# 11 — Cryptography, Downward Compilation (`emit`), Extractors & Formal Conformance

This chapter closes the loop between the **verified model** and the **running
system**. It covers four layers that sit on top of the kernel mathematics of
[09-mathematical-foundations.md](09-mathematical-foundations.md) and the
information-flow/evolution layer of
[10-information-flow-protocols-and-evolution.md](10-information-flow-protocols-and-evolution.md):

1. **Pure Lean cryptography** — FIPS 180-4 SHA-256 and RFC 2104/4231
   HMAC-SHA256, used for report integrity and assessment attestation
   (`Architecture/IO/Sha256.lean`, `Architecture/Semantics/Attestation.lean`,
   `Architecture/Specs/Attestation.lean`).
2. **Gate-enforced downward compilation** — `architecture-check emit` compiles
   an accepted `Architecture` into Kubernetes, SQL RBAC, TypeScript, Rust,
   OpenAPI, and fitness-harness artifacts (`Architecture/Codegen/Emit.lean`).
3. **Deterministic extraction** — zero-dependency Python extractors turn source
   code, Kubernetes manifests, and OpenAPI specs into an observed
   `Architecture` JSON (`tools/extractors/`).
4. **Formal conformance** — extracted facts are compared with the declared
   specification and the executable check is reflected against an independent
   propositional specification (`Architecture/Semantics/Conformance.lean`,
   `Architecture/Specs/Conformance.lean`).

The CLI surface, exit codes, and report envelopes are documented in
[06-json-cli-policy.md](06-json-cli-policy.md); the theorem names below are
exact names in the Lean sources. The end-to-end workflow that uses all of
these pieces is in
[12-synthesizer-and-architecture-walkthrough.md](12-synthesizer-and-architecture-walkthrough.md).

---

## 1. Pure Lean Cryptography

### 1.1 FIPS 180-4 SHA-256 (`Architecture/IO/Sha256.lean`)

The implementation is total, pure Lean over `Array UInt8` and `Array UInt32`.
It is used by the CLI for `inputSha256`, `modelSha256`, `policySha256`,
baseline fingerprints, emitted-artifact digests, and the HMAC primitive. No
external crypto library is linked.

#### Constants and word operations

`sha256K` is the standard 64-entry round-constant table
(`0x428a2f98 … 0xc67178f2`). The kernel theorem

```lean
theorem sha256K_size : sha256K.size = 64 := by decide
```

checks the table length by reduction. `rotr32 x n` is the 32-bit right
rotation

$$
\mathrm{rotr}_{32}(x,n) = (x \ggg n) \;\lor\; (x \lll (32-n)),
$$

and `sha256WordAt bytes off` builds one big-endian 32-bit word from four
`O(1)` indexed byte reads:

$$
w = b_0 \ll 24 \;\lor\; b_1 \ll 16 \;\lor\; b_2 \ll 8 \;\lor\; b_3.
$$

#### Padding math

`sha256Pad` implements the FIPS 180-4 padding rule for a message of length
$L = \text{bytes.size}$ bytes:

1. append the byte `0x80`;
2. append $z$ zero bytes, where

$$
z = (55 + 64 - (L \bmod 64)) \bmod 64;
$$

3. append the 64-bit big-endian bit length $8L$ as eight bytes, unrolled from
   `b7` (most significant) to `b0` (least significant).

The formula is deliberately written with the `+ 64` and outer `% 64` so that
it is total in `Nat` and reduces in the kernel even when $L \bmod 64 \ge 56$
(where a plain `55 - L % 64` would truncate). For example:

* $L = 0$: $z = (119) \bmod 64 = 55$, total padded length $1 + 55 + 8 = 64$;
* $L = 3$ (`"abc"`): $z = (116) \bmod 64 = 52$, total length $3 + 1 + 52 + 8 = 64$;
* $L = 56$: $z = (63) \bmod 64 = 63$, total length $56 + 1 + 63 + 8 = 128$;
* $L = 64$: $z = (119) \bmod 64 = 55$, total length $64 + 1 + 55 + 8 = 128$.

The padding is loop-free and built with `push`/`append`, so each byte is
`O(1)` amortized. Two kernel-checked structural facts pin the exact padded
arrays:

```lean
theorem sha256Pad_empty :
    sha256Pad #[] = #[128] ++ Array.replicate 55 (0 : UInt8) ++ #[0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem sha256Pad_abc :
    sha256Pad #[0x61, 0x62, 0x63]
      = #[97, 98, 99, 128] ++ Array.replicate 52 (0 : UInt8) ++ #[0, 0, 0, 0, 0, 0, 0, 24] := by decide
```

#### Message schedule and compression

For each 64-byte block at byte offset `off`, `sha256Schedule` builds the
64-word schedule $W_0,\dots,W_{63}$:

* $W_i$ for $0 \le i < 16$ is read directly by `sha256WordAt padded (off + 4i)`;
* for $16 \le i < 64$:

$$
\begin{aligned}
s_0(x) &= \mathrm{rotr}_{32}(x,7) \oplus \mathrm{rotr}_{32}(x,18) \oplus (x \gg 3),\\
s_1(x) &= \mathrm{rotr}_{32}(x,17) \oplus \mathrm{rotr}_{32}(x,19) \oplus (x \gg 10),\\
W_i &= W_{i-16} + s_0(W_{i-15}) + W_{i-7} + s_1(W_{i-2}) \pmod{2^{32}}.
\end{aligned}
$$

`sha256Compress` runs the 64 rounds with the standard working variables
$a,\dots,h$:

$$
\begin{aligned}
S_1(e) &= \mathrm{rotr}_{32}(e,6) \oplus \mathrm{rotr}_{32}(e,11) \oplus \mathrm{rotr}_{32}(e,25),\\
\mathrm{ch}(e,f,g) &= (e \land f) \oplus (\neg e \land g),\\
T_1 &= h + S_1(e) + \mathrm{ch}(e,f,g) + K_i + W_i,\\
S_0(a) &= \mathrm{rotr}_{32}(a,2) \oplus \mathrm{rotr}_{32}(a,13) \oplus \mathrm{rotr}_{32}(a,22),\\
\mathrm{maj}(a,b,c) &= (a \land b) \oplus (a \land c) \oplus (b \land c),\\
T_2 &= S_0(a) + \mathrm{maj}(a,b,c),
\end{aligned}
$$

then shifts the state and adds the eight initial state words
`0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c,
0x1f83d9ab, 0x5be0cd19` after all blocks.

#### Complexity and zero-copy entry points

`sha256HexOfArray` pads once, computes `blockCount = padded.size / 64`, and
reads each block by index; there is no list round-trip or rescanning of the
message. The public wrappers are:

| function | input | note |
|---|---|---|
| `sha256HexOfArray` | `Array UInt8` | core, `O(n)` |
| `sha256HexOfByteArray` | `ByteArray` | passes `bytes.data` directly, zero-copy |
| `sha256HexOfBytes` | `List UInt8` | converts via `toArray` (legacy API) |
| `sha256Hex` | `String` | hashes `s.toUTF8` |

The four NIST FIPS 180-4 vectors are checked at runtime by
`sha256VectorsOk`:

| input | expected digest |
|---|---|
| `""` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `"abc"` | `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad` |
| `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"` | `248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1` |
| 64 × `'a'` | `ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb` |

`Main.lean` runs `sha256VectorsOk` on every start of the `architecture-demo`
executable and exits non-zero if any digest differs. Full-digest equalities
do not reduce in the kernel because `String.toUTF8` and the array/loop
machinery are irreducible there, so the vectors are deliberately a runtime
check while the structural padding facts above are kernel-checked by
`decide`. `scripts/check_schemas.py` additionally checks that the CLI's
`inputSha256` matches Python's `hashlib.sha256` on a >100 KB input within a
5-second budget.

### 1.2 RFC 2104 / RFC 4231 HMAC-SHA256 and assessment attestation

#### The primitive

`Architecture/Semantics/Attestation.lean` defines `sha256RawBytes` (the same
padding and compression as `Sha256.lean`, emitting the eight final state
words as 32 big-endian bytes) and `hmacSha256Bytes`:

$$
\begin{aligned}
K' &= \begin{cases}
\mathrm{SHA256}(K) & |K| > 64,\\
K \,\|\, 0^{64-|K|} & |K| \le 64,
\end{cases}\\
\mathrm{ipad} &= K' \oplus 0x36^{64}, \qquad
\mathrm{opad} = K' \oplus 0x5c^{64},\\
\mathrm{HMAC}(K,m) &= \mathrm{SHA256}\bigl((K' \oplus \mathrm{opad}) \;\|\; \mathrm{SHA256}((K' \oplus \mathrm{ipad}) \;\|\; m)\bigr).
\end{aligned}
$$

`hmacSha256Hex` encodes UTF-8 strings and returns lowercase hex. The
executable RFC 4231 known-answer check `hmacSha256VectorsOk` verifies:

| key | message | expected HMAC-SHA256 |
|---|---|---|
| `"Jefe"` | `"what do ya want for nothing?"` | `5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843` |
| `"key"` | `"The quick brown fox jumps over the lazy dog"` | `f7bc83f430538424b13298e6aa6fb143ef4d59a14946175997479dbc2d1a3cd8` |

`Main.lean` checks `hmacSha256VectorsOk` at startup alongside the SHA-256
vectors.

#### Canonical signing payload

An assessment is signed over a deterministic pipe-delimited string
(`canonicalAssessmentPayload`):

```text
scenario | verdict | source | artifactVersion | recordedAt
         | expiresAt | artifactDigest | commit | issuer
```

Concretely, `String.intercalate "|"` joins exactly these nine fields in this
order:

1. `a.scenario`
2. `verdictTag a.verdict` — `"pass"`, `"fail"`, or `"unknown"`
3. `a.source`
4. `toString a.artifactVersion`
5. `toString a.recordedAt`
6. `optNatTag a.expiresAt` — `""` for `none`, decimal for `some n`
7. `optStrTag a.artifactDigest` — `""` for `none`, the string otherwise
8. `optStrTag a.commit`
9. `optStrTag a.issuer`

The signature field itself is not part of the payload. Two signing schemes
are supported:

* **`hmac-sha256`** — `signAssessmentHmac secretKey a` returns
  `"hmac-sha256:" ++ hmacSha256Hex secretKey (canonicalAssessmentPayload a)`.
* **`sha256-envelope`** (legacy) — `signAssessmentSha256Envelope secretKey a`
  returns `"sha256:" ++ sha256Hex (secretKey ++ ":" ++ canonicalAssessmentPayload a)`.
  This is a secret-prefix hash, not a MAC; it is retained for compatibility
  and should not be chosen for new deployments.

#### `sign-evidence` CLI workflow

`architecture-check sign-evidence FILE --key SECRET [--algorithm hmac-sha256|sha256-envelope] [--output FILE] [--allow-unknown-fields]`
parses the architecture, maps `signAssessmentWith` over every assessment,
sets `signature := some sig`, and writes the pretty-printed signed
architecture to stdout or `--output`. It does not add attesters; the
architecture must already declare an `Attester` whose `id` matches each
assessment's `issuer` and whose `publicKey` is the shared secret and
`algorithm` matches the chosen scheme.

```bash
architecture-check sign-evidence architecture.json \
  --key "$SECRET" --algorithm hmac-sha256 --output signed.json
```

#### Verification semantics and reflection theorems

`attesterFor A issuer` is the first `Attester` in `A.attesters` with
`x.id == issuer`. `assessmentSignatureValid A a` returns `true` exactly when:

* `a.issuer = some issuer` and `a.signature = some sig`;
* `attesterFor A issuer = some att`;
* either `att.algorithm == "hmac-sha256"` and
  `sig == signAssessmentHmac att.publicKey a`, or
  `att.algorithm == "sha256-envelope"` and
  `sig == signAssessmentSha256Envelope att.publicKey a`;
* any other algorithm fails closed (`false`).

`unverifiedAttestationAssessments A` filters `A.assessments` by
`!assessmentSignatureValid A a`, and `attestationsOk A` is that list being
empty. Under `--verified`, `PolicyProfile.verified` sets
`requireCryptographicAttestation := true`, which turns each unverified
assessment into a `PolicyViolation.unverifiedAttestation`.

`Architecture/Specs/Attestation.lean` states the independent relational
specifications:

```lean
def AttesterLookup (A : Architecture) (issuer : Id) : Option Attester → Prop
  | some att => FirstWhere (fun x : Attester => x.id = issuer) A.attesters att
  | none => FirstMatch (fun x : Attester => x.id = issuer) A.attesters none

def AssessmentSignatureValidSpec (A : Architecture) (a : Assessment) : Prop :=
  ∃ issuer sig att,
    a.issuer = some issuer ∧ a.signature = some sig ∧
      AttesterLookup A issuer (some att) ∧
        ((att.algorithm = "hmac-sha256" ∧
            sig = signAssessmentHmac att.publicKey a) ∨
          (att.algorithm ≠ "hmac-sha256" ∧
            att.algorithm = "sha256-envelope" ∧
            sig = signAssessmentSha256Envelope att.publicKey a))

def AttestationsOkSpec (A : Architecture) : Prop :=
  ∀ a ∈ A.assessments, AssessmentSignatureValidSpec A a
```

The proved reflection theorems are:

* `attesterFor_eq_iff` — `attesterFor A issuer = o ↔ AttesterLookup A issuer o`,
  using `find?_eq_none_iff_firstMatch` / `find?_eq_some_iff_firstWhere` and
  `firstWhere_unique` in the signature proof;
* `assessmentSignatureValid_eq_true_iff` — the executable validity check is
  equivalent to `AssessmentSignatureValidSpec`, by case analysis on
  `issuer`, `signature`, `attesterFor`, and the two algorithm branches;
* `mem_unverifiedAttestationAssessments_iff` — membership in the unverified
  list is exactly membership in `A.assessments` with
  `assessmentSignatureValid A a = false`;
* `attestationsOk_eq_true_iff` — `attestationsOk A = true ↔ AttestationsOkSpec A`,
  via `List.filter_eq_nil_iff`.

#### Trust boundary

The cryptography is **symmetric and declared-key**:

* `Attester.publicKey` is a string holding the shared secret for HMAC or the
  envelope key; despite the field name it is not an asymmetric public key.
* HMAC-SHA256 provides integrity and authenticity to parties sharing the
  secret; it does **not** provide public verifiability or non-repudiation.
* `sha256-envelope` is a legacy secret-prefix construction and is weaker than
  HMAC.
* Asymmetric **Ed25519 / Sigstore** verification is intentionally outside the
  Lean checker. `--verified` verifies only the two symmetric schemes above
  against declared attesters; an external verifier is still required for
  asymmetric signatures, key rotation, and trust-root distribution.
* Key custody, secret distribution, and the honesty of the declared
  `attesters` list remain deployment responsibilities. The checker proves
  that the recorded signature matches the declared key and canonical payload;
  it does not prove that the key was kept secret or that the evidence source
  is honest.

---

## 2. Gate-Enforced Downward Compilation (`Architecture/Codegen/Emit.lean`)

### 2.1 Proof-carrying compilation model

`Emit.lean` defines pure, total emitters over the `Architecture` record. The
proof-carrying entry point is:

```lean
def emitChecked (ca : CheckedArchitecture) (target : EmitTarget) : List EmittedArtifact :=
  emitArtifacts ca.value target
```

`CheckedArchitecture` carries `ca.valid`, the proof that the model's
validation-problem list is empty; `emitChecked` compiles `ca.value` and
therefore cannot be called on an unchecked value without the wrapper. The
CLI adds the full policy gate on top: `runEmit` parses the file, replaces
`asOf` with the trusted `--as-of`, computes `gateReport policy arch`, and:

* if `!report.accepted`, writes **no artifacts** and prints a JSON envelope
  with `"accepted": false`, `"emitted": false`, `"target"`, `"outDir"`, and
  the gate report fields, exiting `1`;
* if accepted, writes every artifact under `--out-dir` (creating parent
  directories), computes `sha256Hex art.content` for each, and prints an
  envelope with `"accepted": true`, `"emitted": true`, `"artifactCount"`,
  and `"artifacts": [{"path", "sha256"}, …]`, exiting `0`.

```bash
architecture-check emit architecture.json --as-of "$NOW" \
  --strict --target all --out-dir generated
```

`--target` accepts `k8s`, `sql`, `typescript`, `rust`, `openapi`, `tests`,
or `all` (default `all`). `--out-dir` and `--as-of` are required. The policy
flags (`--minimal`, `--standard`, `--strict`, `--verified`, `--policy`) select
the gate that must accept before anything is emitted.

Every emitter is a deterministic function of the model: a diff in a
generated artifact is traceable to a declared model change. `emitArtifacts`
dispatches as:

```lean
| .all => emitK8s A ++ emitSql A ++ emitTypeScript A ++ emitRust A ++
          emitOpenApi A ++ emitTests A
```

### 2.2 Translation table: relation → artifact

| `Architecture` relation / field | Emitted artifact | How it is compiled |
|---|---|---|
| `components`, `connectors`, `ports`, `componentOwners`, `componentZones`, `zoneGateways` | `k8s/network-policies.yaml` | One default-deny `NetworkPolicy` per component; ingress/egress opened only along declared connectors; owner, trust-zone, and gateway-approval annotations |
| `components`, `replicaPolicies`, `separationRequirements`, `componentArtifacts`, `componentOwners`, `componentZones` | `k8s/deployments.yaml` | One `Deployment` per component with replicas, topology spread, pod anti-affinity, image + digest, owner/zone/artifact annotations |
| `components`, `stores`, `storeOwners`, `reads`, `writes` | `sql/store-sovereignty.sql` | PostgreSQL RBAC: revoke PUBLIC writes, one role per component, owner-only write grants, declared read-only `SELECT` grants |
| `components`, `ports`, `portContracts`, `componentOwners` | `typescript/ports/<c>.ts` | Typed port interfaces, port-id constants, contract name/version constants, `ProvidedPorts`/`RequiredPorts` maps |
| `layers`, `modules`, `moduleLayers`, `moduleDependencies`, `components`, `componentOwners` | `typescript/architecture-boundaries.json` | Machine-readable layer ranks, per-module `mayImport`, dependency list, owners, ESLint boundary rules |
| `components`, `ports`, `portContracts`, `componentOwners` | `rust/Cargo.toml`, `rust/crates/<c>/Cargo.toml`, `rust/crates/<c>/src/lib.rs`, `rust/crates/<c>/src/ports.rs` | Workspace + per-crate manifests, `pub mod ports;`, port constants and traits |
| `ports` (provided), `portContracts` | `openapi/<port>.json` | OpenAPI 3.1.0 stub per provided port with contract `info` and lossless `x-arch-owner` / `x-arch-port` metadata |
| `goals`, `goalOwners`, `scenarios`, `scenarioThresholds`, `fitnessFunctions`, `assessments` template | `tests/fitness-harness.json` | Goals, scenarios + thresholds, executable fitness functions, and null-filled assessment templates |

#### `k8s/network-policies.yaml`

`emitK8s` joins one `k8sNetworkPolicyDoc A c` per component with `\n---\n`.
For component `c`:

* `metadata.name: default-deny-<c>`, label `app: <c>`;
* annotations (when present): `architecture.io/owner: <owner>`,
  `architecture.io/trust-zone: <zone>`, and for every connector touching `c`
  (ingress or egress) `architecture.io/connector-<k.id>-gateway-approved: "<gatewayApproved A k.id>"`;
* `spec.podSelector.matchLabels.app: <c>`;
* `policyTypes: [Ingress, Egress]`;
* `ingress`: for each connector whose **server** endpoint component is `c`,
  a `from` rule selecting the connector's **client** component by
  `podSelector.matchLabels.app`; if none, `ingress: []`;
* `egress`: for each connector whose **client** endpoint component is `c`,
  a `to` rule selecting the connector's **server** component; if none,
  `egress: []`.

Thus the policy is default-deny in both directions and the only allowed paths
are exactly the declared connectors. Gateway approval is surfaced as an
annotation computed from `gatewayApproved` (approved, unexpired, declared
approver principal).

#### `k8s/deployments.yaml`

`emitK8s` joins one `k8sDeploymentDoc A c` per component with `\n---\n`.
For component `c`:

* `metadata.name: <c>`, labels `app: <c>` and optional
  `architecture.io/owner: <owner>`;
* annotations: optional `architecture.io/trust-zone: <zone>` and
  `architecture.io/artifact-version: v<version>` when a `ComponentArtifact`
  exists;
* `spec.replicas`: `replicasFor A c` — the declared
  `ComponentReplicaPolicy.minReplicas`, or `1` when no policy exists or the
  policy is `0`;
* `spec.selector.matchLabels.app: <c>` and template label `app: <c>`;
* if `replicas > 1`, `topologySpreadConstraints` with `maxSkew: 1`,
  `topologyKey: topology.kubernetes.io/zone`,
  `whenUnsatisfiable: DoNotSchedule`, and a label selector on `app: <c>`;
* if `separationRequirements` mention `c`, `affinity.podAntiAffinity.requiredDuringSchedulingIgnoredDuringExecution`
  with one term per peer: `differentUnits` uses
  `topologyKey: kubernetes.io/hostname`; `differentDomains` uses
  `topologyKey: topology.kubernetes.io/zone`; each term selects
  `matchLabels.app: <peer>`;
* one container named `<c>` with image `containerImageOf A c`:
  `registry.architecture.local/<c>:v<version>` plus `@<digest>` when the
  artifact declares a digest, or `registry.architecture.local/<c>:latest`
  when no artifact is declared; `imagePullPolicy: IfNotPresent`.

#### `sql/store-sovereignty.sql`

`emitSql` emits one script with a transaction (`BEGIN; … COMMIT;`):

1. header comments and
   `REVOKE INSERT, UPDATE, DELETE, TRUNCATE ON ALL TABLES IN SCHEMA public FROM PUBLIC;`
2. `CREATE ROLE "<c>" NOLOGIN;` and
   `GRANT USAGE ON SCHEMA public TO "<c>";` for every component;
3. for each store `s` in `A.stores`:
   * if `storeOwners` has no owner for `s`, a comment saying default-deny
     applies and **no grants** are issued;
   * otherwise, with declared owner `o`:
     * `REVOKE ALL PRIVILEGES ON TABLE "<s>" FROM PUBLIC;`
     * `GRANT SELECT, INSERT, UPDATE, DELETE ON TABLE "<s>" TO "<o>";`
     * for every declared non-owner writer `w` (from `A.writes`, deduped,
       excluding `o`), a comment
       `-- NOTE: declared writer "<w>" is not the owner of "<s>"; no write grant issued.`
       — no write privilege is ever granted to a non-owner;
     * for every declared non-owner reader `r` (from `A.reads`, deduped,
       excluding `o`), `GRANT SELECT ON TABLE "<s>" TO "<r>"; -- declared non-owner read`.

This is the RBAC projection of the kernel's `dataSovereignty` axiom: single
writer (the owner), declared read-only access for other readers, and no
PUBLIC write privileges.

#### `typescript/ports/<c>.ts` and `typescript/architecture-boundaries.json`

For each component `c`, `tsComponentFile` emits a header with component and
optional owner, then one block per port owned by `c`:

* comment `// provided port "<id>"` or `// required port "<id>"`;
* `export const PORT_<SYM>_ID = "<id>";` where `SYM` is
  `(sanitizeIdent p.id).toUpper` and `sanitizeIdent` replaces every
  non-alphanumeric character with `_`;
* if a `PortContract` exists for the port:
  `PORT_<SYM>_CONTRACT_NAME = "<name>";` and
  `PORT_<SYM>_VERSION = "<major>.<minor>.0";`;
* `export interface I<UpperFirst(sanitizeIdent id)> { readonly portId: "<id>"; readonly direction: "provided"|"required"; }`;
* `ProvidedPorts` and `RequiredPorts` interfaces mapping each sanitized port
  id to its interface type.

`tsBoundariesJson` emits a compressed JSON manifest with:

* `generatedBy: "architecture-emit"`, `modelVersion`,
  `description`, `layerDirection: "higher-rank-may-import-lower-rank"`;
* `layers: [{id, rank}]`;
* `modules: [{id, layer, mayImport}]` where `modulesMayImport A m` is the
  list of other modules whose layer rank is `<=` the rank of `m`'s layer
  (modules without a declared layer may import nothing);
* `moduleDependencies: [{from, to}]`;
* `components: [{id, owner}]`;
* `rules: {enforce: "import-boundaries", allowSameLayerImports: true}`.

#### `rust/Cargo.toml` and `rust/crates/<c>/src/ports.rs`

`emitRust` emits:

* `rust/Cargo.toml` — `[workspace]` with `resolver = "2"`, one member
  `"crates/<c>"` per component, and `[workspace.package]` with
  `version = "1.0.0"`, `edition = "2021"`;
* per component `c`:
  * `rust/crates/<c>/Cargo.toml` — package `name = "<c>"`, workspace
    version/edition, `[lib] path = "src/lib.rs"`;
  * `rust/crates/<c>/src/lib.rs` — `pub mod ports;`;
  * `rust/crates/<c>/src/ports.rs` — header with component/owner, then per
    port: `pub const PORT_<SYM>: &str = "<id>";`, optional
    `PORT_<SYM>_CONTRACT_NAME`, `PORT_<SYM>_VERSION_MAJOR`,
    `PORT_<SYM>_VERSION_MINOR`, and a trait
    `<UpperFirst(sanitizeIdent id)>` with
    `fn port_id(&self) -> &'static str { PORT_<SYM> }`.

#### `openapi/<port>.json`

`emitOpenApi` emits one OpenAPI 3.1.0 document per **provided** port `p`:

```json
{
  "openapi": "3.1.0",
  "info": {
    "title": "<contract.name or p.id>",
    "version": "<major>.<minor>.0 or 1.0.0",
    "x-arch-owner": "<p.owner>",
    "x-arch-port": "<p.id>"
  },
  "paths": {
    "/": {
      "get": {
        "operationId": "<sanitizeIdent p.id>",
        "summary": "Provided port <p.id> of component <p.owner>",
        "responses": {"200": {"description": "OK"}}
      }
    }
  }
}
```

The `x-arch-owner` and `x-arch-port` keys are the lossless round-trip
metadata: `extract_openapi.py` reads them first (before falling back to
`x-component`/`x-owner`/`x-port-id` or slug-derived defaults), so the emitted
port id and owner survive extraction exactly. The contract name is carried
in `info.title` and re-slugified by the extractor; contract names that are
already lowercase slug-compatible round-trip exactly. The version is parsed
as `major.minor` from `info.version`.

#### `tests/fitness-harness.json`

`emitTests` emits a compressed JSON harness spec:

* `generatedBy: "architecture-emit"`, `modelVersion`;
* `goals: [{id, priority, owner}]` (owner from `goalOwners`);
* `scenarios: [{id, goal, threshold}]` where `threshold` is
  `{unit, op, target}` from `scenarioThresholds` (`op` is `atLeast`,
  `atMost`, or `equal`) or `null`;
* `fitnessFunctions: [{id, scenario, kind, executable: true}]` where `kind`
  is `test`, `monitor`, `review`, `proof`, or `analysis`;
* `assessmentTemplates: [{scenario, expected: {verdict, source,
  artifactVersion, recordedAt, expiresAt, observed, observedUnit,
  artifactDigest, commit, issuer, signature}}]` with every expected field
  `null` — the template lists exactly the provenance fields an evidence
  collector must fill.

The example theorems in `Examples.Codegen` check by `decide` that
`k8s/network-policies.yaml`, `sql/store-sovereignty.sql`, and
`tests/fitness-harness.json` are in the `.all` path list.

---

## 3. Deterministic Extraction & Formal Conformance

### 3.1 `tools/extractors/extract_code.py`

Zero-dependency source extractor for Python, TypeScript/JavaScript, Rust, and
Go. It ignores `.git`, `node_modules`, `.lake`, `target`, `dist`,
`__pycache__`, and walks files in sorted order for deterministic output.

**Language map** (`LANGUAGE_BY_EXT`): `.ts/.tsx/.js/.mjs → ts`, `.py →
python`, `.rs → rust`, `.go → go`.

**Module roots** come from manifests (`pyproject.toml`, `package.json`,
`Cargo.toml`, `go.mod`) and top-level Python packages (`__init__.py`), with
module ids slugified from package/crate/module names; remaining files fall
back to their top-level directory (or file stem). Manifests also supply
import aliases (e.g. `@acme/kit → frontend-kit`, Go module paths).

**Dependency extraction**:

* Python — `ast.parse` over `Import`/`ImportFrom`, resolving absolute and
  relative imports against module ids/aliases; regex fallback on syntax
  errors;
* TypeScript/JavaScript — regex over `from '…'`, `import '…'`, and
  `require('…')`, resolving relative paths and package aliases;
* Rust — regex over `use …;` and `mod …;`, resolving `crate::…`, aliases,
  and crate names (crate-local modules ignored);
* Go — regex over `import (…)` and single `import`, matching module paths
  and aliases.

**SQL and annotations** (`_collect_accesses`):

* annotation regex
  `@arch-(component|store-read|store-write|port-provided|port-required)\s+([A-Za-z0-9_.\-/:]+)`;
* `@arch-component <id>` sets the active subject for that line and subsequent
  lines; `@arch-store-read`/`@arch-store-write` add `(active, store)` to
  reads/writes and declare the store; `@arch-port-provided`/`@arch-port-required`
  add `(port, active, direction)`;
* SQL regexes scan the raw text for `SELECT … FROM <table>`, `INSERT INTO
  <table>`, `UPDATE <table> SET`, and `DELETE FROM <table>`; each access is
  attributed to the active subject on the matching line (default: first
  `@arch-component` in the file, else the module id);
* annotations and SQL are matched textually, including inside comments or
  string literals (the test fixture deliberately shows a SQL string being
  detected).

Output keys: `modules`, `moduleDependencies`, `stores`, `reads`, `writes`,
`components`, `ports` — all sorted and deduplicated, with one port record per
port id.

### 3.2 `tools/extractors/extract_k8s.py`

Pure-Python Kubernetes extractor with **no PyYAML dependency**. It includes a
minimal deterministic YAML subset parser supporting block mappings/sequences,
flow `[...]`/`{...}`, quoted/plain scalars, comments, multi-document `---`
separators, and JSON input. A `kind: List` document is flattened.

Supported kinds: `Deployment`, `StatefulSet`, `Service`, `NetworkPolicy`,
`Namespace`. For each workload (`Deployment`/`StatefulSet`):

* `unit = metadata.name`, `environment = metadata.namespace or "default"`;
* `component` from labels `app.kubernetes.io/name`, `app`, or `k8s-app`
  (first non-empty), else the workload name;
* `replicas` from `spec.replicas` (default 1, clamped at 0), taking the
  maximum per component for `replicaPolicies`;
* primary container: the container whose `name` equals the component, else
  the first container (or first init container);
* image parsing: digest after `@`, version = first integer in the tag
  (default 0); the highest version per component wins, with a digest
  preferred on ties;
* topology/failure domains collected from topology labels/annotations
  (`topology.kubernetes.io/region|zone|node`, legacy
  `failure-domain.beta.kubernetes.io/...`, `kubernetes.io/hostname`,
  `cluster`), `nodeSelector`, required `nodeAffinity`, and
  `topologySpreadConstraints` (falling back to the kind name when no concrete
  value is pinned);
* one `RuntimeObservation` per workload:
  `{component, unit, artifactVersion, environment, digest, source:
  "k8s-extractor", collectedAt: collected_at}`.

`Namespace` documents populate `environments` with inferred kinds
(`production` if the name contains `prod`, `staging` for `stag`/`stage`/
`preprod`, else `development`). `Service` and `NetworkPolicy` are parsed and
accepted but emit no standalone architecture entity.

Output keys: `components`, `deploymentUnits`, `placements`,
`environments`, `environmentUnits`, `failureDomains`, `unitDomains`,
`replicaPolicies`, `componentArtifacts`, plus the sorted/deduplicated
observation list. CLI: `extract_k8s.py MANIFESTS... [--out FILE]
[--observations-out FILE] [--collected-at UNIX]`.

### 3.3 `tools/extractors/extract_openapi.py`

Zero-dependency OpenAPI 3.x extractor for JSON, YAML, or directories of
specs. It reuses `parse_yaml_documents` from `extract_k8s.py`, requires
`openapi` to start with `"3."`, and requires an `info` object.

For each spec:

* `title = info.title` or the file stem; `slug = _slugify(title)` (NFKD
  ASCII, lowercase, non-alphanumerics collapsed to `-`);
* `major, minor` parsed from `info.version` (leading `v` and pre-release/
  build suffixes tolerated; fallback to first `N[.M]`; else `0, 0`);
* owner: `info["x-arch-owner"]` if non-empty, else top-level `x-component` or
  `x-owner`, else `slug`;
* port id: `info["x-arch-port"]` if non-empty, else top-level `x-port-id`,
  else `f"{slug}.prov"`;
* direction is always `"provided"`; contract name is `slug`.

Output: `{"ports": [{id, owner, direction}], "portContracts": [{port, name,
major, minor}]}`, sorted by id/port. CLI: `extract_openapi.py SPECS...
[--out FILE]`.

### 3.4 `tools/extractors/extract_all.py`

The unified CLI merges the three extractors into one clean
`Architecture`-compatible JSON document containing only schema keys:

```bash
python3 tools/extractors/extract_all.py \
  --repo . --k8s k8s/ --openapi openapi/ \
  --out extracted.json --observations-out observations.json --as-of "$NOW"
```

Merge rules:

* `modules` deduped by `id`; `moduleDependencies` deduped by `(source,
  target)` and filtered to declared module ids;
* `ports` merged from code + OpenAPI, sorted, one record per id;
* `portContracts` deduped by `port` and filtered to declared port ids;
* `stores` deduped by `id`; `reads`/`writes` deduped and filtered to declared
  store ids;
* `components` is the union of code components, Kubernetes components, port
  owners, read/write subjects, placement components, and artifact components;
* deployment fields (`deploymentUnits`, `placements`, `environments`,
  `environmentUnits`, `failureDomains`, `unitDomains`, `replicaPolicies`,
  `componentArtifacts`) come from the Kubernetes extractor;
* `modelVersion` is fixed at `1` and `asOf` is the supplied `--as-of` value.

All output is `json.dumps(..., indent=2, sort_keys=True)` with a trailing
newline, so repeated runs on the same inputs are byte-identical. No
third-party packages are imported.

### 3.5 Exact conformance rules

`Architecture/Semantics/Conformance.lean` defines the issue type:

```lean
inductive ConformanceIssue where
  | undeclaredComponent (component : Id)
  | undeclaredModuleDependency (source target : Id)
  | undeclaredStoreWrite (writer store : Id)
  | undeclaredStoreRead (reader store : Id)
  | undeclaredPort (port owner : Id)
  | contractVersionDrift (port : Id) (expectedName actualName : Id)
      (expectedMajor expectedMinor actualMajor actualMinor : Nat)
```

`conformanceIssues spec extracted` concatenates six checks in this order:

| issue | condition on extracted facts | specification clause (`ConformanceIssueSpec`) |
|---|---|---|
| `undeclaredComponent c` | `c ∈ extracted.components` and `c ∉ spec.components` | `c ∈ extracted.components ∧ c ∉ spec.components` |
| `undeclaredModuleDependency s t` | `(s,t) ∈ extracted.moduleDependencies` and not in `spec.moduleDependencies` | `∃ d ∈ extracted.moduleDependencies, d.source = s ∧ d.target = t ∧ d ∉ spec.moduleDependencies` |
| `undeclaredStoreWrite w s` | `(w,s) ∈ extracted.writes` and not in `spec.writes` | `∃ x ∈ extracted.writes, x.writer = w ∧ x.store = s ∧ x ∉ spec.writes` |
| `undeclaredStoreRead r s` | `(r,s) ∈ extracted.reads` and not in `spec.reads` | `∃ x ∈ extracted.reads, x.reader = r ∧ x.store = s ∧ x ∉ spec.reads` |
| `undeclaredPort p o` | no `sp ∈ spec.ports` with `sp.id = p ∧ sp.owner = o ∧ sp.direction = p.direction` | `∃ q ∈ extracted.ports, q.id = p ∧ q.owner = o ∧ ¬ ∃ sp ∈ spec.ports, sp.id = q.id ∧ sp.owner = q.owner ∧ sp.direction = q.direction` |
| `contractVersionDrift p en an emaj emin amaj amin` | `ec ∈ extracted.portContracts`, `sc = portContractFor spec ec.port` exists, and not (`contractsCompatible sc ec ∧ sc.name = ec.name ∧ sc.major = ec.major ∧ sc.minor = ec.minor`) | `∃ ec ∈ extracted.portContracts, ec.port = p ∧ ec.name = an ∧ ec.major = amaj ∧ ec.minor = amin ∧ ∃ sc, FirstPortContract spec ec.port sc ∧ sc.name = en ∧ sc.major = emaj ∧ sc.minor = emin ∧ ¬ (ContractCompatibleSpec sc ec ∧ sc.name = ec.name ∧ sc.major = ec.major ∧ sc.minor = ec.minor)` |

Important details:

* Conformance is **one-directional**: extracted facts must be a subset of
  declared facts. Missing declarations in the extraction are not issues;
  extra or drifted facts are.
* `undeclaredPort` compares the triple `(id, owner, direction)`, not just the
  id.
* `contractVersionDrift` is emitted only when the specification has a
  contract for that port (`portContractFor spec ec.port = some sc`). If the
  spec declares no contract for the port, no drift issue is produced. The
  check requires exact `name`, `major`, and `minor` equality in addition to
  `contractsCompatible sc ec` (which itself requires same name, same major,
  and `sc.minor <= ec.minor`), so even a compatible minor bump is reported as
  drift until the specification is updated.
* `conforms spec extracted := conformanceIssues spec extracted == []`.
  `conformanceReport` adds `specComponents`, `extractedComponents`, `issues`,
  and `conforms`; the CLI `check-conformance SPEC_FILE EXTRACTED_FILE
  [--format json|pretty] [--output FILE]` prints
  `{schemaVersion, toolVersion, command, accepted, conforms, specComponents,
  extractedComponents, issues}` and exits `0` iff `conforms`.

### 3.6 Reflection walkthrough

`Architecture/Specs/Conformance.lean` proves the executable check equals the
independent specification:

1. **`mem_contractDriftIssues_iff`** — unfolds `List.mem_filterMap`, cases on
   `portContractFor spec ec.port`, and converts the Boolean conjunction into
   the propositional `ContractCompatibleSpec` using
   `contractsCompatible_eq_true_iff` and `portContractFor_eq_some_iff`.
2. **`mem_conformanceIssues_iff`** — cases on each `ConformanceIssue`
   constructor; for the five list-membership rules it unfolds
   `conformanceIssues`, `ConformanceIssueSpec`, `List.mem_append`,
   `List.mem_map`, `List.mem_filter`, and closes with `grind`; for
   `contractVersionDrift` it plugs in `mem_contractDriftIssues_iff` and
   `grind`.
3. **`conforms_eq_true_iff`** — `conforms spec extracted = true ↔
   ConformsSpec spec extracted`, where `ConformsSpec` is
   `∀ issue, ¬ ConformanceIssueSpec spec extracted issue`. Forward direction:
   `conformanceIssues = []` plus membership reflection gives a contradiction
   for any issue satisfying the spec. Backward direction: if no issue
   satisfies the spec, `List.eq_nil_iff_forall_not_mem` gives the empty issue
   list.
4. **Meta-theorem `conforms_preserves_write_sovereignty`**:

```lean
theorem conforms_preserves_write_sovereignty {spec extracted : Architecture}
    (hSpec : Holds .dataSovereignty spec)
    (hConf : conforms spec extracted = true) :
    ∀ w ∈ extracted.writes, w ∈ spec.writes ∧
      findOwner spec.storeOwners w.store = some w.writer
```

Proof sketch: from `hConf` obtain `ConformsSpec spec extracted`. For any
extracted write `w`, if `w ∉ spec.writes` then
`ConformanceIssueSpec spec extracted (.undeclaredStoreWrite w.writer w.store)`
holds (witness `w`), contradicting `ConformsSpec`; hence `w ∈ spec.writes`.
Unfolding `dataSovereignty spec = true` gives, for every declared write, that
its writer is the declared store owner; case analysis on
`findOwner spec.storeOwners w.store` yields the required equality. In words:
**if the specification enforces single-writer data sovereignty and the
extracted code conforms, every extracted write is a declared write by the
store's sole owner.** This is the formal bridge between the kernel axiom and
the extracted codebase.

### 3.7 The lossless round-trip

```text
verified.json
    │  architecture-check emit --target all --out-dir generated
    ▼
generated/
  k8s/network-policies.yaml      (default-deny + connector allowlists + annotations)
  k8s/deployments.yaml           (replicas, spread, anti-affinity, image@digest)
  sql/store-sovereignty.sql      (owner-only writes, declared read-only SELECT)
  typescript/ports/<c>.ts        (port ids, contracts, interfaces)
  typescript/architecture-boundaries.json
  rust/Cargo.toml + crates/<c>/… (workspace, port constants, traits)
  openapi/<port>.json            (x-arch-owner, x-arch-port, contract info)
  tests/fitness-harness.json     (goals, scenarios, thresholds, templates)
    │  python3 tools/extractors/extract_all.py \
    │      --repo generated --k8s generated/k8s --openapi generated/openapi \
    │      --out extracted.json
    ▼
extracted.json
    │  architecture-check check-conformance verified.json extracted.json
    ▼
accepted: true  (issues: [])
```

The round-trip is lossless **for the conformance relation**, not for the
entire `Architecture` record:

* OpenAPI `x-arch-owner` and `x-arch-port` preserve port identity and owner;
  `info.title`/`info.version` preserve the contract name and `major.minor`.
* Kubernetes labels/annotations preserve component names, owners, trust
  zones, artifact versions, and digests; the extractor also derives
  deployment facts and `RuntimeObservation`s.
* SQL encodes store ownership and read grants, but the extractor's SQL
  regexes look for DML (`SELECT … FROM`, `INSERT INTO`, `UPDATE … SET`,
  `DELETE FROM`), not `GRANT` statements, so the emitted RBAC script does not
  fabricate store accesses.
* Generated TypeScript/Rust port scaffolds contain no imports or `@arch-*`
  annotations, so they do not fabricate module dependencies or extra ports.
* Conformance checks only components, module dependencies, store reads/writes,
  ports, and port contracts; deployment units/placements and other fields are
  extracted for reconciliation and inspection but are not part of
  `conformanceIssues`.

---

## 4. Summary

| layer | executable | specification | guarantee |
|---|---|---|---|
| SHA-256 | `sha256Hex`, `sha256HexOfByteArray` | `sha256K_size`, `sha256Pad_empty`, `sha256Pad_abc` | kernel-checked structure; NIST vectors at runtime |
| HMAC-SHA256 | `hmacSha256Hex`, `signAssessmentHmac` | RFC 4231 vectors at runtime | RFC 2104 construction; symmetric shared-key trust |
| Attestation | `assessmentSignatureValid`, `attestationsOk` | `AssessmentSignatureValidSpec`, `AttestationsOkSpec` | `assessmentSignatureValid_eq_true_iff`, `attestationsOk_eq_true_iff` |
| Compilation | `emitChecked`, `emitArtifacts` | `CheckedArchitecture.valid` + CLI `gateReport.accepted` | no artifacts emitted unless the gate accepts |
| Conformance | `conformanceIssues`, `conforms` | `ConformanceIssueSpec`, `ConformsSpec` | `mem_conformanceIssues_iff`, `conforms_eq_true_iff`, `conforms_preserves_write_sovereignty` |

For the synthesizer that produces the `verified.json` input, the repository
map, and a copy-pasteable end-to-end run, continue to
[12-synthesizer-and-architecture-walkthrough.md](12-synthesizer-and-architecture-walkthrough.md).
For the CLI/report contract see [06-json-cli-policy.md](06-json-cli-policy.md);
for the proof boundary see [03-soundness-and-limits.md](03-soundness-and-limits.md).
