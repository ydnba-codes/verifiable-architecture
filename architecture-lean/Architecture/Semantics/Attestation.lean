import Std
import Lean.Data.Json
import Architecture.Kernel.Syntax
import Architecture.IO.Sha256
import Architecture.Kernel.Witness

namespace Architecture

/-- Raw 32-byte SHA-256 digest of a byte array. Reuses the padding and
compression function from `Architecture.IO.Sha256`, emitting the eight final
state words in big-endian byte order. -/
def sha256RawBytes (bytes : Array UInt8) : Array UInt8 := Id.run do
  let padded := Architecture.IO.sha256Pad bytes
  let blockCount := padded.size / 64
  let mut h : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  for i in [0:blockCount] do
    h := Architecture.IO.sha256Compress h padded (i * 64)
  let mut out : Array UInt8 := Array.mkEmpty 32
  for w in h do
    out := out.push (UInt8.ofNat ((w >>> 24).toNat % 256))
    out := out.push (UInt8.ofNat ((w >>> 16).toNat % 256))
    out := out.push (UInt8.ofNat ((w >>> 8).toNat % 256))
    out := out.push (UInt8.ofNat (w.toNat % 256))
  return out

/-- RFC 2104 HMAC-SHA256 over raw byte arrays, with block size 64 bytes and
the standard `ipad = 0x36` / `opad = 0x5c` pads. Keys longer than one block
are first hashed to 32 bytes; shorter keys are zero-padded to 64 bytes. -/
def hmacSha256Bytes (key msg : Array UInt8) : Array UInt8 :=
  let blockSize := 64
  let key' := if key.size > blockSize then sha256RawBytes key else key
  let paddedKey := key'.append (Array.replicate (blockSize - key'.size) (0 : UInt8))
  let ipad := paddedKey.map (fun b => b ^^^ (0x36 : UInt8))
  let opad := paddedKey.map (fun b => b ^^^ (0x5c : UInt8))
  let inner := sha256RawBytes (ipad ++ msg)
  sha256RawBytes (opad ++ inner)

/-- Hex encoding of a single byte, zero-padded to two lowercase hex digits. -/
def hexByte (b : UInt8) : String :=
  let digits := String.ofList (Nat.toDigits 16 b.toNat)
  String.ofList (List.replicate (2 - digits.length) '0') ++ digits

/-- Hex encoding of a byte array. -/
def bytesToHex (bytes : Array UInt8) : String :=
  bytes.toList.map hexByte |>.foldl (· ++ ·) ""

/-- RFC 2104 HMAC-SHA256 of UTF-8 strings, returned as lowercase hex. -/
def hmacSha256Hex (key msg : String) : String :=
  bytesToHex (hmacSha256Bytes key.toUTF8.data msg.toUTF8.data)

/-- Executable RFC 4231 / known-answer check for the HMAC-SHA256 primitive. -/
def hmacSha256VectorsOk : Bool :=
  hmacSha256Hex "Jefe" "what do ya want for nothing?" ==
      "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843" &&
  hmacSha256Hex "key" "The quick brown fox jumps over the lazy dog" ==
      "f7bc83f430538424b13298e6aa6fb143ef4d59a14946175997479dbc2d1a3cd8"

/-- Stable string tag for a verdict in the canonical signing payload. -/
def verdictTag : Verdict → String
  | .pass => "pass"
  | .fail => "fail"
  | .unknown => "unknown"

/-- Encoding of an optional Nat in the canonical signing payload. -/
def optNatTag : Option Nat → String
  | none => ""
  | some n => toString n

/-- Encoding of an optional String in the canonical signing payload. -/
def optStrTag : Option String → String
  | none => ""
  | some s => s

/-- Canonical, pipe-delimited payload signed for an assessment attestation. -/
def canonicalAssessmentPayload (a : Assessment) : String :=
  String.intercalate "|"
    [a.scenario, verdictTag a.verdict, a.source, toString a.artifactVersion,
      toString a.recordedAt, optNatTag a.expiresAt, optStrTag a.artifactDigest,
      optStrTag a.commit, optStrTag a.issuer]

/-- HMAC-SHA256 attestation over an assessment's canonical payload, tagged
with the `hmac-sha256:` algorithm prefix. -/
def signAssessmentHmac (secretKey : String) (a : Assessment) : String :=
  "hmac-sha256:" ++ hmacSha256Hex secretKey (canonicalAssessmentPayload a)

/-- Legacy sha256-envelope attestation: SHA-256 over `secretKey:payload`,
tagged with the `sha256:` algorithm prefix. -/
def signAssessmentSha256Envelope (secretKey : String) (a : Assessment) : String :=
  "sha256:" ++ Architecture.IO.sha256Hex
    (secretKey ++ ":" ++ canonicalAssessmentPayload a)

/-- Look up the declared attester for `issuer` in `A.attesters`. -/
def attesterFor (A : Architecture) (issuer : Id) : Option Attester :=
  A.attesters.find? (fun x => x.id == issuer)

/-- An assessment signature is valid when it names an issuer and signature,
that issuer resolves to a declared attester, and the signature matches the
attester's configured algorithm and key material. Unknown algorithms fail. -/
def assessmentSignatureValid (A : Architecture) (a : Assessment) : Bool :=
  match a.issuer, a.signature with
  | some issuer, some sig =>
      match attesterFor A issuer with
      | none => false
      | some att =>
          if att.algorithm == "hmac-sha256" then
            sig == signAssessmentHmac att.publicKey a
          else if att.algorithm == "sha256-envelope" then
            sig == signAssessmentSha256Envelope att.publicKey a
          else
            false
  | _, _ => false

/-- Assessments whose attestation signature does not verify. -/
def unverifiedAttestationAssessments (A : Architecture) : List Assessment :=
  A.assessments.filter (fun a => !assessmentSignatureValid A a)

/-- Attestation policy: every recorded assessment carries a valid signature. -/
def attestationsOk (A : Architecture) : Bool :=
  unverifiedAttestationAssessments A == []

end Architecture
