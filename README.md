<p align="center">
  <img src="assets/banner.png" alt="Verifiable Architecture" width="100%">
</p>

# Verifiable Architecture

Software architecture is usually written in diagrams, documents, and team memory. This project turns that description into a small, precise model that a program can check. You describe components, owners, interfaces, data stores, deployments, goals, evidence, and decisions as JSON. The checker then runs rules over the model and gives you a gate report.

The intended way to use it is through the `verifiable-architecture` agent skill. The skill knows how to inspect a repository, write the model, run the checker, interpret failures, and report what is proven and what is only declared.

## Start with the skill

Install the skill into your coding agent, then ask it to model or check an architecture.

```text
Use verifiable-architecture to model this repository and run the standard gate.
```

```text
Use verifiable-architecture to add a policy for production deployment and check it.
```

```text
Use verifiable-architecture to reconcile these runtime observations under strict policy.
```

The skill finds or downloads the `architecture-check` binary. It then reads the repository and configuration, writes `architecture.json`, and runs the right command. It can also explain a finding, create a baseline for legacy issues, add a time-bounded waiver, or build a trade study.

The skill file lives at [skills/verifiable-architecture/SKILL.md](skills/verifiable-architecture/SKILL.md). It follows the Agent Skills format, so it works in several harnesses.

### Claude Code

Install the skill for all projects:

```bash
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a claude-code -g -y
```

The skill is copied to `~/.claude/skills/verifiable-architecture/SKILL.md`. Claude Code picks it up automatically. Invoke it with `/verifiable-architecture`, or just describe the task and let Claude choose it.

To install it in one repository instead, remove `-g` and commit `.claude/skills/verifiable-architecture/SKILL.md`.

### Codex

Install the skill for all projects:

```bash
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a codex -g -y
```

Codex reads personal skills from `~/.agents/skills/verifiable-architecture/SKILL.md`. Invoke it with `$verifiable-architecture`, or open `/skills` and select it.

For a project install, remove `-g` and commit `.agents/skills/verifiable-architecture/SKILL.md`.

### Cursor

Install the skill for all projects:

```bash
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a cursor -g -y
```

Cursor reads personal skills from `~/.cursor/skills/verifiable-architecture/SKILL.md` and also reads the shared `~/.agents/skills` folder. In Agent chat, type `/` and select `verifiable-architecture`.

For a project install, remove `-g` and commit `.cursor/skills/verifiable-architecture/SKILL.md` or `.agents/skills/verifiable-architecture/SKILL.md`.

### OpenCode

Install the skill for all projects:

```bash
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a opencode -g -y
```

OpenCode reads personal skills from `~/.config/opencode/skills/verifiable-architecture/SKILL.md` and from the shared `~/.agents/skills` folder. In OpenCode 2, mention `@verifiable-architecture`. In OpenCode 1, use `/verifiable-architecture`.

For a project install, remove `-g` and commit `.opencode/skills/verifiable-architecture/SKILL.md` or `.agents/skills/verifiable-architecture/SKILL.md`.

### Gemini CLI

Install the skill for all projects:

```bash
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a gemini-cli -g -y
```

Gemini CLI reads personal skills from `~/.gemini/skills/verifiable-architecture/SKILL.md` and from the shared `~/.agents/skills` folder. Use `/skills` to list and activate it, or ask Gemini to use `verifiable-architecture`.

For a project install, remove `-g` and commit `.gemini/skills/verifiable-architecture/SKILL.md` or `.agents/skills/verifiable-architecture/SKILL.md`.

### GitHub Copilot

Install the skill for all projects:

```bash
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a github-copilot -g -y
```

GitHub Copilot reads personal skills from `~/.copilot/skills/verifiable-architecture/SKILL.md` and from the shared `~/.agents/skills` folder. Ask Copilot to use `verifiable-architecture`, or select it from the skill picker when available.

For a project install, remove `-g` and commit `.github/skills/verifiable-architecture/SKILL.md`, `.claude/skills/verifiable-architecture/SKILL.md`, or `.agents/skills/verifiable-architecture/SKILL.md`.

### Install with GitHub CLI or by hand

If you use the GitHub CLI, `gh skill install` can place the skill for a specific harness:

```bash
gh skill install ydnba-codes/verifiable-architecture verifiable-architecture --agent claude-code --scope user
```

Replace `claude-code` with `codex`, `cursor`, `opencode`, `gemini-cli`, or `github-copilot`. Use `--scope project` to install into the current repository, and `--pin v1.0.0` to pin the release.

To install without a tool, save [SKILL.md](skills/verifiable-architecture/SKILL.md) into the harness folder listed above. For example, this installs it for Claude Code:

```bash
mkdir -p ~/.claude/skills/verifiable-architecture
curl -fsSL https://raw.githubusercontent.com/ydnba-codes/verifiable-architecture/v1.0.0/skills/verifiable-architecture/SKILL.md \
  -o ~/.claude/skills/verifiable-architecture/SKILL.md
```

Codex, Cursor, OpenCode, Gemini CLI, and Copilot can share a single copy at `~/.agents/skills/verifiable-architecture/SKILL.md`:

```bash
mkdir -p ~/.agents/skills/verifiable-architecture
curl -fsSL https://raw.githubusercontent.com/ydnba-codes/verifiable-architecture/v1.0.0/skills/verifiable-architecture/SKILL.md \
  -o ~/.agents/skills/verifiable-architecture/SKILL.md
```

Claude Code does not read `.agents/skills`, so install separately into `.claude/skills` if you use both.

## Run the checker yourself

You do not need an agent to use the checker. This is also the path to use in CI or scripts.

### Install the binary

Download the release asset for your platform from the [Releases page](https://github.com/ydnba-codes/verifiable-architecture/releases). On Linux x86_64:

```bash
curl -fsSL https://github.com/ydnba-codes/verifiable-architecture/releases/download/v1.0.0/architecture-check-linux-x86_64 \
  -o architecture-check
chmod +x architecture-check
./architecture-check --version
```

The other assets are `architecture-check-macos-arm64`, `architecture-check-macos-x86_64`, and `architecture-check-windows-x86_64.exe`. Each release also includes `SHA256SUMS` and `SBOM.cdx.json`.

If you prefer to build from source, you need Lean 4.37.1, which is pinned in `lean-toolchain`:

```bash
git clone https://github.com/ydnba-codes/verifiable-architecture.git
cd verifiable-architecture/architecture-lean
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
./scripts/verify.sh
```

### Create a model and run a gate

`init` writes a small starter file with the schema URL included:

```bash
./architecture-check init --output architecture.json
```

Every gate takes a trusted time through `--as-of`. This parameter replaces the `asOf` field inside the JSON file, so the submitted model cannot choose its own verification time.

```bash
NOW="$(date +%s)"

./architecture-check validate-architecture architecture.json \
  --as-of "$NOW" --standard
```

Use `--strict` when you want the full policy set. Strict mode requires expiry and binding metadata on assessments, checks units and gateway approvals, rejects trust downgrades, and asks for coverage metadata across modules, deployments, security, thresholds, and lifecycle.

```bash
./architecture-check validate-architecture architecture.json \
  --as-of "$NOW" --strict --format pretty
```

A custom policy is a partial JSON object layered over the standard profile:

```bash
./architecture-check validate-architecture architecture.json \
  --as-of "$NOW" --policy policy.json
```

For design comparisons, `validate-trade` checks a trade study and its options. For operations, `reconcile-architecture` compares runtime observations with the model and runs the selected policy gate at the same time.

```bash
./architecture-check validate-trade study.json --as-of "$NOW" --strict

./architecture-check reconcile-architecture architecture.json observations.json \
  --as-of "$NOW" --strict --max-observation-age 3600
```

The CLI returns `0` when the model is accepted or reconciliation is clean. It returns `1` when the model is rejected or runtime drift is found, `2` for a usage error, `3` for a file read or write error, and `4` for JSON parsing, unknown keys, or decoding errors. JSON reports go to stdout by default, or to `--output FILE`. Errors go to stderr as JSON.

The main options are `--minimal`, `--standard`, `--strict`, `--profile NAME`, `--policy FILE`, `--as-of UNIX`, `--format json|pretty|sarif|junit`, `--output FILE`, `--baseline FILE`, `--write-baseline FILE`, and `--max-observation-age SECONDS`. Use `-` as the file name to read from stdin. `validate-architecture --format sarif` emits SARIF 2.1.0 for code scanning.

### CI and editor integrations

The repository includes a GitHub Action in `action.yml`. It downloads a release binary, verifies the SHA-256 checksum, runs the checker, and turns findings into annotations. A pre-commit hook is defined in `.pre-commit-hooks.yaml`. A multi-stage `Dockerfile` builds a container with the standalone CLI.

## How the model works

An architecture model is a finite set of lists. There are components and their owners, ports and connectors, stores and data access edges, deployment units and placements, goals and scenarios, evidence assessments, decisions, and optional metadata for modules, contracts, deployment domains, security zones, thresholds, lifecycle records, waivers, and migrations.

Some rules are universal. These are the ten kernel axioms. They say that identifiers are unique, components and goals and decisions have owners, connectors join ports in the correct direction, stores have one owner and one writer, components are placed somewhere, goals have scenarios, scenarios have fitness functions, and the description is not empty. The kernel is small on purpose. It checks structure and accountability.

Other rules are policy. A team might require accepted decision records, connector contracts, replica coverage, security clearances, or evidence fields. Policy profiles and custom policy files turn those rules on. They sit on top of the kernel and do not change it.

Evidence is a separate layer. An assessment records a scenario, a verdict, a source, a version, and timestamps. A pass only counts when the source is declared, the version matches, the assessment is not from the future, and it has not expired at the trusted time. Strict policy can also require an artifact digest, commit ID, issuer, and observed unit. Those fields are checked for presence and consistency. They are not signatures verified by the CLI.

Runtime reconciliation compares observations with the model. It checks that every declared placement was observed, that versions and digests match, that environment labels make sense, and that duplicate or conflicting observations are reported. It also checks that observations have a source and a timestamp, and that they are fresh enough. Reconciliation is clean only when the policy gate accepts the model and no runtime issue is found.

## What the checker can tell you, and what it cannot

The Lean library has machine-checked proofs for consistency, independence, and every semantic layer. The independent `Architecture.Specs` modules connect the executable checks for evidence, contracts, quantitative thresholds, governance, deployment, security, weighted analysis, runtime reconciliation, module policy, validation problems, trade-study problems, policy violations, waivers, and gate acceptance to declarative specifications. JSON parsing and CLI behavior are covered by boundary tests.

The checker works over the model and evidence you submit. It does not extract architecture from source code, Infrastructure as Code, OpenAPI, or service catalogs. It does not prove that a declared owner is the real owner, that a digest belongs to a deployed artifact, or that a runtime observation came from a trusted collector. It does not model authentication, authorization, transactions, distributed consistency, or probabilistic availability. Read [Soundness and Limits](architecture-lean/docs/03-soundness-and-limits.md) for the exact boundary.

## Documentation

The docs are written as a short course in the model. Start with [Kernel Axioms](architecture-lean/docs/01-axioms.md) to see what every valid architecture must satisfy. Then read [Consistency and Independence](architecture-lean/docs/02-consistency-and-independence.md) to understand what is proved about those axioms. [Soundness and Limits](architecture-lean/docs/03-soundness-and-limits.md) explains the proof boundary.

For day-to-day use, read [JSON, CLI, and Policy](architecture-lean/docs/06-json-cli-policy.md) and the [API Reference](architecture-lean/docs/07-api-reference.md). [Evidence and Trade-offs](architecture-lean/docs/04-evidence-and-tradeoffs.md) explains how verdicts, goals, and design choices are evaluated. [Coverage](architecture-lean/docs/05-coverage.md) maps the model to common architecture concerns, and [Extending the Library](architecture-lean/docs/08-extending.md) shows how to add fields, checks, policies, or axioms. The [Lean library README](architecture-lean/README.md) covers the folder layout and build commands.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Sign commits with `git commit -s`.

## License

See [LICENSE](LICENSE).
