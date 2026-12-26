import Lean
import Architecture
import Architecture.IO.Json
import Architecture.IO.Sha256

open Architecture
open Architecture.IO
open Lean

def toolVersion : String := "1.0.0"
def reportSchemaVersion : String := "1.0.0"

def usage : String :=
  "architecture-check " ++ toolVersion ++ " — Lean-verified architecture gate\n\n" ++
  "usage:\n" ++
  "  architecture-check validate-architecture FILE --as-of UNIX [options]\n" ++
  "  architecture-check validate-trade FILE --as-of UNIX [options]\n" ++
  "  architecture-check reconcile-architecture FILE OBSERVATIONS --as-of UNIX [options]\n" ++
  "  architecture-check show-policy [--minimal|--standard|--strict|--verified]\n" ++
  "  architecture-check init [--output FILE]\n" ++
  "  architecture-check emit FILE --as-of UNIX --out-dir DIR [options]\n" ++
  "  architecture-check check-conformance SPEC_FILE EXTRACTED_FILE [options]\n" ++
  "  architecture-check check-refinement CONCRETE_FILE ABSTRACT_FILE MAP_FILE [options]\n" ++
  "  architecture-check check-migration FILE1 FILE2 [FILE3 ...] [options]\n" ++
  "  architecture-check sign-evidence FILE --key SECRET [options]\n" ++
  "  architecture-check explain CODE | --list\n" ++
  "  architecture-check --help | --version\n\n" ++
  "options:\n" ++
  "  --minimal | --standard | --strict | --verified   Policy preset (default: standard)\n" ++
  "  --profile NAME                     Select minimal, standard, strict, or verified\n" ++
  "  --target TARGET                    Emit target: k8s|sql|typescript|rust|openapi|tests|all (default: all)\n" ++
  "  --out-dir DIR                      Output directory for emit\n" ++
  "  --key SECRET                       Signing key for sign-evidence\n" ++
  "  --algorithm ALG                    Signing algorithm: hmac-sha256|sha256-envelope\n" ++
  "  --policy FILE                      Custom policy JSON overlaid on standard\n" ++
  "  --as-of UNIX                       Trusted verification time (required for gates)\n" ++
  "  --format json|pretty|sarif|junit   Output format (default: json)\n" ++
  "  --output FILE                      Write output to FILE instead of stdout\n" ++
  "  --allow-unknown-fields             Disable strict unknown-key rejection\n" ++
  "  --baseline FILE                    Accept fingerprinted legacy violations\n" ++
  "  --write-baseline FILE              Write baseline for current violations\n" ++
  "  --max-observation-age SECONDS      Runtime observation freshness bound (default: 3600)\n" ++
  "  --help, -h                         Show help\n" ++
  "  --version, -V                      Show version\n\n" ++
  "exit codes: 0 accepted/clean, 1 rejected/drift, 2 usage, 3 I/O, 4 JSON/decode"

def commandHelp (cmd : String) : String :=
  match cmd with
  | "validate-architecture" =>
      "usage: architecture-check validate-architecture FILE --as-of UNIX [--minimal|--standard|--strict|--verified|--policy FILE] [--format json|pretty|sarif|junit] [--output FILE] [--baseline FILE] [--write-baseline FILE] [--allow-unknown-fields]\n\n" ++
      "Validates an Architecture JSON model and runs the selected policy gate at the supplied trusted time. `verified` additionally requires information-flow, protocol-safety, and cryptographic-attestation checks. `-` reads the model from stdin."
  | "validate-trade" =>
      "usage: architecture-check validate-trade FILE --as-of UNIX [--minimal|--standard|--strict|--policy FILE] [--format json|pretty|junit] [--output FILE] [--allow-unknown-fields]\n\nValidates a TradeStudy JSON model and runs the selected policy gate."
  | "reconcile-architecture" =>
      "usage: architecture-check reconcile-architecture FILE OBSERVATIONS --as-of UNIX [--minimal|--standard|--strict|--policy FILE] [--format json|pretty|junit] [--output FILE] [--max-observation-age SECONDS] [--allow-unknown-fields]\n\nReconciles runtime observations against the model and requires the policy gate to accept."
  | "init" =>
      "usage: architecture-check init [--output FILE]\n\nWrites a strict-schema starter Architecture JSON (passes the standard gate with --as-of 10)."
  | "emit" =>
      "usage: architecture-check emit FILE --as-of UNIX --out-dir DIR [--target k8s|sql|typescript|rust|openapi|tests|all] [--minimal|--standard|--strict|--verified|--policy FILE] [--allow-unknown-fields]\n\n" ++
      "Emits code/generated artifacts from an Architecture JSON model. Refuses (exit 1, \"emitted\": false) if the selected policy gate does not accept the architecture."
  | "check-conformance" =>
      "usage: architecture-check check-conformance SPEC_FILE EXTRACTED_FILE [--format json|pretty] [--output FILE] [--allow-unknown-fields]\n\n" ++
      "Checks extracted architecture facts against a specification architecture and reports any undeclared components, dependencies, store accesses, ports, or contract drift."
  | "check-refinement" =>
      "usage: architecture-check check-refinement CONCRETE_FILE ABSTRACT_FILE MAP_FILE [--format json|pretty] [--output FILE] [--allow-unknown-fields]\n\n" ++
      "Checks that a concrete architecture refines an abstract architecture under the given RefinementMap JSON (componentMap/storeMap/unitMap)."
  | "check-migration" =>
      "usage: architecture-check check-migration FILE1 FILE2 [FILE3 ...] [--format json|pretty] [--output FILE] [--allow-unknown-fields]\n\n" ++
      "Checks that each adjacent pair in the ordered architecture files is a safe (expand-and-contract) migration step."
  | "sign-evidence" =>
      "usage: architecture-check sign-evidence FILE --key SECRET [--algorithm hmac-sha256|sha256-envelope] [--output FILE] [--allow-unknown-fields]\n\n" ++
      "Signs every assessment in an Architecture JSON model with the given key and writes the signed architecture JSON."
  | "show-policy" =>
      "usage: architecture-check show-policy [--minimal|--standard|--strict|--verified|--profile NAME] [--output FILE]\n\nPrints the resolved policy profile JSON."
  | "explain" =>
      "usage: architecture-check explain CODE | architecture-check explain --list\n\nPrints remediation text for a violation/finding code (policy rule, validation kind, kernel axiom name or label, diagnostic/runtime issue, trade-study problem, or CLI error code; SARIF-prefixed forms such as policy/<rule> and validation/<kind> are also accepted). With --list, prints every supported code, one per line, and exits 0."
  | _ => usage

structure CliOptions where
  profile : PolicyProfile := PolicyProfile.standard
  profileName : String := "standard"
  explicitProfile : Bool := false
  policyFile : Option String := none
  asOf : Option Nat := none
  format : String := "json"
  output : Option String := none
  allowUnknown : Bool := false
  maxObservationAge : Nat := 3600
  baseline : Option String := none
  writeBaseline : Option String := none
  target : String := "all"
  outDir : Option String := none
  signKey : Option String := none
  algorithm : String := "hmac-sha256"
  positional : List String := []
  help : Bool := false

def parseProfileName : String → Except String PolicyProfile
  | "minimal" => .ok PolicyProfile.minimal
  | "standard" => .ok PolicyProfile.standard
  | "strict" => .ok PolicyProfile.strict
  | "verified" => .ok PolicyProfile.verified
  | name => .error s!"invalid profile '{name}' (expected minimal, standard, strict, or verified)"

def parseOptions : List String → Except String CliOptions
  | [] => .ok {}
  | "--minimal" :: rest =>
      parseOptions rest |>.map fun o => { o with profile := .minimal, profileName := "minimal", explicitProfile := true }
  | "--standard" :: rest =>
      parseOptions rest |>.map fun o => { o with profile := .standard, profileName := "standard", explicitProfile := true }
  | "--strict" :: rest =>
      parseOptions rest |>.map fun o => { o with profile := .strict, profileName := "strict", explicitProfile := true }
  | "--verified" :: rest =>
      parseOptions rest |>.map fun o => { o with profile := .verified, profileName := "verified", explicitProfile := true }
  | "--profile" :: [] => .error "option --profile requires a value"
  | "--profile" :: name :: rest => do
      let profile ← parseProfileName name
      let o ← parseOptions rest
      pure { o with profile := profile, profileName := name, explicitProfile := true }
  | "--policy" :: [] => .error "option --policy requires a value"
  | "--policy" :: file :: rest => do
      let o ← parseOptions rest
      pure { o with policyFile := some file }
  | "--as-of" :: [] => .error "option --as-of requires a value"
  | "--as-of" :: v :: rest => do
      let n ← match v.toNat? with
        | some n => pure n
        | none => .error s!"--as-of expects a non-negative integer, got '{v}'"
      let o ← parseOptions rest
      pure { o with asOf := some n }
  | "--format" :: [] => .error "option --format requires a value"
  | "--format" :: f :: rest => do
      if !(["json", "pretty", "sarif", "junit"].contains f) then
        .error s!"invalid format '{f}' (expected json, pretty, sarif, or junit)"
      let o ← parseOptions rest
      pure { o with format := f }
  | "--output" :: [] => .error "option --output requires a value"
  | "--output" :: file :: rest => do
      let o ← parseOptions rest
      pure { o with output := some file }
  | "--baseline" :: [] => .error "option --baseline requires a value"
  | "--baseline" :: file :: rest => do
      let o ← parseOptions rest
      pure { o with baseline := some file }
  | "--write-baseline" :: [] => .error "option --write-baseline requires a value"
  | "--write-baseline" :: file :: rest => do
      let o ← parseOptions rest
      pure { o with writeBaseline := some file }
  | "--max-observation-age" :: [] => .error "option --max-observation-age requires a value"
  | "--max-observation-age" :: v :: rest => do
      let n ← match v.toNat? with
        | some n => pure n
        | none => .error s!"--max-observation-age expects a non-negative integer, got '{v}'"
      let o ← parseOptions rest
      pure { o with maxObservationAge := n }
  | "--target" :: [] => .error "option --target requires a value"
  | "--target" :: t :: rest => do
      if !(["k8s", "sql", "typescript", "rust", "openapi", "tests", "all"].contains t) then
        .error s!"invalid target '{t}' (expected k8s, sql, typescript, rust, openapi, tests, or all)"
      let o ← parseOptions rest
      pure { o with target := t }
  | "--out-dir" :: [] => .error "option --out-dir requires a value"
  | "--out-dir" :: dir :: rest => do
      let o ← parseOptions rest
      pure { o with outDir := some dir }
  | "--key" :: [] => .error "option --key requires a value"
  | "--key" :: secret :: rest => do
      let o ← parseOptions rest
      pure { o with signKey := some secret }
  | "--algorithm" :: [] => .error "option --algorithm requires a value"
  | "--algorithm" :: alg :: rest => do
      if !(["hmac-sha256", "sha256-envelope"].contains alg) then
        .error s!"invalid algorithm '{alg}' (expected hmac-sha256 or sha256-envelope)"
      let o ← parseOptions rest
      pure { o with algorithm := alg }
  | "--allow-unknown-fields" :: rest => do
      let o ← parseOptions rest
      pure { o with allowUnknown := true }
  | "--help" :: rest => parseOptions rest |>.map fun o => { o with help := true }
  | "-h" :: rest => parseOptions rest |>.map fun o => { o with help := true }
  | "--" :: rest => .ok { positional := rest }
  | arg :: rest =>
      if arg.startsWith "-" && arg != "-" then
        .error s!"unknown option: {arg}"
      else
        parseOptions rest |>.map fun o => { o with positional := arg :: o.positional }

def errorJson (command code message : String) : Json :=
  Json.mkObj
    [ ("schemaVersion", Json.str reportSchemaVersion)
    , ("toolVersion", Json.str toolVersion)
    , ("command", Json.str command)
    , ("accepted", Json.bool false)
    , ("error", Json.mkObj [("code", Json.str code), ("message", Json.str message)])
    ]

def emitError (command code message : String) (exitCode : UInt32) : IO UInt32 := do
  IO.eprintln (errorJson command code message).compress
  pure exitCode

def emitUsageError (command message : String) : IO UInt32 :=
  emitError command "USAGE_ERROR" (message ++ " (run architecture-check --help)") 2

def errorExit (code : String) : UInt32 :=
  if code == "USAGE_ERROR" then 2
  else if code == "IO_ERROR" then 3
  else 4

def readSource (path : String) : IO (Except String String) := do
  try
    if path == "-" then
      let stdin ← IO.getStdin
      let content ← stdin.readToEnd
      pure (.ok content)
    else
      pure (.ok (← IO.FS.readFile path))
  catch e =>
    pure (.error s!"cannot read '{path}': {e}")

def writeTextFile (path text : String) : IO (Except String Unit) := do
  try
    IO.FS.writeFile path (text ++ "\n")
    pure (.ok ())
  catch e =>
    pure (.error s!"cannot write '{path}': {e}")

def emitOutput (output : Option String) (text : String) : IO (Except String Unit) := do
  match output with
  | none =>
      IO.println text
      pure (.ok ())
  | some path => writeTextFile path text

def mergeMeta (base : Json) (extra : List (String × Json)) : Json :=
  match base with
  | .obj m =>
      Json.mkObj (extra ++ m.toList.filter (fun e =>
        !(extra.any (fun x => x.1 == e.1))))
  | other => other

def jnum (n : Nat) : Json := toJson n

def metaFields (command inputPath inputSha modelSha : String) (profile : PolicyProfile)
    (profileName : String) (asOf : Nat) (extra : List (String × Json) := []) :
    List (String × Json) :=
  [ ("schemaVersion", Json.str reportSchemaVersion)
  , ("toolVersion", Json.str toolVersion)
  , ("command", Json.str command)
  , ("inputPath", Json.str inputPath)
  , ("inputSha256", Json.str inputSha)
  , ("modelSha256", Json.str modelSha)
  , ("policySha256", Json.str (sha256Hex (encodePolicyProfile profile)))
  , ("profileName", Json.str profileName)
  , ("asOf", jnum asOf)
  , ("timeSource", Json.str "cli")
  ] ++ extra

def fingerprint (kind payload : String) : String :=
  kind ++ ":" ++ sha256Hex payload

def validationFingerprint (p : ValidationProblem) : String :=
  fingerprint "validation" (encodeJson p)

def policyFingerprint (v : PolicyViolation) : String :=
  fingerprint "policy" (encodeJson v)

def goalIssueFingerprint (i : Issue) : String :=
  fingerprint "goal" (encodeJson i)

def isGoalIssue : Issue → Bool
  | .goalViolated _ => true
  | .goalUnverified _ => true
  | _ => false

def baselineEntriesFor (report : ArchitectureGateReport) : List String :=
  (report.validationProblems.map validationFingerprint ++
    report.policyViolations.map policyFingerprint ++
    (report.diagnosticIssues.filter isGoalIssue).map goalIssueFingerprint).eraseDups

def rawGoalIssueCount (report : ArchitectureGateReport) : Nat :=
  (report.diagnosticIssues.filter isGoalIssue).length

def baselineAdjusted (report : ArchitectureGateReport) (entries : List String) :
    Bool × Nat × Nat × Nat :=
  let newValidation := report.validationProblems.filter
    (fun p => !entries.contains (validationFingerprint p))
  let newPolicy := report.policyViolations.filter
    (fun v => !entries.contains (policyFingerprint v))
  let newGoals := (report.diagnosticIssues.filter isGoalIssue).filter
    (fun i => !entries.contains (goalIssueFingerprint i))
  let accepted := report.kernelOk && newValidation.isEmpty &&
    newPolicy.isEmpty && newGoals.isEmpty
  (accepted, newValidation.length, newPolicy.length, newGoals.length)

def baselinedCount (report : ArchitectureGateReport) (nv np ng : Nat) : Nat :=
  (report.validationProblems.length - nv) + (report.policyViolations.length - np) +
    (rawGoalIssueCount report - ng)

def collectMessagesArchitecture (report : ArchitectureGateReport) : List String :=
  (report.validationProblems.map (fun p => "validation: " ++ (toJson p).compress)) ++
  (report.policyViolations.map (fun v => "policy: " ++ (toJson v).compress)) ++
  (report.diagnosticIssues.map (fun i => "diagnostic: " ++ (toJson i).compress))

def xmlEscape (s : String) : String :=
  ((((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;").replace "'" "&apos;"

def junitReport (name : String) (accepted : Bool) (messages : List String) : String :=
  let failure :=
    if accepted then ""
    else
      let details := if messages.isEmpty then "rejected" else String.intercalate "\n" messages
      "\n    <failure message=\"rejected\">" ++ xmlEscape details ++ "</failure>\n  "
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
  s!"<testsuite name=\"architecture-check\" tests=\"1\" failures=\"{if accepted then 0 else 1}\">\n" ++
  s!"  <testcase classname=\"architecture-check\" name=\"{xmlEscape name}\">{failure}</testcase>\n" ++
  "</testsuite>"

def diagnosticFingerprint (i : Issue) : String :=
  if isGoalIssue i then goalIssueFingerprint i
  else fingerprint "diagnostic" (encodeJson i)

def validationRuleId : ValidationProblem → String
  | .kernelAxiom _ => "validation/kernelAxiom"
  | .duplicateEntity _ _ => "validation/duplicateEntity"
  | .danglingReference _ _ => "validation/danglingReference"
  | .invalidConstraint _ _ => "validation/invalidConstraint"

def policyRuleId (v : PolicyViolation) : String :=
  "policy/" ++ policyViolationRule v

def issueRuleId : Issue → String
  | .axiomViolation _ => "diagnostic/axiomViolation"
  | .evidenceConflict _ => "diagnostic/evidenceConflict"
  | .goalViolated _ => "diagnostic/goalViolated"
  | .goalUnverified _ => "diagnostic/goalUnverified"
  | .crossOwnerRead _ _ _ => "diagnostic/crossOwnerRead"

def issueLevel : Issue → String
  | .crossOwnerRead _ _ _ => "warning"
  | _ => "error"

def sarifReport (inputPath : String) (report : ArchitectureGateReport) (accepted : Bool)
    (inputSha modelSha : String) (baselineEntries : List String := []) : String :=
  let kernelAxiomOfValidation : ValidationProblem → Option KernelAxiom
    | .kernelAxiom ax => some ax
    | _ => none
  let emittedValidation := report.validationProblems.filter
    (fun p => !baselineEntries.contains (validationFingerprint p))
  let emittedPolicy := report.policyViolations.filter
    (fun v => !baselineEntries.contains (policyFingerprint v))
  let emittedKernelAxioms := emittedValidation.filterMap kernelAxiomOfValidation
  let baselinedKernelAxioms := (report.validationProblems.filterMap kernelAxiomOfValidation).filter
    (fun ax => baselineEntries.contains (validationFingerprint (.kernelAxiom ax)))
  let suppressedAxioms := (emittedKernelAxioms ++ baselinedKernelAxioms).eraseDups
  let emittedIssues := report.diagnosticIssues.filter (fun i =>
    match i with
    | .axiomViolation ax => !suppressedAxioms.contains ax
    | .goalViolated _ => !baselineEntries.contains (goalIssueFingerprint i)
    | .goalUnverified _ => !baselineEntries.contains (goalIssueFingerprint i)
    | _ => true)
  let result (ruleId level fp msg : String) : Json :=
    Json.mkObj
      [ ("ruleId", Json.str ruleId)
      , ("level", Json.str level)
      , ("message", Json.mkObj [("text", Json.str msg)])
      , ("locations", Json.arr #[
          Json.mkObj [("physicalLocation", Json.mkObj
            [("artifactLocation", Json.mkObj [("uri", Json.str inputPath)])])]])
      , ("partialFingerprints", Json.mkObj
          [("verifiableArchitecture/v1", Json.str fp)]) ]
  let raw : List (String × String × String × String) :=
    (emittedValidation.map (fun p =>
      (validationRuleId p, "error", validationFingerprint p, (toJson p).compress))) ++
    (emittedPolicy.map (fun v =>
      (policyRuleId v, "error", policyFingerprint v, (toJson v).compress))) ++
    (emittedIssues.map (fun i =>
      (issueRuleId i, issueLevel i, diagnosticFingerprint i, (toJson i).compress)))
  let results := raw.map (fun r => result r.1 r.2.1 r.2.2.1 r.2.2.2)
  let ruleIds := (raw.map Prod.fst).eraseDups
  let rules : Array Json := ruleIds.toArray.map (fun id =>
    Json.mkObj [("id", Json.str id), ("name", Json.str id)])
  let doc := Json.mkObj
    [ ("$schema", Json.str "https://json.schemastore.org/sarif-2.1.0.json")
    , ("version", Json.str "2.1.0")
    , ("runs", Json.arr #[
        Json.mkObj
          [ ("tool", Json.mkObj [("driver", Json.mkObj
              [ ("name", Json.str "architecture-check")
              , ("version", Json.str toolVersion)
              , ("rules", Json.arr rules) ])])
          , ("results", Json.arr results.toArray)
          , ("properties", Json.mkObj
              [ ("accepted", Json.bool accepted)
              , ("inputSha256", Json.str inputSha)
              , ("modelSha256", Json.str modelSha)
              , ("schemaVersion", Json.str reportSchemaVersion) ]) ] ]) ]
  doc.pretty

def formatSection (title : String) (items : List String) : String :=
  title ++ " (" ++ toString items.length ++ "):" ++
    (if items.isEmpty then "\n  none"
     else "\n" ++ String.intercalate "\n" (items.map (fun x => "  - " ++ x)))

def renderArchitecturePretty (report : ArchitectureGateReport) (accepted : Bool)
    (profileName : String) (inputPath : String) (asOf : Nat)
    (waived baselined : Nat) : String :=
  let status := if accepted then "ACCEPTED" else "REJECTED"
  String.intercalate "\n"
    [ s!"architecture-check {toolVersion} — validate-architecture"
    , s!"input: {inputPath}"
    , s!"profile: {profileName}   trusted as-of: {asOf}"
    , s!"result: {status}"
    , s!"architectureValid={report.architectureValid} kernelOk={report.kernelOk} aligned={report.aligned} archOk={report.archOk} accepted={accepted}"
    , s!"waived policy violations: {waived}; baselined findings: {baselined}"
    , formatSection "validationProblems" (report.validationProblems.map (fun p => (toJson p).compress))
    , formatSection "policyViolations" (report.policyViolations.map (fun v => (toJson v).compress))
    , formatSection "diagnosticIssues" (report.diagnosticIssues.map (fun i => (toJson i).compress)) ]

def renderTradePretty (report : TradeStudyGateReport) (profileName inputPath : String)
    (asOf : Nat) : String :=
  let status := if report.accepted then "ACCEPTED" else "REJECTED"
  let items := report.problems.map (fun p => (toJson p).compress)
  String.intercalate "\n"
    [ s!"architecture-check {toolVersion} — validate-trade"
    , s!"input: {inputPath}"
    , s!"profile: {profileName}   trusted as-of: {asOf}"
    , s!"result: {status}"
    , s!"wellFormed={report.wellFormed} accepted={report.accepted}"
    , formatSection "problems" items ]

def renderReconcilePretty (report : RuntimeReconciliationReport)
    (profileName inputPath obsPath : String) (asOf : Nat) : String :=
  let status := if report.clean then "CLEAN" else "DRIFT/REJECTED"
  String.intercalate "\n"
    [ s!"architecture-check {toolVersion} — reconcile-architecture"
    , s!"architecture: {inputPath}"
    , s!"observations: {obsPath}"
    , s!"profile: {profileName}   trusted as-of: {asOf}"
    , s!"result: {status}"
    , s!"architectureValid={report.architectureValid} gateAccepted={report.gateAccepted} clean={report.clean}"
    , formatSection "policyViolations"
        (report.policyViolations.map (fun v => (toJson v).compress))
    , formatSection "runtimeIssues"
        (report.issues.map (fun i => (toJson i).compress)) ]

def loadPolicyFromOptions (opts : CliOptions) : IO (Except (String × String) PolicyProfile) := do
  match opts.policyFile with
  | none => pure (.ok opts.profile)
  | some path =>
      if opts.explicitProfile then
        pure (.error ("USAGE_ERROR", "--policy cannot be combined with --minimal/--standard/--strict/--profile"))
      else
        match ← readSource path with
        | .error message => pure (.error ("IO_ERROR", message))
        | .ok input =>
            match parsePolicyJsonWith opts.allowUnknown input with
            | .ok profile => pure (.ok profile)
            | .error message => pure (.error ("DECODE_ERROR", s!"policy '{path}': {message}"))

def policyDisplayName (opts : CliOptions) : String :=
  if opts.policyFile.isSome then "custom" else opts.profileName

def emitArchitectureOutput (opts : CliOptions) (cmd file input : String)
    (arch : Architecture) (policy : PolicyProfile) (asOf : Nat)
    (report : ArchitectureGateReport) (accepted : Bool) (baselineApplied : Bool)
    (baselineCount waived baselined : Nat) (baselineWritten : Option String)
    (baselineEntries : List String := []) :
    IO UInt32 := do
  let pName := policyDisplayName opts
  let inputSha := sha256Hex input
  let modelSha := sha256Hex (encodeArchitecture arch)
  let extra : List (String × Json) :=
    [ ("accepted", Json.bool accepted)
    , ("rawAccepted", Json.bool report.accepted)
    , ("baselineApplied", Json.bool baselineApplied)
    , ("baselineEntries", jnum baselineCount)
    , ("baselinedFindings", jnum baselined)
    , ("waivedPolicyViolationCount", jnum waived)
    ] ++ (match baselineWritten with
          | some p => [("baselineWritten", Json.str p)]
          | none => [])
  let metadata := metaFields cmd file inputSha modelSha policy pName asOf extra
  let rendered : String :=
    match opts.format with
    | "json" => (mergeMeta (toJson report) metadata).compress
    | "pretty" => renderArchitecturePretty report accepted pName file asOf waived baselined
    | "sarif" => sarifReport file report accepted inputSha modelSha baselineEntries
    | "junit" => junitReport (cmd ++ ": " ++ file) accepted (collectMessagesArchitecture report)
    | _ => (mergeMeta (toJson report) metadata).compress
  match ← emitOutput opts.output rendered with
  | .error message => emitError cmd "IO_ERROR" message 3
  | .ok () => pure (if accepted then 0 else 1)

def runValidateArchitecture (args : List String) : IO UInt32 := do
  let cmd := "validate-architecture"
  match parseOptions args with
  | .error message => emitUsageError cmd message
  | .ok opts =>
      if opts.help then
        IO.println (commandHelp cmd); pure 0
      else if opts.positional.length != 1 then
        emitUsageError cmd "validate-architecture expects exactly one FILE argument"
      else
        let file := opts.positional.head!
        match opts.asOf with
        | none => emitUsageError cmd "trusted time required: pass --as-of UNIX_SECONDS"
        | some asOf =>
            if opts.baseline.isSome && opts.writeBaseline.isSome then
              emitUsageError cmd "--baseline and --write-baseline cannot be combined"
            else
              match ← loadPolicyFromOptions opts with
              | .error (code, message) => emitError cmd code message (errorExit code)
              | .ok policy =>
                  match ← readSource file with
                  | .error message => emitError cmd "IO_ERROR" message 3
                  | .ok input =>
                      match parseArchitectureJsonWith opts.allowUnknown input with
                      | .error message => emitError cmd "DECODE_ERROR" message 4
                      | .ok rawArch =>
                          let arch := { rawArch with asOf := asOf }
                          let report := gateReport policy arch
                          let waived := report.waivedPolicyViolations.length
                          match opts.writeBaseline with
                          | some bpath =>
                              let entries := baselineEntriesFor report
                              let bjson := (toJson ({ schemaVersion := reportSchemaVersion, entries := entries } : BaselineFile)).pretty
                              match ← writeTextFile bpath bjson with
                              | .error message => emitError cmd "IO_ERROR" message 3
                              | .ok () =>
                                  let (acc, nv, np, ng) := baselineAdjusted report entries
                                  let baselined := baselinedCount report nv np ng
                                  emitArchitectureOutput opts cmd file input arch policy asOf report
                                    acc true entries.length waived baselined (some bpath) entries
                          | none =>
                              match opts.baseline with
                              | some bpath =>
                                  match ← readSource bpath with
                                  | .error message => emitError cmd "IO_ERROR" message 3
                                  | .ok binput =>
                                      match parseBaselineJsonWith opts.allowUnknown binput with
                                      | .error message => emitError cmd "DECODE_ERROR" message 4
                                      | .ok bf =>
                                          if bf.schemaVersion != reportSchemaVersion then
                                            emitError cmd "DECODE_ERROR" s!"unsupported baseline schemaVersion '{bf.schemaVersion}'" 4
                                          else
                                            let (acc, nv, np, ng) := baselineAdjusted report bf.entries
                                            let baselined := baselinedCount report nv np ng
                                            emitArchitectureOutput opts cmd file input arch policy asOf report
                                              acc true bf.entries.length waived baselined none bf.entries
                              | none =>
                                  emitArchitectureOutput opts cmd file input arch policy asOf report
                                    report.accepted false 0 waived 0 none

def applyTradeAsOf (S : TradeStudy) (n : Nat) : TradeStudy :=
  { S with
    architecture := { S.architecture with asOf := n }
    variants := S.variants.map (fun v =>
      { v with architecture := { v.architecture with asOf := n } }) }

def runValidateTrade (args : List String) : IO UInt32 := do
  let cmd := "validate-trade"
  match parseOptions args with
  | .error message => emitUsageError cmd message
  | .ok opts =>
      if opts.help then
        IO.println (commandHelp cmd); pure 0
      else if opts.positional.length != 1 then
        emitUsageError cmd "validate-trade expects exactly one FILE argument"
      else if opts.format == "sarif" then
        emitUsageError cmd "SARIF output is only supported by validate-architecture"
      else if opts.baseline.isSome || opts.writeBaseline.isSome then
        emitUsageError cmd "baseline options are only supported by validate-architecture"
      else
        let file := opts.positional.head!
        match opts.asOf with
        | none => emitUsageError cmd "trusted time required: pass --as-of UNIX_SECONDS"
        | some asOf =>
            match ← loadPolicyFromOptions opts with
            | .error (code, message) => emitError cmd code message (errorExit code)
            | .ok policy =>
                match ← readSource file with
                | .error message => emitError cmd "IO_ERROR" message 3
                | .ok input =>
                    match parseTradeStudyJsonWith opts.allowUnknown input with
                    | .error message => emitError cmd "DECODE_ERROR" message 4
                    | .ok rawStudy =>
                        let study := applyTradeAsOf rawStudy asOf
                        let report := tradeStudyGateReport policy study
                        let pName := policyDisplayName opts
                        let inputSha := sha256Hex input
                        let modelSha := sha256Hex (encodeTradeStudy study)
                        let extra : List (String × Json) :=
                          [ ("accepted", Json.bool report.accepted)
                          , ("rawAccepted", Json.bool report.accepted) ]
                        let metadata := metaFields cmd file inputSha modelSha policy pName asOf extra
                        let rendered :=
                          match opts.format with
                          | "json" => (mergeMeta (toJson report) metadata).compress
                          | "pretty" => renderTradePretty report pName file asOf
                          | "junit" => junitReport (cmd ++ ": " ++ file) report.accepted
                              (report.problems.map (fun p => (toJson p).compress))
                          | _ => (mergeMeta (toJson report) metadata).compress
                        match ← emitOutput opts.output rendered with
                        | .error message => emitError cmd "IO_ERROR" message 3
                        | .ok () => pure (if report.accepted then 0 else 1)

def runReconcile (args : List String) : IO UInt32 := do
  let cmd := "reconcile-architecture"
  match parseOptions args with
  | .error message => emitUsageError cmd message
  | .ok opts =>
      if opts.help then
        IO.println (commandHelp cmd); pure 0
      else if opts.positional.length != 2 then
        emitUsageError cmd "reconcile-architecture expects FILE and OBSERVATIONS_FILE"
      else if opts.format == "sarif" then
        emitUsageError cmd "SARIF output is only supported by validate-architecture"
      else if opts.baseline.isSome || opts.writeBaseline.isSome then
        emitUsageError cmd "baseline options are only supported by validate-architecture"
      else
        let file := opts.positional[0]!
        let obsFile := opts.positional[1]!
        match opts.asOf with
        | none => emitUsageError cmd "trusted time required: pass --as-of UNIX_SECONDS"
        | some asOf =>
            match ← loadPolicyFromOptions opts with
            | .error (code, message) => emitError cmd code message (errorExit code)
            | .ok policy =>
                match ← readSource file with
                | .error message => emitError cmd "IO_ERROR" message 3
                | .ok input =>
                    match parseArchitectureJsonWith opts.allowUnknown input with
                    | .error message => emitError cmd "DECODE_ERROR" message 4
                    | .ok rawArch =>
                        match ← readSource obsFile with
                        | .error message => emitError cmd "IO_ERROR" message 3
                        | .ok obsInput =>
                            match parseRuntimeObservationsJsonWith opts.allowUnknown obsInput with
                            | .error message => emitError cmd "DECODE_ERROR" s!"observations: {message}" 4
                            | .ok observations =>
                                let arch := { rawArch with asOf := asOf }
                                let report := runtimeReconciliationReportWith policy asOf
                                  opts.maxObservationAge true arch observations
                                let pName := policyDisplayName opts
                                let inputSha := sha256Hex input
                                let obsSha := sha256Hex obsInput
                                let modelSha := sha256Hex (encodeArchitecture arch)
                                let extra : List (String × Json) :=
                                  [ ("accepted", Json.bool report.clean)
                                  , ("rawAccepted", Json.bool report.clean)
                                  , ("observationsPath", Json.str obsFile)
                                  , ("observationsSha256", Json.str obsSha)
                                  , ("maxObservationAge", jnum opts.maxObservationAge)
                                  ]
                                let metadata := metaFields cmd file inputSha modelSha policy pName asOf extra
                                let rendered :=
                                  match opts.format with
                                  | "json" => (mergeMeta (toJson report) metadata).compress
                                  | "pretty" => renderReconcilePretty report pName file obsFile asOf
                                  | "junit" => junitReport (cmd ++ ": " ++ file) report.clean
                                      (report.issues.map (fun i => (toJson i).compress))
                                  | _ => (mergeMeta (toJson report) metadata).compress
                                match ← emitOutput opts.output rendered with
                                | .error message => emitError cmd "IO_ERROR" message 3
                                | .ok () => pure (if report.clean then 0 else 1)

def starterArchitecture : String :=
  "{\n" ++
  "  \"$schema\": \"https://raw.githubusercontent.com/ydnba-codes/verifiable-architecture/main/architecture-lean/schema/architecture.schema.json\",\n" ++
  "  \"components\": [\"web\"],\n" ++
  "  \"componentOwners\": [{\"subject\": \"web\", \"owner\": \"team\"}],\n" ++
  "  \"ports\": [{\"id\": \"web.http\", \"owner\": \"web\", \"direction\": \"provided\"}],\n" ++
  "  \"deploymentUnits\": [\"prod\"],\n" ++
  "  \"placements\": [{\"component\": \"web\", \"unit\": \"prod\"}],\n" ++
  "  \"goals\": [{\"id\": \"g-reliability\", \"priority\": \"critical\"}],\n" ++
  "  \"goalOwners\": [{\"subject\": \"g-reliability\", \"owner\": \"team\"}],\n" ++
  "  \"scenarios\": [{\"id\": \"s-health\", \"goal\": \"g-reliability\"}],\n" ++
  "  \"fitnessFunctions\": [{\"id\": \"ff-health\", \"scenario\": \"s-health\", \"kind\": \"test\"}],\n" ++
  "  \"assessments\": [{\"scenario\": \"s-health\", \"verdict\": \"pass\", \"source\": \"ci\", \"artifactVersion\": 1, \"recordedAt\": 0}],\n" ++
  "  \"principals\": [{\"id\": \"team\", \"kind\": \"team\"}],\n" ++
  "  \"evidenceSources\": [{\"id\": \"ci\", \"kind\": \"test\"}],\n" ++
  "  \"modelVersion\": 1,\n" ++
  "  \"asOf\": 10\n" ++
  "}"

def runInit (args : List String) : IO UInt32 := do
  let cmd := "init"
  match parseOptions args with
  | .error message => emitUsageError cmd message
  | .ok opts =>
      if opts.help then IO.println (commandHelp cmd); pure 0
      else if opts.positional.length != 0 then emitUsageError cmd "init accepts no positional arguments"
      else if opts.policyFile.isSome || opts.explicitProfile || opts.asOf.isSome ||
          opts.baseline.isSome || opts.writeBaseline.isSome then
        emitUsageError cmd "init only accepts --output and --help"
      else
        match Json.parse starterArchitecture with
        | .error message => emitError cmd "INTERNAL_ERROR" message 1
        | .ok json =>
            match ← emitOutput opts.output json.pretty with
            | .error message => emitError cmd "IO_ERROR" message 3
            | .ok () => pure 0

def runShowPolicy (args : List String) : IO UInt32 := do
  let cmd := "show-policy"
  match parseOptions args with
  | .error message => emitUsageError cmd message
  | .ok opts =>
      if opts.help then IO.println (commandHelp cmd); pure 0
      else if opts.positional.length != 0 then emitUsageError cmd "show-policy accepts no positional arguments"
      else if opts.asOf.isSome || opts.baseline.isSome || opts.writeBaseline.isSome then
        emitUsageError cmd "show-policy only accepts policy and output options"
      else
        match ← loadPolicyFromOptions opts with
        | .error (code, message) => emitError cmd code message (errorExit code)
        | .ok policy =>
            match ← emitOutput opts.output (toJson policy).pretty with
            | .error message => emitError cmd "IO_ERROR" message 3
            | .ok () => pure 0

def parseEmitTarget : String → Except String Codegen.EmitTarget
  | "k8s" => .ok .k8s
  | "sql" => .ok .sql
  | "typescript" => .ok .typescript
  | "rust" => .ok .rust
  | "openapi" => .ok .openapi
  | "tests" => .ok .tests
  | "all" => .ok .all
  | t => .error s!"invalid target '{t}' (expected k8s, sql, typescript, rust, openapi, tests, or all)"

def loadArchFile (allowUnknown : Bool) (path : String) :
    IO (Except (String × String) Architecture) := do
  match ← readSource path with
  | .error message => pure (.error ("IO_ERROR", message))
  | .ok input =>
      pure (match parseArchitectureJsonWith allowUnknown input with
        | .ok arch => .ok arch
        | .error message => .error ("DECODE_ERROR", message))

def loadArchFiles : Bool → List String →
    IO (Except (String × String) (List Architecture))
  | _, [] => pure (.ok [])
  | allowUnknown, path :: rest => do
      match ← loadArchFile allowUnknown path with
      | .error e => pure (.error e)
      | .ok arch =>
          match ← loadArchFiles allowUnknown rest with
          | .error e => pure (.error e)
          | .ok archs => pure (.ok (arch :: archs))

def adjacentPairs : List Architecture → List (Architecture × Architecture)
  | a :: b :: rest => (a, b) :: adjacentPairs (b :: rest)
  | _ => []

def writeArtifact (outDir : String) (art : Codegen.EmittedArtifact) :
    IO (Except String Unit) := do
  let dest := System.FilePath.mk outDir / art.relativePath
  try
    match dest.parent with
    | some parent => IO.FS.createDirAll parent
    | none => pure ()
    IO.FS.writeFile dest art.content
    pure (.ok ())
  catch e =>
    pure (.error s!"cannot write '{dest.toString}': {e}")

def writeArtifacts : String → List Codegen.EmittedArtifact →
    IO (Except String Unit)
  | _, [] => pure (.ok ())
  | outDir, art :: rest => do
      match ← writeArtifact outDir art with
      | .error message => pure (.error message)
      | .ok () => writeArtifacts outDir rest

def runEmit (args : List String) : IO UInt32 := do
  let cmd := "emit"
  match parseOptions args with
  | .error message => emitUsageError cmd message
  | .ok opts =>
      if opts.help then
        IO.println (commandHelp cmd); pure 0
      else if opts.positional.length != 1 then
        emitUsageError cmd "emit expects exactly one FILE argument"
      else
        let file := opts.positional.head!
        match opts.asOf with
        | none => emitUsageError cmd "trusted time required: pass --as-of UNIX_SECONDS"
        | some asOf =>
            match opts.outDir with
            | none => emitUsageError cmd "emit requires --out-dir DIR"
            | some outDir =>
                match parseEmitTarget opts.target with
                | .error message => emitUsageError cmd message
                | .ok parsedTarget =>
                    match ← loadPolicyFromOptions opts with
                    | .error (code, message) => emitError cmd code message (errorExit code)
                    | .ok policy =>
                        match ← readSource file with
                        | .error message => emitError cmd "IO_ERROR" message 3
                        | .ok input =>
                            match parseArchitectureJsonWith opts.allowUnknown input with
                            | .error message => emitError cmd "DECODE_ERROR" message 4
                            | .ok rawArch =>
                                let arch := { rawArch with asOf := asOf }
                                let report := gateReport policy arch
                                if !report.accepted then
                                  let pName := policyDisplayName opts
                                  let inputSha := sha256Hex input
                                  let modelSha := sha256Hex (encodeArchitecture arch)
                                  let metadata := metaFields cmd file inputSha modelSha policy pName asOf
                                    [ ("accepted", Json.bool false)
                                    , ("emitted", Json.bool false)
                                    , ("target", Json.str opts.target)
                                    , ("outDir", Json.str outDir) ]
                                  let rendered := (mergeMeta (toJson report) metadata).compress
                                  match ← emitOutput opts.output rendered with
                                  | .error message => emitError cmd "IO_ERROR" message 3
                                  | .ok () => pure 1
                                else
                                  let arts := Codegen.emitArtifacts arch parsedTarget
                                  match ← writeArtifacts outDir arts with
                                  | .error message => emitError cmd "IO_ERROR" message 3
                                  | .ok () =>
                                      let artJson : List Json := arts.map (fun art =>
                                        Json.mkObj
                                          [ ("path", Json.str art.relativePath)
                                          , ("sha256", Json.str (sha256Hex art.content)) ])
                                      let doc : Json := Json.mkObj
                                        [ ("schemaVersion", Json.str reportSchemaVersion)
                                        , ("toolVersion", Json.str toolVersion)
                                        , ("command", Json.str cmd)
                                        , ("accepted", Json.bool true)
                                        , ("emitted", Json.bool true)
                                        , ("target", Json.str opts.target)
                                        , ("outDir", Json.str outDir)
                                        , ("artifactCount", jnum arts.length)
                                        , ("artifacts", Json.arr artJson.toArray) ]
                                      match ← emitOutput opts.output doc.compress with
                                      | .error message => emitError cmd "IO_ERROR" message 3
                                      | .ok () => pure 0

def runCheckConformance (args : List String) : IO UInt32 := do
  let cmd := "check-conformance"
  match parseOptions args with
  | .error message => emitUsageError cmd message
  | .ok opts =>
      if opts.help then
        IO.println (commandHelp cmd); pure 0
      else if opts.positional.length != 2 then
        emitUsageError cmd "check-conformance expects SPEC_FILE and EXTRACTED_FILE"
      else if opts.format != "json" && opts.format != "pretty" then
        emitUsageError cmd "check-conformance supports --format json|pretty"
      else
        let specFile := opts.positional[0]!
        let extractedFile := opts.positional[1]!
        match ← loadArchFile opts.allowUnknown specFile with
        | .error (code, message) => emitError cmd code message (errorExit code)
        | .ok spec =>
            match ← loadArchFile opts.allowUnknown extractedFile with
            | .error (code, message) => emitError cmd code message (errorExit code)
            | .ok extracted =>
                let report := conformanceReport spec extracted
                let issuesJson : List Json := report.issues.map toJson
                let doc : Json := Json.mkObj
                  [ ("schemaVersion", Json.str reportSchemaVersion)
                  , ("toolVersion", Json.str toolVersion)
                  , ("command", Json.str cmd)
                  , ("accepted", Json.bool report.conforms)
                  , ("conforms", Json.bool report.conforms)
                  , ("specComponents", jnum report.specComponents)
                  , ("extractedComponents", jnum report.extractedComponents)
                  , ("issues", Json.arr issuesJson.toArray) ]
                let rendered :=
                  match opts.format with
                  | "pretty" =>
                      String.intercalate "\n"
                        [ s!"architecture-check {toolVersion} — check-conformance"
                        , s!"spec: {specFile}"
                        , s!"extracted: {extractedFile}"
                        , s!"result: {if report.conforms then "ACCEPTED" else "REJECTED"} conforms={report.conforms}"
                        , s!"specComponents={report.specComponents} extractedComponents={report.extractedComponents}"
                        , formatSection "issues" (report.issues.map (fun i => (toJson i).compress)) ]
                  | _ => doc.compress
                match ← emitOutput opts.output rendered with
                | .error message => emitError cmd "IO_ERROR" message 3
                | .ok () => pure (if report.conforms then 0 else 1)

def parseRefinementMapJsonWith (allowUnknown : Bool) (input : String) :
    Except String RefinementMap := do
  let json ← Json.parse input
  if !allowUnknown then
    checkObjectKeys (α := RefinementMap) "$" json
  FromJson.fromJson? (mergeJsonFuel 3 (toJson ({} : RefinementMap)) json)

def runCheckRefinement (args : List String) : IO UInt32 := do
  let cmd := "check-refinement"
  match parseOptions args with
  | .error message => emitUsageError cmd message
  | .ok opts =>
      if opts.help then
        IO.println (commandHelp cmd); pure 0
      else if opts.positional.length != 3 then
        emitUsageError cmd "check-refinement expects CONCRETE_FILE, ABSTRACT_FILE and MAP_FILE"
      else if opts.format != "json" && opts.format != "pretty" then
        emitUsageError cmd "check-refinement supports --format json|pretty"
      else
        let concreteFile := opts.positional[0]!
        let abstractFile := opts.positional[1]!
        let mapFile := opts.positional[2]!
        match ← loadArchFile opts.allowUnknown concreteFile with
        | .error (code, message) => emitError cmd code message (errorExit code)
        | .ok concrete =>
            match ← loadArchFile opts.allowUnknown abstractFile with
            | .error (code, message) => emitError cmd code message (errorExit code)
            | .ok abstract =>
                match ← readSource mapFile with
                | .error message => emitError cmd "IO_ERROR" message 3
                | .ok mapInput =>
                    match parseRefinementMapJsonWith opts.allowUnknown mapInput with
                    | .error message => emitError cmd "DECODE_ERROR" message 4
                    | .ok rmap =>
                        let issues := refinementIssues concrete abstract rmap
                        let ok := refines concrete abstract rmap
                        let issuesJson : List Json := issues.map toJson
                        let doc : Json := Json.mkObj
                          [ ("schemaVersion", Json.str reportSchemaVersion)
                          , ("toolVersion", Json.str toolVersion)
                          , ("command", Json.str cmd)
                          , ("accepted", Json.bool ok)
                          , ("refines", Json.bool ok)
                          , ("issues", Json.arr issuesJson.toArray) ]
                        let rendered :=
                          match opts.format with
                          | "pretty" =>
                              String.intercalate "\n"
                                [ s!"architecture-check {toolVersion} — check-refinement"
                                , s!"concrete: {concreteFile}"
                                , s!"abstract: {abstractFile}"
                                , s!"map: {mapFile}"
                                , s!"result: {if ok then "ACCEPTED" else "REJECTED"} refines={ok}"
                                , formatSection "issues" (issues.map (fun i => (toJson i).compress)) ]
                          | _ => doc.compress
                        match ← emitOutput opts.output rendered with
                        | .error message => emitError cmd "IO_ERROR" message 3
                        | .ok () => pure (if ok then 0 else 1)

def runCheckMigration (args : List String) : IO UInt32 := do
  let cmd := "check-migration"
  match parseOptions args with
  | .error message => emitUsageError cmd message
  | .ok opts =>
      if opts.help then
        IO.println (commandHelp cmd); pure 0
      else if opts.positional.length < 2 then
        emitUsageError cmd "check-migration expects at least two architecture FILE arguments"
      else if opts.format != "json" && opts.format != "pretty" then
        emitUsageError cmd "check-migration supports --format json|pretty"
      else
        match ← loadArchFiles opts.allowUnknown opts.positional with
        | .error (code, message) => emitError cmd code message (errorExit code)
        | .ok archs =>
            let pairs := adjacentPairs archs
            let stepIssues := pairs.flatMap (fun p => safeMigrationStepIssues p.1 p.2)
            let ok := safeMigrationPlan archs
            let issuesJson : List Json := stepIssues.map toJson
            let doc : Json := Json.mkObj
              [ ("schemaVersion", Json.str reportSchemaVersion)
              , ("toolVersion", Json.str toolVersion)
              , ("command", Json.str cmd)
              , ("accepted", Json.bool ok)
              , ("safe", Json.bool ok)
              , ("stepCount", jnum pairs.length)
              , ("stepIssues", Json.arr issuesJson.toArray) ]
            let rendered :=
              match opts.format with
              | "pretty" =>
                  String.intercalate "\n"
                    [ s!"architecture-check {toolVersion} — check-migration"
                    , s!"files: {String.intercalate ", " opts.positional}"
                    , s!"result: {if ok then "ACCEPTED" else "REJECTED"} safe={ok}"
                    , s!"stepCount={pairs.length}"
                    , formatSection "stepIssues" (stepIssues.map (fun i => (toJson i).compress)) ]
              | _ => doc.compress
            match ← emitOutput opts.output rendered with
            | .error message => emitError cmd "IO_ERROR" message 3
            | .ok () => pure (if ok then 0 else 1)

def signAssessmentWith (algorithm : String) (secret : String) (a : Assessment) :
    Assessment :=
  let sig := if algorithm == "sha256-envelope" then
    signAssessmentSha256Envelope secret a
  else
    signAssessmentHmac secret a
  { a with signature := some sig }

def runSignEvidence (args : List String) : IO UInt32 := do
  let cmd := "sign-evidence"
  match parseOptions args with
  | .error message => emitUsageError cmd message
  | .ok opts =>
      if opts.help then
        IO.println (commandHelp cmd); pure 0
      else if opts.positional.length != 1 then
        emitUsageError cmd "sign-evidence expects exactly one FILE argument"
      else
        match opts.signKey with
        | none => emitUsageError cmd "sign-evidence requires --key SECRET"
        | some secret =>
            if opts.algorithm != "hmac-sha256" && opts.algorithm != "sha256-envelope" then
              emitUsageError cmd "sign-evidence supports --algorithm hmac-sha256|sha256-envelope"
            else
              let file := opts.positional.head!
              match ← loadArchFile opts.allowUnknown file with
              | .error (code, message) => emitError cmd code message (errorExit code)
              | .ok arch =>
                  let signed : Architecture :=
                    { arch with assessments :=
                      arch.assessments.map (signAssessmentWith opts.algorithm secret) }
                  match ← emitOutput opts.output (toJson signed).pretty with
                  | .error message => emitError cmd "IO_ERROR" message 3
                  | .ok () => pure 0

def policyRuleNames : List String :=
  [ "ownerNotPrincipal", "missingDecisionRecord", "missingDecisionLink", "expiredWaiver"
  , "retiredComponentInUse", "deprecatedWithoutReplacement", "incompleteMigration"
  , "crossOwnerReadIssue", "layerViolation", "dependencyCycle", "missingPortContract"
  , "incompatiblePortContract", "replicaDeficit", "separationViolation"
  , "unitMissingEnvironment", "unitMissingFailureDomain"
  , "productionEnvironmentWithoutFailureDomain", "dataAccessViolation"
  , "unauthorizedCrossZone", "thresholdIssue", "selfConnector", "coverageShortfall"
  , "evidenceWithoutExpiry", "unboundEvidence"
  , "transitiveFlowViolation", "protocolViolation", "unverifiedAttestation" ]

def validationKindNames : List String :=
  [ "kernelAxiom", "duplicateEntity", "danglingReference", "invalidConstraint" ]

def kernelAxiomNames : List String :=
  [ "uniqueIds", "componentOwner", "interfaceValidity", "dataSovereignty", "deploymentTotal"
  , "goalOwner", "goalMeasurable", "verificationGrounded", "decisionOwner", "substantive" ]

def kernelAxiomLabels : List String :=
  [ "unique-identifiers", "component-ownership", "interface-validity", "data-sovereignty"
  , "deployment-totality", "goal-ownership", "goal-measurability", "verification-grounding"
  , "decision-ownership", "substantive-description" ]

def runtimeIssueNames : List String :=
  [ "unknownComponent", "unknownUnit", "unplacedObservation", "versionMismatch"
  , "digestMismatch", "environmentMismatch", "missingPlacement", "missingComponent"
  , "duplicateObservation", "conflictingObservation", "missingObservationSource"
  , "missingObservationTimestamp", "futureObservation", "staleObservation" ]

def issueNames : List String :=
  [ "axiomViolation", "evidenceConflict", "goalViolated", "goalUnverified", "crossOwnerRead" ]

def tradeStudyProblemNames : List String :=
  [ "architecture", "duplicateOption", "unknownSatisfiedGoal", "duplicateSatisfiedGoal"
  , "chosenNotFound", "duplicateGoalWeight", "unknownWeightedGoal", "duplicateWeightedOption"
  , "unknownWeightedOption", "unknownScoreGoal", "invalidScoreInterval", "duplicateVariant"
  , "unknownVariant", "missingVariant", "variantArchitecture", "variantSatisfactionMismatch"
  , "invalidConstraint", "optionCoverageShortfall" ]

def conformanceIssueNames : List String :=
  [ "undeclaredComponent", "undeclaredModuleDependency", "undeclaredStoreWrite"
  , "undeclaredStoreRead", "undeclaredPort", "contractVersionDrift" ]

def migrationIssueNames : List String :=
  [ "breakingPortRemoval", "breakingContractChange", "unmigratedStoreOwnerChange" ]

def refinementIssueNames : List String :=
  [ "writeSovereigntyBroken" ]

def cliErrorCodes : List String :=
  [ "unknownField", "unknown-field", "DECODE_ERROR", "USAGE_ERROR", "IO_ERROR", "INTERNAL_ERROR" ]

def explainCodes : List String :=
  (cliErrorCodes ++ policyRuleNames ++ validationKindNames ++ kernelAxiomNames ++
    kernelAxiomLabels ++ runtimeIssueNames ++ issueNames ++ tradeStudyProblemNames ++
    conformanceIssueNames ++ migrationIssueNames ++ refinementIssueNames ++
    (validationKindNames.map (fun n => "validation/" ++ n)) ++
    (policyRuleNames.map (fun n => "policy/" ++ n)) ++
    (issueNames.map (fun n => "diagnostic/" ++ n))).eraseDups

def explainCodeDirect (code : String) : Option String :=
  match code with
  | "unknownField" | "unknown-field" =>
      some "A JSON key is not part of the model schema. Fix the spelling at the reported JSON Pointer; use --allow-unknown-fields only for forward-compatible tooling."
  | "DECODE_ERROR" =>
      some "Input JSON was malformed or contained unknown/invalid fields. Check the reported path and the published schema."
  | "USAGE_ERROR" =>
      some "The command line was malformed or missing a required option or argument. Run architecture-check --help (or help <command>) and retry with the documented usage."
  | "IO_ERROR" =>
      some "A required file could not be read or written (missing file, permission, or path error). Check the path and permissions, then retry."
  | "INTERNAL_ERROR" =>
      some "The tool hit an internal failure not caused by the input model. Report the command and input with the error message; retry on a current tool version if it persists."
  | "ownerNotPrincipal" =>
      some "Policy requires every owner named in ownership/waiver entries to be a declared principal. Add a Principal with that id, or correct the owner reference."
  | "missingDecisionRecord" =>
      some "Policy requires a DecisionRecord for every decision. Add a decisionRecords entry for the reported decision with status and rationale, or remove the decision."
  | "missingDecisionLink" =>
      some "Policy requires at least one DecisionLink for every decision. Add a decisionLinks entry linking the decision to a declared component, goal, store, module, or scenario."
  | "expiredWaiver" =>
      some "A waiver is past expiresAt at the trusted as-of time, so it no longer suppresses anything and is itself rejected. Renew it with a later expiresAt and a documented reason, or fix the underlying finding and remove the waiver."
  | "retiredComponentInUse" =>
      some "A retired lifecycle component is still placed or otherwise in use. Migrate placements/connectors to its replacement, or restore an active lifecycle state if retirement was premature."
  | "deprecatedWithoutReplacement" =>
      some "A deprecated component has no replacedBy successor. Name the replacement component in replacedBy, or restore the component to active/experimental state."
  | "incompleteMigration" =>
      some "A migration is not complete where policy requires completed migrations. Finish the migration and mark it complete, or remove it before the gate as-of."
  | "crossOwnerReadIssue" =>
      some "Strict policy: a component reads a store owned by another component. Route access through the owner or a connector/contract, transfer ownership deliberately, or redesign so readers only read their own stores."
  | "layerViolation" =>
      some "A module dependency violates the declared layer ordering. Invert or remove the dependency, reassign module layers, or introduce an intermediary in an allowed layer."
  | "dependencyCycle" =>
      some "Module dependencies contain a cycle involving the reported module. Break the cycle by removing/reversing one dependency or splitting a module."
  | "missingPortContract" =>
      some "Strict policy requires a PortContract for every connector port. Add portContracts entries (port, name, major, minor) for the reported connector's ports."
  | "incompatiblePortContract" =>
      some "The client and server port contracts for a connector are incompatible (name or version mismatch). Align contract name and compatible version on both ports, or change the connector."
  | "replicaDeficit" =>
      some "A component has fewer placements/replicas than its ComponentReplicaPolicy.minReplicas requires. Add placements in declared units, or lower minReplicas deliberately."
  | "separationViolation" =>
      some "Components that must be separated (differentUnits/differentDomains) are co-placed or share a failure domain. Move one component to a different unit/domain, or revise the separation requirement."
  | "unitMissingEnvironment" =>
      some "A deployment unit has no EnvironmentUnit mapping to a declared environment. Add an environmentUnits entry for the unit, or remove the unit."
  | "unitMissingFailureDomain" =>
      some "A deployment unit has no UnitDomain mapping to a declared failure domain. Add a unitDomains entry for the unit."
  | "productionEnvironmentWithoutFailureDomain" =>
      some "A production environment is used by a unit with no failure domain. Assign the unit a failure domain via unitDomains so production placement is fault-isolated."
  | "dataAccessViolation" =>
      some "A data-access finding violates security policy (non-owner write, missing clearance for the store classification, unclassified store, or similar). Fix ownership, classification/clearance, or the access itself."
  | "unauthorizedCrossZone" =>
      some "A cross-zone connector lacks an approved, unexpired gateway with a declared approver, or it lowers trust. Add an approved ZoneGateway with approver and expiresAt, or redesign the flow."
  | "thresholdIssue" =>
      some "A quantitative scenario threshold is missing or violated: no observed measured value/unit, a unit mismatch, or a breaching value. Supply a matching assessment for the scenario/unit and meet the target, or correct the threshold."
  | "selfConnector" =>
      some "A connector joins ports owned by the same component. Remove it, or add an expiring waiver with rule selfConnector and subject equal to the connector ID."
  | "coverageShortfall" =>
      some "Strict policy requires metadata coverage for the reported metric. Add the missing declarations, or use a lower profile, baseline, or scoped waiver."
  | "evidenceWithoutExpiry" =>
      some "Strict policy requires expiresAt on every assessment so stale evidence cannot stay valid forever."
  | "unboundEvidence" =>
      some "Strict policy requires artifactDigest, commit, and issuer on every assessment. Bind evidence to the exact artifact and source control revision."
  | "transitiveFlowViolation" =>
      some "Verified policy: classified store data reaches a lower-clearance component transitively through connectors. Route flow through the owner/a sufficiently cleared component, or add a valid unexpired declassifier on the downgrading connector with a declared approver."
  | "protocolViolation" =>
      some "Verified policy: a connector protocol is unsafe — a non-idempotent at-least-once async delivery, a compensator that does not reverse endpoints, or a synchronous deadlock cycle. Make at-least-once delivery idempotent, fix the compensating connector, or break the sync cycle."
  | "unverifiedAttestation" =>
      some "Verified policy: an assessment lacks a valid cryptographic attestation (issuer resolving to a declared attester with a matching hmac-sha256 or sha256-envelope signature). Declare the attester and sign the assessment (see sign-evidence), or correct issuer/signature."
  | "undeclaredComponent" =>
      some "Conformance: extracted facts name a component not declared in the specification architecture. Declare the component in the spec, or remove it from the extraction."
  | "undeclaredModuleDependency" =>
      some "Conformance: extracted facts contain a module dependency not declared in the specification. Declare the dependency in the spec, or remove the import in code."
  | "undeclaredStoreWrite" =>
      some "Conformance: extracted facts contain a store write not declared in the specification. Declare the write in the spec (respecting store sovereignty), or remove the write in code."
  | "undeclaredStoreRead" =>
      some "Conformance: extracted facts contain a store read not declared in the specification. Declare the read in the spec, or remove the read in code."
  | "undeclaredPort" =>
      some "Conformance: extracted facts contain a port (id/owner/direction) not declared in the specification. Declare the port in the spec, or remove it from the code."
  | "contractVersionDrift" =>
      some "Conformance: an extracted port contract drifts from the specification (name, major, or minor mismatch). Align the extracted contract with the spec version, or deliberately bump the spec contract."
  | "breakingPortRemoval" =>
      some "Migration safety: a previously provided port still required by a connector in the after-architecture was removed. Keep the port during expansion, or update/remove dependent connectors before contracting."
  | "breakingContractChange" =>
      some "Migration safety: a provided port contract changed incompatibly (major bump or name change; only compatible minor bumps are safe). Expand with a compatible minor version first, or migrate clients before the breaking change."
  | "unmigratedStoreOwnerChange" =>
      some "Migration safety: a store changed owner with no in-progress or complete migration covering old-to-new owner. Add a migration record (inProgress/complete) for the ownership transfer, or revert the owner change."
  | "writeSovereigntyBroken" =>
      some "Refinement: a concrete write maps to an abstract writer that does not own the mapped abstract store. Remap the concrete component/store so the abstract writer owns the abstract store, or fix the abstract ownership."
  | "kernelAxiom" =>
      some "A kernel axiom is violated; the finding names the specific axiom (explain its constructor name or hyphenated label for details). Fix the model so that axiom holds; kernel violations cannot be waived."
  | "duplicateEntity" =>
      some "The same identifier appears more than once within an entity sort. Remove or rename the duplicate entries so each id is unique in its sort."
  | "danglingReference" =>
      some "A reference names an entity that is not declared. Declare the target entity, or correct/remove the reference."
  | "invalidConstraint" =>
      some "A constraint is self-contradictory or invalid (e.g. self-separation, self-migration, unknown decision target, invalid provenance, duplicate or invalid scores/intervals). Correct the entry named by its constraint code and subject."
  | "uniqueIds" | "unique-identifiers" =>
      some "Kernel axiom unique-identifiers (uniqueIds): identifiers must be unique within each entity sort. Remove or rename duplicates."
  | "componentOwner" | "component-ownership" =>
      some "Kernel axiom component-ownership (componentOwner): every component has exactly one accountable owner and every ownership entry names a declared component. Fix componentOwners so each component has exactly one owner."
  | "interfaceValidity" | "interface-validity" =>
      some "Kernel axiom interface-validity (interfaceValidity): every port belongs to a declared component and every connector joins a required client port to a provided server port. Fix port owners or connector endpoints/directions."
  | "dataSovereignty" | "data-sovereignty" =>
      some "Kernel axiom data-sovereignty (dataSovereignty): every store has exactly one owning component, only the owner writes directly, and reads/writes name declared components/stores. Fix storeOwners, writes, or reads."
  | "deploymentTotal" | "deployment-totality" =>
      some "Kernel axiom deployment-totality (deploymentTotal): every component is placed in at least one declared deployment unit and every placement is valid. Add placements or correct component/unit names."
  | "goalOwner" | "goal-ownership" =>
      some "Kernel axiom goal-ownership (goalOwner): every goal has exactly one owner and every goal-owner entry names a declared goal. Fix goalOwners."
  | "goalMeasurable" | "goal-measurability" =>
      some "Kernel axiom goal-measurability (goalMeasurable): every goal has at least one scenario and every scenario belongs to a declared goal. Attach orphan scenarios and add scenarios for unmeasured goals."
  | "verificationGrounded" | "verification-grounding" =>
      some "Kernel axiom verification-grounding (verificationGrounded): every scenario has at least one fitness function and assessments refer to declared scenarios. Add fitness functions or correct scenario references."
  | "decisionOwner" | "decision-ownership" =>
      some "Kernel axiom decision-ownership (decisionOwner): every decision has exactly one owner and every decision-owner entry names a declared decision. Fix decisionOwners."
  | "substantive" | "substantive-description" =>
      some "Kernel axiom substantive-description (substantive): the model is non-vacuous and declares at least one component and at least one goal. Add a real component and goal."
  | "unknownComponent" =>
      some "A runtime observation names a component not declared in the model. Fix the collector mapping, or declare the component (owners/placements) if it is real."
  | "unknownUnit" =>
      some "A runtime observation names a deployment unit not declared in the model. Declare the unit (with placements/environment/domain as needed), or fix the collector."
  | "unplacedObservation" =>
      some "An observation reports a component in a unit where the model has no placement for it. Add the placement if intended, or fix the collector/model mismatch."
  | "versionMismatch" =>
      some "The observed artifactVersion differs from the expected version (componentArtifacts entry or modelVersion). Deploy the expected version, or update componentArtifacts/modelVersion deliberately."
  | "digestMismatch" =>
      some "The observed digest differs from the declared componentArtifacts digest, or is missing when one is declared. Redeploy the expected artifact, or update the declared digest from a trusted build."
  | "environmentMismatch" =>
      some "The observed environment for a unit differs from the declared EnvironmentUnit environment. Fix the collector/environment mapping, or correct environmentUnits."
  | "missingPlacement" =>
      some "A declared component placement was not observed. Verify the collector covered every unit; if the placement is retired, update the model and as-of date."
  | "missingComponent" =>
      some "A declared, unplaced component was not observed at all. Deploy/observe it, place it, or remove it from the model."
  | "duplicateObservation" =>
      some "The same component/unit pair was observed more than once. Deduplicate collector output before reconciliation; conflicting duplicates are reported separately as conflictingObservation."
  | "conflictingObservation" =>
      some "The same component/unit was observed with conflicting versions or digests. Resolve the conflicting sources before trusting reconciliation."
  | "missingObservationSource" =>
      some "An observation has no source (collector provenance). Configure the collector to report source; provenance-required reconciliation rejects unattributed observations."
  | "missingObservationTimestamp" =>
      some "An observation has no collectedAt timestamp. Configure the collector to report collection time; freshness cannot be verified without it."
  | "futureObservation" =>
      some "An observation's collectedAt is after the trusted as-of time. Check collector clock skew or correct collectedAt; future-dated evidence is not trusted."
  | "staleObservation" =>
      some "An observation is older than --max-observation-age. Refresh telemetry or raise the bound deliberately; do not silently reuse stale files."
  | "axiomViolation" =>
      some "Diagnostic form of a kernel axiom violation. It is normally reported once as validation/kernelAxiom (SARIF deduplicates it); explain the specific axiom named in the finding."
  | "evidenceConflict" =>
      some "A scenario has conflicting evidence (both pass and fail assessments). Resolve the contradictory assessments so the scenario does not carry both verdicts."
  | "goalViolated" =>
      some "A goal is violated: it has failing or threshold-breaching evidence. Fix the underlying system/evidence so its scenarios pass, or revise the goal deliberately."
  | "goalUnverified" =>
      some "A goal is unverified: it has no passing evidence. Add passing assessments from declared evidence sources for its scenarios."
  | "crossOwnerRead" =>
      some "Advisory diagnostic: a component reads a store owned by another component (SARIF warning; strict policy may promote it to policy/crossOwnerReadIssue). Consider routing reads through the owner or an explicit contract."
  | "architecture" =>
      some "Trade-study architecture problem: the base architecture has validation findings (validation/kernelAxiom, duplicateEntity, danglingReference, or invalidConstraint). Fix the nested architecture object."
  | "duplicateOption" =>
      some "Two design options share the same option id. Rename or remove the duplicate so option ids are unique."
  | "unknownSatisfiedGoal" =>
      some "An option claims to satisfy a goal not declared in the architecture. Declare the goal, or remove it from the option's satisfies list."
  | "duplicateSatisfiedGoal" =>
      some "An option lists the same satisfied goal more than once. Deduplicate the option's satisfies list."
  | "chosenNotFound" =>
      some "The trade study's chosen option id matches no declared option. Choose a declared option, or add the missing option."
  | "duplicateGoalWeight" =>
      some "A goal has more than one GoalWeight entry. Keep exactly one weight per goal."
  | "unknownWeightedGoal" =>
      some "A GoalWeight names a goal that is not declared. Declare the goal, or remove the weight."
  | "duplicateWeightedOption" =>
      some "More than one WeightedOption entry exists for the same option. Keep one weighted entry per option."
  | "unknownWeightedOption" =>
      some "A WeightedOption names an option that is not declared. Declare the option, or remove the weighted entry."
  | "unknownScoreGoal" =>
      some "A PartialScore names a goal not declared in the architecture. Declare the goal, or remove/correct the score."
  | "invalidScoreInterval" =>
      some "A PartialScore interval is invalid (high < low). Ensure every score has low <= high."
  | "duplicateVariant" =>
      some "More than one OptionVariant exists for the same option. Keep exactly one variant architecture per option."
  | "unknownVariant" =>
      some "An OptionVariant names an option that is not declared. Declare the option, or remove the variant."
  | "missingVariant" =>
      some "Policy requires a variant architecture for every option, but this option has none. Add an OptionVariant for it, or use a profile that does not require variants."
  | "variantArchitecture" =>
      some "A variant's architecture has validation findings; the finding names the option and the nested validation problem. Fix that variant architecture object."
  | "variantSatisfactionMismatch" =>
      some "A variant architecture's actually satisfied goals differ from its option's claimed satisfies list. Align satisfies with the variant's outcomes/evidence."
  | "optionCoverageShortfall" =>
      some "The trade study has fewer options than the profile's minTradeOptions requires. Add design options, or choose a profile with a lower minimum deliberately."
  | _ => none

def explainCode (code : String) : Option String :=
  match explainCodeDirect code with
  | some text => some text
  | none =>
      match (code.splitOn "/").getLast? with
      | some last => if last == code then none else explainCodeDirect last
      | none => none

def runExplain (args : List String) : IO UInt32 := do
  let cmd := "explain"
  match args with
  | ["--help"] | ["-h"] => IO.println (commandHelp cmd); pure 0
  | ["--list"] => IO.println (String.intercalate "\n" explainCodes); pure 0
  | [code] =>
      match explainCode code with
      | some text => IO.println text; pure 0
      | none => emitUsageError cmd s!"unknown code '{code}'"
  | _ => emitUsageError cmd "explain expects exactly one CODE argument (or --list)"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => emitUsageError "architecture-check" "missing command"
  | ["--help"] | ["-h"] => IO.println usage; pure 0
  | ["--version"] | ["-V"] => IO.println s!"architecture-check {toolVersion} (report schema {reportSchemaVersion})"; pure 0
  | ["version"] => IO.println s!"architecture-check {toolVersion} (report schema {reportSchemaVersion})"; pure 0
  | ["help"] => IO.println usage; pure 0
  | ["help", cmd] => IO.println (commandHelp cmd); pure 0
  | "validate-architecture" :: rest => runValidateArchitecture rest
  | "validate-trade" :: rest => runValidateTrade rest
  | "reconcile-architecture" :: rest => runReconcile rest
  | "init" :: rest => runInit rest
  | "show-policy" :: rest => runShowPolicy rest
  | "emit" :: rest => runEmit rest
  | "check-conformance" :: rest => runCheckConformance rest
  | "check-refinement" :: rest => runCheckRefinement rest
  | "check-migration" :: rest => runCheckMigration rest
  | "sign-evidence" :: rest => runSignEvidence rest
  | "explain" :: rest => runExplain rest
  | cmd :: _ => emitUsageError "architecture-check" s!"unknown command '{cmd}'"
