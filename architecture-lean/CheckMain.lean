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
  "  architecture-check show-policy [--minimal|--standard|--strict]\n" ++
  "  architecture-check init [--output FILE]\n" ++
  "  architecture-check explain CODE\n" ++
  "  architecture-check --help | --version\n\n" ++
  "options:\n" ++
  "  --minimal | --standard | --strict   Policy preset (default: standard)\n" ++
  "  --profile NAME                     Select minimal, standard, or strict\n" ++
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
      "usage: architecture-check validate-architecture FILE --as-of UNIX [--minimal|--standard|--strict|--policy FILE] [--format json|pretty|sarif|junit] [--output FILE] [--baseline FILE] [--write-baseline FILE] [--allow-unknown-fields]\n\n" ++
      "Validates an Architecture JSON model and runs the selected policy gate at the supplied trusted time. `-` reads the model from stdin."
  | "validate-trade" =>
      "usage: architecture-check validate-trade FILE --as-of UNIX [--minimal|--standard|--strict|--policy FILE] [--format json|pretty|junit] [--output FILE] [--allow-unknown-fields]\n\nValidates a TradeStudy JSON model and runs the selected policy gate."
  | "reconcile-architecture" =>
      "usage: architecture-check reconcile-architecture FILE OBSERVATIONS --as-of UNIX [--minimal|--standard|--strict|--policy FILE] [--format json|pretty|junit] [--output FILE] [--max-observation-age SECONDS] [--allow-unknown-fields]\n\nReconciles runtime observations against the model and requires the policy gate to accept."
  | "init" =>
      "usage: architecture-check init [--output FILE]\n\nWrites a strict-schema starter Architecture JSON (passes the standard gate with --as-of 10)."
  | "show-policy" =>
      "usage: architecture-check show-policy [--minimal|--standard|--strict|--profile NAME] [--output FILE]\n\nPrints the resolved policy profile JSON."
  | "explain" =>
      "usage: architecture-check explain CODE\n\nPrints remediation text for a violation/finding code."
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
  positional : List String := []
  help : Bool := false

def parseProfileName : String → Except String PolicyProfile
  | "minimal" => .ok PolicyProfile.minimal
  | "standard" => .ok PolicyProfile.standard
  | "strict" => .ok PolicyProfile.strict
  | name => .error s!"invalid profile '{name}' (expected minimal, standard, or strict)"

def parseOptions : List String → Except String CliOptions
  | [] => .ok {}
  | "--minimal" :: rest =>
      parseOptions rest |>.map fun o => { o with profile := .minimal, profileName := "minimal", explicitProfile := true }
  | "--standard" :: rest =>
      parseOptions rest |>.map fun o => { o with profile := .standard, profileName := "standard", explicitProfile := true }
  | "--strict" :: rest =>
      parseOptions rest |>.map fun o => { o with profile := .strict, profileName := "strict", explicitProfile := true }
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

def sarifReport (inputPath : String) (report : ArchitectureGateReport) (accepted : Bool)
    (inputSha modelSha : String) : String :=
  let result (ruleId msg : String) : Json :=
    Json.mkObj
      [ ("ruleId", Json.str ruleId)
      , ("level", Json.str "error")
      , ("message", Json.mkObj [("text", Json.str msg)])
      , ("locations", Json.arr #[
          Json.mkObj [("physicalLocation", Json.mkObj
            [("artifactLocation", Json.mkObj [("uri", Json.str inputPath)])])]]) ]
  let results :=
    (report.validationProblems.map (fun p => result "validation" (toJson p).compress)) ++
    (report.policyViolations.map (fun v => result "policy" (toJson v).compress)) ++
    (report.diagnosticIssues.map (fun i => result "diagnostic" (toJson i).compress))
  let rules : Array Json := ["validation", "policy", "diagnostic"].toArray.map (fun id =>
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
    (baselineCount waived baselined : Nat) (baselineWritten : Option String) :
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
    | "sarif" => sarifReport file report accepted inputSha modelSha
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
                                    acc true entries.length waived baselined (some bpath)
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
                                              acc true bf.entries.length waived baselined none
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

def explainCode (code : String) : Option String :=
  match code with
  | "unknownField" | "unknown-field" =>
      some "A JSON key is not part of the model schema. Fix the spelling at the reported JSON Pointer; use --allow-unknown-fields only for forward-compatible tooling."
  | "unboundEvidence" =>
      some "Strict policy requires artifactDigest, commit, and issuer on every assessment. Bind evidence to the exact artifact and source control revision."
  | "evidenceWithoutExpiry" =>
      some "Strict policy requires expiresAt on every assessment so stale evidence cannot stay valid forever."
  | "selfConnector" =>
      some "A connector joins ports owned by the same component. Remove it, or add an expiring waiver with rule selfConnector and subject equal to the connector ID."
  | "unauthorizedCrossZone" =>
      some "A cross-zone connector lacks an approved, unexpired gateway with a declared approver, or it lowers trust. Add an approved ZoneGateway with approver and expiresAt, or redesign the flow."
  | "coverageShortfall" =>
      some "Strict policy requires metadata coverage for the reported metric. Add the missing declarations, or use a lower profile, baseline, or scoped waiver."
  | "missingPlacement" =>
      some "A declared component placement was not observed. Verify the collector covered every unit; if the placement is retired, update the model and as-of date."
  | "staleObservation" =>
      some "An observation is older than --max-observation-age. Refresh telemetry or raise the bound deliberately; do not silently reuse stale files."
  | "conflictingObservation" =>
      some "The same component/unit was observed with conflicting versions or digests. Resolve the conflicting sources before trusting reconciliation."
  | "DECODE_ERROR" =>
      some "Input JSON was malformed or contained unknown/invalid fields. Check the reported path and the published schema."
  | _ => none

def runExplain (args : List String) : IO UInt32 := do
  let cmd := "explain"
  match args with
  | ["--help"] | ["-h"] => IO.println (commandHelp cmd); pure 0
  | [code] =>
      match explainCode code with
      | some text => IO.println text; pure 0
      | none => emitUsageError cmd s!"unknown code '{code}'"
  | _ => emitUsageError cmd "explain expects exactly one CODE argument"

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
  | "explain" :: rest => runExplain rest
  | cmd :: _ => emitUsageError "architecture-check" s!"unknown command '{cmd}'"
