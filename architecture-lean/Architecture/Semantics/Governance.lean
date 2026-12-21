import Std
import Lean.Data.Json
import Architecture.Kernel.Syntax
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-- Whether `pid` names a declared principal. -/
def principalDeclared (A : Architecture) (pid : Id) : Bool :=
  A.principals.any (fun p => p.id == pid)

/-- Component, goal, and decision ownership entries whose owner is not a
declared principal. Store ownership is intentionally excluded. -/
def ownerPrincipalViolations (A : Architecture) : List OwnerOf :=
  (A.componentOwners ++ A.goalOwners ++ A.decisionOwners).filter
    (fun o => !principalDeclared A o.owner)

/-- Declared decisions without an accepted `DecisionRecord`. Proposed,
rejected, and superseded records do not discharge the decision. -/
def missingDecisionRecords (A : Architecture) : List Id :=
  (A.decisions.filter (fun d =>
    !(A.decisionRecords.any (fun r =>
      r.decision == d.id && r.status == .accepted)))).map Decision.id

/-- Declared decisions without a `DecisionLink`. -/
def missingDecisionLinks (A : Architecture) : List Id :=
  (A.decisions.filter (fun d =>
    !A.decisionLinks.any (fun l => l.decision == d.id))).map Decision.id

/-- Waivers whose expiry is strictly before `A.asOf`. -/
def expiredWaivers (A : Architecture) : List Id :=
  (A.waivers.filter (fun w => w.expiresAt < A.asOf)).map Waiver.id

/-- Components marked retired that still occur in a placement. -/
def retiredComponentsInUse (A : Architecture) : List Id :=
  (A.lifecycle.filter (fun l =>
    (l.state == .retired) &&
      A.placements.any (fun p => p.component == l.component))).map
        LifecycleRecord.component

/-- Components marked deprecated without a declared replacement. -/
def deprecatedWithoutReplacement (A : Architecture) : List Id :=
  (A.lifecycle.filter (fun l =>
    (l.state == .deprecated) && l.replacedBy.isNone)).map
      LifecycleRecord.component

/-- Migrations still planned or in progress. -/
def incompleteMigrations (A : Architecture) : List Id :=
  (A.migrations.filter (fun m =>
    (m.status == .planned) || (m.status == .inProgress))).map Migration.id

/-- Policy hygiene Boolean: ownership, decision records and links, waivers,
retired-in-use, and deprecated-without-replacement must all be clean. -/
def governancePolicyOk (A : Architecture) : Bool :=
  (ownerPrincipalViolations A = []) &&
  (missingDecisionRecords A = []) &&
  (missingDecisionLinks A = []) &&
  (expiredWaivers A = []) &&
  (retiredComponentsInUse A = []) &&
  (deprecatedWithoutReplacement A = [])

namespace Examples.Governance

open Architecture

/-- `baseArchitecture` declares all owners as principals, but it has decisions
without records or links yet. -/
theorem base_owner_principal_violations_nil :
    ownerPrincipalViolations baseArchitecture = [] := by
  decide

theorem base_missing_decision_records :
    missingDecisionRecords baseArchitecture = ["d-sync-checkout"] := by
  decide

theorem base_missing_decision_links :
    missingDecisionLinks baseArchitecture = ["d-sync-checkout"] := by
  decide

theorem base_policy_not_ok :
    governancePolicyOk baseArchitecture = false := by
  decide

/-- Extension of the base model with a complete decision record, a link to
the `orders` component, and explicit active lifecycle records. -/
def governedArchitecture : Architecture :=
  { baseArchitecture with
    decisionRecords :=
      [⟨"d-sync-checkout", .accepted, "Accept synchronous checkout"⟩]
    decisionLinks :=
      [⟨"d-sync-checkout", "orders", .component⟩]
    lifecycle :=
      [⟨"web", .active, 1, none⟩
      , ⟨"orders", .active, 1, none⟩] }

theorem governed_owner_violations_nil :
    ownerPrincipalViolations governedArchitecture = [] := by
  decide

theorem governed_missing_records_nil :
    missingDecisionRecords governedArchitecture = [] := by
  decide

theorem governed_missing_links_nil :
    missingDecisionLinks governedArchitecture = [] := by
  decide

theorem governed_expired_waivers_nil :
    expiredWaivers governedArchitecture = [] := by
  decide

theorem governed_retired_in_use_nil :
    retiredComponentsInUse governedArchitecture = [] := by
  decide

theorem governed_deprecated_without_replacement_nil :
    deprecatedWithoutReplacement governedArchitecture = [] := by
  decide

theorem governed_policy_ok :
    governancePolicyOk governedArchitecture = true := by
  decide

/-- Removing a principal leaves the owner entry reported. -/
def missingPrincipalArchitecture : Architecture :=
  { governedArchitecture with
    principals :=
      [⟨"team-orders", .team⟩, ⟨"team-compliance", .team⟩] }

theorem missing_principal_reported :
    ownerPrincipalViolations missingPrincipalArchitecture =
      [⟨"web", "team-web"⟩] := by
  decide

/-- Removing the decision record leaves that decision reported. -/
def missingRecordArchitecture : Architecture :=
  { governedArchitecture with decisionRecords := [] }

theorem missing_record_reported :
    missingDecisionRecords missingRecordArchitecture =
      ["d-sync-checkout"] := by
  decide

/-- Removing the decision link leaves that decision reported. -/
def missingLinkArchitecture : Architecture :=
  { governedArchitecture with decisionLinks := [] }

theorem missing_link_reported :
    missingDecisionLinks missingLinkArchitecture =
      ["d-sync-checkout"] := by
  decide

/-- An expired waiver is reported; strict expiry boundary is not. -/
def expiredWaiverArchitecture : Architecture :=
  { governedArchitecture with
    waivers :=
      [⟨"w-expired", "checkout-latency", "team-compliance",
        "temporary exception", 50, none⟩] }

theorem expired_waiver_reported :
    expiredWaivers expiredWaiverArchitecture = ["w-expired"] := by
  decide

def currentWaiverArchitecture : Architecture :=
  { governedArchitecture with
    waivers :=
      [⟨"w-current", "checkout-latency", "team-compliance",
        "current exception", 100, none⟩] }

theorem current_waiver_not_expired :
    expiredWaivers currentWaiverArchitecture = [] := by
  decide

/-- Retiring `orders` while it remains placed is reported. -/
def retiredOrdersArchitecture : Architecture :=
  { governedArchitecture with
    lifecycle :=
      [⟨"web", .active, 1, none⟩
      , ⟨"orders", .retired, 50, none⟩] }

theorem retired_orders_in_use :
    retiredComponentsInUse retiredOrdersArchitecture = ["orders"] := by
  decide

theorem retired_orders_break_policy :
    governancePolicyOk retiredOrdersArchitecture = false := by
  decide

/-- The deprecated component without a replacement is reported, while the
one naming a replacement is not. -/
def deprecatedArchitecture : Architecture :=
  { governedArchitecture with
    lifecycle :=
      [⟨"web", .deprecated, 10, none⟩
      , ⟨"orders", .deprecated, 10, some "web"⟩] }

theorem deprecated_without_replacement_reported :
    deprecatedWithoutReplacement deprecatedArchitecture = ["web"] := by
  decide

theorem deprecated_without_replacement_breaks_policy :
    governancePolicyOk deprecatedArchitecture = false := by
  decide

/-- Only planned and in-progress migrations are incomplete. -/
def migratingArchitecture : Architecture :=
  { governedArchitecture with
    migrations :=
      [⟨"m-planned", "web", "orders", .planned⟩
      , ⟨"m-progress", "orders", "web", .inProgress⟩
      , ⟨"m-done", "web", "orders", .complete⟩
      , ⟨"m-rollback", "orders", "web", .rolledBack⟩] }

theorem incomplete_migrations_reported :
    incompleteMigrations migratingArchitecture = ["m-planned", "m-progress"] := by
  decide

end Examples.Governance

end Architecture
