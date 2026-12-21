import Std
import Architecture.Kernel.Syntax
import Architecture.Semantics.Diagnostics
import Architecture.Semantics.TradeReport

namespace Architecture.Examples

open Architecture

/-- Three-goal architecture used by the trade studies:
`latency` (critical), `cost` (critical), `audit` (optional). -/
def tradeArchitecture : Architecture where
  components := ["web", "orders"]
  componentOwners :=
    [ ⟨"web", "team-web"⟩
    , ⟨"orders", "team-orders"⟩ ]
  ports :=
    [ ⟨"web.orders.req", "web", .required⟩
    , ⟨"orders.api.prov", "orders", .provided⟩ ]
  connectors :=
    [ ⟨"web-to-orders", "web.orders.req", "orders.api.prov", .sync⟩ ]
  stores := [ ⟨"orders.db"⟩ ]
  storeOwners := [ ⟨"orders.db", "orders"⟩ ]
  writes := [ ⟨"orders", "orders.db"⟩ ]
  reads := [ ⟨"orders", "orders.db"⟩ ]
  deploymentUnits := ["prod-cluster"]
  placements :=
    [ ⟨"web", "prod-cluster"⟩
    , ⟨"orders", "prod-cluster"⟩ ]
  goals :=
    [ ⟨"latency", .critical⟩
    , ⟨"cost", .critical⟩
    , ⟨"audit", .optional⟩ ]
  goalOwners :=
    [ ⟨"latency", "team-orders"⟩
    , ⟨"cost", "team-orders"⟩
    , ⟨"audit", "team-compliance"⟩ ]
  scenarios :=
    [ ⟨"s-latency", "latency"⟩
    , ⟨"s-cost", "cost"⟩
    , ⟨"s-audit", "audit"⟩ ]
  fitnessFunctions :=
    [ ⟨"ff-latency", "s-latency", .test⟩
    , ⟨"ff-cost", "s-cost", .analysis⟩
    , ⟨"ff-audit", "s-audit", .monitor⟩ ]
  assessments :=
    [ ⟨"s-latency", .pass, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩
    , ⟨"s-cost", .pass, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩
    , ⟨"s-audit", .pass, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩ ]
  decisions := [ ⟨"d-checkout"⟩ ]
  decisionOwners := [ ⟨"d-checkout", "team-orders"⟩ ]
  principals :=
    [ ⟨"team-web", .team⟩
    , ⟨"team-orders", .team⟩
    , ⟨"team-compliance", .team⟩ ]
  evidenceSources := [ ⟨"ci-checkout", .test⟩ ]
  modelVersion := 1
  asOf := 100

theorem tradeArchitecture_clean : diagnosticIssues tradeArchitecture = [] := by
  decide

theorem tradeArchitecture_ok : archOk tradeArchitecture = true := by
  decide

/-- Cache-only satisfies latency; budget-only satisfies cost and audit.
No explored option achieves latency and cost together. -/
def overconstrainedStudy : TradeStudy where
  architecture := tradeArchitecture
  options :=
    [ ⟨"cacheOnly", ["latency"]⟩
    , ⟨"budgetOnly", ["cost", "audit"]⟩ ]
  chosen := some "budgetOnly"

/-- Weak meets both critical goals; strong additionally satisfies `audit`,
so strong Pareto-dominates weak on the declared goals. -/
def dominatedStudy : TradeStudy where
  architecture := tradeArchitecture
  options :=
    [ ⟨"weak", ["latency", "cost"]⟩
    , ⟨"strong", ["latency", "cost", "audit"]⟩ ]
  chosen := some "weak"

/-- The fully aligned choice among the same two options. -/
def alignedStudy : TradeStudy where
  architecture := tradeArchitecture
  options :=
    [ ⟨"weak", ["latency", "cost"]⟩
    , ⟨"strong", ["latency", "cost", "audit"]⟩ ]
  chosen := some "strong"

/-- Only the weak option is explored, so `audit` is a gap, not a trade-off. -/
def infeasibleStudy : TradeStudy where
  architecture := tradeArchitecture
  options := [ ⟨"weak", ["latency", "cost"]⟩ ]
  chosen := some "weak"

theorem overconstrained_critical_conflict :
    ("latency", "cost") ∈ (analyzeTradeStudy overconstrainedStudy).criticalConflicts := by
  decide

theorem overconstrained_chosen_not_critical_aligned :
    (analyzeTradeStudy overconstrainedStudy).chosenCriticalAligned = false := by
  decide

theorem overconstrained_forced_latency_cost :
    ForcedTradeoff overconstrainedStudy "latency" "cost" :=
  (forcedTradeoff_eq_true_iff _ _ _).1 (by decide)

theorem overconstrained_cost_audit_compatible :
    Compatible overconstrainedStudy "cost" "audit" :=
  (compatible_eq_true_iff _ _ _).1 (by decide)

theorem dominated_chosen_dominated :
    (analyzeTradeStudy dominatedStudy).chosenDominatedBy = ["strong"] := by
  decide

theorem dominated_sacrificed :
    (analyzeTradeStudy dominatedStudy).sacrificedGoals = ["audit"] := by
  decide

theorem dominated_critical_aligned_but_not_fully :
    (analyzeTradeStudy dominatedStudy).chosenCriticalAligned = true ∧
    (analyzeTradeStudy dominatedStudy).chosenFullyAligned = false := by
  decide

theorem aligned_all_good :
    (analyzeTradeStudy alignedStudy).chosenCriticalAligned = true ∧
    (analyzeTradeStudy alignedStudy).chosenRequiredAligned = true ∧
    (analyzeTradeStudy alignedStudy).chosenFullyAligned = true ∧
    (analyzeTradeStudy alignedStudy).chosenDominatedBy = [] ∧
    (analyzeTradeStudy alignedStudy).sacrificedGoals = [] := by
  decide

theorem infeasible_goals_are_gaps :
    (analyzeTradeStudy infeasibleStudy).infeasibleGoals = ["audit"] ∧
    (analyzeTradeStudy infeasibleStudy).forcedTradeoffs = [] := by
  decide

/-- The report's Boolean alignment fields are equivalent to their semantic
specifications whenever the chosen option resolves. -/
theorem report_chosen_critical_aligned_iff (S : TradeStudy) :
    (analyzeTradeStudy S).chosenCriticalAligned = true ↔ ChosenCriticalAligned S :=
  chosenCriticalAligned_iff_exists S

theorem report_chosen_required_aligned_iff (S : TradeStudy) :
    (analyzeTradeStudy S).chosenRequiredAligned = true ↔ ChosenRequiredAligned S :=
  chosenRequiredAligned_iff_exists S

theorem report_chosen_fully_aligned_iff (S : TradeStudy) :
    (analyzeTradeStudy S).chosenFullyAligned = true ↔ ChosenFullyAligned S :=
  chosenFullyAligned_iff_exists S

end Architecture.Examples
