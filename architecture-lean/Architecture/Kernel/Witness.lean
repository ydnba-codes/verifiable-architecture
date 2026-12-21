import Architecture.Kernel.Syntax

namespace Architecture

/-- A reference architecture: a web client calling an orders service synchronously,
with one owned store, one deployment unit, one owned critical goal with one
measurable scenario, one passing fitness function, and one owned decision. -/
def baseArchitecture : Architecture where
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
  goals := [ ⟨"checkout-correctness", .critical⟩ ]
  goalOwners := [ ⟨"checkout-correctness", "team-orders"⟩ ]
  scenarios := [ ⟨"checkout-latency", "checkout-correctness"⟩ ]
  fitnessFunctions :=
    [ ⟨"ff-checkout-latency", "checkout-latency", .test⟩ ]
  assessments :=
    [ ⟨"checkout-latency", .pass, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩ ]
  decisions := [ ⟨"d-sync-checkout"⟩ ]
  decisionOwners := [ ⟨"d-sync-checkout", "team-orders"⟩ ]
  principals :=
    [ ⟨"team-web", .team⟩
    , ⟨"team-orders", .team⟩
    , ⟨"team-compliance", .team⟩ ]
  evidenceSources := [ ⟨"ci-checkout", .test⟩ ]
  modelVersion := 1
  asOf := 100

end Architecture
