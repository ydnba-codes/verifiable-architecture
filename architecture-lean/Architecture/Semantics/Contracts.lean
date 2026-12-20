import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Validation
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-- The contract bound to `port`, if one is declared. -/
def portContractFor (A : Architecture) (port : Id) : Option PortContract :=
  A.portContracts.find? (fun c => c.port == port)

/-- Client contract compatibility: identical name and major version, with a
client minor version no newer than the server minor version. -/
def contractsCompatible (client server : PortContract) : Bool :=
  client.name == server.name && client.major == server.major &&
    client.minor <= server.minor

/-- Connector IDs with at least one endpoint port lacking a contract entry. -/
def missingContractConnectors (A : Architecture) : List Id :=
  (A.connectors.filter (fun k =>
    (portContractFor A k.client).isNone ||
      (portContractFor A k.server).isNone)).map Connector.id

/-- Connector IDs whose endpoints both have contracts and those contracts are
incompatible (client contract on `k.client`, server contract on `k.server`). -/
def incompatibleContractConnectors (A : Architecture) : List Id :=
  (A.connectors.filter (fun k =>
    match portContractFor A k.client, portContractFor A k.server with
    | some client, some server => !contractsCompatible client server
    | _, _ => false)).map Connector.id

/-- Contract policy: no missing endpoint contracts and no incompatible ones. -/
def contractsOk (A : Architecture) : Bool :=
  missingContractConnectors A = [] && incompatibleContractConnectors A = []

namespace Examples.Contracts

open Architecture

/-- Compatible contracts: client 1.1 requires orders-api, server 1.2 provides
orders-api. -/
def compatibleContractsArchitecture : Architecture :=
  { baseArchitecture with
    portContracts :=
      [ ⟨"web.orders.req", "orders-api", 1, 1⟩
      , ⟨"orders.api.prov", "orders-api", 1, 2⟩ ] }

theorem compatible_missing_nil :
    missingContractConnectors compatibleContractsArchitecture = [] := by
  decide

theorem compatible_incompatible_nil :
    incompatibleContractConnectors compatibleContractsArchitecture = [] := by
  decide

theorem compatible_contractsOk :
    contractsOk compatibleContractsArchitecture = true := by
  decide

/-- Minor-version mismatch: client 1.3 is newer than server 1.2. -/
def minorMismatchContractsArchitecture : Architecture :=
  { baseArchitecture with
    portContracts :=
      [ ⟨"web.orders.req", "orders-api", 1, 3⟩
      , ⟨"orders.api.prov", "orders-api", 1, 2⟩ ] }

theorem minorMismatch_incompatible_mem :
    "web-to-orders" ∈
      incompatibleContractConnectors minorMismatchContractsArchitecture := by
  decide

theorem minorMismatch_contractsOk_false :
    contractsOk minorMismatchContractsArchitecture = false := by
  decide

/-- Major-version mismatch: client 2.0 requires a different major version than
server 1.0. -/
def majorMismatchContractsArchitecture : Architecture :=
  { baseArchitecture with
    portContracts :=
      [ ⟨"web.orders.req", "orders-api", 2, 0⟩
      , ⟨"orders.api.prov", "orders-api", 1, 0⟩ ] }

theorem majorMismatch_incompatible_mem :
    "web-to-orders" ∈
      incompatibleContractConnectors majorMismatchContractsArchitecture := by
  decide

theorem majorMismatch_contractsOk_false :
    contractsOk majorMismatchContractsArchitecture = false := by
  decide

/-- Missing server contract: only the client port has a contract entry. -/
def missingServerContractArchitecture : Architecture :=
  { baseArchitecture with
    portContracts :=
      [ ⟨"web.orders.req", "orders-api", 1, 1⟩ ] }

theorem missingServer_missing_mem :
    "web-to-orders" ∈
      missingContractConnectors missingServerContractArchitecture := by
  decide

theorem missingServer_missing_eq :
    missingContractConnectors missingServerContractArchitecture =
      ["web-to-orders"] := by
  decide

theorem missingServer_contractsOk_false :
    contractsOk missingServerContractArchitecture = false := by
  decide

end Examples.Contracts

end Architecture
