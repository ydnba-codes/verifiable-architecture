#!/usr/bin/env python3
"""Unit and end-to-end tests for the CEGIS constraint synthesizer."""

from __future__ import annotations

import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from synthesize import (  # noqa: E402
    UnsatisfiableError,
    analyze_options,
    cegis_verify,
    solve_placements,
    synthesize,
)

ROOT = os.path.dirname(os.path.dirname(HERE))
ARCH_CHECK = os.path.join(
    ROOT, "architecture-lean", ".lake", "build", "bin", "architecture-check"
)
AS_OF = 1_735_689_600


def base_requirements() -> dict:
    return {
        "asOf": AS_OF,
        "modelVersion": 3,
        "approver": "team-compliance",
        "principals": [
            {"id": "team-web", "kind": "team"},
            {"id": "team-orders", "kind": "team"},
            {"id": "team-compliance", "kind": "role"},
        ],
        "components": [
            {
                "id": "web",
                "owner": "team-web",
                "zone": "edge",
                "clearance": "publicData",
                "minReplicas": 2,
                "module": "web-mod",
                "layer": "application",
                "artifactVersion": 2,
                "digest": "sha256:" + "a" * 64,
            },
            {
                "id": "orders",
                "owner": "team-orders",
                "zone": "core",
                "clearance": "confidentialData",
                "minReplicas": 2,
                "module": "orders-mod",
                "layer": "domain",
                "artifactVersion": 4,
                "digest": "sha256:" + "b" * 64,
            },
        ],
        "stores": [
            {
                "id": "orders.db",
                "owner": "orders",
                "classification": "confidentialData",
                "readers": ["orders"],
            }
        ],
        "connectors": [
            {
                "id": "web-to-orders",
                "clientComponent": "web",
                "serverComponent": "orders",
                "mode": "sync",
                "contractName": "orders-api",
                "contractMajor": 1,
                "contractMinor": 2,
            }
        ],
        "trustZones": [
            {"id": "edge", "trustLevel": 0},
            {"id": "core", "trustLevel": 2},
        ],
        "environments": [{"id": "prod", "kind": "production"}],
        "failureDomains": [
            {"id": "zone-a", "kind": "zone"},
            {"id": "zone-b", "kind": "zone"},
            {"id": "zone-c", "kind": "zone"},
            {"id": "zone-d", "kind": "zone"},
        ],
        "deploymentUnits": [
            {"id": "prod-a", "environment": "prod", "domain": "zone-a"},
            {"id": "prod-b", "environment": "prod", "domain": "zone-b"},
            {"id": "prod-c", "environment": "prod", "domain": "zone-c"},
            {"id": "prod-d", "environment": "prod", "domain": "zone-d"},
        ],
        "separationRequirements": [
            {"first": "web", "second": "orders", "kind": "differentDomains"}
        ],
        "goals": [
            {
                "id": "g-latency",
                "priority": "critical",
                "owner": "team-orders",
                "scenario": "checkout-latency",
                "threshold": {"unit": "ms", "op": "atMost", "target": 150},
                "observed": 120,
            },
            {
                "id": "g-availability",
                "priority": "important",
                "owner": "team-web",
                "scenario": "availability",
                "threshold": {"unit": "percent", "op": "atLeast", "target": 99},
                "observed": 99,
            },
        ],
        "decisions": [
            {
                "id": "d-sync-checkout",
                "owner": "team-orders",
                "rationale": "Synchronous checkout keeps orders explicit.",
                "target": "orders",
                "targetKind": "component",
            }
        ],
        "options": [
            {"id": "o1", "satisfies": ["g-latency"]},
            {"id": "o2", "satisfies": ["g-latency", "g-availability"]},
            {"id": "o3", "satisfies": []},
        ],
        "goalWeights": [
            {"goal": "g-latency", "weight": 2},
            {"goal": "g-availability", "weight": 1},
        ],
        "weightedOptions": [
            {
                "optionId": "o1",
                "scores": [
                    {"goal": "g-latency", "low": 2, "high": 4},
                    {"goal": "g-availability", "low": 1, "high": 2},
                ],
            },
            {
                "optionId": "o2",
                "scores": [
                    {"goal": "g-latency", "low": 4, "high": 5},
                    {"goal": "g-availability", "low": 2, "high": 3},
                ],
            },
            {
                "optionId": "o3",
                "scores": [
                    {"goal": "g-latency", "low": 0, "high": 0},
                    {"goal": "g-availability", "low": 0, "high": 0},
                ],
            },
        ],
    }


class SynthesizerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._tmp = tempfile.TemporaryDirectory()
        cls.tmp = cls._tmp.name

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp.cleanup()

    def test_satisfiable_multi_component_multi_zone_multi_domain_synthesis(self) -> None:
        requirements = base_requirements()
        architecture = synthesize(requirements)

        placements = architecture["placements"]
        by_component: dict = {}
        for placement in placements:
            by_component.setdefault(placement["component"], set()).add(placement["unit"])
        unit_domain = {
            entry["unit"]: entry["domain"] for entry in architecture["unitDomains"]
        }
        for component in requirements["components"]:
            cid = component["id"]
            units = by_component.get(cid, set())
            self.assertGreaterEqual(len(units), max(1, component["minReplicas"]))
            domains = {unit_domain[unit] for unit in units}
            self.assertGreaterEqual(len(domains), component["minReplicas"])

        # differentDomains separation is strictly satisfied.
        web_domains = {unit_domain[u] for u in by_component["web"]}
        orders_domains = {unit_domain[u] for u in by_component["orders"]}
        self.assertTrue(web_domains.isdisjoint(orders_domains))

        # Cross-zone connector gets an approved, unexpired gateway.
        self.assertEqual(len(architecture["zoneGateways"]), 1)
        gateway = architecture["zoneGateways"][0]
        self.assertEqual(gateway["connector"], "web-to-orders")
        self.assertTrue(gateway["approved"])
        self.assertEqual(gateway["approver"], "team-compliance")
        self.assertGreaterEqual(gateway["expiresAt"], AS_OF)

        # Complete strict-schema metadata is present.
        for field in (
            "ports",
            "connectors",
            "portContracts",
            "modules",
            "layers",
            "moduleLayers",
            "lifecycle",
            "evidenceSources",
            "fitnessFunctions",
            "assessments",
            "componentArtifacts",
            "componentZones",
            "componentClearances",
            "dataClassifications",
            "scenarioThresholds",
            "replicaPolicies",
        ):
            self.assertIn(field, architecture)
            self.assertGreater(len(architecture[field]), 0, field)
        for assessment in architecture["assessments"]:
            self.assertEqual(assessment["artifactVersion"], requirements["modelVersion"])
            self.assertIsNotNone(assessment["expiresAt"])
            self.assertIsNotNone(assessment["artifactDigest"])
            self.assertIsNotNone(assessment["commit"])
            self.assertIsNotNone(assessment["issuer"])

    def test_unsat_when_min_replicas_exceed_available_failure_domains(self) -> None:
        requirements = {
            "asOf": AS_OF,
            "components": [
                {
                    "id": "orders",
                    "owner": "team-orders",
                    "zone": "core",
                    "clearance": "internalData",
                    "minReplicas": 3,
                }
            ],
            "environments": [{"id": "prod", "kind": "production"}],
            "failureDomains": [
                {"id": "zone-a", "kind": "zone"},
                {"id": "zone-b", "kind": "zone"},
            ],
            "deploymentUnits": [
                {"id": "prod-a", "environment": "prod", "domain": "zone-a"},
                {"id": "prod-b", "environment": "prod", "domain": "zone-b"},
            ],
        }
        with self.assertRaises(UnsatisfiableError) as ctx:
            solve_placements(requirements)
        diagnosis = ctx.exception.to_dict()
        self.assertEqual(diagnosis["status"], "unsat")
        self.assertIn("failure-domain", diagnosis["reason"])
        self.assertEqual(diagnosis["component"], "orders")
        self.assertEqual(diagnosis["required"], 3)
        self.assertEqual(diagnosis["available"], 2)

    def test_unsat_when_connector_causes_trust_zone_downgrade(self) -> None:
        requirements = base_requirements()
        # Reverse the connector direction: core (trust 2) -> edge (trust 0).
        requirements["connectors"] = [
            {
                "id": "orders-to-web",
                "clientComponent": "orders",
                "serverComponent": "web",
                "mode": "async",
                "contractName": "web-api",
                "contractMajor": 1,
                "contractMinor": 0,
            }
        ]
        with self.assertRaises(UnsatisfiableError) as ctx:
            synthesize(requirements)
        diagnosis = ctx.exception.to_dict()
        self.assertEqual(diagnosis["status"], "unsat")
        self.assertEqual(diagnosis["reason"], "trust-downgrade")
        self.assertEqual(diagnosis["connector"], "orders-to-web")
        self.assertEqual(diagnosis["clientTrust"], 2)
        self.assertEqual(diagnosis["serverTrust"], 0)
        self.assertIn("clientTrust > serverTrust", diagnosis["message"])

    def test_pareto_frontier_and_robust_dominance(self) -> None:
        analysis = analyze_options(base_requirements())
        self.assertEqual(analysis["paretoFrontier"], ["o2"])
        self.assertEqual(analysis["paretoDominatedBy"]["o1"], ["o2"])
        self.assertEqual(analysis["paretoDominatedBy"]["o3"], ["o1", "o2"])
        self.assertEqual(analysis["weightedUtilities"]["o1"], {"lower": 5, "upper": 10})
        self.assertEqual(analysis["weightedUtilities"]["o2"], {"lower": 10, "upper": 13})
        self.assertEqual(analysis["weightedUtilities"]["o3"], {"lower": 0, "upper": 0})
        self.assertEqual(analysis["weightedFrontier"], ["o2"])
        self.assertEqual(analysis["weightedDominatedBy"]["o1"], ["o2"])
        self.assertEqual(analysis["weightedDominatedBy"]["o2"], [])
        self.assertEqual(analysis["weightedDominatedBy"]["o3"], ["o1", "o2"])
        self.assertIn("o1", analysis["robustDominates"]["o2"])
        self.assertIn("o3", analysis["robustDominates"]["o2"])
        self.assertEqual(analysis["robustRanking"], ["o2", "o1", "o3"])

    def test_end_to_end_cegis_strict_verification_accepted_exit_zero(self) -> None:
        self.assertTrue(
            os.path.exists(ARCH_CHECK),
            f"architecture-check binary not found at {ARCH_CHECK}",
        )
        requirements = base_requirements()
        # Remove one threshold to exercise the CEGIS repair loop against strict
        # coverage requirements (scenarioThresholds >= scenarios).
        requirements["goals"][1].pop("threshold")
        requirements["goals"][1].pop("observed", None)
        req_path = os.path.join(self.tmp, "requirements.json")
        out_path = os.path.join(self.tmp, "architecture.json")
        report_path = os.path.join(self.tmp, "report.json")
        with open(req_path, "w", encoding="utf-8") as handle:
            json.dump(requirements, handle)

        arch = synthesize(requirements)
        final_arch, verification = cegis_verify(
            arch,
            requirements,
            ARCH_CHECK,
            profile="strict",
            max_iters=5,
            out_path=out_path,
        )
        self.assertTrue(verification["accepted"], verification)
        self.assertEqual(verification["iterations"], 2)
        self.assertFalse(verification["history"][0]["accepted"])
        self.assertTrue(verification["history"][-1]["accepted"])
        self.assertTrue(final_arch["scenarioThresholds"])

        # Run the synthesizer CLI end-to-end and verify the written model.
        req_path2 = os.path.join(self.tmp, "requirements_cli.json")
        out_path2 = os.path.join(self.tmp, "architecture_cli.json")
        report_path2 = os.path.join(self.tmp, "report_cli.json")
        with open(req_path2, "w", encoding="utf-8") as handle:
            json.dump(requirements, handle)
        proc = subprocess.run(
            [
                sys.executable,
                os.path.join(HERE, "synthesize.py"),
                "--requirements",
                req_path2,
                "--out",
                out_path2,
                "--verify-with",
                ARCH_CHECK,
                "--profile",
                "strict",
                "--max-iters",
                "5",
                "--report-out",
                report_path2,
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        with open(report_path2, "r", encoding="utf-8") as handle:
            report = json.load(handle)
        self.assertEqual(report["status"], "sat")
        self.assertTrue(report["verification"]["accepted"])
        self.assertEqual(report["verification"]["profile"], "strict")
        self.assertEqual(report["paretoFrontier"], ["o2"])
        self.assertEqual(report["weightedFrontier"], ["o2"])

        check = subprocess.run(
            [
                ARCH_CHECK,
                "validate-architecture",
                out_path2,
                "--as-of",
                str(AS_OF),
                "--strict",
                "--format",
                "json",
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=False,
        )
        self.assertEqual(check.returncode, 0, check.stderr + check.stdout)
        gate = json.loads(check.stdout)
        self.assertTrue(gate["accepted"])
        self.assertEqual(gate["policyViolations"], [])
        self.assertEqual(gate["validationProblems"], [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
