#!/usr/bin/env python3
"""End-to-end tests for the deterministic extraction suite."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import textwrap
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from extract_all import extract_all  # noqa: E402
from extract_code import extract_code  # noqa: E402
from extract_k8s import extract_k8s  # noqa: E402
from extract_openapi import extract_openapi  # noqa: E402

AS_OF = 1_735_689_600
DIGEST_ORDERS = "sha256:" + "a" * 64
DIGEST_LEDGER = "sha256:" + "b" * 64


def _write(base: str, rel: str, content: str) -> None:
    path = os.path.join(base, rel)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(textwrap.dedent(content).lstrip("\n"))


class ExtractorSuiteTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._tmp = tempfile.TemporaryDirectory()
        cls.root = cls._tmp.name
        cls.repo = os.path.join(cls.root, "repo")
        cls.k8s = os.path.join(cls.root, "k8s")
        cls.specs = os.path.join(cls.root, "specs")
        os.makedirs(cls.repo)
        os.makedirs(cls.k8s)
        os.makedirs(cls.specs)
        cls._build_fixture()

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp.cleanup()

    @classmethod
    def _build_fixture(cls) -> None:
        # Python package "orders" (explicit manifest root) depends on "billing".
        _write(
            cls.repo,
            "orders/pyproject.toml",
            """
            [project]
            name = "orders-service"
            version = "1.0.0"
            """,
        )
        _write(cls.repo, "orders/orders/__init__.py", '"""Orders package."""\n')
        _write(
            cls.repo,
            "orders/orders/service.py",
            '''
            """Orders service."""
            from billing.ledger import Ledger

            # @arch-component orders-api
            # @arch-port-provided orders.api.prov
            # @arch-port-required orders.db.req
            def load(conn):
                conn.execute("SELECT * FROM orders WHERE id = ?")
                conn.execute("INSERT INTO audit_log (id) VALUES (?)")
            ''',
        )
        # Python top-level package "billing" (no manifest).
        _write(cls.repo, "billing/__init__.py", "")
        _write(
            cls.repo,
            "billing/ledger.py",
            '''
            # @arch-component billing-service
            # @arch-store-read ledger_db
            # @arch-store-write ledger_db
            def reconcile(conn):
                conn.execute("UPDATE accounts SET balance = balance + 1")
                conn.execute("DELETE FROM sessions WHERE expired = 1")
                conn.execute("SELECT id FROM invoices")
            ''',
        )
        # TypeScript packages "web" depends on "@acme/kit" -> "frontend-kit".
        _write(
            cls.repo,
            "web/package.json",
            '{"name": "@acme/web", "version": "1.0.0"}',
        )
        _write(
            cls.repo,
            "web/src/client.ts",
            '''
            import { Button } from "@acme/kit";
            const api = require("./api");

            // @arch-component web-ui
            // @arch-port-required web.orders.req
            // @arch-store-read web_cache
            export const query = "SELECT * FROM browser_cache";
            export const button = Button;
            export const endpoint = api;
            ''',
        )
        _write(cls.repo, "web/src/api.ts", "export const api = '/orders';\n")
        _write(
            cls.repo,
            "frontend-kit/package.json",
            '{"name": "@acme/kit", "version": "0.4.0"}',
        )
        _write(cls.repo, "frontend-kit/src/index.ts", "export const Button = 1;\n")
        # Rust crates "engine" depends on "crypto"; crate-local mod is ignored.
        _write(
            cls.repo,
            "engine/Cargo.toml",
            """
            [package]
            name = "engine"
            version = "0.1.0"
            """,
        )
        _write(
            cls.repo,
            "engine/src/lib.rs",
            """
            mod storage;
            pub use crate::storage::Store;
            use crypto::hash::digest;
            pub fn run() {}
            """,
        )
        _write(cls.repo, "engine/src/storage.rs", "pub struct Store;\n")
        _write(
            cls.repo,
            "crypto/Cargo.toml",
            """
            [package]
            name = "crypto"
            version = "0.1.0"
            """,
        )
        _write(cls.repo, "crypto/src/lib.rs", "pub fn digest() {}\n")
        # Go modules "gateway" depends on "telemetry".
        _write(
            cls.repo,
            "gateway/go.mod",
            """
            module example.com/demo/gateway
            go 1.22
            """,
        )
        _write(
            cls.repo,
            "gateway/main.go",
            '''
            package main

            import (
                "fmt"
                "example.com/demo/telemetry"
            )

            func main() { fmt.Println(telemetry.Ping()) }
            ''',
        )
        _write(
            cls.repo,
            "telemetry/go.mod",
            """
            module example.com/demo/telemetry
            go 1.22
            """,
        )
        _write(
            cls.repo,
            "telemetry/telemetry.go",
            'package telemetry\nfunc Ping() string { return "pong" }\n',
        )
        # Ignored directory contents must not be scanned.
        _write(
            cls.repo,
            "node_modules/ignored/index.js",
            "import x from 'crypto'; // @arch-store-write ignored_store\n",
        )
        _write(
            cls.repo,
            "dist/ignored.js",
            "require('/should/not/appear');\n",
        )

        # Kubernetes manifests: Deployment + StatefulSet with digests.
        _write(
            cls.k8s,
            "app.yaml",
            f'''
            apiVersion: v1
            kind: Namespace
            metadata:
              name: production
            ---
            apiVersion: v1
            kind: Namespace
            metadata:
              name: staging
            ---
            apiVersion: apps/v1
            kind: Deployment
            metadata:
              name: orders
              namespace: production
              labels:
                app: orders
            spec:
              replicas: 3
              selector:
                matchLabels:
                  app: orders
              template:
                metadata:
                  labels:
                    app: orders
                spec:
                  nodeSelector:
                    topology.kubernetes.io/zone: zone-a
                  containers:
                    - name: orders
                      image: ghcr.io/acme/orders:2.1.0@{DIGEST_ORDERS}
                      ports:
                        - containerPort: 8080
            ---
            apiVersion: apps/v1
            kind: StatefulSet
            metadata:
              name: ledger-db
              namespace: production
              labels:
                app: ledger-db
            spec:
              serviceName: ledger-db
              replicas: 2
              selector:
                matchLabels:
                  app: ledger-db
              template:
                metadata:
                  labels:
                    app: ledger-db
                spec:
                  containers:
                    - name: ledger-db
                      image: ghcr.io/acme/ledger-db:v4.0.2@{DIGEST_LEDGER}
            ---
            apiVersion: v1
            kind: Service
            metadata:
              name: orders
              namespace: production
            spec:
              selector:
                app: orders
              ports:
                - port: 80
                  targetPort: 8080
            ---
            apiVersion: networking.k8s.io/v1
            kind: NetworkPolicy
            metadata:
              name: orders-ingress
              namespace: production
            spec:
              podSelector:
                matchLabels:
                  app: orders
              policyTypes:
                - Ingress
            ''',
        )

        # OpenAPI 3.0 JSON spec.
        _write(
            cls.specs,
            "orders-api.json",
            json.dumps(
                {
                    "openapi": "3.0.3",
                    "info": {"title": "Orders API", "version": "2.4.1"},
                    "x-component": "orders-api",
                    "paths": {},
                },
                indent=2,
            ),
        )

    def test_extract_code_exact(self) -> None:
        self.assertEqual(
            extract_code(self.repo),
            {
                "modules": [
                    {"id": "billing"},
                    {"id": "crypto"},
                    {"id": "engine"},
                    {"id": "frontend-kit"},
                    {"id": "gateway"},
                    {"id": "orders"},
                    {"id": "telemetry"},
                    {"id": "web"},
                ],
                "moduleDependencies": [
                    {"source": "engine", "target": "crypto"},
                    {"source": "gateway", "target": "telemetry"},
                    {"source": "orders", "target": "billing"},
                    {"source": "web", "target": "frontend-kit"},
                ],
                "stores": [
                    {"id": "accounts"},
                    {"id": "audit_log"},
                    {"id": "browser_cache"},
                    {"id": "invoices"},
                    {"id": "ledger_db"},
                    {"id": "orders"},
                    {"id": "sessions"},
                    {"id": "web_cache"},
                ],
                "reads": [
                    {"reader": "billing-service", "store": "invoices"},
                    {"reader": "billing-service", "store": "ledger_db"},
                    {"reader": "orders-api", "store": "orders"},
                    {"reader": "web-ui", "store": "browser_cache"},
                    {"reader": "web-ui", "store": "web_cache"},
                ],
                "writes": [
                    {"writer": "billing-service", "store": "accounts"},
                    {"writer": "billing-service", "store": "ledger_db"},
                    {"writer": "billing-service", "store": "sessions"},
                    {"writer": "orders-api", "store": "audit_log"},
                ],
                "components": ["billing-service", "orders-api", "web-ui"],
                "ports": [
                    {
                        "id": "orders.api.prov",
                        "owner": "orders-api",
                        "direction": "provided",
                    },
                    {
                        "id": "orders.db.req",
                        "owner": "orders-api",
                        "direction": "required",
                    },
                    {
                        "id": "web.orders.req",
                        "owner": "web-ui",
                        "direction": "required",
                    },
                ],
            },
        )

    def test_extract_k8s_exact(self) -> None:
        arch, observations = extract_k8s([self.k8s], AS_OF)
        self.assertEqual(
            arch,
            {
                "components": ["ledger-db", "orders"],
                "deploymentUnits": ["ledger-db", "orders"],
                "placements": [
                    {"component": "ledger-db", "unit": "ledger-db"},
                    {"component": "orders", "unit": "orders"},
                ],
                "environments": [
                    {"id": "production", "kind": "production"},
                    {"id": "staging", "kind": "staging"},
                ],
                "environmentUnits": [
                    {"unit": "ledger-db", "environment": "production"},
                    {"unit": "orders", "environment": "production"},
                ],
                "failureDomains": [{"id": "zone-a", "kind": "zone"}],
                "unitDomains": [{"unit": "orders", "domain": "zone-a"}],
                "replicaPolicies": [
                    {"component": "ledger-db", "minReplicas": 2},
                    {"component": "orders", "minReplicas": 3},
                ],
                "componentArtifacts": [
                    {
                        "component": "ledger-db",
                        "version": 4,
                        "digest": DIGEST_LEDGER,
                    },
                    {
                        "component": "orders",
                        "version": 2,
                        "digest": DIGEST_ORDERS,
                    },
                ],
            },
        )
        self.assertEqual(
            observations,
            [
                {
                    "component": "ledger-db",
                    "unit": "ledger-db",
                    "artifactVersion": 4,
                    "environment": "production",
                    "digest": DIGEST_LEDGER,
                    "source": "k8s-extractor",
                    "collectedAt": AS_OF,
                },
                {
                    "component": "orders",
                    "unit": "orders",
                    "artifactVersion": 2,
                    "environment": "production",
                    "digest": DIGEST_ORDERS,
                    "source": "k8s-extractor",
                    "collectedAt": AS_OF,
                },
            ],
        )

    def test_extract_openapi_exact(self) -> None:
        self.assertEqual(
            extract_openapi([self.specs]),
            {
                "ports": [
                    {
                        "id": "orders-api.prov",
                        "owner": "orders-api",
                        "direction": "provided",
                    }
                ],
                "portContracts": [
                    {
                        "port": "orders-api.prov",
                        "name": "orders-api",
                        "major": 2,
                        "minor": 4,
                    }
                ],
            },
        )

    def test_extract_openapi_yaml(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            _write(
                tmp,
                "billing.yaml",
                """
                openapi: 3.0.1
                info:
                  title: Billing API
                  version: 1.5.0
                paths: {}
                """,
            )
            self.assertEqual(
                extract_openapi([tmp]),
                {
                    "ports": [
                        {
                            "id": "billing-api.prov",
                            "owner": "billing-api",
                            "direction": "provided",
                        }
                    ],
                    "portContracts": [
                        {
                            "port": "billing-api.prov",
                            "name": "billing-api",
                            "major": 1,
                            "minor": 5,
                        }
                    ],
                },
            )

    def test_extract_all_function_exact(self) -> None:
        architecture, observations = extract_all(
            self.repo, [self.k8s], [self.specs], as_of=AS_OF
        )
        self.assertEqual(
            architecture,
            {
                "modelVersion": 1,
                "asOf": AS_OF,
                "components": [
                    "billing-service",
                    "ledger-db",
                    "orders",
                    "orders-api",
                    "web-ui",
                ],
                "modules": [
                    {"id": "billing"},
                    {"id": "crypto"},
                    {"id": "engine"},
                    {"id": "frontend-kit"},
                    {"id": "gateway"},
                    {"id": "orders"},
                    {"id": "telemetry"},
                    {"id": "web"},
                ],
                "moduleDependencies": [
                    {"source": "engine", "target": "crypto"},
                    {"source": "gateway", "target": "telemetry"},
                    {"source": "orders", "target": "billing"},
                    {"source": "web", "target": "frontend-kit"},
                ],
                "ports": [
                    {
                        "id": "orders-api.prov",
                        "owner": "orders-api",
                        "direction": "provided",
                    },
                    {
                        "id": "orders.api.prov",
                        "owner": "orders-api",
                        "direction": "provided",
                    },
                    {
                        "id": "orders.db.req",
                        "owner": "orders-api",
                        "direction": "required",
                    },
                    {
                        "id": "web.orders.req",
                        "owner": "web-ui",
                        "direction": "required",
                    },
                ],
                "portContracts": [
                    {
                        "port": "orders-api.prov",
                        "name": "orders-api",
                        "major": 2,
                        "minor": 4,
                    }
                ],
                "stores": [
                    {"id": "accounts"},
                    {"id": "audit_log"},
                    {"id": "browser_cache"},
                    {"id": "invoices"},
                    {"id": "ledger_db"},
                    {"id": "orders"},
                    {"id": "sessions"},
                    {"id": "web_cache"},
                ],
                "reads": [
                    {"reader": "billing-service", "store": "invoices"},
                    {"reader": "billing-service", "store": "ledger_db"},
                    {"reader": "orders-api", "store": "orders"},
                    {"reader": "web-ui", "store": "browser_cache"},
                    {"reader": "web-ui", "store": "web_cache"},
                ],
                "writes": [
                    {"writer": "billing-service", "store": "accounts"},
                    {"writer": "billing-service", "store": "ledger_db"},
                    {"writer": "billing-service", "store": "sessions"},
                    {"writer": "orders-api", "store": "audit_log"},
                ],
                "deploymentUnits": ["ledger-db", "orders"],
                "placements": [
                    {"component": "ledger-db", "unit": "ledger-db"},
                    {"component": "orders", "unit": "orders"},
                ],
                "environments": [
                    {"id": "production", "kind": "production"},
                    {"id": "staging", "kind": "staging"},
                ],
                "environmentUnits": [
                    {"unit": "ledger-db", "environment": "production"},
                    {"unit": "orders", "environment": "production"},
                ],
                "failureDomains": [{"id": "zone-a", "kind": "zone"}],
                "unitDomains": [{"unit": "orders", "domain": "zone-a"}],
                "replicaPolicies": [
                    {"component": "ledger-db", "minReplicas": 2},
                    {"component": "orders", "minReplicas": 3},
                ],
                "componentArtifacts": [
                    {
                        "component": "ledger-db",
                        "version": 4,
                        "digest": DIGEST_LEDGER,
                    },
                    {
                        "component": "orders",
                        "version": 2,
                        "digest": DIGEST_ORDERS,
                    },
                ],
            },
        )
        self.assertEqual(len(observations), 2)
        self.assertEqual(
            observations[1],
            {
                "component": "orders",
                "unit": "orders",
                "artifactVersion": 2,
                "environment": "production",
                "digest": DIGEST_ORDERS,
                "source": "k8s-extractor",
                "collectedAt": AS_OF,
            },
        )

    def test_cli_entry_points(self) -> None:
        with tempfile.TemporaryDirectory() as out_dir:
            code_out = os.path.join(out_dir, "code.json")
            subprocess.run(
                [
                    sys.executable,
                    os.path.join(HERE, "extract_code.py"),
                    self.repo,
                    "--out",
                    code_out,
                ],
                check=True,
            )
            with open(code_out, encoding="utf-8") as handle:
                self.assertEqual(json.load(handle), extract_code(self.repo))

            k8s_out = os.path.join(out_dir, "k8s.json")
            k8s_obs_out = os.path.join(out_dir, "k8s-obs.json")
            subprocess.run(
                [
                    sys.executable,
                    os.path.join(HERE, "extract_k8s.py"),
                    self.k8s,
                    "--out",
                    k8s_out,
                    "--observations-out",
                    k8s_obs_out,
                    "--collected-at",
                    str(AS_OF),
                ],
                check=True,
            )
            k8s_expected, obs_expected = extract_k8s([self.k8s], AS_OF)
            with open(k8s_out, encoding="utf-8") as handle:
                self.assertEqual(json.load(handle), k8s_expected)
            with open(k8s_obs_out, encoding="utf-8") as handle:
                self.assertEqual(json.load(handle), obs_expected)

            openapi_out = os.path.join(out_dir, "openapi.json")
            subprocess.run(
                [
                    sys.executable,
                    os.path.join(HERE, "extract_openapi.py"),
                    self.specs,
                    "--out",
                    openapi_out,
                ],
                check=True,
            )
            with open(openapi_out, encoding="utf-8") as handle:
                self.assertEqual(json.load(handle), extract_openapi([self.specs]))

            all_out = os.path.join(out_dir, "extracted.json")
            all_obs_out = os.path.join(out_dir, "observations.json")
            subprocess.run(
                [
                    sys.executable,
                    os.path.join(HERE, "extract_all.py"),
                    "--repo",
                    self.repo,
                    "--k8s",
                    self.k8s,
                    "--openapi",
                    self.specs,
                    "--out",
                    all_out,
                    "--observations-out",
                    all_obs_out,
                    "--as-of",
                    str(AS_OF),
                ],
                check=True,
            )
            arch_expected, obs_expected = extract_all(
                self.repo, [self.k8s], [self.specs], as_of=AS_OF
            )
            with open(all_out, encoding="utf-8") as handle:
                self.assertEqual(json.load(handle), arch_expected)
            with open(all_obs_out, encoding="utf-8") as handle:
                self.assertEqual(json.load(handle), obs_expected)

            # Every top-level key must exist in the Architecture schema.
            schema_path = os.path.join(
                HERE,
                "..",
                "..",
                "architecture-lean",
                "schema",
                "architecture.schema.json",
            )
            if os.path.exists(schema_path):
                with open(schema_path, encoding="utf-8") as handle:
                    schema_keys = set(json.load(handle)["properties"].keys())
                self.assertTrue(set(arch_expected.keys()).issubset(schema_keys))


if __name__ == "__main__":
    unittest.main(verbosity=2)
