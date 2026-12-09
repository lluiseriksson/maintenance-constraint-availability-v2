"""
AST Zero-Float Audit for ARR-2025-4MV7NKFB2G9KXV82 v2.

Enforces strictly zero floating-point literals, complex literals, float() casts,
or floating-point library imports (numpy, scipy, math) across src/ and tests/.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_file(path: Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                violations.append(
                    f"{path}:{node.lineno}: forbidden numeric literal {node.value!r}"
                )
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(
                    f"{path}:{node.lineno}: forbidden call {node.func.id}()"
                )
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {
                "evalf",
                "n",
            }:
                violations.append(
                    f"{path}:{node.lineno}: forbidden numeric evaluation .{node.func.attr}()"
                )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(
                        f"{path}:{node.lineno}: forbidden import '{alias.name}'"
                    )
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(
                    f"{path}:{node.lineno}: forbidden import from '{node.module}'"
                )

    return violations


def run_audit(repo_root: Path | None = None) -> tuple[int, list[str]]:
    if repo_root is None:
        repo_root = Path(__file__).resolve().parent.parent
    files: list[Path] = []
    for sub in ("src", "tests"):
        sub_dir = repo_root / sub
        if sub_dir.exists():
            files.extend(sorted(sub_dir.rglob("*.py")))

    all_violations: list[str] = []
    for path in files:
        all_violations.extend(audit_file(path))
    return len(files), all_violations


def main() -> int:
    count, violations = run_audit()
    if violations:
        print(f"AST ZERO-FLOAT AUDIT FAILED ({len(violations)} violation(s) across {count} files):")
        for item in violations:
            print(f"  - {item}")
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASSED: 0 float literals/casts/imports across {count} Python files.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
