"""Black-box tests for scripts/check_readme_counts.py (stdlib unittest, offline).

Every test builds a synthetic repository in a temporary directory and runs the
checker as a subprocess with ``--root``, so nothing depends on the real checkout's
``lean/`` state or on the real documentation counts.
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "check_readme_counts.py"

README = """\
# fixture toolkit

### 本仓 2 个纯 Mathlib 模块功能分组（全量 `verify.py` 3/3 通过，2/2 `local_check_proof` 洁净）

### A. 纯 Mathlib Lean 4.36.0 数学模块（2 大模块，0 `sorry`）

- 提供 **3 个端到端可编译调用示例**（覆盖全部 2 个纯 Mathlib 模块）。
- `verify.py` 自动编译全部 **3 个 Lean 模块**至临时目录，并对 **3 条公开声明**执行审计。

| 脚本 | 说明 |
| --- | --- |
| `to_delivery_fragment.py` | 生成无头片段并可选调用上游 `local_check_proof` 复检（2/2 全过）。 |

> `verify.py` 顺序编译全部 3 个 `import Mathlib` 模块。

使用转换脚本（目前 **2 / 2 全部纯 Mathlib 模块实测通过**）：

# 导出全部 2 个无头交付片段并用上游 local_check_proof 逐一复检：
"""

ATTRIBUTION = """\
| `lean/Examples.lean` | 原创调用示例 | 独立编写的 3 个端到端调用示例，演示全部 2 个纯 Mathlib 模块的直接调用。 |
| `verify.py` | 原创一键复验脚本 | 将全部 3 个 Lean 模块编译至临时目录，并对 3 条公开声明执行 `#print axioms` 核验。 |
"""

CATALOG = """\
为方便社区复用，本仓已将工具重构进三个纯 Mathlib 模块（**0 社区依赖，全部通过 `verify.py` 3/3 三公理审计与 `to_delivery_fragment.py` 2/2 `local_check_proof` 守卫**）：

| `to_delivery_fragment.py`（2/2 模块过上游 `local_check_proof`）、`verify.py`（3/3 三公理审计） |
| 优先直接用本仓纯 Mathlib 模块（0 外部依赖，2/2 过 `local_check_proof`） |
"""

GUIDE = """\
F1["提交前质检: to_delivery_fragment.py (2/2)<br/>大仓瘦身"]

使用 `to_delivery_fragment.py` 剥离文件头（全部 2/2 模块实测通过 `local_check_proof`）。

```bash
# 1. 一键复验本仓全部纯 Mathlib 定理与示例（2 模块、3 条声明，严格标准三公理）
# 1b. 生成无头片段并校验 local_check_proof（2/2 全过）
```
"""

EXAMPLES_LEAN = """\
/- Fixture examples. -/

/-- Example 1: named without a `Demo` suffix, like `fareyUnitIntegralOrderThree`. -/
theorem alphaExample : True := trivial

/-- Example 2: a regular demo. -/
theorem betaDemo : True := trivial

/-- Example 3: another demo. -/
theorem gammaDemo : True := trivial
"""

VERIFY_PY = """\
#!/usr/bin/env python3
AUDIT_DECLS = [
    "GoldbachCircleToolkit.alpha",
    "GoldbachCircleToolkit.beta",
    "GoldbachCircleToolkit.gamma",
]
"""


def build_fixture(base: Path) -> Path:
    """Materialise a minimal synthetic repository under ``base`` and return it."""
    (base / "lean" / "GoldbachCircleToolkit").mkdir(parents=True)
    (base / "docs" / "tooling").mkdir(parents=True)
    (base / "lean" / "GoldbachCircleToolkit" / "Alpha.lean").write_text("\n", newline="\n", encoding="utf-8")
    (base / "lean" / "GoldbachCircleToolkit" / "Beta.lean").write_text("\n", newline="\n", encoding="utf-8")
    (base / "lean" / "Examples.lean").write_text(EXAMPLES_LEAN, newline="\n", encoding="utf-8")
    (base / "verify.py").write_text(VERIFY_PY, newline="\n", encoding="utf-8")
    (base / "README.md").write_text(README, newline="\n", encoding="utf-8")
    (base / "ATTRIBUTION.md").write_text(ATTRIBUTION, newline="\n", encoding="utf-8")
    (base / "docs" / "tooling" / "COMMUNITY_TOOLS_CATALOG.md").write_text(CATALOG, newline="\n", encoding="utf-8")
    (base / "docs" / "tooling" / "TOOLKIT_GUIDE.md").write_text(GUIDE, newline="\n", encoding="utf-8")
    return base


class CheckReadmeCountsTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.root = build_fixture(Path(self._tmp.name))

    def run_checker(self, *extra: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(self.root), *extra],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )

    def replace(self, relative: str, old: str, new: str) -> None:
        path = self.root / relative
        text = path.read_text(encoding="utf-8")
        self.assertIn(old, text)
        path.write_text(text.replace(old, new), newline="\n", encoding="utf-8")

    def test_consistent_fixture_exits_zero(self) -> None:
        result = self.run_checker()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("OK:", result.stdout)
        self.assertIn("2 pure-Mathlib modules", result.stdout)
        self.assertIn("3 declarations", result.stdout)
        self.assertIn("3 Lean modules", result.stdout)
        self.assertIn("3 examples", result.stdout)
        self.assertNotIn("未找到", result.stdout)

    def test_wrong_readme_number_exits_one_and_reports_diff(self) -> None:
        self.replace("README.md", "3 个端到端可编译调用示例", "99 个端到端可编译调用示例")
        result = self.run_checker()
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("README.md", result.stdout)
        self.assertIn("expected 3 (derived), found 99", result.stdout)
        self.assertIn("FAIL:", result.stderr)

    def test_missing_sentence_is_reported_not_skipped(self) -> None:
        self.replace("README.md", "（覆盖全部 2 个纯 Mathlib 模块）", "")
        result = self.run_checker()
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("README.md", result.stdout)
        self.assertIn("未找到", result.stdout)
        self.assertIn("覆盖全部纯 Mathlib 模块数", result.stdout)

    def test_missing_document_file_is_reported(self) -> None:
        (self.root / "ATTRIBUTION.md").unlink()
        result = self.run_checker()
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ATTRIBUTION.md: 未找到「文件不存在」", result.stdout)

    def test_json_report_matches_derived_truth(self) -> None:
        result = self.run_checker("--json")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        payload = json.loads(result.stdout)
        self.assertTrue(payload["ok"])
        self.assertEqual(
            payload["derived"],
            {
                "pure_mathlib_modules": 2,
                "declarations": 3,
                "lean_modules": 3,
                "examples": 3,
            },
        )
        self.assertFalse(payload["mismatches"])
        self.assertFalse(payload["missing"])
        # One non-Demo example is counted via its `/-- Example` doc comment.
        self.assertEqual(payload["details"]["demo_suffixed_examples"], 2)
        self.assertEqual(len(payload["checks"]), 26)

    def test_broken_verify_py_is_a_derivation_error(self) -> None:
        (self.root / "verify.py").write_text("AUDIT_DECLS = 'not a list'\n", newline="\n", encoding="utf-8")
        result = self.run_checker()
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("AUDIT_DECLS", result.stderr)


if __name__ == "__main__":
    unittest.main()
