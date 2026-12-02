# 文档索引（`docs/`）

本仓文档按**用途**分两栏：**基建 / 工具链**放 [`docs/tooling/`](./tooling/README.md)，**研究与做题**留在本目录。
两者不混放：工具文档只讲「怎么查、怎么跑、怎么验」，研究文档才写数学路线、结论与交接。

- 仓库总览与模块清单：见根目录 [`README.md`](../README.md)。
- 第三方归属与许可证：见 [`ATTRIBUTION.md`](../ATTRIBUTION.md)。

## 一、基建 / 工具链（→ [`docs/tooling/`](./tooling/README.md)）

| 文档 | 内容 |
| :--- | :--- |
| [`tooling/README.md`](./tooling/README.md) | **基建总览**：工具目录、脚本清单、验收命令（`main_guard` / `check_tool_catalog` / `plan_fragments`）与复验流程。建议从这一篇进入。 |
| [`tooling/AGENT_TOOL_WORKFLOWS.md`](./tooling/AGENT_TOOL_WORKFLOWS.md) | Agent 工具入口：按任务类型给出调用顺序与交接字段。 |
| [`tooling/TOOLKIT_GUIDE.md`](./tooling/TOOLKIT_GUIDE.md) | 6 大研究场景的工具选型决策树、实操手册与避坑清单。 |
| [`tooling/COMMUNITY_TOOLS_CATALOG.md`](./tooling/COMMUNITY_TOOLS_CATALOG.md) | 上游与社区工具分类总目录（只做导航索引，不拷贝第三方源码）。 |
| [`tooling/WINDOWS_WORKFLOW.md`](./tooling/WINDOWS_WORKFLOW.md) | Windows / PowerShell 本地工作流：代理断流、工作区复用、提交前检查。 |
| [`tool_catalog.json`](./tool_catalog.json) | 离线工具目录（`schema_version: 1`），机器可读的单一事实源；由 `scripts/tool_catalog.py` 查询。 |

## 二、研究 / 做题（本目录）

| 文档 | 内容 |
| :--- | :--- |
| [`AGENT_RESEARCH_GUIDE.md`](./AGENT_RESEARCH_GUIDE.md) | 哥德巴赫研究台 Agent 攻坚指南：八台选题、工具、证明复核与协作交接。 |
| [`GRH_EXPLICIT_BOUNDS.md`](./GRH_EXPLICIT_BOUNDS.md) | RH/GRH 显式界入口（`New.Main`）、组装链、常数窗口与 Stage-2 内核预算。 |
| [`LINNIK_GRH_ROADMAP.md`](./LINNIK_GRH_ROADMAP.md) | Linnik / GRH 选题路线、高分目标冲刺榜与硬障碍排雷。 |
| [`MASTER_TECHNIQUES_HANDBOOK.md`](./MASTER_TECHNIQUES_HANDBOOK.md) | 主干高分证明的 Lean 4 技法精读（第 1–4 期）与 `comm_deps ≤ 16` 速查表。 |
| [`MERTENS_PEER_LEARNING.md`](./MERTENS_PEER_LEARNING.md) | Mertens 相关同行方案、Abel 求和与显式常数笔记。 |
| [`MIDSEG_EXTENSION_NOTES.md`](./MIDSEG_EXTENSION_NOTES.md) | Chebyshev 函数中段延拓的计算与形式化笔记。 |
| [`SESSION_HANDOFF_2026-12-01.md`](./SESSION_HANDOFF_2026-12-01.md) | 会话交接：参数、数值证书与可复现顺序。 |
| [`TASK_VERDICT_CHECKLIST.md`](./TASK_VERDICT_CHECKLIST.md) | 声明冻结、验真与任务裁决检查表。 |
| [`TWISTED_PRIME_SUMS.md`](./TWISTED_PRIME_SUMS.md) | GRH 扭曲素数和的声明、调用范例与适用条件（配套 [`tool_catalog.json`](./tool_catalog.json) 与 [`twisted_prime_sums_api.json`](./twisted_prime_sums_api.json)）。 |
| [`MAJOR_ARCS_GRH.md`](./MAJOR_ARCS_GRH.md) | GRH 主弧积分工具说明：任意有界权、二元主项与已知局限。 |
| [`attempts/`](./attempts/README.md) | 平台任务尝试记录：命题原文、已有弹药、尝试路径与定量负结果。 |
| [`discussions/`](./discussions/) | 讨论草稿（A/B/C 方案，供公开讨论与 RFC 引用）。 |

## 三、维护规则

1. **新增基建文档**放 `docs/tooling/`，并在 [`tool_catalog.json`](./tool_catalog.json) 登记 `kind: "document"` 条目；新增研究文档留在本目录。
2. **移动任何被目录索引的文件**时，同步更新 `tool_catalog.json` 的 `path` / `references` 与全仓引用，再跑：
   ```bash
   python .github/scripts/main_guard.py
   python scripts/check_tool_catalog.py
   python -m unittest discover -s tests
   ```
3. 旧路径不留残链（含 `README.md`、`ATTRIBUTION.md`、`research_handoff/`、`skills/`、`scripts/` 中的引用）。
