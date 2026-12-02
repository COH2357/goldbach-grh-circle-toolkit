# 工具与基建文档（`docs/tooling/`）

本目录只放**基建 / 工具链**文档：怎么查工具、怎么跑脚本、怎么在提交前复验。
数学研究、路线图、会话交接与尝试记录留在上一级 [`docs/`](../README.md)，两栏互不混放。

## 1. 文档目录

| 文档 | 内容 |
| :--- | :--- |
| [`AGENT_TOOL_WORKFLOWS.md`](./AGENT_TOOL_WORKFLOWS.md) | Agent 工具入口：按任务类型（选题 / 找定理 / 数值探索 / 分层迭代 / 单文件交付 / 复验）给出调用顺序与交接字段。 |
| [`TOOLKIT_GUIDE.md`](./TOOLKIT_GUIDE.md) | 场景化工具实战引导：6 大场景的选型决策树、一键复验命令与高频踩坑清单。 |
| [`COMMUNITY_TOOLS_CATALOG.md`](./COMMUNITY_TOOLS_CATALOG.md) | 上游与社区工具分类总目录（只做导航索引与互补选型对照，不拷贝第三方源码；归属见 [`ATTRIBUTION.md`](../../ATTRIBUTION.md)）。 |
| [`WINDOWS_WORKFLOW.md`](./WINDOWS_WORKFLOW.md) | Windows + PowerShell 本地工作流：代理 / HTTP2 断流、工作区复用、提交前两道本地检查。 |

## 2. 工具目录（单一事实源）

[`docs/tool_catalog.json`](../tool_catalog.json) 是离线工具目录，`schema_version: 1`，`entries[]` 覆盖 `kind=lean|cli|experiment|document`。
JSON 本身留在 `docs/` 根，不进本目录：脚本、CI 与其他文档都按这个固定路径读取，只有其中 `document` 条目的 `path` 字段随文档位置更新。

```bash
# 按类别 / 阶段 / id / 关键词查询，stdout 是 JSON 数组，空数组表示零匹配
python scripts/tool_catalog.py --kind lean --stage residue
python scripts/tool_catalog.py --query qFiber_energy_identity
python scripts/tool_catalog.py --id verify_full_mathlib
```

Lean 条目另有 `import` / `imports` 字段；把模块路径去掉 `lean/` 与扩展名、斜杠换点即得 Lean import。

## 3. 脚本

| 脚本 | 作用 |
| :--- | :--- |
| [`scripts/tool_catalog.py`](../../scripts/tool_catalog.py) | 查询 `docs/tool_catalog.json`，只读离线。 |
| [`scripts/plan_fragments.py`](../../scripts/plan_fragments.py) | 从目录的 `imports` 边规划交付片段的导出顺序（依赖在前，共享祖先只出现一次）。 |
| [`scripts/build-agent-atlas.py`](../../scripts/build-agent-atlas.py) | 联网生成公开题库与讨论索引（`--discussions` 需 `gh`）。 |
| [`scripts/scan_open_gaps.py`](../../scripts/scan_open_gaps.py) | 扫描本地 checkout 的开放 gap，并计算社区模块传递依赖闭包。 |
| [`scripts/to_delivery_fragment.py`](../../scripts/to_delivery_fragment.py) | 剥离文件头与 `import GoldbachCircleToolkit.*`，导出可抄录的交付片段。 |
| [`scripts/assemble_module.py`](../../scripts/assemble_module.py) | 按依赖顺序把多个分层模块合并成严格 LF 单文件。 |
| [`scripts/build_grh_stub.py`](../../scripts/build_grh_stub.py) | 生成轻量 GRH 本地迭代桩（**只用于本地加速，绝不提交**）。 |
| [`scripts/compile_fast.py`](../../scripts/compile_fast.py) | 复用 `LEAN_PATH` 与分层 `.olean` 的秒级增量检查。 |
| [`scripts/verify_full_mathlib.py`](../../scripts/verify_full_mathlib.py) | 模拟 CI 全量 `import Mathlib`，校验 LF 行尾并审计 `#print axioms`。 |
| [`scripts/check_guards.py`](../../scripts/check_guards.py) | 串联上游 `local_check_proof`、`outside-guard.mjs imports/closure`（`comm_deps ≤ 16`）。 |
| [`scripts/desk_radar.py`](../../scripts/desk_radar.py) | 研究台释放雷达（轮询公开 API，写本地日志）。 |
| [`scripts/lean_project.py`](../../scripts/lean_project.py) | 上游 CLI 共用的 Lean 环境引导（供其他脚本 import，不是独立 CLI）。 |
| [`verify.py`](../../verify.py) | 一键复验本工具包全部纯 Mathlib 模块与示例。 |

## 4. 验收命令

在仓库根执行，全部应退出码 0：

```bash
# 静态安全 / 完整性守卫（CI 唯一强制项，见 .github/workflows/main-guard.yml）
python .github/scripts/main_guard.py

# 工具目录一致性：条目 path/references 必须真实存在、lean 条目的 import 必须与源码一致
python scripts/check_tool_catalog.py

# 交付片段导出顺序可规划（示例）
python scripts/plan_fragments.py --module FejerSamplingKit

# 目录 CLI 与规划器的单元测试
python -m unittest discover -s tests
```

`main_guard.py` 覆盖：禁用文件 / 扩展名、大文件、`.lean/.py/.sh/.yml/.yaml` 严格 LF、密钥模式、Python 语法、JSON 合法性、受信 Lean 路径的 `sorry`/`axiom`/`native_decide` 扫描、workflow 的 SHA pin 与 `pull_request_target`。
`check_tool_catalog.py` 只读 JSON 与仓库文件，不 import、不运行任何被索引的工具。

## 5. 复验流程（改动本仓后）

1. **改文档位置或新增文档**：同步更新 [`docs/tool_catalog.json`](../tool_catalog.json) 里该条目的 `path`（以及任何 `references`），再跑 `python scripts/check_tool_catalog.py`。
2. **改链接**：`python .github/scripts/main_guard.py` 不校验链接，需自己确认相对路径可解析；旧路径不得留残链。
3. **改脚本 / 目录结构**：`python -m unittest discover -s tests` 全绿。
4. **改 Lean 模块**：`python verify.py --project "$REPO/lean"`（本仓）或 `scripts/verify_full_mathlib.py`（对接上游交付）。
5. **提交前**：以上四项 + `git diff --stat upstream/main...HEAD` 自查，确认没有误带桩文件或缓存。

## 6. 与别处的分工

- 选题、路线图、显式界、交接与裁决：见 [`docs/` 研究侧索引](../README.md)。
- 第三方归属与许可证：见根目录 [`ATTRIBUTION.md`](../../ATTRIBUTION.md)。
- 平台侧规则（`local_check_proof`、守卫、内核预算）以上游 `goldbach-proofs` 实现为准，本目录只记录本仓的对接方式。
