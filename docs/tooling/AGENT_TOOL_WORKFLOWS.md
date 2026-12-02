# Agent 工具入口

从仓库根运行。目录查询只读，可离线运行。stdout 是 JSON 数组，空数组表示零匹配。调度器也可直接读 [tool_catalog.json](../tool_catalog.json) 的 `entries`。路径相对仓库根，`id` 精确匹配，`stage` 和 `kind` 可以组合。

```bash
python scripts/tool_catalog.py --kind lean --stage residue
python scripts/tool_catalog.py --query qFiber_energy_identity
python scripts/tool_catalog.py --id verify_full_mathlib
```

| 当前任务 | 读取或调用 | 交给下一位 Agent |
|---|---|---|
| 选题与查重 | [八台指南](../AGENT_RESEARCH_GUIDE.md)、[社区目录](COMMUNITY_TOOLS_CATALOG.md)、`scan_open_gaps`（本地；自动探测 `gaps.json` 与 `research/gaps.json`，可用 `--gaps` 覆盖）或 `build-agent-atlas`（联网） | 上游 commit、题号、冻结声明、直接依赖 |
| 找可导入的定理 | 按主题筛选 `kind=lean`。把模块路径去掉 `lean/` 和扩展名，再将斜杠换成点，得到 Lean import。打开源码核对 namespace、参数、假设及直接 imports | import、完整声明名和适用条件。扭曲素数和另有[专用 API](../twisted_prime_sums_api.json) |
| 数值探索 | 在 `kind=experiment` 下选模型，按[会话交接](../SESSION_HANDOFF_2026-12-01.md)核对参数与输入文件 | 运行参数、日志、证书或数值观察，以及仍需形式化的命题 |
| 分层迭代 | `build_grh_stub` → `compile_fast`。可用 `--olean-out` 生成中间对象，用 `--` 传递 Lean 参数 | 源文件、依赖顺序、工具链版本和缓存对应的 checkout |
| 单文件交付 | 对纯 Mathlib 模块先用 `plan_fragments` 取依赖顺序，再用 `to_delivery_fragment` 导出，并按该顺序用 `assemble_module` 拼接 | LF 单文件、目标声明、归属说明 |
| 复验 | 对组装文件用真实上游环境运行 `verify_full_mathlib`，再用 `check_guards` 检查平台约束；纯 Mathlib 工具库整体复验用 `verify` | commit、目标全名、公理清单、命令与退出码。见[裁决清单](../TASK_VERDICT_CHECKLIST.md) |

`argv` 是从仓库根启动的参数模板。把 `UPSTREAM` 换成已准备的上游 checkout，把样例文件名和定理名换成实际输入。缓存路径应绑定到对应 checkout 与工具链。对纯 Mathlib 目标运行单文件审计时传入 `--allowed-axioms propext,Classical.choice,Quot.sound`。

## 模块名 → 依赖顺序 → 片段导出/组装（可执行示例）

`plan_fragments` 输出的 JSON 数组就是片段顺序：**数组第一项作 `--base`，其后各项按原顺序作 `--layers`**。先把每个模块导出到同一个输出目录，再组装成目标文件：

```bash
# 1) 查一个纯 Mathlib 模块的依赖顺序（依赖在前、目标最后；共享祖先只出现一次）
python scripts/plan_fragments.py --module FejerSamplingKit
# => ["FareySobolevKit", "FejerSamplingKit"]

# 2) 按数组顺序逐个导出无头交付片段，输出目录固定为仓库根的 work/fragments
python scripts/to_delivery_fragment.py --module FareySobolevKit --out work/fragments
python scripts/to_delivery_fragment.py --module FejerSamplingKit --out work/fragments

# 3) 第一项作 --base，其余按数组顺序作 --layers，组装为 work/Final.lean
python scripts/assemble_module.py \
  --base work/fragments/FareySobolevKit.lean \
  --layers work/fragments/FejerSamplingKit.lean \
  --out work/Final.lean
```

数组里只会有本仓纯 Mathlib 模块：依赖外部社区模块的目标（如 `TwistedPrimeSumGRH`）会被 `plan_fragments` 明确拒绝并返回非零；这类目标需要走上游 checkout 的整文件交付流程，不能导出为独立片段。


[实战手册](TOOLKIT_GUIDE.md)按数学场景选工具，[技法手册](../MASTER_TECHNIQUES_HANDBOOK.md)按证明步骤找引理。[讨论草稿](../discussions/)和[研究报告](../../research_handoff/reports/)记录研究路线与计算依据。复用时以对应 Lean 声明和调用方环境中的核验结果为准。
