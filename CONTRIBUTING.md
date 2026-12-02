# 贡献指南 / Contributing

本仓是 `goldbach-grh-circle-toolkit`：一批**纯 Mathlib 的 Lean 4 圆法 / 解析数论工具模块**，外加一套**离线验证与交付脚本**。下面写清哪些东西该进这里、怎么验证、以及一次 PR 需要满足什么才会被合入。

如果你是 agent，请先读完第 3 节（验证矩阵）和第 6 节（静态守卫）——这两节决定了你的改动能不能进 `main`。

---

## 0. 这个仓库是什么、不是什么

| 是 | 不是 |
| :--- | :--- |
| 纯 Mathlib 的 Lean 4 工具模块（`lean/GoldbachCircleToolkit/`）：Farey/Sobolev、Fejér 采样、Vinogradov、Kloosterman、Weyl–Hua、Selberg 筛、显式 Chebyshev/Mertens 等 | **题目仓库**。不在这里领题、刷分、交 `goldbach-proofs` 的单个任务解 |
| GRH / Linnik 相关的工具与桥接模块（依赖上游闭包的放在 `lean/TwistedPrimeSumGRH/`） | 未验收 / 开放任务的证明草稿。草稿属于 `docs/attempts/` 或对方仓库 |
| 离线验证脚本（`verify.py`、`scripts/`）：编译、LF 检查、`#print axioms` 审计、交付片段导出 | 运行时服务、CI 之外的后台任务。仓里没有 daemon，脚本都是一次性命令 |
| 工具目录（`docs/tool_catalog.json`）与面向 agent 的导航文档 | 第三方源码镜像。**不要**把别人的 `.lean` 整文件拷进来（见第 7 节） |

一句话判据：**「这段东西离开具体题目也成立吗？」** 成立 → 可以进 `lean/`；只对某道题成立 → 放 `docs/attempts/` 或留在上游仓库。

---

## 1. 目录结构速查

| 路径 | 放什么 | 能不能改 |
| :--- | :--- | :--- |
| `lean/GoldbachCircleToolkit/*.lean` | 纯 Mathlib 工具模块（受静态守卫 + 公理审计约束） | 可以，但见第 4 节同步清单 |
| `lean/TwistedPrimeSumGRH/*.lean` | 依赖上游 GRH 闭包的模块 | 可以，同样受守卫约束 |
| `lean/Examples.lean` | 全部模块的端到端调用示例（`theorem xxxDemo`） | 可以，新增模块必须加 |
| `verify.py` | 一键复验：编译 + LF + `#print axioms` | 谨慎，改动会影响所有人的复验基线 |
| `scripts/` | 离线工程脚本（目录查询、片段导出、增量编译…） | 可以，但必须带测试 |
| `tests/` | 上述脚本的黑盒测试（stdlib `unittest`） | 可以，新增脚本必须加 |
| `docs/tool_catalog.json` | agent 工具目录（`schema_version: 1`） | 可以，新增模块/脚本要加条目 |
| `docs/attempts/` | 平台任务的尝试记录与可编译归约接口 | 可以，属于「非验收」内容 |
| `docs/*.md` | 导航、技法手册、路线图、踩坑笔记 | 可以 |
| `research_handoff/` | 跨机器交接包与研究脚本 | 可以 |
| `.github/scripts/main_guard.py` | 静态安全 / 完整性守卫 | **不要为了让自己过而放宽它** |
| `ATTRIBUTION.md` / `LICENSE` / `SECURITY.md` | 归属、许可、安全政策 | 见第 7、12 节 |

---

## 2. 环境准备

### 2.1 Python

只需要 Python 3（**仅标准库，无第三方依赖**）。`docs/tool_catalog.json` 对脚本的运行环境声明是 `Python 3.10+`。

```bash
python --version      # Windows / 某些发行版是 python3
```

### 2.2 Lean 4.36.0 + 锁定的 Mathlib

本仓**自身不带** `lean-toolchain` 和 `lakefile`：它只放模块源码，编译要挂到一个已构建的 Lean 项目上（通常是 `goldbach-proofs` checkout 的 `lean/` 目录，里面有 `lean-toolchain` 和 `.lake/`）。

在这个项目目录里：

```bash
# 1) 版本必须正好是 4.36.0（输出形如 "Lean (version 4.36.0, ...)"）
lake env lean --version

# 2) 拉取与当前 lean-toolchain 配套的 Mathlib 预编译缓存（不是重新编译 Mathlib）
lake exe cache get
```

> **不要跑 `lake update`。** 它会把 Mathlib 锁版本顶到最新，本仓的编译基线、`#print axioms` 审计结果和别人的复验记录会一起失效。依赖版本由 `lean-toolchain` / `lake-manifest.json` 锁定——需要升级时单独开一个 `chore(deps):` PR 并说明为什么。

内存提示：`verify.py` 顺序编译 `import Mathlib` 的模块，单模块峰值 RSS 约 6–7 GB；总内存 < 12 GiB 的机器请保持顺序编译，不要并发起多个 `lean` 进程。

---

## 3. 验证矩阵

在**仓库根**执行。前三条是每个 PR 的最低要求；后两条取决于你改了什么。

| 命令 | 检查什么 | 什么时候必须跑 |
| :--- | :--- | :--- |
| `python .github/scripts/main_guard.py` | 静态安全与完整性守卫（第 6 节完整规则） | **每次改动都要**，这是 CI 唯一执行的检查 |
| `python scripts/check_tool_catalog.py` | `docs/tool_catalog.json` 与仓库是否一致：路径存在、`import` = 路径推导出的模块名、`imports` 与源码直接 import 逐项对齐且顺序一致、id 唯一、`argv` 里的 `.py` 与 `path` 相同 | 改了 catalog、加了模块、改了某个模块的 `import` 头 |
| `python -m unittest discover -s tests` | `scripts/` 的黑盒测试（stdlib `unittest`） | **每次改动都要**，末尾应为 `OK` |
| `python verify.py --project <goldbach-proofs>/lean` | 编译全部模块 + 严格 LF 检查 + 对公开声明跑 `#print axioms`（只允许 `propext` / `Classical.choice` / `Quot.sound`） | 改了 `lean/` 下的任何 `.lean`、或改了 `verify.py` 的 `mods` / `AUDIT_DECLS` |
| `python scripts/to_delivery_fragment.py --module <Name> --out <dir>` | 能否剥出可直接抄进上游单文件提交的无头片段（去掉文件头与局部 `import GoldbachCircleToolkit.*`） | 新增模块、或改动会影响 `local_check_proof` 扫描的内容（注释里的整词、`@[...]` 特性等） |

关于 `verify.py` 的几个坑，都实测过：

- **独立克隆里必须传 `--project`。** 不传会走「本仓挂在 `research/grh-circle-toolkit/` 下」的默认路径，直接以退出码 2 报 `ERROR: lean-toolchain not found in <dir>. Pass --project <path/to/lean>.`
- 可选的 `--lake` / `--lean` / `--elan-home` 用来指定可执行文件位置；`--elan-home` 缺省读环境变量 `ELAN_HOME`。
- 想在挂载位置零参数运行，就把本仓放到上游的 `research/grh-circle-toolkit/`。

`to_delivery_fragment.py` 的常用形态：

```bash
# 导出全部纯 Mathlib 模块（模块名单是脚本里的 TOOLKIT_MODULES）
python scripts/to_delivery_fragment.py --all --out ./out/frag

# 只导出一个，并顺带用上游 local_check_proof 复检（要求 --repo 是 goldbach-proofs 根，且含 tools/goldbach.py）
python scripts/to_delivery_fragment.py --module KloostermanDispersionKit --repo <goldbach-proofs> --out ./out/frag
```

没有 `--repo` 时只做片段导出、不跑上游守卫；给了 `--repo` 但目录里没有 `tools/goldbach.py` 会直接报错退出（码 2）。

> 若仓库中存在 `scripts/check_links.py`（Markdown 内链检查），也把它加进必跑项。

按主题查工具目录（只读、离线）：

```bash
python scripts/tool_catalog.py --kind lean --stage residue
python scripts/tool_catalog.py --query qFiber_energy_identity
python scripts/tool_catalog.py --id verify_full_mathlib
```

---

## 4. 新增一个 Lean kit（主要贡献类型）

一个模块不是「加一个 `.lean` 文件」就完事——它要在下面这 7 个位置同时登记（`verify.py` 里就有 3 处），否则下一个 agent 在工具目录里搜不到它，或者复验/交付链路直接漏掉。

### 4.1 同步清单

| # | 位置 | 要加什么 |
| :--- | :--- | :--- |
| 1 | `lean/GoldbachCircleToolkit/<Name>.lean` | 模块本体（多数以 `Kit` 结尾）：纯 Mathlib，0 `sorry`，标准三公理 |
| 2 | `lean/Examples.lean` | 至少一个 `theorem <name>Demo …`，端到端调用新模块的主定理 |
| 3 | `docs/tool_catalog.json` | 一个 `kind: "lean"` 条目（字段见 4.3） |
| 4 | `README.md` | 功能分组表、`### A.` 模块清单、以及散落的模块数 / 声明数 / 示例数 |
| 5 | `verify.py`（3 处） | `mods` 列表加一行；`_AxiomAudit.lean` 的导入块加 `import GoldbachCircleToolkit.<Name>`；`AUDIT_DECLS` 加你要审计的公开声明全名 |
| 6 | `scripts/to_delivery_fragment.py` | `TOOLKIT_MODULES` 加模块名 |
| 7 | `ATTRIBUTION.md` | 第 1 节表格里写明性质（原创 / 精简重构 / 吸收来源）与著作权归属 |

补充：

- **`_AxiomAudit.lean` 的导入块是硬编码的字符串列表**（`verify.py` 里逐行 `import GoldbachCircleToolkit.…` 加 `import Examples`）。漏掉这一处，审计阶段的 `#print axioms` 找不到你的声明，会报 `ERROR: Missing axiom report for …` 并以退出码 3 失败。
- **计数是硬编码字面量。** README 和 `to_delivery_fragment.py` 里写着「20 个模块」这类字面量（`TOOLKIT_MODULES` 列表长度、`--all` 的帮助文本、README 的功能分组标题与复验说明都会用到）。新增一个模块就全部 +1，**必须手工同步**，没有自动同步机制。
- 模块数 / 声明数的权威值分别是 `verify.py` 的 `mods` 列表长度和 `AUDIT_DECLS` 长度；README 必须与它们对齐，不要各写各的。
- 若新模块在 `docs/tooling/COMMUNITY_TOOLS_CATALOG.md` / `docs/tooling/TOOLKIT_GUIDE.md` 里有对应叙事（吸收社区来源时通常有），同步补一行引用链。

### 4.2 模块本体要求

- 文件头放一段块注释：模块做什么、主要定理名、归属与来源（吸收了谁的思路就写作者与原 PR/讨论号）。**注释里出现 `sorry` 之类的词是安全的**——守卫会先剥掉注释和字符串再扫描（见第 6 节）；但这些词出现在代码里会被拦下。
- 只 `import Mathlib`，必要时 `import GoldbachCircleToolkit.<已有>Kit`。**不要** import 上游 `Conjectures.*`——纯 Mathlib 是本仓的卖点之一。
- 公理集必须只有 `propext`、`Classical.choice`、`Quot.sound`。
- 换行一律 LF；文件 < 10 MiB。
- 数学上「已经证了」和「数值上看起来对」是两件事，见第 9 节。

### 4.3 catalog 条目（`kind: "lean"`）

```json
{
  "id": "MyKit",
  "kind": "lean",
  "stage": "sieve-linnik",
  "summary": "一句话说明这个模块解决什么",
  "path": "lean/GoldbachCircleToolkit/MyKit.lean",
  "symbols": ["主定理名", "第二个高频结论"],
  "import": "GoldbachCircleToolkit.MyKit",
  "imports": ["Mathlib"]
}
```

`scripts/check_tool_catalog.py` 会逐条校验：

- `path` 必须是仓库内真实存在的文件（不能 `..`、不能绝对路径）；
- `import` 必须**等于**由 `path` 推导出的模块名（`lean/A/B.lean` → `A.B`）；
- `imports` 必须与该文件顶部的直接 `import` **完全一致且同序**（多写、少写、乱序都会报错）；
- `id` 全局唯一；`kind` 只能是 `lean` / `cli` / `experiment` / `document`；`stage`、`summary` 非空。

`stage` 的现有取值：`assemble`、`discover`、`explicit-bounds`、`harmonic`、`iterate`、`polynomial`、`residue`、`sieve-linnik`、`verify`。检查脚本只要求它非空，但 `tool_catalog.py --stage` 是按这个枚举筛的——自造值会让新条目筛不出来，请复用现有取值。

注意：检查器只保证「写了就一致」，**不保证「该写的都写了」**。漏条目不会让检查失败，但你的模块在 agent 的工具目录里等于不存在。

### 4.4 自检

```bash
python scripts/check_tool_catalog.py
python -m unittest discover -s tests
python .github/scripts/main_guard.py
python verify.py --project <goldbach-proofs>/lean
```

四条全过，再按 4.1 回头核一遍 README 里的数字。PR 描述里贴命令 + 退出码 + 关键输出（例如通过的声明条数、编译耗时、失败项），不要只写「已通过」。

---

## 5. 新增或修改脚本

脚本的规矩比模块更轻，但有三条硬要求：

1. **`tests/` 下必须有黑盒测试。** 只用标准库 `unittest`，文件名 `tests/test_<主题>.py`，这样 `python -m unittest discover -s tests` 能自动发现。测试不要真的去编译 Lean 或联网——现有测试全部是离线、用临时目录构造夹具的。
2. **登记到 `docs/tool_catalog.json`。** `kind` 选 `cli`（有稳定 CLI 入口）或 `experiment`（一次性研究脚本）。这两种都要求 `argv` 是非空字符串数组，且里面那个以 `.py` 结尾的 token 必须**等于** `path`：

   ```json
   {
     "id": "my_tool",
     "kind": "cli",
     "stage": "discover",
     "summary": "一句话说明这个脚本做什么",
     "path": "scripts/my_tool.py",
     "argv": ["python", "scripts/my_tool.py", "--root", "UPSTREAM"],
     "requires": "Python 3.10+",
     "output": "stdout 上的 JSON 数组，退出码 0/1"
   }
   ```

   `argv` 里的 `UPSTREAM` / 文件名 / 定理名是占位符，读者自行替换（见 `docs/tooling/AGENT_TOOL_WORKFLOWS.md`）。
3. **过 `main_guard`。** `.py` 会被 `py_compile` 真编译一遍，密钥模式也会扫——别在脚本里写死 token，也别把测试夹具写成真 key 的形状。

另外：脚本不要偷偷跑网络或写仓库外的路径；需要外部 checkout 的用参数传入，缺参数就报 `ERROR` + 非 0 退出码（`check_guards.py` / `verify_full_mathlib.py` 的 `--repo` 都是必填），不要猜路径。

---

## 6. 静态安全守卫（`main_guard.py`）

CI 只跑这一条：`.github/workflows/main-guard.yml` 在 `pull_request` / `push` 到 `main` 时执行 `python3 .github/scripts/main_guard.py`（`permissions: contents: read`，5 分钟超时）。本地用 `python .github/scripts/main_guard.py` 跑同一条。

它遍历除 `.git/` 外的全部文件，检查：

| 类别 | 具体规则 |
| :--- | :--- |
| 禁用文件名 | `.env`、`.env.local`、`.env.production`、`id_rsa`、`id_ed25519`、`credentials.json` |
| 禁用扩展名 | `.olean`、`.ilean`、`.exe`、`.dll`、`.so`、`.dylib`、`.pem`、`.key`、`.p12`、`.pfx` |
| 文件大小 | 单文件 ≤ 10 MiB |
| LF 换行 | `.lean`、`.py`、`.sh`、`.yml`、`.yaml` 中出现任何 `\r` 即失败 |
| 密钥模式 | GitHub 经典/细粒度 PAT、OAuth token、App token、`sk-` 开头的 API key、`-----BEGIN … PRIVATE KEY-----` |
| Python 语法 | 每个 `.py` 走一遍 `py_compile` |
| JSON | 每个 `.json` 必须能被 `json.loads` |
| Lean 真值 | 在 `lean/GoldbachCircleToolkit/`、`lean/TwistedPrimeSumGRH/`、`lean/Examples.lean` 里，代码中不得出现 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`，也不得用 `@[implemented_by]` / `@[extern]` |
| workflow 加固 | 禁止 `pull_request_target`；`uses:` 引用的 action 必须钉在 40 位 commit SHA（`./` 本地 action 除外） |

两个容易误判的点：

- **注释和字符串是剥掉的。** Lean 检查前会先移除 `--` 行注释、`/- … -/` 块注释（支持嵌套）和字符串字面量，所以文档里写「本模块不含 `sorry`」不会被当成违规；但真代码里出现就会被拦。
- **守卫扫的是工作区里的所有文件，不限 git 跟踪范围**（`.git/` 除外）。临时脚本忘删也可能连带失败——跑之前先看一眼 `git status`。

守卫失败时会把每条问题打成 `[类别] 路径:行号 …`，逐条修，不要靠改守卫绕过。

---

## 7. 归属与许可

- 许可：**Apache-2.0**（`LICENSE`），与上游 `CGandGameEngineLearner/goldbach-proofs` 一致。提交即表示你同意以该协议发布。
- 归属：**每个新增/实质修改的文件都要在 `ATTRIBUTION.md` 第 1 节登记**，写清性质（独立原创 / 精简重构 / 吸收并推广）、关键定理、以及零外部公理。
- 致谢：如果你的想法来自上游 `goldbach-proofs`、`lsernau/grh-lean` 或社区作者的 PR / discussion，必须在 `ATTRIBUTION.md` 第 2 节写原作者 + 原 PR/讨论号。本仓的规矩是**不拷贝第三方整文件**——吸收思路就自己重写并在文件头注明来源。
- 交付片段里**不要写版权/作者注释**：上游 `local_check_proof` 遇到首个非 `import` 行就停止扫描 import，且对 `Lean`、`extern`、`attribute` 等整词敏感。归属信息写进提交说明，`scripts/to_delivery_fragment.py --drop-header` 负责剥掉文件头。
- 保密：不要提交任何尚处于 `open` / `submitted` 状态的任务证明或题面剧透（`ATTRIBUTION.md` 第 4 节）。

---

## 8. 模型与工具声明

用 AI 生成或大幅辅助的内容，**必须在 PR 描述和提交信息里写明生成工具**，格式：

```
生成模型: deepseek v4.1 flash
Harness: deepseek harness 0.2.2-rc5
```

- 提交信息里可以放在 footer：`Model: deepseek v4.1 flash / harness: deepseek harness 0.2.2-rc5`。
- 声明的是**工具**，不是作者：署名与责任仍然归提交者，归属仍按第 7 节处理。
- 同时写清**人工复核到哪一步**（例如「逐条核对 `#print axioms` 输出」/「只核对了文件清单，未逐条读证明」）。含糊的「已 review」没有信息量。
- 换模型/harness 就照实写新的版本号，不要沿用上一条 PR 的模板文字。

---

## 9. 诚实性

这是仓库的硬要求，比代码风格重要：

- **数值证据必须标注性质。** 用 Python 算出来的、用 LP/证书验出来的、用启发式估出来的，分别写成「数值验证」「精确证书」「启发式」，不要混成「已证明」。
- **未验证的结论不许写成已证。** 没跑过的命令不要贴「已通过」；跑挂了就贴报错原文和退出码。
- **负结果也要写。** 「这条路在定量上最多到 `n log n`」比「还在研究中」有用得多，`docs/attempts/` 就是为此存在的。
- **区分假设与无条件。** 依赖 GRH 的结论要写明是「在 GRH 下」，别在摘要里省掉。
- 引用的他人结论给出处（论文 / arXiv / 讨论号），不要转述成自己的。

---

## 10. 代码风格

- **同主题的代码放在同一个文件里。** 一个模块文件通常对应一个数学主题（Farey 剖分 + 短窗包络 → `FareySobolevKit`），不要一个引理一个文件，也不要为了「好看」把耦合的证明拆开。
- Lean：沿用 Mathlib 命名习惯（`snake_case` 引理、`camelCase` 定义/结构），定理顺序按「定义 → 辅助引理 → 主定理」，文件头写模块摘要。
- Python：`from __future__ import annotations`，`pathlib` 处理路径，CLI 用 `argparse` 且 `--help` 要能说清参数；错误走 `stderr` + 非 0 退出码。
- 换行：**一律 LF**（`.gitattributes` 已经设了 `* text=auto eol=lf`，别再手动写 CRLF）。
- 编码：UTF-8，Markdown 里中文与代码混排时，命令放代码块、别放行内斜体。

---

## 11. PR 流程

1. **从最新 `main` 开分支**，命名沿用现有习惯：`feat/<主题>`、`fix/<主题>`、`docs/<主题>`、`test/<主题>`、`ci/<主题>`、`attempt/<任务>`。
2. **提交信息**用 `<type>(<scope>): <subject>`，例如 `feat(lean): add WeilDispersionKit`、`fix(catalog): list AnalyticTricksKit import for WeilDispersionKit`。一个提交只做一件事；格式化/重排单独一个 commit。
3. **关联 issue。** 来自社区的候选工具优先用 [社区工具候选](./.github/ISSUE_TEMPLATE/community-tool.yml) 表单登记（含作者、固定 commit 链接、直接 imports、验证证据）；PR 描述里写 `Closes #N`。
4. **跑完第 3 节要求的命令**，把命令、退出码和关键输出贴进 PR 描述（用 `.github/pull_request_template.md` 的清单）。
5. **不要直接 push `main`、不要 force-push、不要删 `main`。** 全走 PR。
6. **CI 期望**：`main-guard` 这条检查必须绿。注意 **CI 不编译 Lean**——`verify.py` 要你在本地跑并把命令、退出码与结果贴上来（单模块峰值内存 6–7 GB，见第 2 节）。
7. **Review**：`.github/CODEOWNERS` 规定全仓改动需要 `@Crescent12138` 批准；有新 push 会作废旧批准（stale approval dismissed）。
8. 合入方式由维护者决定；被要求 squash 就 squash，不要自己强推。

写 PR 描述的三条底线：贴真实命令与退出码、声明模型/harness、写清归属来源。

---

## 12. 安全

- 安全与完整性问题的报告渠道见 [`SECURITY.md`](./SECURITY.md)：泄漏的凭据、`lean/` 模块里的 soundness 绕过、workflow 漏洞，走私下渠道（GitHub 私信维护者，或在启用时开 private security advisory），**不要**开公开 issue 贴细节。
- 不要提交 token、`.env`、凭据缓存、`.olean` / `.lake` 构建产物（`.gitignore` 已覆盖常见项，但它不是安全边界）。
- 发现 `main_guard` 漏掉的攻击面，按「加固守卫 + 加测试」的方式提 PR，不要顺手放宽规则。

---

## 13. 常用命令速查

```bash
# 最低要求（每个 PR）
python .github/scripts/main_guard.py
python scripts/check_tool_catalog.py
python -m unittest discover -s tests

# 改了 lean/ 下任何文件
python verify.py --project <goldbach-proofs>/lean

# 交付片段
python scripts/to_delivery_fragment.py --all --out ./out/frag
python scripts/to_delivery_fragment.py --module <Name> --out ./out/frag

# 按主题找工具
python scripts/tool_catalog.py --kind lean --stage residue
python scripts/tool_catalog.py --query <关键字>
```

文档索引：[工具库实战手册](./docs/tooling/TOOLKIT_GUIDE.md) · [技法工具书](./docs/MASTER_TECHNIQUES_HANDBOOK.md) · [agent 工具入口](./docs/tooling/AGENT_TOOL_WORKFLOWS.md) · [任务尝试记录](./docs/attempts/README.md) · [归属清单](./ATTRIBUTION.md)。
