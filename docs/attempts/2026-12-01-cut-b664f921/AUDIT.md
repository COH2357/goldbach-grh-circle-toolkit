# 审计：L-goldbach-cut-b664f921e8f212184b4e75cd（odd-character-interference，1477 分）

- 审计者：route-b2（子代理）
- 模型 / 工具声明：deepseek v4.1 flash / deepseek harness 0.2.2-rc5
- 方式：只读 `official/`（`git log/show/grep/ls-files` + 读文件），只写 `work/round2/agentB/`；未 commit / push / release / submit / 发帖。
- 限制：未编译 Lean（本地只做源文本 + git 合并记录核对）；`∃K` 语义、`sorry` 扫描、常数计算均已复核。

---

## 1. 结论（先行）

1. **逐字一致，确认。** `Cut2970f20b` 的 child 1（`h_Lambda`）与本任务冻结命题**逐字一致**（只差 `let` / `have` 写法与变量名）。本任务就是该已验证 cut 的 premise 1/2，也是这个装配里**唯一未证**的前提。
2. **child 2 已证，确认。** `Task1181504451851151c09a4be6` 无 `sorry`/`admit`/`axiom`，依赖的 `ProperPowerCorrection` 也已证（无 `sorry`），合并于 `2eaf3a324`（"Prove L-goldbach-cut-1181504451851151c09a4be6 (#5117)"）。`Cut2970f20b` 本身无 `sorry`（合并于 `1c93df5db`）。
3. **父题未证，但只差本前提。** `756d10db` 无任何 `Task756d10db*` / `Cut756d10db*` 模块，`research/gaps.json` 也不含该 id；唯一"已验证的父题相关模块"是两个**条件**装配：`Cut2970f20b`（本任务 + child 2 ⟹ 父题 w 版）与 `Cut0c73c8`（有限 `k≤2e6` + 渐近 ⟹ 父题）。结论：**父题未证，但经 `Cut2970f20b` 只差本前提**（child 2 已验证）。
4. **route_parent 未证，但已有条件装配。** `L-goldbach-dyadic-cell-reflected-cancellation` 的模块 `DyadicCellReflectedCancellation.lean` **不存在**；不过 `Cut248e319`（已验证）已把等价形式（`P(k) − b(k)` 的 `−n/64` 下界，经已验证协方差恒等式与 `Σ_j diff/(2H)` 形式逐项等价）归约到两个未证前提（`hPrimePow`、`hMangoldt`）。`OC105` 笔记自述该层"仍是开放问题"。
5. **本任务本身已被再拆（审计中的新发现）。** `Cut3b281d`（commit `f2dbcbed2`，已验证）从 3 个 Vaughan 型前提**推出本任务的完整冻结命题**（`9031/80000 = 8951/80000 + 80/80000`，见文件 :157）。即：本任务已不是"叶子"，它的直接证明路径是这 3 个前提。
6. **over-strong：是，但幅度是 +0.894%（不是 0.09%）。** 冻结的 `+n/1000` 相对主门槛 `8951/80000` 是 `+0.8938%`（`0.1118875n → 0.1128875n`）。child 2 的真实粗界 `C0√n(log n)³`（`C0 = 4/(log 2)² = 8.3255`）从 `k=59` 起就 ≤ `n/1000`；`k=100` 时仅为允许量的 `2.5e-6`，`k=1000` 时 `8.4e-139`。所以 `+n/1000` 是 child 2 粗界的**安全余量**，不是必需项。
7. **硬度：本任务 ⟹ 每个充分大的 `2^k` 是两个素数之和。** 质量和 `> 0` 迫使某一项 `Λ(p)Λ(n−p) > 0`；而"至少一项是素数的真幂（prime power）、或 `p=q=n/2`"的总贡献只有 `O(√n log²n) = o(n)`（这正是 `Cut248e319` 的 `hPrimePow`，:12–19 的 `8√n (log n)²`），远小于 `0.1128875n`。故大 `k` 时必有一个真素数对 —— 即**dyadic 子列上的二元 Goldbach**。这不是现有的无条件方法能覆盖的（数值验证只到 `4e18`，全列无证明）。
8. **没有任何已验证模块直接给出窗口 Λ 双线性质量的正下界。** 该形状全仓库只出现在 4 个文件：`Cut2970f20b`（作为假设）、`Cut3b281d`（作为结论，条件）、`Cut0c73c8`（w 版，条件）、本任务的 `Taskb664…`（`sorry` 脚手架）。见 §4。
9. **建议：release（放弃），不建议保留。** 理由与文案见 §5；若坚持保留，唯一有意义的投入是把 `Cut248e319` 的初等 `hPrimePow`（`≤ 8√n (log n)²`）当作独立小目标，而不是直接攻本节点。

---

## 2. 证据（文件:行号，均相对工作区，`official/` 只读）

### 2.1 `h_Lambda` ≡ 本任务冻结命题（逐字）

- 本任务冻结声明：`_claim_r2.json:4`（与本地 `official/lean/Conjectures/Cuts/Taskb664f921e8f212184b4e75cd.lean:3` 的 `sorry` 脚手架同一字符串）；`_claim_r2.json:7-8` 自述 "Premise 1/2 of a cut of L-goldbach-cut-756d10db…"；`:13-19` 记录 `cut_origin.pr = 5057, position = 1`；`:22-25` 模块/文件/1477 分。
- `Cut2970f20b` 的 child 1：`official/lean/Conjectures/Cuts/Cut2970f20b518722d0024c96f1.lean:28-40`
  `h_Lambda : ∃ K, ∀ k ≥ K, let n := 2^k; H := 2^(k-k/4); B := 2^(k/4-3); p := fun j t => n/2+j*H+t; 8951*(n:ℝ)/80000 + (n:ℝ)/1000 ≤ ∑ j∈range B, ∑ s∈range H, Λ(p j s)*Λ(n−p j s)`
  与冻结声明同构：`H = 2^(k−⌊k/4⌋)`、`B = 2^(⌊k/4⌋−3)`、窗口 `[n/2, 5n/8)`（`B·H = 2^(k−3) = n/8`）、常数 `8951/80000 + 1/1000`。**差异仅为 `let` vs `have`、变量名与书写顺序。**
- 同一字符串还出现在：`Cut3b281d…:51-59`（作为**结论**）、`Cut2970f20b…:31-40`（作为**假设**）。

### 2.2 child 2 已证

- `official/lean/Conjectures/Cuts/Task1181504451851151c09a4be6.lean`
  - 结论：`:125-126`（`ΛPair − wPair ≤ N/1000`，同一 `H`、`B`、`p` 定义）。
  - 唯一外部输入：`:127` `obtain ⟨C0, hC0pos, hmain⟩ := Conjectures.Goldbach.ProperPowerCorrection`；`:183-187` 把全区间 `range (N+1)` 的差压到 `C0√N(log N)³`；`:205-223` 用 `pow_dom`（`:68-119`）把 `C0√N log³N ≤ N/1000` 的阈值取为 `Nat.ceil (2985984*(1000*C0)*(log 2)^3) + 10000`（`:129`）。
  - `grep '\bsorry\b|admit'`：**0 命中**；`git grep -n -E "\bsorry\b|^axiom " -- lean/Conjectures`：**exit 1（无命中）**，即当前受版本控制的 `lean/Conjectures` 全树无 `sorry`/`axiom`。
  - 合并记录：`git log -1` = `2eaf3a324 "Prove L-goldbach-cut-1181504451851151c09a4be6 (#5117)"`。
- 依赖：`official/lean/Conjectures/Goldbach/ProperPowerCorrection.lean:6-17`（`∃ C>0, 0 ≤ D ∧ D ≤ C√n (log n)^3`）、`:18` 取 `C = 4/(log 2)^2`、文件结束 `:194`，无 `sorry`。
- 结论：**child 2 已证**；其阈值 `K ≈ 2,985,984·1000·C0·(log 2)^3 + 10000 = 8,278,915,564 ≈ 8.28e9`（见 §3）。这个 `K` 是证明产物（`∃K` 可任意大），不是错误，但意味着 `Cut2970f20b` 推出的父题在 `k ≥ 8.28e9` 才生效。

### 2.3 `Cut2970f20b` 已验证

- 文件：`official/lean/Conjectures/Cuts/Cut2970f20b518722d0024c96f1.lean`
  - 文档：`:11-26`（明说 child 1 是 Goldbach-type input，child 2 初等，`R = ΛPair − Gap ≥ (8951/80000+1/1000)n − n/1000`）。
  - 结论（父题的 w 版）：`:55` `∃ K, ∀ k ≥ K, (8951/80000)·2^k ≤ ∑_{j<B}∑_{s<H} w(p)w(n−p)`。
  - 证明：`:56-65`（`rcases` 两个前提后 `linarith`）；**无 `sorry`**。
  - 合并：`git log -1` = `1c93df5db "Cut L-goldbach-cut-756d10db76cd43da7f0162e7 into a von Mangoldt correlation floor and an explicit prime-power correction (#5057)"`。
- 方向核对：`Λ ≥ w ≥ 0` 逐项成立，故 `ΛPair ≥ wPair`；再由 `wPair ≥ (8951/80000)n` 得父题。**本任务单独即可补上该装配**（child 2 已证）。

### 2.4 父题与祖父题状态

- 父题 `L-goldbach-cut-756d10db76cd43da7f0162e7`
  - 全仓库引用只出现在 3 处注释：`Cut2970f20b…:11`、`Task118150…:7`、`official/research/notes/oc105-finite-even-budget.md:37`。
  - `Task756d10db*` / `Cut756d10db*` 文件：**不存在**（`git ls-files` 无命中；`official/lean/Conjectures/Goldbach/` 下也无同名模块）。
  - 已验证的父题条件模块（两个，互相独立）：
    1. `Cut2970f20b…:28-55`：本任务 + child 2 ⟹ 父题（本任务是唯一未证项）。
    2. `Cut0c73c851528142595afc9e84.lean:8-11`：父题按 `k ≤ 2e6` / `k > 2e6` 二分（`commit 7716be9ef`，"Verify L-goldbach-cut-756d10db…"）。两个分支都是**未证**任务（`∃K,∀k≥K` + 一个 `≤2e6` 的有限段）。
  - 父题的另一种独立归约在 `official/research/notes/oc105-finite-even-budget.md:37`：文中自述"已有拆法还包括直接要求 `P(k) ≥ (8951/80000)n` 的子题"，并链接该任务 —— 与本任务一致。
- 祖父题 / route_parent `L-goldbach-dyadic-cell-reflected-cancellation`
  - 注册陈述：`official/research/problems/goldbach/routes/odd-character-interference/tasks/L-goldbach-dyadic-cell-reflected-cancellation.json:3`（`−(n)/64` 的块内差分下界，`role: target`）。
  - 模块 `Conjectures.Goldbach.DyadicCellReflectedCancellation`：**文件不存在**（`Test-Path` = False）→ 未证。
  - 但已有已验证装配 `Cut248e319ec9abcf8fe7e04f6b.lean`（commit `29dd80460`，属 cut `f00dc527…`）：`:11-32` 从 `hPrimePow`（`:12-19`，`≤ 8√n (log n)^2` 的素数幂污染）与 `hMangoldt`（`:20-31`，`−15n/1024`）推出 `−n/64` 的反射块结论。两前提均未证。
  - 同路线的装配链（这条链把路线目标 `∃c>0, c·n ≤ Σ_{n≤3p≤2n} w(p)w(n−p)` 归到**唯一**一个未证输入）：
    1. `L-goldbach-dyadic-cell-parent-assembly.json:3`（`role: conditional`），模块 `DyadicCellParentAssembly.lean` 已证（commit `4a2e879f2`）：三个前提 ⟹ 路线目标。
    2. 前提 1（短窗质量 `H/2 ≤ Σ_{t<H} w(x+t)`）**已证**：`DyadicCellShortPrimeFloor.lean:45309-45311`，commit `58074f8dc`。
    3. 前提 2（窗口转移不等式 `n/32 + Σ_j diff/(2H) ≤ Σ_{n≤3p≤2n} w w`）**已证**（在前提 1 下，对一切 `k≥12`）：`DyadicCellWindowTransfer.lean:204-205`，commit `bfb728971`。
    4. 前提 3 = `reflected-cancellation`（`−n/64`）**未证**（`DyadicCellReflectedCancellation.lean` 不存在）。
    5. 另有代数恒等式 `DyadicCellMixedDifference`（`commit ebe5f9d2b`）与协方差恒等式 `Taskefe3e130…`（`commit` 见文件，:3）用于改写差分和。
  - 因此：**这条路线实质上只剩 route_parent 这一个未证输入**；`Cut248e319` 又把 route_parent 归约到 `hPrimePow` + `hMangoldt`。
- `research/gaps.json`
  - 1282 条 `"id"`，其中只有一个 `L-goldbach-cut-` id（`L-goldbach-cut-ec8ca834…`）；本审计的 4 个 id（`b664f921…`、`756d10db…`、`2970f20b…`、`1181504451851151…`）**均不在** `gaps.json`。这与"cut/task id 登记在任务台（goldbach.tech API），不写回 `gaps.json` 快照"一致。
- 结论：**父题未证**（无模块）；**它经 `Cut2970f20b` 只差本前提**；另一条独立路径 `Cut0c73c8` 也还缺两段。**祖父题（route_parent）未证**，但有已验证装配 `Cut248e319`，缺两个前提。

### 2.5 本任务已被再拆（重要）

- `official/lean/Conjectures/Cuts/Cut3b281d7fd086e8f32d1fc754.lean`
  - 结论 = 本任务冻结命题：`:51-59`。
  - 三个前提：`hPrincipal`（`:5-19`，`4/25·n ≤ main`，main 为 Vaughan 分解的 `Λ + μ_{≤U}*log` 主项，`U = 2^{k/5}`）、`hTypeI`（`:20-34`，`|sub| ≤ n/200`）、`hHighHigh`（`:35-50`，`rem ≥ −n/25`）。
  - 装配：`:157` `(9031:ℝ)*(vN k)/80000 ≤ vPairMass k`，其中 `9031/80000 = 0.1128875 = 8951/80000 + 1/1000`；`4/25 − 1/200 − 1/25 = 23/200 = 0.115 ≥ 0.1128875`。
  - `git log -1` = `f2dbcbed2 "Verify L-goldbach-cut-b664f921e8f212184b4e75cd (Conjectures.Cuts.Cut3b281d7fd086e8f32d1fc754)"`，`Task desk run: 1796010269667296`，贡献者 `@liangebra`。
- 含义：**直接攻本节点 = 攻这 3 个 Vaughan 前提的汇编**；这 3 个前提仍是 Goldbach-硬（含 dyadic 子列的素数对正质量），但与"整个任务"相比是可分片、可独立评估的目标。

### 2.6 全树 `sorry` 扫描

- `git grep -n -E "\bsorry\b|^axiom " -- lean/Conjectures` → **无命中（exit 1）**。唯一带 `sorry` 的文件是本地**未跟踪**的任务脚手架 `Taskb664f921e8f212184b4e75cd.lean:4`（`git status` 显示 `??`），属于冻结声明占位，不是仓库内容。

---

## 3. over-strong 量化

### 3.1 常数对比

| 量 | 值 |
|---|---|
| 父题需要的主门槛 `8951/80000` | `0.1118875` |
| 本任务冻结门槛 `8951/80000 + 1/1000` | `0.1128875` |
| 绝对增量 | `n/1000` = **0.1 个百分点（占 n）** |
| 相对主门槛 | `(1/1000)/(8951/80000)` = **0.8938%**（不是 0.09%；提示里的 0.09% 差 10 倍） |
| 相对冻结门槛 | `0.8858%` |

### 3.2 child 2 的真实修正量级

`ProperPowerCorrection` 给 `D(k) = ΛPair − wPair ≤ C0√n (log n)³`，`C0 = 4/(log 2)² = 8.32548`。于是"紧"的 child 1 只需

```
Σ ΛΛ ≥ (8951/80000)·n + D(k)   （D(k) ≤ C0√n (log n)^3）
```

而冻结版要求 `≥ (8951/80000)n + n/1000`。二者之差（over-strength）`= n/1000 − D(k)`，在 `n/1000 ≥ C0√n (log n)³` 时为正。数值：

| k（n = 2^k） | `C0√n(log n)³` | `n/1000` | `n/1000 ÷ 粗界` |
|---|---|---|---|
| 20 | 2.27e7 | 1.05e3 | 4.6e-5（此段冻结版反而更弱） |
| 40 | 1.86e11 | 1.10e9 | 5.9e-3 |
| **59** | — | — | **1（临界：从 k=59 起 `n/1000` ≥ 粗界）** |
| 100 | 3.12e21 | 1.27e27 | 4.06e5 |
| 1000 | 9.08e159 | 1.07e298 | 1.18e138 |

- 因为 `∃K` 自由，证明者可取 `K ≥ 59`，于是 `n/1000` 段永远盖住 child 2 的粗界；**在生效区间，over-strength ≈ 0.1% 的 n，即门槛常数的 +0.894%**。
- 反过来看：child 2 的修正在 `k = 100` 时只有允许量的 `2.5e-6`，在它自己的阈值 `K = 8.28e9` 处相对 `n/1000` 是 `2^{-K/2}` 级别（即 `10^{-1.2e9}`）。所以 `+n/1000` 的**全部作用**是吸收一个粗到荒谬的界。
- 若 child 2 改成"`D(k) ≤ C0√n(log n)³`"（`ProperPowerCorrection` 已经有这个形式），child 1 只需 `(8951/80000)n + C0√n(log n)³`（k 依赖的误差项），**不需要 `n/1000`**；但代价是装配结论的常数项不再是干净的有理数，且 `∃K` 的阈值要同时容纳 `n/1000` 段的单调性 —— 这正是作者选 `n/1000` 的原因（换"干净可陈述的常数"）。
- 结论：**是 over-strong，但只在"常数层面 +0.894%"，不是数量级失真**；它不会把可证问题变成不可证问题（真障碍在 §3.3），但它使"证明紧版本"也不能替代本任务。

### 3.3 硬度（比 over-strength 更关键）

- 设 `Σ Λ(p)Λ(n−p) ≥ 0.1128875n > 0`，则存在 `p ∈ [n/2, 5n/8)` 使 `Λ(p)Λ(n−p) > 0`，即 `p`、`n−p` 都是素数幂。
- "素数幂对"（含 `p = q = n/2` 的 2-幂情形，`Λ` 贡献 `≤ (log n)²`）的总质量有初等上界 `O(√n log²n)`：`≤ n` 的素数幂只有 `≤ √n + n^{1/3} + …` 个，每项 `≤ log n`。`Cut248e319…:12-19` 把同类污染写成 `≤ 8√n (log n)²`（作为未证前提，但初等为真）。
- 对 `n = 2^k`、`k ≥ 59`，`8√n(log n)² ≪ 0.1128875n`，故必存在**真素数对** `p + q = 2^k`。
- 所以：**本任务 ⟹ 对每个充分大的 k，`2^k` 是两个素数之和**。这是二元 Goldbach 在 dyadic 子列上的特例，现有无条件方法（几乎全部偶数、例外集 `O(x^{1−δ})`）不覆盖全子列，数值验证也只到 `4e18`。反过来，任何"对每个大 k 的 dyadic 正质量"结果都必须先解决这个特例 —— 这是本任务不可在会话预算内证明的**结构性理由**。
- 注意：child 2 与 `ProperPowerCorrection` 只处理"修正量"，**不能**把一个 `o(n)` 的下界提升为 `c·n`；因此"用已验证模块拼出本任务"这条路不存在（§4 亦无模块可用）。

---

## 4. 可用 / 不可用模块清单

### 4.1 可直接用（已验证 / 已证，且方向正确）

| 模块 | 内容 | 用途 | 依据 |
|---|---|---|---|
| `Conjectures.Cuts.Task1181504451851151c09a4be6` | `ΛPair − wPair ≤ n/1000`（窗口版） | **装配本任务 → 父题**（与本任务一起） | 无 sorry；commit `2eaf3a324` |
| `Conjectures.Cuts.Cut2970f20b518722d0024c96f1` | `(本任务) ∧ (child 2) ⟹ 父题 w 版` | 证明本任务后**直接**给出父题 | 无 sorry；commit `1c93df5db` |
| `Conjectures.Cuts.Cut3b281d7fd086e8f32d1fc754` | `hPrincipal ∧ hTypeI ∧ hHighHigh ⟹ 本任务` | 本任务的**现成归约**（3 个未证前提） | 无 sorry；commit `f2dbcbed2` |
| `Conjectures.Cuts.Cut0c73c851528142595afc9e84` | `有限(k≤2e6) ∧ 渐近 ⟹ 父题 w 版` | 父题的**另一条**归约（2 个未证前提） | 无 sorry；commit `7716be9ef` |
| `Conjectures.Cuts.Cut248e319ec9abcf8fe7e04f6b` | `hPrimePow ∧ hMangoldt ⟹` `−n/64 ≤ P(k) − b(k)`（cut id `f00dc527…`） | 经已验证协方差恒等式 `Taskefe3e130…:3` 与 route_parent 的 `−n/64 ≤ Σ_j diff/(2H)` **逐项等价**，故是 route_parent 的现成归约；`hPrimePow` 是初等可攻的小目标 | 无 sorry；commit `29dd80460` |
| `Conjectures.Cuts.Taskefe3e130aa35ff5e27bf2ad1` | 协方差恒等式 `Σ_j (Σ_sΣ_t diff)/(2H) = Σ_j (Σ_s a_s b_s − (Σa)(Σb)/H)` | 把差分形式换成质量形式（OC105 用的同一恒等式） | 无 sorry |
| `Conjectures.Goldbach.DyadicCellMixedDifference` / `DyadicCellWindowTransfer` | 同类块内差分恒等式（`Fin H` / `range H` 两版） | 代数重写 | 已证；`ebe5f9d2b` / `bfb728971` |
| `Conjectures.Goldbach.DyadicCellShortPrimeFloor` | `(H:ℝ)/2 ≤ Σ_{t<H} w(x+t)`（`n≤3x≤2n`，dyadic） | 短窗**线性**素数质量下界（不是双线性） | 已证；commit `58074f8dc` |
| `Conjectures.Goldbach.DyadicCellParentAssembly` | 3 前提 ⟹ `∃c>0, c·n ≤ Σ_{n≤3p≤2n} w(p)w(n−p)` | 条件装配（前提含未证的 reflected-cancellation） | 已证；commit `4a2e879f2` |
| `Conjectures.Goldbach.ProperPowerCorrection` | `0 ≤ ΛPair − wPair ≤ C0√n(log n)³`（全区间） | child 2 的引擎；也可给"紧版"误差项 | 已证 |

### 4.2 不能用于本任务（方向相反 / 只是条件 / 形状不符）

| 模块 | 原因 |
|---|---|
| `CentralSieveUpper` | Selberg 上筛：给的是**上界**（"pair count ≤ …"），方向相反 |
| `LiLiuPrimePowerRemoval` | **条件转移**：从"加权 `ΛΛ` 质量和 ≥ c·SS(N)"推出"素数对个数 ≥ c'·SS(N)·N/log²N"（`:412-427`）；它**消费**质量下界，不提供下界；且要求权重 `φ` 支撑在 `[1/3,2/3]`、`ΛΛ` 和取全区间 `[1,N]`，与本任务窗口/权重不匹配 |
| `LiLiuOddCharacterProjection` / `LiLiuSpectralZeroFreeFactor` / `LiLiuSquareRootExceptionalSet` | 特征投影、零点自由区、例外集，都是辅助估计，没有窗口双线性质量下界 |
| `BulkBinary*` / `BinaryShift*` / `*ArcMajorFloor` / `*SecondMomentFloor` / `Reflected*Floor` / `WideRemainder*Floor` 等 | 都是 Fourier/弧积分（`intervalIntegral` + `arcs` + `S n w t`）或"次矩/弧质量"形式，或本身是其他 track 的**任务前提**；既不是 `Σ_p Λ(p)Λ(n−p)` 的窗口下界，也不能在 `o(n)` 精度上转成本任务 |
| `OddCharacterMixedMoment` | `ZMod N` 上的 Parseval/混合矩恒等式，代数工具，非质量下界 |
| `DyadicCellShortPrimeFloor` | 是**线性**短窗质量（`≥ H/2`），不能张成双线性正质量（乘积会掉到 `H/2 · H/2` 之外的交叉项，需协方差/反射抵消，而那正是未证部分） |

### 4.3 直接给"窗口 Λ 双线性质量下界"的已验证模块：**没有**

全仓库出现该形状的只有 4 处，全部不是已证下界：

1. `Cut2970f20b…:31-40` —— 作为**假设**（本任务）。
2. `Cut3b281d…:51-59` —— 作为**结论**，但前提 3 个未证。
3. `Cut0c73c8…:8-11` —— 父题的 **w 版**（不是 Λ），且二分前提未证。
4. `Taskb664f921…:3` —— 本任务的 `sorry` 脚手架（未跟踪）。

---

## 5. 建议

### 5.1 判定：**release（放弃）**，不建议保留

三条独立理由（按强度排序）：

1. **结构性不可证**：本任务 ⟹ dyadic 二元 Goldbach（§3.3）；没有已验证模块给任何正下界（§4.3）；`Λ` 双线性质量的正下界超出当前仓库与公开无条件方法。
2. **已被完全分解，攻本节点是"汇编"**：`Cut3b281d`（验证过）已经把本任务的**完整冻结命题**归约到 3 个 Vaughan 前提；任何真实进展都在那 3 个前提或 `Cut248e319` 的 `hPrimePow` 上，而不在这个节点。
3. **over-strong（次强理由）**：`+n/1000` 使门槛常数从 `0.1118875` 抬到 `0.1128875`（`+0.894%`），而 child 2 的粗界在 `k≥59` 就被它盖住。即使有人证出"紧版"（`(8951/80000)n + C0√n log³n`）也**不能**直接替换本任务；这会让"照实际需要去证"的路线白做。

### 5.2 建议的 release reason（可直接粘贴，任务台英文/中文各一版）

英文（短）：

> Statement implies binary Goldbach on the dyadic subsequence (a positive proportion of the window mass forces a genuine prime pair, since prime-power contamination is O(sqrt(n) log^2 n) = o(n)). No verified module gives any positive lower bound for this bilinear von Mangoldt mass; the only assembly (Cut2970f20b) *takes* this exact statement as a hypothesis, and this statement is itself already reduced by the verified Cut3b281d to three unproven Vaughan-type premises. Additionally over-strong: the frozen +n/1000 surcharge is +0.894% of the 8951/80000 constant, while the verified child 2 gives C*sqrt(n)*log^3(n) << n/1000 for k >= 59. Better targets: the elementary windowed prime-power contamination (Cut248e319 hPrimePow, <= 8*sqrt(n)*log^2(n)) or one of Cut3b281d's three premises.

中文（短）：

> 该命题蕴含 dyadic 子列上的二元 Goldbach（正质量 + 素数幂污染 `O(√n log²n)=o(n)` 迫使真素数对），无已验证模块给出此双线性 Λ 质量的正下界；唯一装配 Cut2970f20b 把它当作假设，而它本身已被已验证的 Cut3b281d 归约到 3 个未证 Vaughan 前提。且 over-strong：冻结的 `+n/1000` 是 `8951/80000` 门槛的 `+0.894%`，而已验证的 child 2 的 `C√n log³n` 在 `k≥59` 已 `≪ n/1000`。更值得做的是 Cut248e319 的初等 `hPrimePow`（`≤8√n log²n`）或 Cut3b281d 的某个前提。

### 5.3 若主 agent 决定"保留"，条件与下一步

- 只有在"要把本节点当作装配位、等待别人补前提"时保留才有意义；此时把预算投到 **`Cut248e319` 的 `hPrimePow`**（`∀ n≥4`，`[n/2, n/2+n/8)` 上 `Λ` 卷积与 `w` 卷积之差 `≤ 8√n (log n)²`）—— 它是初等的、`ProperPowerCorrection.lean:63-133` 的证明结构可几乎照搬（把 `range (n+1)` 换成 `Ico`，把常数从 `4/(log 2)²·log³` 改成 `8 log²`），是本路线里**唯一看起来能在一次会话内做出的已验证增量**。
- 不要直接攻 `hPrincipal` / `hTypeI` / `hHighHigh` 中的任何一个：三者都含 `Λ` 双线性正质量或等价强度（`hPrincipal` 是 `4/25·n` 的主项下界）。
- 也不建议改 `Cut2970f20b`：它的结论（父题 w 版）与 `Cut0c73c8` 的渐近分支互不替代（`Cut0c73c8` 的渐近段本身未证）。

### 5.4 附带发现（可能对主 agent 有用）

- 父题有**两条独立已验证归约**：`Cut2970f20b`（缺本任务）与 `Cut0c73c8`（缺两段）。若本任务 release，父题的这两条都仍然缺"非本任务"的输入。
- `Cut1181` 的 `K ≈ 8.28e9` 意味着 `Cut2970f20b` 的父题结论只在 `k ≥ 8.28e9` 成立；`Cut0c73c8` 的有限段 `k ≤ 2e6` 与它不重叠，两条路线可以并存。
- `research/gaps.json`（1282 条）只含 1 个 cut id（`ec8ca834…`），本审计的 4 个 id 全不在其中 —— 与"cut/task id 只在任务台、不回写 gaps.json"一致；不能用 `gaps.json` 缺失来推断"任务不存在"。

---

## 6. 错误编号

- 本次审计**未调用** `work/round2/log_error.py`，无错误条目（错误编号：无）。
- 一处**输入数据纠正**（非我方错误）：任务提示中的"相对门槛 0.09%"应为 **0.894%**（`(1/1000)/(8951/80000) = 0.0089375`）；若按 `(1/1000)/(8951/80000+1/1000)` 计是 `0.8858%`。均已写入 §3.1。
- 审计方法限制：未运行 `lake env lean`（会拉满 Mathlib 编译，超出 25–35 分钟窗口）；"已验证/已证"依据是 `git log` 的 `Verify …` / `Prove …` 合并提交 + 受控树 `sorry` 扫描 + 源文本核对，不是本次现场内核复核。
