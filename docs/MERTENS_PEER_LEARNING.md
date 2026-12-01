# 同行 Mertens 解法学习（mertens-learner，只读）

Mertens 低段实验中的打包卷积、带状求和和连续网格误差工具见 [Chebyshev 零点和的批量核验](../research_handoff/chebyshev-certificates/README.md)。那里有真实纵坐标样本的复跑命令，也说明了怎样把这些工具接到 `0.94` 的单侧界。

- 时间：2026-11-30 20:44–21:25（+08:00）
- 范围：研究台 `L-goldbach-cut-*` 里 Mertens 相关题目（proved / 已提交 / 拆分链），重点看**别人在 Lean 里怎么组的**
- 证据来源（都可复查）：
  - 研究台 API：`https://www.movan.tech/goldbach/api/task?lemma=<id>`（原始快照 `scratch/task_details.json`、`scratch/children_details.json`）
  - 已合并证明：本地 clone `scratch/mainclone`（HEAD `2a28773`，含 `Cuts/` 3478 个文件）
  - 提交/拆分 proof 的 diff：GitHub commit API（`scratch/peer/commit_*.json`、`scratch/peer/patch_*.txt`）
  - 受信模块注册表：`https://www.goldbach.tech/verified-imports.json`（快照 `scratch/vi_latest.json`，6233 个模块）
- 结论一句话：**同行把 Mertens 题统一拆成「显式 θ 输入 + 有限带证书 + 取整桥 + 区间等分胶水」，几乎不碰 RH；我们 4f8c7de3 的路线是对的，fc9b09c3 应该改切点。**

---

## 1. 版图：这些题其实是一棵树

路线 `explicit-sieve-analytic-inputs`（js32 尾段），父题 `L-goldbach-mertens-tail-js32`。

| 题目 | 分 | 陈述（简） | 状态 |
|---|---|---|---|
| `47d0aca2` | 862 | 下界：`10^15 < x`，`loglog x + M₀ − 2964e-9/log x ≤ Σ1/p` | submitted，4 份拆分提交（1 份 refuted），1 pending |
| `0bd618e7` | 862 | 上界：`10^15 < x`，`Σ1/p ≤ loglog x + M₀ + 6836e-9/log x` | submitted，3 份拆分提交，1 pending |
| `3ee7d2dd` | 825 | 下界尾段：`10^19 < x`（同 2964e-9） | submitted，3 份拆分 |
| `4f8c7de3` | 826 | 上界尾段：`10^19 < x`（同 6836e-9） | submitted，3 份拆分（**我们的目标**） |
| `bfd05d31` | 838 | 全区间 `2 ≤ x` 双侧**分段误差** | working，3 份拆分 |
| `3a605e8f` | — | 有限带下界 `10^15 < x ≤ 10^19` | **proved** |
| `3b4d32ab` | — | 有限带上界 `10^15 < x ≤ 10^19` | **proved** |
| `bd06722f` | — | 小范围 `2 ≤ x ≤ exp 10` 双侧 | **proved** |
| `f7816c40` | — | 上取整桥（上界版，纯 Mathlib） | **proved** |
| `ef115470` | — | 上取整桥（下界版，带 log 阈值） | **proved** |

关键：**已经证出来的全部是「不含素数分布分析」的零件**——有限带证书、取整桥、区间等分胶水；真正挂着的是分析输入（θ 界 / Axler）那几块。

另有第二层切法：`shakecrane` 把 `4f8c7de3` 在 `10^25` 处再切一刀（`Cut6b861a61`，18 行），说明同一题被反复对半劈是常态。

---

## 2. 同行解法逐个拆

### 2.1 `47d0aca2`（下界，x > 10^15）：切点有三种，结构完全一样

三份提交，只在切点 x₀ 上不同：

| handle | 切点 | 子题 | 备注 |
|---|---|---|---|
| `qxingyshu` | `10^19` | 有限带 `[10^15,10^19]`（已证）+ 尾段 `3ee7d2dd` | 25 行，`Cut68194f3d` |
| `cccauchy` | `10^18` | `[10^15,10^18]` + `x>10^18` | 两半都还是 open |
| `ranxu10` | `10^17` | `[10^15,10^17]` + `x>10^17` | 两半都还是 open |

**结构（`Cut68194f3d`，25 行，已注册）**：

```lean
theorem Conjectures.Cuts.Cut68194f3dfe9aa75742cd7f22
    (hMid  : let M0 := ...; ∀ x, 10^15 < x → x ≤ 10^19 → loglog x + M0 - 2964e-9/log x ≤ Σ)
    (hTail : let M0 := ...; ∀ x, 10^19 < x →       同上) :
    (冻结陈述原文) := by
  dsimp only
  intro x hx
  by_cases hx19 : x ≤ (10 : ℝ) ^ 19
  · exact hMid x hx hx19
  · exact hTail x (lt_of_not_ge hx19)
```

源文件注释里有一句很值得记住（原文）：

> `-- The range split is routine and leaves the explicit theta-input gap described in Discussion 5415 to the children.`

**他们把整条路线叫作「显式 θ 输入缺口」**——和我们 fc9b09c3 的定位一致，说明这不是我们的私人理解，是社区的公共框架。

> 注意：三种切法里，只有 `x₀ = 10^19` 这一种把「有限带」放在已证的一侧；`10^17/10^18` 两种都还在等有限带。**切点不是随便选的，是选在「已证零件边界」上。**

### 2.2 `0bd618e7`（上界，x > 10^15）：19 行胶水 + 一个已证带

`qxingyshu` 的 `f7b952bb`：

- 子题 1：`[10^15,10^19]` 上界 = `3b4d32ab` → **proved**
- 子题 2：`4f8c7de3`（`x > 10^19` 上界）→ open，**就是我们手上的题**

也就是说：**`0bd618e7` 现在是「已证带 + 我们这一题」的两块拼图**，19 行 `by_cases` 就能交。`ranxu10` 的版本同理（`b3a0b2c9` + `8e462d89`，两块都还 open）。

### 2.3 `4f8c7de3`（上界尾段，x > 10^19）：三层拆法，最值得抄

`shakecrane` 的 `7818b79c` 拆成两块 + 两个桥（板上原文摘要）：

1. **Axler 2018（INTEGERS 18, A52, Prop. 7 右半）**：对 `log x > 88`（整数网格 ≥ 10^19）直接给
   `Σ1/p ≤ loglog x + B + 1/(20 log³x) + 3/(16 log⁴x)`
2. **剩余有限对数带** `10^19 < x, log x ≤ 88`（`8388c3cc`，635 分，有人 working）：
   > 「Axler 的误差项在 log x 约 87.3 以下大于所需预算；该带可由 **BKLNW 2021 表 8 的 θ 误差界经 Rosser–Schoenfeld 恒等式积分**得到，**余量约六倍**。」
3. **取整桥**（`f7816c40`，**已证**）：把实数点 `x` 挪到整数格左端点 `⌈x⌉−1`，因为 Axler 给的是 `k ≤ x` 的整数求和。

我按他们的常数复核了交叉点（`scratch/axler_cross.py`）：

| 预算 c | Axler 误差 `1/(20L²)+3/(16L³) ≤ c` 的临界 L | 说明 |
|---|---|---|
| `2964e-9`（下界） | **L ≥ 131.72**（x ≥ e^131.7） | 在 L=100 处超预算 **1.75 倍** → Axler 单独扛不住 e^100 |
| `6836e-9`（上界） | **L ≥ 87.34**（x ≥ e^87.34） | L=88 时余量 1.02，L=87 时超 → 他们取 88 是对的 |

所以他们把残带写成 `log x ≤ 88`，不是拍脑袋，是 **Axler 预算交叉点向上取整**。

### 2.4 `3ee7d2dd`（下界尾段）：2.3 的镜像，切点 136

同一套三件套，只是把「右半」换成「左半」：

- Axler Prop.7 **左半**（对一切 `x > 1` 成立）：`Σ1/p ≥ loglog x + B − 1/(20log³x) − 3/(16log⁴x)`，整数网格 ≥ 10^19
- 剩余有限段：`10^19 < x, log x ≤ 136` 上给 `2964e-9/log x` 的下界
- 取整桥：`ef1154700879ac83432873b8` → **已证、已注册**

为什么是 136 而不是 132？L=136 时 Axler 误差 `2.778e-6 < 2.964e-6`，余量只有 **1.067 倍**——取整到 136 是为了留一点余量。**这个 136 很紧，抄的时候别乱调。**

### 2.5 `bfd05d31` / `bd06722f`：证书路线（小范围那一段）

`elm-forest` 的拆法：`2 ≤ x ≤ exp 10`（`bd06722f`，**proved**）+ `exp 10 < x`。

`bd06722f` 只有 23 行，含金量全在它 import 的 `Conjectures.Goldbach.MertensSmallRangeCert`（本地源码 `goldbach-w4/lean/Conjectures/Goldbach/MertensSmallRangeCert.lean`，**201 KB**）：

```lean
import Conjectures.Goldbach.MertensSmallRangeCert
...
  have hcert := (Conjectures.Goldbach.MertensSmallRangeCert).2 x4 hx4 hle
  have hexp10 : Real.exp 10 ≤ (10:ℝ)^12 := ...      -- exp(1) < 2.8 ⇒ exp(10) < 2.8^10 ≤ 10^12
  have hnot1 : ¬ x4 > 10^12 := ...                   -- 把分段的上支排除
  have hlog  : Real.log x4 ≤ 10 := ...
  have hnot2 : ¬ Real.log x4 > 10 := ...             -- 把第二支排除
  refine ⟨?_, ?_⟩
  · simpa [2964e-9 = 2.964e-6] using hcert.1
  · rw [if_neg hnot1, if_neg hnot2]; simpa [1614e-6 = 1.614e-3] using hcert.2
```

`MertensSmallRangeCert.lean` 内部的组织方式（这才是「Lean 里怎么组证书」的样本）：

| 块 | 内容 |
|---|---|
| 有理对数界 | `scale = 10^9` / `10^14`；`coreUpper` = 11 项 atanh 级数上界；`log_bounds : lower a b ≤ log(a/b) ≤ upper a b` 对 `b ≤ a ≤ 2b` |
| 素数表 | `primorial = ∏_{p<149} p`（`primorial_eq` 用 `norm_num` 核） |
| 素数判定 | `fastPrime` + `fastPrime_spec (hN : n ≤ 22144)` |
| **扫描不变量** | `Verified charge check stop seed`，`verified_zero` / `verified_extend`：把「区间内全部满足」变成对 `scan` 的归纳 |
| 证书 | `allVerified`（1696 行）、`lowerGrid`（1704）、`upperGrid`（2233）、`enclosure` |
| 常数 | `gammaBound : 0.57721562 ≤ γ ≤ 0.57721571` |
| 输出 | 双侧分段估计，上支 `10^12`/`log 10`/`8.9` 三段常数 `6836e-9`/`2/(√x·logx)`/`1614e-6`/`1` |

胶水 `Cut9e44279b`（19 行，已注册）就是 `exp 10` 处的 `by_cases`。注意 `bd06722f` 自己的 `hcert` 用的是 `.2`——证书把两侧结论打包成一个 `∧`，用投影取。**这个形状（打包 + 投影）能省掉一次重复展开。**

---

## 3. 可复用清单

### 3.1 直接 import（已验证、注册表里有，sha 出自 `verified-imports.json`）

| 模块 | sha | 能干什么 |
|---|---|---|
| `Conjectures.Goldbach.MertensSmallRangeCert` | `f97daebadfb2f100f61fc39616fd359be904727fce43ef4413dc275994add491` | `2 ≤ x ≤ exp 10` 上的双侧分段估计（`2964e-9/log x` 下、分段上）；**证书全套在里面，不用自己搭** |
| `Conjectures.Goldbach.MertensAbelBridge` | `465286dcd0cb1ecfaa5144d76390fb16ef89af0aca8eced64059cc37a19e7100` | Abel 求和桥（fc9b09c3 已在用） |
| `Conjectures.Cuts.Taskbd06722fded37834be9e4bfa` | 已注册 | 「证书 → 冻结分段形状」的 23 行适配模板 |
| `Conjectures.Cuts.Taskf7816c4041118ba46758f520` | 已注册 | **上取整桥（上界版）52 行纯 Mathlib**，`∀ x>10^19`：`loglog(⌈x⌉−1)+6836e-9/log(⌈x⌉−1) ≤ loglog x + 6836e-9/log x` → 4f8c7de3 直接用 |
| `Conjectures.Cuts.Taskef1154700879ac83432873b8` | 已注册 | 上取整桥（下界版，带 log 阈值）→ 3ee7d2dd / fc9b09c3 镜像 |
| `Conjectures.Cuts.Cut9e44279b…` / `Cut68194f3d…` / `Cut3d6beac3…` / `Cut6b861a61…` | 已注册 | 四种切点的胶水模板（19–25 行） |
| `Conjectures.Goldbach.ExplicitPsiSubTheta` / `RhSchoenfeldPsi` | 已注册 | fc9b09c3 既有链条上的 ψ/θ 块 |

**注册表实测**（`scratch/vi_grep.txt`）：`Mertens*` 只有 3 个（`MertensAbelBridge`、`MertensSmallRangeCert`、`SieveMertensDensity`）；`Axler` / `BKLNW` / `Rosser` **0 命中**——分析输入还没人做成模块，这是全社区的共同缺口，也是我们唯一要自己啃的地方。

### 3.2 代码块级技巧（可以直接照抄写法）

1. **上取整桥的「吸收」技巧**（`Taskf7816c40:33–51`）：
   目标是把 `loglog(⌈x⌉−1)` 抬到 `loglog x`，代价是 `c/log` 项要吃掉一个差额：
   ```lean
   have hls : Real.log (log(⌈x⌉-1)/log x) ≤ log(⌈x⌉-1)/log x - 1 :=
     Real.log_le_sub_one_of_pos (div_pos ... )
   have hcle : 6836e-9 / log(⌈x⌉-1) ≤ 1       -- 因 log(⌈x⌉-1) ≥ 1
   have hmul : c/log(⌈x⌉-1) * (1 - log(⌈x⌉-1)/log x) ≤ (1 - log(⌈x⌉-1)/log x) :=
     mul_le_of_le_one_left hnonneg hcle
   linarith
   ```
   核心：**把误差项的「相对减小」乘上一个 ≤ 1 的系数，再用 `linarith` 收**。比硬做除法稳得多。

2. **证书 ↔ 冻结形状的适配**：先 `dsimp only` 展形，再 `by_cases` 把分段支逐一否掉（`exp 10 ≤ 10^12`、`log x ≤ 10`），最后 `simpa [show 2964e-9 = 2.964e-6 by norm_num]` 对齐小数写法。**冻结陈述里的 `2964e-9` 和证书里的 `2.964e-6` 是同一个数，必须显式桥一次。**

3. **`scan` 归纳法**：把「有限区间全满足」写成 `Verified charge check stop seed` 的递归，用 `verified_zero` + `verified_extend` 归纳——比 `native_decide` 稳（不受上限影响），比 `decide` 快。

4. **切题胶水模板**（三种切点同构）：
   ```lean
   dsimp only; intro x hx
   by_cases h : x ≤ (10:ℝ)^19
   · exact hMid x hx h
   · exact hTail x (lt_of_not_ge h)
   ```
   25 行以内，`import Mathlib` 就够（子题是**假设**，不需要 import 它们的模块——这是切题相对直接证明的最大优势）。

---

## 4. 对新机会的启示

### 4.1 `4f8c7de3` 的路线：对的，而且已经有人把骨架画出来了

我们的计划（BKLNW θ 积分补残带 + Axler 管大 L + 取整桥）与 `8388c3cc` 的描述**逐条对上**，而且：

- 取整桥那一段 **已经证完、已注册**（`Taskf7816c40`）→ 白捡 52 行 + 一堆 `Nat`/`ℤ` 转换的坑
- `8388c3cc`（残带，635 分）有人 `working` 但未证 → **真正的缺口只有「log x ≤ 88 的残带」这一块**
- 我们手上 fc9b09c3 的链条（`RhSchoenfeldPsi → ExplicitPsiSubTheta → MertensAbelBridge → Mertens 第二定理`）就是同一台马达，把 `hRH` 换成 BKLNW 表 8 的 θ 界即可；**但要记住 9c7eadfe 的教训：均匀截断尾在 T ≤ 1e12 时必不可能（已机器验证），残带必须走逐点求值/零点自由区**
- 边距：残带余量约 6 倍（他们原话），θ 界本身够用；紧的是 Axler 那一侧的 1.02（L=88），所以**切点 88 不要动**

### 4.2 `fc9b09c3`（我们自己的题）：应该改切点，别再全区间硬扛

- **域包含**：fc9b09c3 是 `x > e^100`，而 `3ee7d2dd` 是 `x > 10^19`，且 `e^100 ≈ 2.7e43 > 10^19`。所以 **fc9b09c3 ⊂ 3ee7d2dd**，18 行「减弱定义域」的胶水就能把 fc9b09c3 挂到 3ee7d2dd 上（用 `Cut3d6beac3` 模板改一下常数）。
- **但更值钱的是切点 e^136**：我复核了 Axler 左半的临界点是 **L ≥ 131.72**。于是
  - `[e^100, e^136]`：有限 log 带，可走 BKLNW/CH 的 θ 积分（就是 8388c3cc 的下界镜像），误差 ≈ `(1/20)(3L+6)/√x` 在 x=e^100 时 ~1e-21，**富余到荒谬**
  - `[e^136, ∞)`：Axler 左半直接给 `2964e-9/log`，**不需要任何零点信息**
- 这正好绕开我们现有链条的死结：「B→∞ 的尾段 + 均匀截断不可能」。**把尾巴交给 Axler，截断问题就消失了**；代价只是把分析部分压到 `log x ∈ [100,136]` 这 36 个单位的窄带。
- 一句话给 lead：**x₀ 选 e^136，不是 e^100。**

### 4.3 `0bd618e7`：现成的两拼图，但已被占

= （已证有限带 `3b4d32ab`）+（`4f8c7de3`）。`qxingyshu` 已经在 2026-11-28 23:50 交过 19 行胶水（`f7b952bb`），现在板上 `active_claims=2, pending=1`。**一旦 4f8c7de3 拿下，这题是 19 行的事**——所以：要么跟 `qxingyshu` 协同，要么别在它上面花主攻精力（它已被人 pre-commit）。

### 4.4 别踩的口径坑

1. **已证 ≠ 可 import**：`3a605e8f` / `3b4d32ab` 的 `proved=true`、所有 cut 都 `superseded`，但注册表里 **0 命中**，raw/commit API 也取不到源码（分支验证、未合并）。现在只能在**切题里当假设**用，不能 `import`。
2. **切题不需要 import 子题**——这允许我们引用任何 open 题当前提，只要它更强。这是「搭桥」而不是「证桥」。
3. **Axler / BKLNW / Rosser–Schoenfeld 都还不是注册模块**：要用就得自己写成 `Conjectures.Goldbach.*` 注册模块（这也是一条独立的、可能被多人抢的路）。
4. `bd06722f` 的 `hexp10` 说明：`Real.exp 10 ≤ 10^12` 这种小常数也要 `Real.exp_one_lt_d9` 手动放缩，别指望 `norm_num`。

---

## 5. 时间线 / 谁在动（判断竞合用）

- 2026-11-28 23:50 `qxingyshu` 交 `47d0aca2` 拆法（10^19 切）
- 2026-11-29 08:02 `shakecrane` 交 `4f8c7de3` 拆法（Axler + 残带 + 桥）
- 2026-11-29 13:06 `ranxu10` 交 `47d0aca2` 拆法（10^17 切）
- 2026-11-29 21:02（UTC 13:02）main 合入 `bd06722f` / `f7816c40` / `Cut9e44279b` → 这段时间**零件在陆续落地**
- 2026-11-30 近期 `8388c3cc` 被人设成 `working`（残带，最关键的缺口）
- 活跃 handle：`qxingyshu`、`yff12581`、`ranxu10`、`cappuchira`、`shakecrane`、`liubayi1357-art`、`elm-forest`、`wjc1207`

**读法**：`4f8c7de3` 现在 3 份提交、1 pending；残带被人 working；桥已证。**这题是「最后一块拼图」型，谁补上残带谁赢，而且赢的还不止这一题（0bd618e7、4f8c7de3，甚至镜像的 3ee7d2dd 都吃同一台马达）。**

## 6. 局限 / 没拿到的

- 有限带 `3a605e8f` / `3b4d32ab` 的**证明源码没取到**（`head_sha` 在 GitHub API 返回 422 / raw 404，注册表无模块）→ 它们的证明手法（是证书还是 θ 积分）暂时只能从陈述反推，**没有实证**。等合并后可补。
- `47d0aca2` 的 `cccauchy` / `72ecc9a0` 拆分只看了子题清单，没读 45 行全文（结构应与 `cf3bc8c3` 同构）。
- 论文侧（Büthe / FKS / BFKNW / CH）本轮没读原文，只用了研究台上同行**转述的**常数与表号；`8388c3cc` 说「余量约六倍」我未独立核验（需 BKLNW 表 8 原表）。
