# MEMO — L-goldbach-cut-b664f921e8f212184b4e75cd 解析可行性评估

**代理人**：analytic-c2（解析可行性评估，不写 Lean）
**对象**：`Conjectures.Cuts.Taskb664f921e8f212184b4e75cd`（`official/lean/Conjectures/Cuts/Taskb664f921e8f212184b4e75cd.lean`，
585 字节，`sorry`），即 `L-goldbach-cut-756d10db76cd43da7f0162e7` 的 child 1。
**归属声明**：deepseek v4.1 flash / deepseek harness 0.2.2-rc5。
**日期**：2026-12-01。

---

## 1. 结论（先行）

**判死（当前数学不可证）。** 这不是「分数贵、功夫大」的问题，而是**已知定理体系里根本没有这个方向的结果**：

1. **没有任何已知定理**给出「对每个充分大偶数 n（更不用说 n=2^k）窗口 [n/2,5n/8) 上 ΛΛ 质量 ≥ 正比例 n」的下界。
   - 无条件侧：Chudakov / van der Corput / Estermann（1937–38）只给 almost all n；
     例外集最好的无条件结果 `E(X) < X^{0.72}`（Pintz，arXiv:1804.09084）；这对 {2^k} **零信息**。
   - GRH 侧：只有例外集 `E(X) ≪ X^{1/2+ε}`（Goldston 改进为 `X^{1/2}log^C X`；综述见 arXiv:1804.09084 §1），
     仍然是 **average / 例外集**，**不是 pointwise**。GRH 不蕴含二元 Goldbach，这是标准事实：
     若 GRH 给出 pointwise，则 E(X)=O(1)，而目前 GRH 下最好的 E(X) 界是 `X^{1/2+o(1)}`。
   - 稀疏序列侧：**没有任何针对 2^k 的结果**。Li–Liu（2610.15784）是六次幂移位，不是本题；
     平台内 `LiLiu*`、`BinaryShift*` 都服务于「移位目标 / 例外集」家族，与本窗口无关。
2. **圆法障碍可以定量到「只差一个 o(n)」**：主弧无条件可拿到 `0.165040·n + o(n)`（主项不是障碍）；
   次弧的平凡界是 `0.35355·n·log n`，而允许的误差预算只有 `0.052153·n`，
   需要 **6.78·log n ≈ 4.70·k 倍**的额外抵消（k=26 时 ≈122 倍）——任何固定的 log 幂都不够，必须是真的幂 saving。
   这个「幂 saving / o(n)」正是平台自己已经形式化出来的缺口
   （`Conjectures.Goldbach.FrontierGrhGoldbachTransfer`：GRH + `deepMinor ≥ -εn` ⇒ 二元 Goldbach pointwise）。
3. 因此**本题与「GRH 下带定量次弧抵消的二元 Goldbach」同难度**；证明它会顺带给出一个强化的 GRH 版二元 Goldbach。
   在当前会话 / 当前平台已验证模块内**不可证**；**不建议 release**（见 §5）。
4. 唯一可白拿的碎片：**cut 的 child 2（ΛΛ−ww ≤ n/1000）是可证的**
   （由已验证的 `ProperPowerCorrection` 直接单调性推出，见 §4.3），但它不是本任务。

> 注：数值真值 0.165·n（k=12..26 精确筛）与 `𝔖(2^k)·n/8 = 1.320324·n/8 = 0.165040·n` 完全吻合。
> 所以本命题**为真但开放**，判死是「不可证」，不是「为假」。

---

## 2. 已知定理与链接（逐条对应任务 §1）

### 2.1 无条件（只到 almost all）

| 结果 | 内容 | 对本题 |
|---|---|---|
| Chudakov 1937 / van der Corput 1937 / Estermann 1938 | 几乎每个偶数都是两素数之和（`E(X)=o(X)`） | 密度型，{2^k} 密度 →0，无用 |
| Montgomery–Vaughan 1975（Acta Arith. 27） | `E(X) ≪ X^{1−δ}`，δ 有效可算 | 幂 saving 的例外集，仍允许整条 {2^k} 落在例外集里 |
| Pintz 2018（[arXiv:1804.09084](https://arxiv.org/abs/1804.09084)） | `E(X) < X^{0.72}`（摘要原文） | 同上；0.72>0 对 log 密度序列零信息 |
| Chen 1973 | 每个充分大偶数 `n=p+P₂`（pointwise！） | 唯一 pointwise 正计数，但 P₂ 不是素数幂，`Λ(n−m)=0`，**不进入 ΛΛ 统计** |
| Helfgott 2013 | 三元 Goldbach pointwise（无条件） | 三元靠 `∫|S|³` 多一个变量；二元没有 |

**为什么例外集对 {2^k} 一定无用（一句话证明）**：`#{2^k ≤ X} = ⌊log₂X⌋ ≤ X^θ` 对任意 θ>0 成立，
所以「例外集 ≪ X^θ」永远不能排除「所有 2^k 都是例外」。这是硬逻辑，不是估计松。

### 2.2 GRH 条件下

| 结果 | 内容 | 对本题 |
|---|---|---|
| GRH 下的例外集（综述见 [arXiv:1804.09084](https://arxiv.org/abs/1804.09084) §1，原文：「apart from the substitution of X^ε by log^c X by Goldston, even today the best conditional result on GRH」） | GRH ⇒ `E(X) ≪ X^{1/2+ε}`，最好条件界 `X^{1/2}log^C X` | 仍是例外集，不是 pointwise |
| 逻辑推论 | 若 GRH 蕴含 pointwise 二元 Goldbach，则 `E(X)=O(1)`；已知条件界是 `X^{1/2+o(1)}`，所以**没有**这种定理 | 本题不能「GRH + 标准引理」拿下 |
| 平台内已验证的等价刻画 | `FrontierGrhGoldbachTransfer`：`GRH ∧ (∀ε>0, deepMinor ≥ −εn) ⇒ 二元 Goldbach pointwise` | **这就是缺口的精确定义**：GRH 本身不够，缺的是 deep minor arc 的 o(n) 界 |

补充（负面证据，需谨慎）：网上有 Zenodo 预印本（[records/16891342](https://zenodo.org/records/16891342)）
声称「GRH 下二元 Goldbach」，但其正文自述是「isolate a single explicit L²-bound target」——
即它同样把**次弧 L² 目标**当额外假设。这反而印证本节结论：连这类尝试都必须外加次弧 L² 输入。
该预印本未经同行评议，**不作为证据引用**。

### 2.3 稀疏序列 / 2^k

- Li–Liu `arXiv:2610.15784` = 六次幂移位（sixth-power shifts），目标是 `n−x^6` 型，与本窗口无关（任务书已注明）。
- 平台内 `Conjectures.Goldbach.BinaryShift*`（`BinaryShiftThirteen`、`BinaryShiftExceptionUnion`、
  `BinaryShiftFourierFourth`…）全部服务「移位目标 `2^k−2^e`」家族（route `L-goldbach-binary-shift-dyadic-band-mass`），
  用的是 2^k 的**局部因子特殊性**；本窗口是**连续区间 [n/2,5n/8)** 的 ΛΛ 质量，**用不上**。
- 特别提醒：`DyadicExceptionLittleOSqrt` 的标题「dyadic exceptional set is o(√X)」具有误导性——
  对 2^k 而言 `|{2^k ≤ X}| = log X = o(√X)` 是**恒真**的，该定理对「某个 2^k 是否例外」**零信息**。
  不要把它当作「dyadic 特殊结构已被利用」的证据。

**§1 判定：三问全部为「不存在」。**

---

## 3. 圆法障碍的定量（任务 §2）

记 `I = [n/2, 5n/8)`，`|I| = n/8`；
`S(α) = Σ_{m≤n} Λ(m)e(mα)`，`S_I(α) = Σ_{m∈I} Λ(m)e(mα)`。则目标量

```
T := Σ_{m∈I} Λ(m)Λ(n−m) = ∫₀¹ S_I(α) S(α) e(−nα) dα.
```

### 3.1 主弧：主项无条件可拿（不是障碍）

`n = 2^k` 没有奇素因子，奇异级数取**最小值**

```
𝔖(2^k) = 2·∏_{p>2}(1 − 1/(p−1)²) = 1.320324…     （双生素数常数 0.6601618… 的两倍）
主项   = 𝔖(2^k)·|I| = 1.320324 × n/8 = 0.165040·n.
```

- 用 `goldbach-grh-circle-toolkit/lean/TwistedPrimeSumGRH.major_arc_explicit`
  （GRH 下每弧误差 `(825004)(√q+2)log²N(√N+√|η|N)`）：
  对所有 `q ≤ Q` 的弧求和并积分，总误差 `≪ log²n·√n·Q`；取 `Q = n^{1/3}/log^C n` 得 `n^{5/6+o(1)} = o(n)`。
- 截断尾：`Σ_{q>Q} μ(q)²/φ(q)² × n ≪ n/Q = n^{2/3} = o(n)`。
- 注意 GRH 在这里的作用**只是把 q 的上界从 `e^{(log n)^{3/5−ε}}`（Vinogradov–Korobov 无条件）推到 `n^{1/2}/log²n`**，
  主项本身无条件也有。**主项 0.165040n 不是问题。**
- 诚实标注：toolkit 的定理是对**全区间和** `Σ_{n<N}`（带支撑在 `[0,N]` 的显式 C⁴ 权）陈述的；
  窗口版要把显式公式里的权换成支撑在 `[n/2,5n/8)` 的截断，属**机械改写**（同一套 Mellin/Laplace 估计），
  是工作量而不是数学障碍——**本 memo 的判死不依赖这一步是否已形式化**。

### 3.2 次弧：平凡界与缺口

允许的误差预算（把阈值写成 `T ≥ (8951/80000 + 1/1000)n = 0.1128875·n`）：

```
预算 := 0.165040n − 0.1128875n = 0.052153·n        （真值的 31.6%）
```

而 Cauchy–Schwarz 给出的**次弧平凡界**：

```
|∫_m S_I S e(−nα)| ≤ ‖S_I‖₂‖S‖₂ = ( (n/8)·log n )^{1/2} · ( n·log n )^{1/2}
                    = n·log n / (2√2) = 0.35355·n·log n.
```

所需抵消倍数：

```
0.35355·log n / 0.052153 = 6.78·log n = 4.70·k        （n = 2^k，ln n = 0.6931k）
k = 26 时 ≈ 122 倍；k 越大越坏（log 增长，无上界）。
```

**关键结论**：需要的不是「A 阶 log 幂」而是**任意 o(n) 界**——
因为 `0.052153n` 是 n 的正倍数，任何 `o(n)` 的次弧误差最终都会被它吞掉。
反过来，任何仅省下 `log^{-A}n` 的估计（A 固定）都**不够**，因为缺口是 `6.78 log n` 且随 k 增长。
等价地：需要 `∫_m |S|² ≤ n·(log n)^{-A}`（A 随需）或 `≤ n^{1−δ}`，即**次弧 L² 上的真抵消**。

### 3.3 GRH 到底给了什么、够不够

`TwistedPrimeSumGRH.main_bound_explicit`（q²≤N，|β−a/q|≤1/(q√N)）：

```
‖Σ_{n<N} Λ(n)e(nβ)‖ ≤ (4·825000+10)·log²N · N / √max(q, qN|β−a/q|).
```

- 在临界深度 `q ≈ n^{1/2}`，右端只有 `n^{3/4}log²n` 量级——**比平凡 sup 好，但远不足以积分**；
- 更根本地：GRH 控制的是**每弧的 pointwise 大小**，而缺的是 `∫_m|S|²` 的**整体**抵消。
  `∫₀¹|S|² = Σ_{m≤n}Λ(m)² ~ n log n` 是**恒等式**，GRH 对它一个字节都不省；
- 用 `main_bound` 去控 `∫_m|S_I S|`：若用 `sup|S|·‖S_I‖₁`，在 q≈√n 处得 `n^{3/4}·(n/8) = n^{7/4}`（更差）；
  若用 `‖S_I‖₂‖S‖₂`，就退回 3.2 节的 `0.354 n log n`。
  **两条路都闭合不了。GRH 不够，且不是「常数不够」，是「结构上不对」。**

### 3.4 与平台已验证缺口的对齐

`Conjectures.Goldbach.FrontierGrhGoldbachTransfer`（8 行、无 sorry）已形式化：

```
GRH  ∧  (∀ε>0 ∃N ∀n≥N, Even n → −εn ≤ (deepMinor n).re)  ⇒  ∃N ∀n≥N, Even n → ∃p q, Prime p ∧ Prime q ∧ p+q=n
```

即**GRH + deep minor arc 的单边 o(n) 界 ⇒ 二元 Goldbach pointwise**。
本题需要的正是同一类输入的**窗口化、带常数版**（`c < 0.052` 的单边界）。
因此：**给出本题的证明 ⇒ 给出一个强化的 GRH 版二元 Goldbach**。
二元 Goldbach 开放 ⇒ 该输入不存在于现有文献 ⇒ 本题不可证。

> 窗口化是否「更容易」？不。`S_I` 只是把 `‖·‖₂` 从 `(n log n)^{1/2}` 换成 `(n log n/8)^{1/2}`，
> 常数因子 `1/(2√2)`，**阶不变**；平滑/截断都不改变次弧的 L² 结构。

---

## 4. 可用件清单（任务 §3）：逐项「能做什么 / 为什么不够」

### 4.1 toolkit（`goldbach-grh-circle-toolkit/lean/`）

| 件 | 能做什么 | 为什么不够 |
|---|---|---|
| `TwistedPrimeSumGRH.major_arc_explicit` | GRH 下每弧主项 `μ(q)/φ(q)·Wm` + 显式误差；是主弧主项的现成引擎 | 只覆盖 q ≤ Q 的主弧；误差 `√n·Q·log²n` 逼 Q ≤ n^{1/3}/log^C，剩下的 deep minor arcs 完全没碰 |
| `TwistedPrimeSumGRH.main_bound_explicit` | 有理点附近 `N/√max(q,qN|β−a/q|)` 的显式上界（常数 3.3×10⁶） | 是**逐点上界**，对 `∫_m|S|²` 零信息；在 q≈√n 只给 n^{3/4}log²n，积分后比平凡界更差 |
| `FareySobolevKit` | Farey 分割、复积分 Cauchy–Schwarz、`trigPoly_parseval`、Gallagher–Sobolev 短窗包络 | 能形式化 **3.2 节那条平凡界本身**（即把障碍写清楚），以及 major/minor 分割；产出不了抵消 |
| `FejerSamplingKit` | Fejér 核、任意测度 Sobolev–Gallagher 采样 | 只能把次弧**分割**成「近/远」两段（正是 `BulkBinaryRecombine` 的 K-核手法），把缺口变成两个同难度缺口 |
| `VinogradovReciprocalKit` | 互反和、分离点 packing、圆核衰减 | Vinogradov 方法需要**第三个变量**吸收次弧（三元 `∫|S|³`）；二元临界段 q≈n^{1/2} 超出其能力，GRH 下也不行 |
| `WeylDifferencingHuaKit` | Weyl 差分、全阶 Hua 引理 `∫‖S_P‖^{2^j} ≤ C·L^{2^j−j}` | j=1 就是 `∫|S|² = n log n`（**我们要打掉的正是它**）；高阶矩更大，方向相反 |

### 4.2 官方模块（`official/lean/Conjectures/Goldbach/`）

| 件 | 能做什么 | 为什么不够 |
|---|---|---|
| `FrontierGrhGoldbachTransfer` | **把缺口精确定义**：GRH + `deepMinor ≥ −εn` ⇒ 二元 Goldbach | 它是「缺口说明书」，不是弹药；照它拆题只会把同一难度改名成假设 |
| `BulkBinaryPartition` / `BulkBinaryRecombine` | 已验证：次弧 `I(high,high)` 经余弦核 K 分裂为 `J(K)+J(1−K)`；两个单边 `≥−n/576` 合成 `≥−n/288` | 只是把**一个**单边次弧界拆成**两个**同硬度单边界；且只处理 high part（n^{1/3} < m） |
| `CentralSieveUpper` | Selberg 筛（改编自 OpenAI `openai/math`，Apache-2.0）：素对/光滑数的**上界** | 方向相反（我们要 ≥）；且**奇偶问题**使筛法给不出正确阶的下界，这是结构性障碍 |
| `ProperPowerCorrection` | **已验证**：`0 ≤ Σ_{m≤n}ΛΛ − Σ_{m≤n}ww ≤ 4/(log2)²·√n·log³n`（全域） | 只处理素数幂修正（n^{1/2+ε}），不含任何 Goldbach 型输入 |
| `LiLiuSquareRootExceptionalSet` / `GrhGoldbachExceptionDensity` | GRH ⇒ Goldbach 例外集 `≪ √X log^C X`（含 `additive_dirichlet_arc_log` 等弧估计） | 例外集/密度型；对 {2^k}（log₂X 个点）零信息 |
| `BalancedGoldbachPositiveProportion` / `CentralPositiveDensity` | 正比例的偶数有平衡 Goldbach 表示 | 密度型；{2^k} 密度 →0，拿不到 |
| `DyadicCellMixedDifference` | **已验证**恒等式 `Σ_{s,t}(a_s−a_t)(b_s−b_t) = 2H Σa_sb_s − 2(Σa)(Σb)` | 纯代数，无算术内容 |
| `DyadicCellParentAssembly` | **已验证**：局部密度 `H/2 ≤ Σ_{t<H}w(x+t)` + `n/32 + D ≤ 平衡带质量` + `D ≥ −n/64` ⇒ `(1/64)n ≤ 平衡带质量` | 把父题常数钉死为 **1/64**，正好用来做 §4.3 的强弱比较 |
| `DyadicExceptionLittleOSqrt` | 「dyadic 例外集 o(√X)」 | **恒真**（点数 = log X），对单个 2^k 零信息；标题易误导 |

### 4.3 顺带发现的真碎片：cut 的 child 2 可证

`Cut2970f20b518722d0024c96f1` 的 child 2 要求
`(Σ_window ΛΛ) − (Σ_window ww) ≤ n/1000`。因为 `Λ ≥ w ≥ 0`，**逐项** `ΛΛ − ww ≥ 0`，
而窗口和是全域和的子和，故

```
0 ≤ window gap ≤ 全域 gap ≤ 4/(log2)²·√n·log³n ≤ n/1000      （n 充分大）
```

——直接由已验证的 `ProperPowerCorrection` + 单调性得到（只需处理 `n−m < n` 的项与 `n/1000` 的比较）。
**这是本 cut 里唯一可白拿的部分**（量级 ~1000 分的一小块），但它不是本任务；
本任务的缺口 100% 在 child 1。

### 4.4 为什么比父题强（任务 §4）

两代父题要分清：

- **直接父题** `L-goldbach-cut-756d10db…`：`R_window(w) ≥ (8951/80000)n`（素数权、窗口）。
  cut 注释说「child 1 单独不蕴含父题」是对的：`Λ ≥ w` 方向相反，必须 `child1 − child2`。
- **route 父题** `L-goldbach-dyadic-cell-reflected-cancellation`（`D(k) ≥ −n/64`，**signed**）。

与 route 父题的比较（`DyadicCellParentAssembly` 精确给出链条）：

```
质量 = D + Σ_j (Σ_t a)(Σ_t b)/H ≥ D + B·H/4 = D + n/32      （局部密度 H/2）
D ≥ −n/64   ⇒   质量 ≥ n/32 − n/64 = n/64 = 0.015625·n.
```

而本任务要求 `0.1128875·n = 7.225 × (n/64)`。

**强在哪（三点，均为硬差异）**：

1. **常数 7.2 倍**：父题（配合已验证的局部密度）只承诺真值的 `1/64 / 0.165040 = 9.47%`；
   本任务要求真值的 `68.4%`。误差预算从「几乎全部」压到 `31.6%`。
2. **无符号（unsigned）**：`D` 是**双线性 signed 型**，`D ≥ −n/64` 可以被「正负大抵消」满足——
   只要负相关不深；它不要求窗口里有任何质量。本任务是**质量本身**的下界，必须有真实的正质量。
   对 `D ≥ −n/64` 来说，把 `a,b` 换成 `−a,−b` 不改变 `D`，却把质量翻号——**signed 条件对质量方向完全不敏感**，
   这就是「signed ⇒ unsigned」不可能靠代价小的技巧跨过的原因。
3. **窗口 ⊂ 平衡带**：`[n/2,5n/8) ⊂ [n/3,2n/3]`，ΛΛ 项非负，故本任务的结论
   **直接蕴含** route 父题的目标（可取 `c = 0.1128875 > 1/64`）。
   即：本任务严格强于父题；父题只是本任务的必要条件。

---

## 5. release 建议与理由（任务 §5）

**建议：不 release、不 submit、不再在本条上拆题；按「blocked on new mathematics」上报。**

理由（按决策优先级）：

1. **数学上不可证**：需要的输入（次弧 `o(n)` 单边界 / 次弧 L² 抵消）不在文献中，
   且平台自己已验证「该输入 ⇒ GRH 版二元 Goldbach」。二元 Goldbach 开放 ⇒ 输入不存在。
   继续拆题只会得到 `FrontierGrhGoldbachTransfer` 同型的「把核当假设」的 4 行组装——
   分数能拿，但那是**缝合而非证明**，一旦被审就是判死的典型（对照 `docs/TASK_VERDICT_CHECKLIST.md` §2.4：
   「拆题前提 = 父题的真内容，不是缝合」）。
2. **不能靠「常数差」抢救**：判死清单的「常数差 >30 倍基本死」，本题的差距是
   `6.78 log n`（k=26 时 122 倍，且无上界）——比 30 倍更糟，且**随 k 增长**，无天花板可等。
3. **没有可替换的既有弹药**：§4 逐项核过——toolkit 的 4 个 kit、官方的 10 个模块，
   要么是密度/例外集（对 {2^k} 零信息），要么是上界（方向相反），要么是「缺口说明书」或「缺口分割器」。
   没有一件能提供 `∫_m|S|²` 的 saving。
4. **唯一可交付的真碎片是 cut 的 child 2**（§4.3，由 `ProperPowerCorrection` 直接推出）。
   建议把它作为**独立小任务**另报（它本身有独立价值：把 cut 化简为「只剩 child 1」），
   但不要把它记到本题头上，也不要因此 release 本题。
5. 若团队坚持要推进，需要明确命名的**新数学输入**（任一即可）：
   - **(A)【GRH + 次弧 L² 抵消】**  `∫_{m_deep} |S(α)|² dα ≤ n·(log n)^{−A}`（A 任意大）或 `≤ n^{1−δ}`；
   - **(B)【窗口化 pointwise 次弧单边界】** `∫_{m_deep} S_I S e(−nα) dα ≥ −c·n`，某个 `c < 0.052`；
   - **(C)【稀疏序列 pointwise 二元 Goldbach】** 对 `n=2^k`，窗口 ΛΛ 质量 ≥ 68.4% 主项（即本题本身）。
   (A)(B)(C) 任一的证明都远超现有文献；其中 (A)+(GRH) 已足以给二元 Goldbach（平台已验证其全域版）。

---

## 6. 复核算术（lead 可直接对）

```
𝔖(2^k)                = 2 × 0.6601618158… = 1.320324…
主项  𝔖·n/8           = 0.165040·n
阈值  8951/80000+1/1000 = 0.1128875·n
预算  主项−阈值        = 0.052153·n          （= 真值的 31.6%）
平凡次弧界            = n·ln n/(2√2) = 0.353553·n·ln n
所需抵消              = 0.353553·ln n / 0.052153 = 6.78·ln n = 4.70·k
k=20 / k=26           ≈ 94× / 122×
阈值 /(n/64)          = 7.225
真值 /(n/64)          = 10.563
```

（数值脚本：`work/round2/agentC/numbers.py`，纯 stdlib，可直接 `python numbers.py` 复算。）

## 7. 错误编号

无。本轮未触发需登记的失败（未跑 Lean、未跑构建；文件读取全部成功）。
`work/round2/ERRORS.md` 未新增条目。

---

### 附：一句话给 lead

> 这条 child 1 是「窗口版、带 68% 常数的 GRH 二元 Goldbach」，平台里所有件都只是把它换个名字；
> 主项 0.165040n 无条件就有，缺口是次弧的 `o(n)`，需要 122 倍（k=26）以上的 L² 抵消——现有数学没有。
> 建议 blocked；可白拿的只有 cut 的 child 2（n/1000，由 `ProperPowerCorrection` 秒推）。
