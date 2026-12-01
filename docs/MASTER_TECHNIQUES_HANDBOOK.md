# 社区大佬 Lean 4 解析数论工具书 / Master Techniques Handbook

> **定位**：持续低强度精读 `CGandGameEngineLearner/goldbach-proofs` 主干中社区高手已验收合并的证明，剥离具体题目外壳，将**最简洁、零外部依赖、高复用度**的 Lean 4 / 解析数论技巧沉淀为本仓库的内部工具书与纯 Mathlib 工具模块：
> - [`AnalyticTricksKit.lean`](../lean/GoldbachCircleToolkit/AnalyticTricksKit.lean)（第 1 期）
> - [`VinogradovReciprocalKit.lean`](../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)（第 2 期）
> - [`FejerSamplingKit.lean`](../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)（第 2 期）
> - [`PlancherelMellinPrimeKit.lean`](../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)（第 2 期）
>
> **归属原则**：每条技巧严格标注上游启发来源模块；本仓库只收录独立精简重写后的纯 Mathlib 通用引理，不拷贝任何第三方整文件或未公开题目证明。

---

## 第一期（`2026-12-01`）：四大高复用基础技巧精粹

本期从 `origin/main` 近期合并的高难度证明中精选 4 份代表作：`Refute4e48e364488d66608d49c449`（`selberg-theta-single-log` 证伪）、`DigitSetIntrinsicSquareRoot`（缺位数字集平方根抵消）、`PrimeSquareDenominatorCancellation`（素数指数和平方分母相消）与 `BinaryShiftSimultaneousRichness`（二幂移位同时丰富性）。

### 技巧 1：15 行 Kronecker / Bohr 可数相位同时回归（显式公式 $\Omega$-振荡与证伪利器）
- **上游启发来源**：`Conjectures.Cuts.Refute4e48e364488d66608d49c449`（用于正式证伪 `L-goldbach-selberg-theta-single-log`）。
- **核心数学思想**：对任意可数个单位圆上的相位 `phase : ι → Circle`，轨道 `n ↦ (fun i => phase i ^ n)` 在紧空间 `ι → Circle` 上由列紧性（`SeqCompactSpace.tendsto_subseq`）必有收敛子列 `k n`。令差值移位 **`shift n := k (n + n) - k n`**（自动满足 `n ≤ shift n`），则 `phase i ^ shift n = phase i ^ k (n + n) * (phase i ^ k n)⁻¹ → z i * (z i)⁻¹ = 1` 同时对所有 `i` 成立！
- **绝妙用法**：配 `tendsto_tsum_of_dominated_convergence`，只需 10 行就能证明**任意绝对收敛的零点级数** $\sum_\rho a_\rho x^{i\gamma_\rho}$ 会在任意大的移位处无限逼近初值 $\sum_\rho a_\rho$。只要初值比某上界严格大出误差容限，就能一键构造反例证伪过紧的 $\theta(x)$ 或 $\psi(x)$ 猜想。
- **本仓库落袋 API**（`AnalyticTricksKit.lean` Section 1）：
  - `simultaneous_phase_recurrence`、`tsum_phase_recurrence`、`observable_arbitrarily_late_above`

### 技巧 2：零三角函数单位圆相位亏损 & 单位根间距界
- **上游启发来源**：`Conjectures.Goldbach.DigitSetIntrinsicSquareRoot`（第 368–465 行）。
- **核心写法**：
  1. **平行四边形法则 + 一行 `nlinarith` 消去 `Real.sqrt`**：挑出任意两项 $a \ne c$，由 `parallelogram_law_with_norm ℂ (f a) (f c)` 得 $\|f(a)+f(c)\|^2 + \|f(a)-f(c)\|^2 = 8$，再喂给 `nlinarith [sq_nonneg (‖f a + f c‖ - 2)]`，一行立得 $\|\sum_{d\in D} f(d)\| \le |D| - \frac{1}{4}\|f(a)-f(c)\|^2$。
  2. **零 `sin / π` 证明单位根间距 `1 / q ≤ ‖t - 1‖`**：对非平凡 $q$ 次单位根 $t^q = 1, t \ne 1$，由等比求和 $\sum_{i<q} t^i = 0$ 得 $q = \|\sum_{i<q}(t^i - 1)\| \le q^2 \|t - 1\|$，20 行纯代数直接出 `1 / q ≤ ‖t - 1‖`。
  3. **缺位数字集乘积分解**：15 行将任意 $b$-进制数字受限块写成精确 Riesz 乘积 $\prod_{j<k}\sum_{d\in D} z^{b^j d}$。
- **本仓库落袋 API**（`AnalyticTricksKit.lean` Section 2）：
  - `unit_sum_pair_deficit`、`unit_root_norm_gap`

### 技巧 3：指数倾斜 Dirichlet 核 `D(N, t)`（彻底绕开 Perron 阶跃积分！）+ `g(δ, t)` 卷积代数
- **上游启发来源**：`Conjectures.Goldbach.PrimeSquareDenominatorCancellation`（第 1–510 行）。
- **核心数学神招**：
  - 定义指数倾斜 Dirichlet 核 $D_N(t) := \sum_{m < N} e^{m/N} e(m t)$。在 `AddCircle 1` 上把 $D_N$ 与指数平滑素数和 $F(t) = \sum \Lambda(m) e^{-m/N} e(mt)$ 做**纯连续卷积**，直接精确还原锐截断和 $S_N(x) = \sum_{m < N}\Lambda(m)e(mx)$，彻底告别 Perron 围道截断。
  - 利用 $e^{1/N} \ge 1$ 直接得到 $\|D_N(t)\| \le \frac{4}{1/N + \|t\|} = 4\,\text{circleKernel}(1/N, t)$；配合 `circleKernel_mul_le`：$g(\delta, s)g(\delta, t) \le g(\delta, s+t)(g(\delta, s)+g(\delta, t))$，卷积上界直接一拆为二。
- **本仓库落袋 API**（`AnalyticTricksKit.lean` Section 3）：
  - `circleKernel`、`circleKernel_pos`、`circleKernel_mul_le`、`addCircle_lift_half`、`fourier_one_sub_norm_ge`、`tiltedDirichletKernel`、`tiltedDirichletKernel_norm_le`

### 技巧 4：von Mangoldt 卷积到真素数对计数的 50 行极简修剪（已落袋为纯 Mathlib 代码）
- **上游启发来源**：`Conjectures.Goldbach.BinaryShiftSimultaneousRichness`（第 130–200 行）。
- **核心写法**：定义 `nonPrimeMangoldt k := if k.Prime then 0 else vonMangoldt k`，调用 Mathlib 内置的 `Chebyshev.psi_sub_theta_le` 直接得 $\sum_{k \le n}\Lambda_{\text{np}}(k) \le 2\sqrt{n}\log n$，再用 `Finset.sum_range_reflect` 翻转对称项，一行立得：
  $$\sum_{k=0}^n \Lambda(k)\Lambda(n-k) \;\le\; (\log n)^2 \cdot \#\{p+q=n\} + 4\sqrt{n}(\log n)^2.$$
- **本仓库落袋 API**（`PlancherelMellinPrimeKit.lean` Section 3）：
  - `nonPrimeMangoldt_sum_le`、`mangoldtConv_le_primePairCount`、`exists_prime_pair_of_mangoldtConv_gt`（任意 $\Lambda\ast\Lambda > 4\sqrt{n}(\log n)^2$ 下界一步转素数对存在性！）

---

## 第二期（`2026-12-01`）：三大重型解析引擎入库（Vinogradov / Fejér 大筛法 / Mellin-Plancherel）

本期深读 `PrimeSquareDenominatorCancellation` / `MangoldtDenominatorDecay` 中段、`BeattyCommonExceptions` 前段与 `WindowOneEighteenth` 前段，将三套圆法与显式公式里最硬核的纯 Mathlib 引擎完整模块化入库。

### 技巧 5：纯 `AddCircle 1` 球堆积证明 Vinogradov 倒数和引理（次弧与双线性估计心脏）
- **上游启发来源**：`Conjectures.Goldbach.PrimeSquareDenominatorCancellation` & `MangoldtDenominatorDecay`（第 17–360 行）。
- **传统痛点**：教材里证 Vinogradov 倒数和 $\sum_{m=1}^R \min(U, 1/\|mx\|)$ 要把点排序、分鸽笼、按最近整数重新编号，在 Lean 里极易陷入索引泥潭。
- **大佬的降维打击（测度球堆积法）**：
  1. **完全不做排序！** 只要有限点集 $\{f(i)\} \subset \mathbb{T}$ 满足两两间距 $\ge s$ 且 $\|f(i)\| \ge s/2$，就在每个点周围放一个闭球 $B_i = \overline{B}(f(i), s/4)$。
  2. 球两两不交且 Haar 测度均为 $s/2$；在球内 $\|t\| \le \|f(i)\| + s/4 \le \frac{3}{2}\|f(i)\|$，于是 $\frac{1}{\|f(i)\|} \le \frac{7}{s}\int_{B_i} g(s, t)\,dt$！
  3. 对所有不交球求和即得 $\sum \frac{1}{\|f(i)\|} \le \frac{7}{s} \int_{\mathbb{T}} g(s, t)\,dt = \frac{7 L(s)}{s}$，而 $L(\delta) \le 2\log(1 + 1/\delta)$ 只需 25 行微积分！
  4. 随后只需按商 $m / h$（$h = \lfloor (q+1)/2 \rfloor$）做 `sum_fiberwise_of_maps_to` 纤维分解，每条纤维里由 Dirichlet 逼近 $|x - a/q| \le 1/q^2$ 自动满足 $1/(2q)$-分离，一键出完整 **Vinogradov 倒数和引理**：
     $$\sum_{m=1}^{R} \frac{1}{m\delta + \|m x\|_{\mathbb{T}}} \;\le\; 2q + \frac{2}{q\delta}\sum_{s=1}^{R}\frac{1}{s} + (2R+q)\cdot 14\, L\!\left(\frac{1}{2q}\right).$$
- **本仓库落袋 API**（`VinogradovReciprocalKit.lean`）：
  - `circleKernelMass_le`、`separated_far_reciprocal_sum`、`separated_weighted_sum`、`circleKernel_row_sum`、`addCircle_mul_dist_lower`、`vinogradov_reciprocal_sum`

### 技巧 6：Fejér 核 + 任意有限测度的 Sobolev–Gallagher 网格采样（通用大筛法！）
- **上游启发来源**：`Conjectures.Goldbach.BeattyCommonExceptions`（`BeattyCellKernel` & `BeattyAudit`，第 37–393 行）。
- **核心数学神招**：
  1. **Fejér 核精确恒等式与二次衰减**：用 `range L ×ˢ range L` 按差值 `x.1 - x.2` 纤维计数（`Finset.card_bij`），精确导出 $\frac{1}{L}\sum_{|n|<L}(1 - |n|/L) e(n\alpha) = \frac{1}{L^2}|\sum_{m<L} e(m\alpha)|^2 \ge 0$，且对非零 $\| \alpha \|$ 有 $K_L(\alpha) \le \frac{1}{4 L^2 \|\alpha\|^2}$。
  2. **把 Sobolev–Gallagher 从 Farey 弧升级到任意有限测度 $\mu$**：
     在任意长为 $1/M$ 的网格单元 $[a, b]$ 上由微积分基本定理有 $g(x) \le M\int_a^b g + \int_a^b |g'|$。于是只要**任意有限测度 $\mu$** 在每个小格 $(j/M, (j+1)/M]$ 上的质量都不超过 $B$，就有：
     $$\int_0^1 g \, d\mu \;\le\; B\left(M\int_0^1 g + \int_0^1 |g'|\right).$$
     取 $g(x) = |P(x)|^2$（$P(x) = \sum_{j<M} c_j e(jx)$）配 Young 不等式 $|2\langle P, P'\rangle| \le M|P|^2 + |P'|^2/M$ 与 15 行 `orthonormal_fourier` Parseval，立得**任意测度版大筛法不等式**：
     $$\int_0^1 \left|\sum_{j<M} c_j e(jx)\right|^2 d\mu(x) \;\le\; (2 + 4\pi^2)\, M B \sum_{j<M} |c_j|^2.$$
- **为什么极度好用**：
  - 取 $\mu = \sum_r \delta_{\alpha_r}$（离散点 Dirac 测度和）→ 立刻得到**经典离散大筛法 / 稀疏点采样均值不等式**；
  - 取 $\mu = \text{Leb}|_{\text{major arcs}}$ 或 $\text{Leb}|_{\text{Beatty set}}$ → 一行得到主弧 / 任意可测子集上的 $L^2$ 能量上界！
- **本仓库落袋 API**（`FejerSamplingKit.lean`）：
  - `fejerWeight`、`fejerKernel`、`fejer_identity`、`norm_phase_sub_one_ge`、`fejerKernel_le_inv_sq`
  - `cell_sobolev_upper`、`measure_grid_sampling`、`circlePoly_parseval`、`circlePoly_measure_sampling`

### 技巧 7：Mathlib 4.36 的 `L¹ ∩ L²` Plancherel 桥 + 复 Mellin–Laplace 变换 + 竖直 Gamma 能量
- **上游启发来源**：`Conjectures.Goldbach.WindowOneEighteenth`（第 10–290 行）。
- **解决的 Mathlib 经典痛点**：
  1. **Concrete `𝓕 f` vs 抽象 `Lp` Plancherel 桥接**：Mathlib 的 `Lp.norm_fourier_eq` 作用在抽象等价类 `Lp ℂ 2 volume` 上，而解析数论算的是具体积分 `𝓕 f = VectorFourier.fourierIntegral ...`。大佬用 `ae_eq_of_integral_contDiff_smul_eq` + 紧支光滑函数转 `SchwartzMap` + `Lp.fourier_toTemperedDistribution_eq`，60 行无痛打通具体函数 `f ∈ L¹ ∩ L²` 的 Plancherel 等距！
  2. **复 Mellin–Laplace 变换 $\int_0^\infty t^{s-1} e^{-zt} dt = \Gamma(s) z^{-s}$**：先由 Mathlib 实参数版 `integral_cpow_mul_exp_neg_mul_Ioi` 得到 $z \in (0, \infty)$ 成立，再通过 `hasDerivAt_integral_of_dominated_loc_of_deriv_le` 证全纯性，最后用 **`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`** 沿半平面 `Re z > 0` 一键解析延拓！
  3. **Gamma 竖直线精确 $L^2$ 能量与 $t^2$ 加权二阶矩**：对对数坐标函数 `expLog σ w v := e^{σv} exp(-w e^v)` 套 Plancherel，直接推出精确等式
     $$\int_{\mathbb{R}} |\Gamma(\sigma + it)\, w^{-(\sigma+it)}|^2\,dt \;=\; 2\pi (2\,\mathrm{Re}\,w)^{-2\sigma}\Gamma(2\sigma),$$
     再借 $\Gamma(s+1) = s\Gamma(s)$ 与 $|t| \le |\sigma + it|$，25 行把 $\sigma \mapsto \sigma + 1$ 免费换出带 $t^2$ 权重的竖直衰减界！
- **本仓库落袋 API**（`PlancherelMellinPrimeKit.lean` Sections 1–2）：
  - `plancherel_L1_L2`、`complex_mellin_exp`、`gamma_exp_integral`、`fourier_expLog`、`gamma_vertical_energy`、`gamma_vertical_energy_sq`

---

## 第三期（`2026-12-01`）：高级证明架构 & Lean 4 内核工程技巧

本节记录从 `QuarticProgressionGoldbachValues`、`AdaptiveMinorNegativeTail` 与 PR `#7037`（`perf/grh-kproof-kernel-reuse`）中提炼的顶层架构模式与 Lean 4 系统级工程技巧（不绑定单一题目，适合做架构蓝图参考）。

### 架构 A：稀疏多项式子列的 8 阶矩窗口归约（`QuarticProgressionGoldbachValues`）
- **核心思路**：面对高度稀疏的目标集 $A \subset (X/2, X]$（例如四次多项式取值 $m_n = P(n)$ 上的无 Goldbach 表示例外集），常规 $L^2$ Parseval 只给 $|A|^2 \ll \dots$ 远远不够。主干采用 **Hölder 高阶矩窗口不等式**：
  $$|A|^8 \;\le\; C\, N^{2+\eta} \int_{\mathbb{T}} \left|\sum_{n \in A} e(-m_n t)\right|^8 dt.$$
  右侧恰好是集合 $\{m_n : n \in A\}$ 的 **4 重加性能量 $E_4$**（方程 $m_{n_1}+\dots+m_{n_4} = m_{n_5}+\dots+m_{n_8}$ 的解数）！只要多项式/稀疏集的高阶加性能量足够小（例如 $E_4 \ll |A|^{4+\varepsilon}$），立刻把例外集压到 $o(|A|)$。
- **迁移价值**：可平移到任意稀疏序列（高次幂、二幂移位、稀疏数字集）的例外集密度估计；只需替换对应的加性能量界 $E_k(A)$。

### 架构 B：自适应次弧负尾与局部核质量亏损（`AdaptiveMinorNegativeTail`）
- **核心思路**：传统圆法常把次弧整块用绝对值上界 $|\int_{\mathfrak{m}}| \le \text{small}$ 压掉，但当你要证明某个次弧积分**不会过于负**或允许主弧宽度自适应随 $n$ 收缩（如 `narrow n = (log₂(n+2))²`）时，可以直接写恒等式 `minor = primeConv - majorModel - majorError`，只对 `majorModel` 做精确的局部截断质量亏损估计（`mass_loss`：$\frac{n+1}{n} - \frac{\text{mass}(n, r)}{n} \le \frac{1}{2rn}$）以及 `majorError` 的 $L^2$ 单元界，避免碰极难的次弧逐点 $L^\infty$ 界。

### 工程 C：PR `#7037` Lean 4 内核回放缓存复用（`CheckLemma.lean`）
- **上游来源**：`CGandGameEngineLearner/goldbach-proofs` PR `#7037`（commit `612ea94b6`）。
- **核心工程技巧**：
  1. **绝不信任 `.olean` 缓存，只缓存经 `Kernel.Environment.replay` 独立重验后的增量常量数组**：通过 `checkedDelta base consts` 先执行 `base.replay consts`、核验 `quotInit` 未被篡改，再 `foldStage2` 抽出新增的 `Array ConstantInfo`，最后用 `CompactedRegion.save` 落盘为 `.kernel` 认证文件。
  2. **极速恢复基座环境**：下次验证叶节点证明时，`CompactedRegion.read` 读入认证增量后用 `restoreDelta`（`addCertified`）秒级恢复 `Kernel.Environment`，只对用户新提交的叶子模块重新跑内核检查（并将 GRH / KProof 依赖重验开销降到近零）。
  3. **内存安全细节**：调用 `region.free` 卸载 `CompactedRegion` 之前，必须把输出字符串显式深拷贝（`String.fromUTF8! (s.toUTF8.extract 0 s.utf8ByteSize)`），防止悬垂指针逃逸。

---

## 第四期（`2026-12-01` 晨间更新）：零对角 `Re(G²)` 优控与 `comm_deps` 工程红线

### 技巧 8：零对角 `Re(G_L²)` 优控与 `Mod3PSD`（纯经典 Selberg 筛压穿 6 阶能量）
- **上游启发来源**：`Conjectures.Goldbach.LinnikTripleCenteredEnergy`（`Mod3PSD` 第 2060–2095 行 & `ReSqAndK20` 第 2800–2845 行）。
- **核心数学神招**：
  - 定义 `tripleRes z := ‖z‖⁶ - 0.148 ‖z‖² - 0.098 Re(z²)`。
  - 与 `|G_L|²` 不同（其物理空间含对角项 $2^a - 2^b = 0$，贡献 $L \cdot N \log N$），**`Re(G_L²)` 的物理空间展开只含和式 $2^a + 2^b > 0$（`zeroPairs L 2 0 = ∅`），对角项严格恒为 0**——即使在 $L = \varepsilon \log_2 N$ 或亚幂次尺度下也绝无对角项爆炸！
  - 在 Ruelle 轨道体上，`‖z‖` 的最大值落在实轴方向（`Im(z)` 明显小于 `Re(z)`），因此 `Re(z²) = (Re z)² - (Im z)²` 能以纯经典 Selberg 上界（$C_1 = 8.008$）精准削平实轴尖峰，将 $\int_0^1 |S|^2 |G_L|^6 dt$ 压到 `1.985 × 2N = 3.97 N`（`< 4N`）。
- **六幂实验**。在模 $55335$、$C_1=6.7814$ 的六幂实验中，去掉原点附近不可能出现的二、三次项，并用两条四进制 Markov 链检验拟合出的多项式。计入检验点后，两组候选比值约为 $0.72221$、$0.96126$。其他候选仍可重拟合，逐点证书和全模尾界仍待证明。[体内检验点、必要条件与复算](../research_handoff/reports/grh_subpolynomial_linnik_six_breakthrough.md#packet-2-的必要条件与独立检验点)

### 工程 D：高频主干底座的 `comm_deps ≤ 16` 传递闭包速查表（`origin/main` `de423746b`）
在 `goldbach-proofs` 中提交证明前，`outside-guard.mjs closure` 强制要求传递依赖的社区模块总数 `comm_deps ≤ 16`：

| 主干已合并模块 | 含自身传递闭包大小 | 可否直接 `import`？ | 说明 |
| :--- | :---: | :---: | :--- |
| `Conjectures.Goldbach.FrontierGrhMediumZones` | **1** | ✅ 极轻 | GRH 中模圆法核心底座 |
| `Conjectures.Goldbach.GrhGoldbachExceptionDensity` | **1** | ✅ 极轻 | GRH 例外集密度底座 |
| `Conjectures.Goldbach.GrimmeltLogEndpoint` | **2** | ✅ 极轻 | GRH 短窗对数幂端点底座 |
| `Conjectures.Goldbach.FrontierSqrtModulusArcBand` | **3** | ✅ 极轻 | 平方根模长 $L^2$ 能量底座 |
| `Conjectures.Goldbach.QuarticProgressionGoldbachValues` | **5** | ✅ 安全 | 四次多项式 8 阶矩蓝图 |
| `Conjectures.Goldbach.LinnikTripleCenteredEnergy` | **17** | ❌ 超限（`17 > 16`） | 不可直接 `import`，只能借鉴其证明技巧 |
| `Conjectures.Goldbach.DyadicExceptionLittleOSqrt` | **17** | ❌ 超限（`17 > 16`） | 不可直接 `import`，只能借鉴其 Aquila 能量框架 |

---

## 第四部分：与我们 V3+ 主线研究的交叉启发矩阵

| 我们的 V3+ 研究方向（见 PR `#7017` / Discussion `#7071`） | 可直接复用的本仓库纯 Mathlib 模块 | 具体落地收益 |
| :--- | :--- | :--- |
| **GRH 短区间 Fejér–Gallagher 桥**（$K=6$ 突破次多项式 $\exp((\log N)^{1/2+\delta})$，$K=5$ 降至 $\eta > 0.2421$） | `FejerSamplingKit` + `AnalyticTricksKit` + `PlancherelMellinPrimeKit` | `fejer_identity` / `fejerKernel_le_inv_sq` 直接给出短区间 Fejér 窗核；`tiltedDirichletKernel` 绕开 Perron 截断；`gamma_vertical_energy` + `plancherel_L1_L2` 一步给出平滑显式公式的竖直 $L^2$ 能量！ |
| **逐点 $L^2$-Majorant 与局部大筛法**（纯 MPR $K=5$ 净余量 `+4.3%/+2.1%`） | `FejerSamplingKit`（`circlePoly_measure_sampling`）+ `FareySobolevKit` | 直接对主弧/采样点测度 $\mu$ 套 `circlePoly_measure_sampling`，把任意局部加权能量变成 10 行调用。 |
| **双线性 / Type-II 色散与次弧估计**（突破 GRH $K=4$ 的 $C_1$ 墙与 $\theta > 1/2$ 探索） | `VinogradovReciprocalKit`（`vinogradov_reciprocal_sum`、`separated_weighted_sum`） | 现成的 `AddCircle 1` Vinogradov 倒数和引擎，支撑 Vaughan 恒等式与双线性指数和的标准次弧估计，无需从头造轮子。 |
| **$\Lambda$-加权定理收尾转真素数 / Linnik 表示** | `PlancherelMellinPrimeKit`（`exists_prime_pair_of_mangoldtConv_gt`） | 1 行把任何超过 $4\sqrt{n}(\log n)^2$ 的 $\Lambda\ast\Lambda$ 下界转成真素数对存在性。 |
| **过紧切题（Cut）自动排雷与证伪** | `AnalyticTricksKit`（`observable_arbitrarily_late_above`） | 15 行 Kronecker 回归 + 控制收敛，专门秒杀常数/对数阶过紧的显式公式上界猜想。 |
