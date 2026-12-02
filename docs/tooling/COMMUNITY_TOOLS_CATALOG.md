# 弱哥猜与哥德巴赫社区实用工具分类总目录 / Community Tools Catalog

> **快照日期 / Snapshot**: `2026-12-01 22:12 CST`（同步上游 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 主干至 `538cf444f2`，锁定工具链：Lean `v4.36.0`、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。
>
> **定位与归属声明**：本文档仅做**导航索引、能力分类、依赖速查与互补选型对照**，**不拷贝**任何第三方 Lean 或脚本源码文件；所有第三方模块与工具的著作权、提交记录和许可证均归原作者及原仓库所有（完整致谢见 [`ATTRIBUTION.md`](../../ATTRIBUTION.md)）。凡标注「✅ 已纯 Mathlib 吸收重构入本仓 M17–M19」的条目，均已由本仓独立重写与推广为 0 社区依赖、通过 `local_check_proof` 与 `verify.py` 三公理审计的纯 Mathlib 工具模块。
>
> **使用前先看引导**：如果你要按具体数学/工程任务快速挑工具，请直接跳到 **[`TOOLKIT_GUIDE.md`](./TOOLKIT_GUIDE.md)**。

---

## 本仓 M17–M19 社区工具纯 Mathlib 吸收总表（来源与解决问题一目了然）

为方便社区直接零依赖复用，本仓已将 11 项高价值社区证明与工具提炼、一般化并独立重构进三个纯 Mathlib 模块（**0 社区依赖，全部通过 `verify.py` 238/238 三公理审计与 `to_delivery_fragment.py` 21/21 `local_check_proof` 守卫**）：

| 本仓纯 Mathlib 模块 | 核心吸收工具 / 公开声明 | 上游来源（模块 / PR / 讨论 / 作者） | 核心解决什么问题 |
| :--- | :--- | :--- | :--- |
| **[`SelbergSieveWheelKit.lean`](../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)** (M17) | `sqfree_mult_conv_eq_sum`、`selberg_lambda_abs_sum_identity` | `SelbergLambdaAbsSumIdentity`（主干 `3f0615adc`，`@Qmhou`） | 通用无平方乘性卷积合和与 Selberg 二维奇无平方筛权双和化单和 $\sum_{k<z}\prod_{p\mid k}\frac{p}{p-2}$ |
| **`SelbergSieveWheelKit.lean`** (M17) | `card_wheelAdmissible_eq_prod`、`squarefree_wheel_residue_bound` | `SquarefreeWheelResidueBound`（PR `#7147`，`@fuck-tecent`） | 任意无平方轮模 $W$ 的 Goldbach 容许剩余类精确 CRT 积公式与 $W\cdot\#U(W,n)\le \varphi(W)^2\prod_{p\mid\gcd(W,n)}\frac{p}{p-1}$ |
| **`SelbergSieveWheelKit.lean`** (M17) | `card_orderedPowerReps_le`、`card_orderedPowerReps_binary_six` | `OrderedPowerSumFibers`（PR `#7091`，`@cyanseek`） | 任意底数 $b\ge 2$ 有序 $r$-幂和表示重数统一界 $r!\prod_{j=1}^r(1+\lfloor\log_b j\rfloor)$；二进制 6 幂锐压至 `77,760` |
| **`SelbergSieveWheelKit.lean`** (M17) | `exists_exact_k_pow_two_sum`、`linnik_short_interval_bridge`、`linnik_finite_goldbach_bridge` | 主干 Linnik `K=11/12` 全段桥接族（`@RagdollSandrone`、`@cjxh21`、`@Ushuaia05`、`@mattsu2020`、`@baoxliu`） | 任意 $K\le M < 2^K$ 精确拆为 $K$ 个二幂之和，并将短区间素数定理与有限 Goldbach 覆盖直接桥接成 Linnik $K$-移位表示 |
| **[`ExplicitChebyshevMertensKit.lean`](../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)** (M18) | `chebyshev_psi_sub_theta_bounds`、`theta_err_le_of_psi_err`、`schoenfeld_theta_transfer` | `ExplicitPsiSubTheta`、`RhThetaBound`（主干 `3f0615adc`，社区作者） | 无条件显式素数幂差 $0\le\psi-\theta\le(\log 4)\sqrt{x}+2x^{1/3}\log x$ 及零外部 RH 依赖的 Schoenfeld $\psi\to\theta$ 转移 |
| **`ExplicitChebyshevMertensKit.lean`** (M18) | `primeRecipSumIoc_abel_eq`、`mertens_relative_error_envelope`、`mertens_absolute_limit_closure_of_tendsto`、`mertens_absolute_from_{div_log,rpow}_envelope` | `MertensAbelBridge`（`@yanshiqwq`）+ `MertensRHLimit`（讨论 `#7128` / PR `#7174`，`@COH2357`） | Abel 求和相对误差包络 + 零广义积分 $b\to\infty$ 极限收口至 Meissel–Mertens 常数 $M_0$，覆盖 `c·t/log t`（PNT）与 `c·t^α`（RH 幂次）闭式界 |
| **`ExplicitChebyshevMertensKit.lean`** (M18) | `strictSupportSum_bounds_iff_endpoints`、`closedSupportSum_bounds_Icc_of_endpoints` | `StepSumEndpoints`（PR `#7110`，`@yousizaitianqiong`） | 将连续区间 `(a, b]` / `[a, b]` 上的阶跃函数上下界（素数计数、Chebyshev、Mertens）精确归约为有限跳点 + 端点核查 |
| **`ExplicitChebyshevMertensKit.lean`** (M18) | `missing_residue_class_weighted_fourier_peak`、`missing_zero_class_fourier_peak_nat` | `MissingResidueFourier`（PR `#7039`，`@ZanyDReam`） | 任意非负加权有限集缺失任一剩余类 $r\bmod d$ 时，迫使存在非零有理频率 $1\le h < d$ 达峰值 $\ge(\sum w)/(d-1)$ |
| **[`OscillatoryIntegralSmoothingKit.lean`](../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)** (M19) | `oscIntegral_ibp`、`vdc_first_deriv_bound`、`vdc_second_deriv_abs_bound`、`vdc_cos_second_deriv_bound` | `TwistedPrimeSumGRH`（本仓 PR `#3` / 讨论 `#7167`，`@JasperHuwww`） | 彻底剥离 GRH 与显式公式依赖的纯 Mathlib van der Corput 一/二阶导数振荡积分消去界（含实部余弦推论） |
| **`OscillatoryIntegralSmoothingKit.lean`** (M19) | `integral_triSmoothKernel_eq_one`、`triSmoothMellin_eq_closed_form`、`triSmoothMellin_norm_le_min`、`triSmoothMellin_imag_axis_bound` | `GmSmoothingKernelMellin`（主干 `3f0615adc`，社区作者） | 紧支撑单位质量三角（Bartlett）平滑核精确复 Mellin 闭式与竖直带二次衰减界 $\le 4e^{\delta|\operatorname{Re}s|}/(\delta^2\|s\|^2)$ |
| **`OscillatoryIntegralSmoothingKit.lean`** (M19) | `card_prodFiber_le_divisors`、`card_closePairNeighbors_le_two_mul_D_mul_T`、`bilinear_closePair_mass_le`、`bilinear_nearDiag_mass_le` | `Type2ClosePairDivisorMass`（PR `#7187`，`@houmy555809`） | 控制 Type-II 双线性指数和中近邻（`0 < |m₁n₁-m₂n₂| ≤ D`）与全近对角（`|m₁n₁-m₂n₂| ≤ D`）除数计数与加权 $L^2$ 质量界 |

---

## 总览：六大工具分类体系 / Six-Category Taxonomy

| 分类编号 | 类别名称 | 典型适用场景 | 代表性工具（本仓 + 社区） |
| :---: | :--- | :--- | :--- |
| **Cat 1** | **弱哥猜（`1+1+1`）与 GRH / 有限验证适配桥** | 三素数定理、将 `grh-lean` 接到 Platt/FiniteRH、小偶数有限验证衔接与弱结果拆分 | `Migrated/Adapter/`、`calr3/ternary-goldbach` + `RSBounds`、`nisbenz/goldbach-grh-lean`（PR `#7068`）、弱结果拆分（PR `#6932`） |
| **Cat 2** | **圆法主次弧框架、核代数与 Ramanujan 展开** | 主次弧分解、局部模型转移、指数倾斜 Dirichlet 核、Farey 剖分、Fejér 大筛法、Mellin–Plancherel | 官方主干 26 工具模块 + 本仓 `FareySobolevKit` / `AnalyticTricksKit` / `VinogradovReciprocalKit` / `FejerSamplingKit` / `PlancherelMellinPrimeKit` |
| **Cat 3** | **筛法、轮模剩余类、除数欧拉积与素数对提取** | 无平方轮模计数、二维筛权下界、指定剩余类主项与 Vaughan Type-I/II、局部素数对提取 | `SquarefreeWheelResidueBound`、`GsfLogPowerLower` 族、`LocalizedPrimeWeightExtraction` + 本仓 `ArithProgCircleKit` / `FiberGaussCircleKit` / `PrescribedResiduePacketsAC` |
| **Cat 4** | **显式素数分布、RH-Mertens 与中心化 BV** | $\psi/\theta/\text{Mertens}$ 显式界、参数化 RH 接口、$\sigma < 1/2$ 中心化 BV、BMOR 零点和 | `MertensRHLimit`、`CenteredBVSubHalf`、`CenteredTriangleReduction` 族、BMOR 零点和、显式零区域地基 |
| **Cat 5** | **高阶矩、多项式能量、Type-II 格点、Linnik 与数字集** | 多项式 6/8 阶矩、立方弦谱、Linnik 幂和重数与零对角优控、Type-II `(2,3)` 格、数字集 Fourier 峰值、交叉相交族 | `OrderedPowerSumFibers`、`Hua/HughesWooley`、`MomentLadder` 族、`FourDistinctBlockSpectrum`、`Type2*` 七模块簇、`digital-additive` + 本仓 `PolynomialMomentBarrierKit` / `LinnikZeroDiagMajorantKit` / `QuadraticStructuralDecompKit` / `GreedyHittingSet` |
| **Cat 6** | **多 Agent 协作、编译构建、剪枝与提交前核验工程** | 大命题多 Agent 协同、秒级增量编译、静态守卫与 `comm_deps ≤ 16` 检查、20 分钟内核回放预算评估、`.olean` 剪枝 | `goldbach-proof-teams`（PR `#7124`/`#7144`）、`goldbach.py` 修复（PR `#7096`）、`WESSELL0` 审计包、`lean-prune-tools`、`goldbach-agent` + 本仓 `scripts/` 与 `verify.py` |

> **核验状态图例**：
> - ✅ **主干已合入**：源码已在 `goldbach-proofs` `main`（是否可在线上任务中直接 `import` 仍以平台最新 `verified-imports.json` 为准）。
> - 🟡 **PR/讨论在审**：已公开提交并通过作者本地 Lean 4.36.0 核验，处于社区审阅或待入受信索引阶段。
> - 📦 **外部独立仓 / Gist**：独立仓库或 Gist 开源，通过固定 commit 与本地/CI 脚本复现。

---

## Cat 1：弱哥猜（`1+1+1`）与 GRH / 有限验证适配桥

聚焦于**三素数弱哥德巴赫猜想、弱陈氏/弱结果拆分、以及将 `lsernau/grh-lean` 无缝对接到各类显式/有限前提接口**的桥梁工具。

| 工具 / 模块 | 作者 & 来源 | 核心能力与公开声明 | 依赖与核验状态 |
| :--- | :--- | :--- | :--- |
| **`Migrated/Adapter/GRH.lean`** | `@NanachiKyubey` · `goldbach-proofs` `lean/Migrated/Adapter/GRH.lean` | 将无条件 `grh-lean`（`Main`）直接转化为 `calr3` 弱哥猜的 `PlattGRH`（`plattGRH_of_grh`）与任意高度 `RSBounds.Goals.FiniteRH A`（`finiteRH_of_grh`、`finiteRH_rs75`），导出消除 `PlattGRH` 后的 `ternary_goldbach_large_of_grh`（$n \ge 10^{27}$）与 `ternary_goldbach_of_grh` | ✅ 主干已合入；仅标准三公理 |
| **`Migrated/Adapter/SmallEvenInputBinaryGoldbach.lean`** | `@NanachiKyubey` · `goldbach-proofs` `lean/Migrated/Adapter/SmallEvenInputBinaryGoldbach.lean` | 统一 `Visio-Vanitas` `k2` 的严格上界前提 `SmallEvenPremise`（$N < 4\cdot 10^{18}$）与 `calr3` 的闭上界前提 `BinaryGoldbachInput`（$N \le 4\cdot 10^{18}$）：提供 `binaryGoldbachInput_of_k2SmallEven` 与无端点版 `binaryGoldbachInput_of_k2SmallEvenLe` | ✅ 主干已合入；仅标准三公理 |
| **`calr3/ternary-goldbach` + `Garald1/RSBounds`** | `@calr3` & H. A. Helfgott · `lean/Migrated/calr3/ternary-goldbach` | Helfgott 三素数定理完整工具基建：<br>• `Ladder/`：至 $10^{27}$ 的 $2.54\times 10^8$ 阶 Proth 素数阶梯（`3^((c-1)/2) ≡ -1 mod c`，纯内核 `decide +kernel` 验证，无 `native_decide`）；<br>• `Prelim/PsiSieve*`：`[12, 5\cdot 10^7)` 内核位筛验证 $\psi/\theta$；<br>• `Helfgott/`：光滑核 $\eta_+, \eta_*$ 与圆法显式主次弧；<br>• `RSBounds`：`PsiCert`（$[1500, 10^{10}]$ 满足 $|\psi(x)-x|\le 0.8\sqrt{x}$）、`MoebiusCert`、Ramaré `0.03/\log x` 与前 29 个零点证书 | ✅ 已迁移至 `Migrated/`，2,439 模块，仅标准三公理 |
| **`nisbenz/goldbach-grh-lean`（Waves 0–64）** | `@eequaled` · PR [`#7068`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7068) & [`nisbenz/goldbach-grh-lean`](https://github.com/nisbenz/goldbach-grh-lean) | 显式 GRH 弱哥猜 + 二元哥猜例外集工具箱（69 个 Lean 4.36.0 模块）：<br>• `Goldbach.FiniteMillion`：纯内核验真 $4 \le n \le 10^6$ 全部 499,999 个偶数；<br>• `Goldbach.GrhPlattBridge`：`lsernau/grh-lean` 到 Platt GRH 的陈述级桥接；<br>• `attack/`：验证优先攻击框架（claim/blocker 图谱、`goldbach_adapter.py`、60 位区间算术复算器） | 🟡 Open PR `#7068`；Lean 4.36.0 零 `sorry`、零 `native_decide` |
| **弱结果拆分 #1（`weak-chen-bounds` + 有限左锚覆盖）** | `@NanachiKyubey` · PR [`#6932`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6932) | 面向弱陈氏 `1+1.7693`、孪生 `1-1.715218` 与 $4\cdot 10^{18}$ 以上左锚有限区间覆盖的标准化拆题接口与复用模板 | ✅ 主干已合入 |
| **无外部计算前提的有限轮筛 `FiniteG3`（$1+3$ 至 $2.59\times 10^{19}$）** | `@SomeoneKong` · [`Visio-Vanitas/buchstab-switching` PR `#27`](https://github.com/Visio-Vanitas/buchstab-switching/pull/27) & PR `#18` | 源自 `goldbach-proofs` 轮模素数表框架：不枚举偶数，用模 `30030` 十二基类素数表 + 整数化 Richert 权重，在纯 Lean 内核（零 `native_decide`）无条件证完 $4 \le N \le 2.59\times 10^{19}$ 的 `1+3`（PR `#18` 证完 $1+4$ 至 $4.35\times 10^{19}$），可彻底消除小偶数段外部算力前提 | 📦 外部仓 PR；纯 Mathlib 零 `sorry` |

---

## Cat 2：圆法主次弧框架、核代数与 Ramanujan 展开

### 2.1 上游主干 26 个官方可导入圆法工具模块

来自 `goldbach-proofs` 主干笔记 [`research/notes/goldbach-import-tools-2026-11-29.md`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/research/notes/goldbach-import-tools-2026-11-29.md)、[`goldbach-ramanujan-expansion-2026-11-30.md`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/research/notes/goldbach-ramanujan-expansion-2026-11-30.md) 与 [`goldbach-model-transfer-2026-11-30.md`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/research/notes/goldbach-model-transfer-2026-11-30.md)（全部在 Lean `v4.36.0` 通过 `lake build`、`check_goldbach_tool.py` 与三公理审计）：

| 子组 | 模块名（`Conjectures.Goldbach.*`） | 核心能力 | 社区依赖 |
| :--- | :--- | :--- | :---: |
| **纯 Mathlib 卷积与相位基础**（9 个） | `RepresentationWeightBridge`、`ConvolutionBasics`、`ConvolutionAlgebra`、`PhasePeriodicity`、`PrimeWeightBasics`、`MajorArcResidueSplit`、`LogPowerLittleO`、`RamanujanSumBasics`、`HarmonicBounds` | 素数对计数与对数权卷积夹逼；任意权卷积代数与 Cauchy–Schwarz；相位 `E` 与指数和 `S` 周期恒等式；剩余类拆分 `Sres`；`n^a (log n)^m = o(n)`；Ramanujan 和 `cR` 除数展开（注意 `cR 1 k = 2` 退化）；调和和精确上下界（`harm n ≤ log n + 5/6`） | **0** |
| **主次弧双线性与单点判据**（9 个） | `MinorBilinearSupport`、`MajorBilinearSupport`、`WeightArcSplit`、`MinorMarginToGoldbach`、`MajorUpperToGoldbach`、`HighWeightMajorUpperToGoldbach`、`HighWeightMajorUpperFromFull`、`BudgetLittleO`、`FullGoldbachFromMinor` | 任意截断 `K` 的主/次弧双线性分解与低段显式预算；任意权主次弧等价；$K+1 \le n^{1/3}$ 时总预算 `o(n)`；将有限核验 + 主弧下界 + 带符号次弧下界拼成全体偶数接口 | **1–9** |
| **主弧局部模型与 Ramanujan 转移链**（8 个） | `RamanujanSumBounds`、`MajorArcLocalModel`、`MajorArcResidueModel`、`ResidueDiagonalSplit`、`ResidueASumRamanujan`、`MajorArcTotalExpansion`、`MajorArcRamanujanExpansion`、`MajorArcModelTransfer` | `‖cR q k‖ ≤ gcd(q,k)`；`2 Q(n)^2 < n` 下主弧精确裁剪分解与边界误差；按约化分子求和得 Ramanujan 模型 `ramModel`；局部模型逼近 `‖S(a/q+β) - M(β)‖ ≤ e` 精确转移至奇异级数主项 `cR q n · M^2` 与显式误差 | **1–10** |

### 2.2 本仓自有纯 Mathlib 圆法与解析引擎（0 社区依赖，全量 `verify.py` 通过）

| 本仓模块（`lean/GoldbachCircleToolkit/`） | 核心能力（与上游 26 模块高度互补） |
| :--- | :--- |
| [`FareySobolevKit.lean`](../../lean/GoldbachCircleToolkit/FareySobolevKit.lean) | 完整 $[0,1]$ Farey 序列剖分（含 Bézout 后继与区间积分切分）、无平方 Euler 乘积上界、以及 Farey 弧上的 Gallagher–Sobolev 短窗口包络 `short_window_sobolev_envelope` |
| [`AnalyticTricksKit.lean`](../../lean/GoldbachCircleToolkit/AnalyticTricksKit.lean) | Kronecker/Bohr 可数相位同时回归（显式公式证伪神器）、零三角函数单位圆亏损、以及**指数倾斜 Dirichlet 核 `tiltedDirichletKernel`**（绕开 Perron 阶跃积分） |
| [`VinogradovReciprocalKit.lean`](../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) | 纯 `AddCircle 1` 球堆积法（无需排序）证明完整 **Vinogradov 倒数和引理 `vinogradov_reciprocal_sum`**（次弧与双线性 Type-I/II 心脏） |
| [`FejerSamplingKit.lean`](../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean) | Fejér 核精确三角展开与二次衰减界、以及面向**任意有限测度 $\mu$** 的 Sobolev–Gallagher 大筛法采样 `circlePoly_measure_sampling` |
| [`PlancherelMellinPrimeKit.lean`](../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean) | 具体积分版 $L^1 \cap L^2$ Plancherel 等距、复 Mellin–Laplace 变换、竖直 Gamma 能量及二阶矩、以及 1 行 von Mangoldt 素数幂修剪桥 `exists_prime_pair_of_mangoldtConv_gt` |

---

## Cat 3：筛法、轮模剩余类、除数欧拉积与素数对提取

| 工具 / 模块 | 作者 & 来源 | 核心能力与公开声明 | 社区依赖 | 状态 |
| :--- | :--- | :--- | :---: | :---: |
| **`SquarefreeWheelResidueBound`** | `@fuck-tecent` · PR [`#7147`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7147) | 推广固定轮模证书到任意无平方轮模 $W \ge 2$ 与目标 $n$：$W \cdot \#U(W,n) \le \varphi(W)^2 \prod_{p\mid\gcd(W,n)} \frac{p}{p-1}$，含 CRT 单射与因子乘积辅助引理 | **0** | 🟡 Open PR（✅ 已吸收重构入本仓 M17） |
| **`SelbergLambdaAbsSumIdentity` / `SelbergTwinG1Lower`** | `@Qmhou` / `@BFvX` · `goldbach-proofs` 主干 `3f0615adc` | 奇无平方 Selberg 筛权双和化单和恒等式（`@Qmhou`，纯 Mathlib）与孪生/二维 Selberg 筛权和 `G1` 下界（`@BFvX`，1,419 行纯 Mathlib） | **0** | ✅ 主干已合入（前者已推广重构入本仓 M17） |
| **`GsfLogPowerLower`** | `@Xiaobai-cat` · PR [`#6695`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6695) / 讨论 `#6696` | 奇无平方二维筛权和 $G_{\mathrm{sf}}(z) = \sum_{k\le z\text{ 奇无平方}}\prod_{p\mid k}\frac{2}{p-2}$ 的无条件刀锋下界：$\forall \eta > 0,\; G_{\mathrm{sf}}(z) \ge c(\log z)^{2-\eta}$（含定指数 `1.7` 实例） | **0** | 🟡 Open PR |
| **`DivisorEulerProducts`** | `@Xiaobai-cat` · PR [`#6681`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6681) / 讨论 `#6682` | 二维筛法局部权重 $g(k)=\prod_{p\mid k}\frac{2}{p-2}$ 的乘性、除数拆解、Euler 乘积与 Rankin 尾估计 | **0** | 🟡 Open PR |
| **`PrimeHarmonicAsymptotic`** | `@Xiaobai-cat` · PR [`#6678`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6678) / 讨论 `#6679` | 由 `Chebyshev.theta` PNT + Abel 求和证明 $|\sum_{p\le y} 1/p - \log\log y| \le \frac{1}{10}\log\log y$ 及双侧 Mertens 乘积窗 $\prod_{5\le p\le y}(1-2/p)$ | **0** | 🟡 Open PR |
| **`ConditionalSurplusAssembly`** | `@Xiaobai-cat` · PR [`#6683`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6683) / 讨论 `#6684` | 参数化解析覆盖前提 → 5 幂盈余冻结命题的条件总装模板 | 轻量 | 🟡 Open PR |
| **`LocalizedPrimeWeightExtraction`** | `@MorningStar0709` · PR [`#6868`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6868) / 讨论 `#6876` | 对任意有限集 `I : Finset ℕ` 与非素数处为零的权 `w`，局部卷积 $\sum_{p\in I} w(p)w(n-p) > 0 \implies \exists p\in I,\; p, n-p$ 均素 | **0** | 🟡 Open PR |
| **本仓 `ArithProgCircleKit` + `FiberGaussCircleKit` + `PrescribedResiduePacketsAC` + `SelbergSieveWheelKit`** | 本仓独立原创与纯 Mathlib 吸收重构（[`lean/GoldbachCircleToolkit/`](../../lean/GoldbachCircleToolkit/)） | 指定剩余类一致 Vaughan Type-I 界、一般模单位纤维 Plancherel 恒等式与 $q$-缩放 GRH $N^{1/3}$ 配平、全模互素奇异级数一致下界 $> 1/2$（奇模 $> 1$）、模 $q$ 精确 Vaughan 恒等式、通用无平方乘性卷积与 Selberg 筛权恒等式，以及任意无平方轮模 CRT 精确积与 $\varphi(W)^2$ 上界 | **0** | ✅ 本仓 `verify.py` 全通 |

---

## Cat 4：显式素数分布、RH-Mertens、扭曲素数和与中心化 BV

| 工具 / 模块 | 作者 & 来源 | 核心能力与适用边界 | 社区依赖 | 状态 |
| :--- | :--- | :--- | :---: | :---: |
| **`MertensRHLimit` & `COH2357/goldbach-094-cert`** | `@COH2357` · 讨论 [`#7128`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7128)（PR `#7174` 因上游 `gap-of-file` 规则要求对应开放 gap 而关闭）& 讨论 [`#7183`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7183)（[`COH2357/goldbach-094-cert`](https://github.com/COH2357/goldbach-094-cert)） | `MertensRHLimit` 以 `hRH` 为显式参数证 $x \ge 10^{19}$ 处 $|\sum_{p\le \lfloor x\rfloor} 1/p - (\log\log x + M_0)| \le 10^{-6}/\log x$（其零广义积分 $b\to\infty$ 极限收口核心已抽象重构入本仓 M18）；`goldbach-094-cert` 面向 Büthe `0.94` 数值壁垒证书与 MVA 区间校验 | 5（受信） / 外部仓 | 📦 讨论 & 外部仓（极限收口已入本仓 M18） |
| **`TwistedPrimeSumGRH`** | `@JasperHuwww` · 讨论 [`#7167`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7167) / 本仓 PR `#3`（[`lean/TwistedPrimeSumGRH/`](../../lean/TwistedPrimeSumGRH/)） | GRH 下扭曲特征和、剩余类和与有理点 $a/q$ 附近 `N^ε` 界（25/25 公开声明公理洁净并过 `local_check_proof`）；其 van der Corput 一/二阶导数检验已解耦重构入本仓纯 Mathlib M19 | 2（`GmSmoothedExplicitFormula`） | ✅ 已合入本仓（VdC 已解耦入 M19） |
| **`MajorArcGRH`** | `@JasperHuwww` · 本仓 [`lean/TwistedPrimeSumGRH/MajorArcGRH.lean`](../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)，指南 [`docs/MAJOR_ARCS_GRH.md`](../MAJOR_ARCS_GRH.md) | GRH 下主弧积分：`major_arc_integral(_prime)` 把主弧上 $S_1S_2$ 换成模型 $(\mu(q)/\varphi(q))^2T_1T_2$ 对任意有界权 $\Phi$ 的积分误差 $\le 24K_m B\,Q^{5/2}\sqrt N\log^2N(\log N+1)$；`singular_integral`；二元主项 `major_arc_binary(_prime)`。θ 权版即平台题面写法（`rfl`）；`MajorArcDesk.lean` 给出题面 $\int_0^1 1_{\mathfrak M}$ 形式（`integral_deskArcs`，需 $2Q^2<M$）；`MajorArcSingular.lean` 给出多位移主弧积分、截断奇异级数下界与主弧积分下界 | **1**（基于 `TwistedPrimeSumGRH`） | 🟡 PR 待审 |
| **`ShortWindowImprovedDensity` & `LiLiuSquareRootExceptionalSet`** | `@Yukk325` / `@AaronZhu-dev` · `goldbach-proofs` 主干 `3f0615adc` | GRH 下短区间改进密度定理（6,041 行，仅 1 社区依赖 `FrontierGrhMediumZones`）与 Li–Liu 平方根级例外集骨架 | 1+ | ✅ 主干已合入 |
| **`BvEndpointSplit` / `B22TerminalPrimeReduction` / `FiniteMajorPhaseBmorTailCutoff` / Ratios 条件三件套** | `@waaccll1123-sudo`、`@woshishabi-dashabi`、`@skayla2007`、`@rachovsky` 等 · `goldbach-proofs` 主干 `3f0615adc` | Bombieri–Vinogradov 端点切分、B22 终端素数归约、BMOR 尾截断有限主弧相位误差、以及 `RatiosConditionalPointwise` / `RatiosPrimeConductorPointwise` / `RatiosUniformPrimePairs` 条件比率接口 | 轻量 | ✅ 主干已合入 |
| **`CenteredBVSubHalf`** | `@minjie703-lab` · PR [`#6924`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6924) | 对任意固定 $\sigma < 1/2$ 证中心化最坏剩余类 Bombieri–Vinogradov：$\sum_{q\le X^\sigma} \max_{(a,q)=1} |\psi(X;q,a) - \psi_{\mathrm{coprime}}(X,q)/\varphi(q)| \le C X/(\log X)^A$（关键一步 `centered_le_two_endpoint`） | **1** (`UnconditionalShort`) | 🟡 Open PR |
| **`CenteredTriangleReduction` / `CenteredTriangleRhBound` / `RhPsi1Explicit`** | `@wuduanduan` · PR [`#6677`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6677) | 中心化 von Mangoldt 三角双和 $\sum (\Lambda(a)-1)(\Lambda(b)-1)$ 精确归约至单和 $\sum (\Lambda(a)-1)(\psi(N-a)-(N-a))$，配套显式 RH 界与 $\psi_1$ 显式误差 | **0–2** | 🟡 Open PR |
| **BMOR 显式加权零点和 & 显式零区域地基** | `@Marscarponetomako` (PR [`#6149`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6149)) / `@zzxxyy2007` (PR [`#6867`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6867)) | BMOR 显式加权零点和参考证明；显式零区域与 Mertens 常数求值地基 | Research 工件 | 🟡 参考工件 |
| **严格素数和端点判据与 Mertens 分段误差归约** | `@yousizaitianqiong` · PR [`#7110`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7110) | 严格素数和端点判据，并将 Mertens 分段误差界做清晰归约 | **0** | 🟡 Open PR（✅ 严格/闭端点判据已吸收重构入本仓 M18） |
| **本仓 `ExplicitChebyshevMertensKit` + `OscillatoryIntegralSmoothingKit`** | 本仓独立重构与扩展（[`lean/GoldbachCircleToolkit/`](../../lean/GoldbachCircleToolkit/)） | 无条件 $\psi-\theta$ 桥 + Schoenfeld $\theta$-转移、Mertens Abel + 零广义积分 $b\to\infty$ 极限收口（`c·t/log t` 与 RH `c·t^α` 闭式）、严格/闭阶跃端点判据、纯 Mathlib van der Corput 一/二阶导数检验与三角平滑核复 Mellin 闭式/二次衰减 | **0** | ✅ 本仓 `verify.py` 全通 |

---

## Cat 5：高阶矩、多项式能量、Type-II 格点、Linnik 与数字集

| 子方向 | 工具 / 模块 | 作者 & 来源 | 核心能力与公开声明 | 社区依赖 | 状态 |
| :--- | :--- | :--- | :--- | :---: | :---: |
| **Linnik 二幂移位** | **`OrderedPowerSumFibers`** | `@cyanseek` · PR [`#7091`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7091) / 讨论 `#7093` | 任意底数 $b\ge 2$、长度 $r$ 的幂和有序表示重数统一上界 $r!\prod_{j=1}^r(1+\lfloor\log_b j\rfloor)$；**$r=6,b=2$ 从 518,400 锐减至 77,760**（可直连 `#7134` 丰富位移计数） | **0** | 🟡 Open PR（✅ 已吸收重构入本仓 M17） |
| **Linnik 二幂移位** | **Linnik `K=11/12` 全段桥接族 + 本仓 `SelbergSieveWheelKit` / `LinnikZeroDiagMajorantKit`** | `@RagdollSandrone`、`@cjxh21`、`@Ushuaia05`、`@mattsu2020`、`@baoxliu`（主干 `3f0615adc`）& 本仓 [`SelbergSieveWheelKit.lean`](../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) / [`LinnikZeroDiagMajorantKit.lean`](../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean) | 精确 $K$ 项二幂拆分、短区间素数定理与有限 Goldbach → Linnik $K$-移位桥（已一般化至任意 $K$ 并重构入本仓 M17）；叠加偶/奇二幂单一项零对角 Parseval 与带符号 `L² + Re(H)` 次弧优控桥 | **0** | ✅ 主干 / ✅ 本仓全通 |
| **多项式高阶矩 & 障碍** | **`HuaCubicIntervalEighthMoment` / `HughesWooleyCubicEighthMoment`** | `@m-rui001` · PR [`#6875`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6875) / `#6847` / `#6849` | 三次整系数多项式的区间 Hua 8 阶矩 $I_8 \ll N^{5+\varepsilon}$、任意支撑 $A \subseteq [1,M]$ 的 Hughes–Wooley 8 阶矩 $I_8(P,A) \ll M^{1+\varepsilon}|A|^4$ 及稀疏双参数 $L^6/L^8$ | 极轻 | 🟡 Open PR |
| **多项式高阶矩 & 障碍** | **`MomentLadder` / `CubicPairSumFibre` / `GmUnsmoothingReduction`** | `@Slouchwind` · 讨论 `#6863` / `#6670` / `#6664` | 有限指标集矩阶梯、立方对和纤维计数与去平滑归约模块 | 待审模块 | 🟡 待审 |
| **多项式高阶矩 & 障碍** | **`FourDistinctBlockSpectrum` / `RatioChordAndGcdBudget`** | `@Flatseafly` · 讨论 `#7063` / `#7078`（[`goldbach-eighth-moment-notes`](https://github.com/Flatseafly/goldbach-eighth-moment-notes/tree/feat/cubic-spectrum-chord-toolkits)） | 多块交叉八次矩去对角化、有限域对称谱、立方弦有限差分、比例弦与 GCD 预算 | **0** | 📦 外部仓 0 `sorry` |
| **多项式高阶矩 & 障碍** | **本仓 `PolynomialMomentBarrierKit` + `QuadraticStructuralDecompKit` + `PolynomialEnergyKit` + `WeylDifferencingHuaKit`** | 本仓独立原创（[`lean/GoldbachCircleToolkit/`](../../lean/GoldbachCircleToolkit/)） | 全 $r\ge 2$ 通用二次黑盒矩 $1/2$ 障碍、修复版贪心重整除纤维剥离、全次数 $\deg P \ge 2$ 差分核与 $E_2/E_3$、Eisenstein $\mathbb{Z}[\omega]$ 范数界 $\le 6\tau(M)$、双引擎 $q_{\mathrm{res}}$ 精确对冲，以及全次数 Weyl 差分与 Hua 引理 | **0** | ✅ 本仓全通 |
| **Type-II 双线性 `(2,3)` 格与近邻质量** | **`Type2ClosePairDivisorMass`** + **`Type2BlockSieve` / `Type2NonzeroLatticeMass` / `Type2ConductorBudget` / `Type2PrimePowerRemoval` / `Type2EffectiveModulusTransfer` / `Type2FourierWindowBound` / `Type2IntegratedResidueBlock`** | `@houmy555809` (PR [`#7187`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7187)) / `@z1074797591-spec`（讨论 `#6618`–`#6762`） | PR `#7187` 近邻（`0 < |m₁n₁-m₂n₂| ≤ D`）除数质量与加权双线性界（✅ 已推广重构入本仓 M19，含对角完整近对角界）；`@z1074797591-spec` 七模块簇覆盖偶阶 Bonferroni 分块筛、非零格频计数、导子预算、素数幂剥离误差、有效模数转移与周期核整块积分 | **0–1** | 🟡 Open PR / 待审（近邻质量已入本仓 M19） |
| **数字受限与组合** | **有理 Fourier 峰值 & 精确数字失配计数** | `@ZanyDReam` · PR [`#7039`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7039) | 缺失零剩余类迫使非零有理 Fourier 峰值 $\ge |P|/(d-1)$（✅ 已推广至任意非负加权与缺失类并重构入本仓 M18）；相邻数位分组的首次兼容对损失精确计数（`research/digital-additive/`） | **0** | 🟡 Open PR（Fourier 峰值已入本仓 M18） |
| **数字受限与组合** | **`CrossIntersectionRectangles` + 本仓 `GreedyHittingSet`** | `@wjc1207` (`#6673`) / 本仓 [`GreedyHittingSet.lean`](../../lean/GoldbachCircleToolkit/GreedyHittingSet.lean) | 均基于纯 Mathlib 确定性贪心剥离/命中集引擎（零概率测度依赖），分别面向交叉相交族同质矩形与加性组合稀疏基覆盖 | **0** | 🟡 待审 / ✅ 本仓全通 |

---

## Cat 6：多 Agent 协作、编译构建、剪枝与提交前核验工程（`C-O` 工具）

| 工具 / 仓库 | 作者 & 来源 | 解决什么痛点 / 核心能力 | 状态 |
| :--- | :--- | :--- | :--- |
| **`additional_proofs` 可审计重验归属台** | `@muxkin` · PR [`#7194`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7194)（主干 `f74dd9ac5`） | 平台支持同一命题下多份独立重验通过的 `additional_proofs` 与可审计归属记录，保留更短/更轻依赖的后续优化证明 | ✅ 主干已合入 |
| **`goldbach-proof-teams` Skill** | `@KeWang0622` · PR [`#7124`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7124)（已合并）& PR [`#7144`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7144) | 平台官方合并的七步多智能体攻坚大命题工作流（可达性评估 → 纸面决策 → 可编译占位骨架 → 并行证接口 → 独立核验 → 顶层提交）：含签名强绑定 `assemble.py` 与支持零公理/冻结头检查的 `validate_proof.py`（PR `#7144` 审阅加固） | ✅ 已合并 + 🟡 增强 PR |
| **`goldbach.py` 五大故障修复 & 冷检出构 GRH 修复** | `@YuHengjie` (PR [`#7096`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7096)) / `@Skylloolo` (PR [`#6946`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6946)) | 修复 release 残留 `Task*.lean` 桩、损坏租约文件报错、`ResearchSupport.Defs` 误报、`status --wait` 瞬时 503 退避与冷检出构建 `Main`/`Statements` | 🟡 Open PR |
| **20 分钟内核回放预算基准 & 轻量守卫包** | `@WESSELL0` · 讨论 [`#7159`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7159)（[`goldbach-lean4-contributions`](https://github.com/WESSELL0/goldbach-lean4-contributions)） | 55 次零罚分合并实战沉淀：`guard_check.py` 静态守卫检查，以及针对 Clean-Room 20 分钟（1,200 s）`CheckLemma` 内核回放上限的 `decide +kernel` 传递重量实测评估方法 | 📦 外部仓公开 |
| **Cut 图审计 / 无用前提拒绝 / 顾问式等价 Lint / 证书契约** | `@LarrySue` (PR `#6657`) / `@takomitkm` (PR `#6662`/`#6665`) / `@lyl7780` (PR `#6626`) | de Bruijn 扫描拒斥无用前提 `reduce-waste`；只读 SQLite Cut 图审计；跨文本命题等价提示；窗口区间证书生成器与格式契约 | 🟡 Open PR |
| **`lean-prune-tools`** | `@Visio-Vanitas` · [`Visio-Vanitas/lean-prune-tools`](https://github.com/Visio-Vanitas/lean-prune-tools) | 零依赖 Python + `Init`-only 正确性证明的 `.olean` 常量图死模块剪枝器（`olean-prune`），以及毫秒级 SQLite 模块导入图索引与依赖环检查器（`import-index`） | 📦 外部仓公开 |
| **`goldbach-agent`** | `@wufangsihan-bit` · [`wufangsihan-bit/goldbach-agent`](https://github.com/wufangsihan-bit/goldbach-agent) | 面向无本地 Lean 算力设备的 8 站猎手、空真前提检测器（`vacdet.py`）、批量 tactic hammer 与基于 GitHub Actions 的远程 Lean 40 秒编译流水线 | 📦 外部仓公开 |
| **本仓工程脚本套件（`scripts/` + `verify.py`）** | 本仓独立原创（[`scripts/`](../../scripts/)） | `build_grh_stub.py`（本地 GRH 轻量编译桩，从分钟级提速至 10–25 秒）、`compile_fast.py`、`assemble_module.py`、`verify_full_mathlib.py`、`check_guards.py`、`scan_open_gaps.py`、`to_delivery_fragment.py`（21/21 模块过上游 `local_check_proof`）、`verify.py`（238/238 三公理审计） | ✅ 本仓全通 |

---

## 与本仓模块的功能互补速查表

| 你手头的子问题 | 优先直接用本仓纯 Mathlib 模块（0 外部依赖，21/21 过 `local_check_proof`） | 再视情况配合社区工具模块 |
| :--- | :--- | :--- |
| 弱哥猜 `1+1+1` 接入 GRH 或对接 $4\times 10^{18}$ | `scripts/build_grh_stub.py`（本地秒编） | `Migrated/Adapter/{GRH,SmallEvenInputBinaryGoldbach}.lean`、`calr3/ternary-goldbach`、`PR #7068` |
| 主弧精确分解、Ramanujan 和与局部模型转移 | `FareySobolevKit`、`PrescribedResiduePacketsAC`、`CongruenceVarianceCircleKit` | 官方主干 26 模块（`MajorArcRamanujanExpansion`、`MajorArcModelTransfer`） |
| 次弧 Vinogradov 倒数和 / Kloosterman 色散 / 振荡积分与平滑核 | `AnalyticTricksKit`、`VinogradovReciprocalKit`、`FejerSamplingKit`、`PlancherelMellinPrimeKit`、`KloostermanDispersionKit`、`OscillatoryIntegralSmoothingKit`（M19：VdC + 三角核 Mellin + Type-II 近邻质量） | `Type2*` 七模块簇（若攻 Type-II `(2,3)` 格）、`TwistedPrimeSumGRH`（若需 GRH 点态扭曲素数和） |
| 轮模筛法、Selberg 筛权恒等式与指定剩余类 | `SelbergSieveWheelKit`（M17：Selberg 奇无平方恒等式 + 任意无平方轮模 CRT 界）、`ArithProgCircleKit`、`FiberGaussCircleKit`、`PrescribedResiduePacketsAC` | `SelbergTwinG1Lower`、`GsfLogPowerLower`、`PrimeHarmonicAsymptotic`、`LocalizedPrimeWeightExtraction` |
| Linnik 幂和重数、$K$-移位桥、零对角 Parseval 与次弧带符号优控 | `SelbergSieveWheelKit`（M17：任意底数幂和重数 + 6 幂 `77,760` + 精确 $K$ 项二幂拆分与短区间/有限 Goldbach 桥）、`LinnikZeroDiagMajorantKit`、`FejerSamplingKit` | 主干具体 $K=11/12$ 实例模块 |
| 多项式 6/8 阶矩、障碍判定、重因子剥离与全次数 Weyl–Hua | `PolynomialMomentBarrierKit`、`QuadraticStructuralDecompKit`、`PolynomialEnergyKit`、`WeylDifferencingHuaKit` | `Hua/HughesWooleyCubicEighthMoment`、`MomentLadder`、`FourDistinctBlockSpectrum` |
| 显式 $\psi/\theta/\text{Mertens}$ 极限收口、阶跃端点与缺失类 Fourier 峰值 | `ExplicitChebyshevMertensKit`（M18：$\psi-\theta$ + Schoenfeld $\theta$ + Mertens 零广义积分极限收口 + 严格/闭阶跃端点 + 加权缺失类 Fourier 峰值）、`PlancherelMellinPrimeKit` | `COH2357/goldbach-094-cert`（$[10^{12},10^{19}]$ 数值壁垒）、`CenteredBVSubHalf`、`CenteredTriangleReduction`、`ShortWindowImprovedDensity` |
| 多 Agent 攻坚、编译加速与提交前零失误质检 | `scripts/build_grh_stub.py`、`compile_fast.py`、`verify_full_mathlib.py`、`check_guards.py`、`to_delivery_fragment.py` | `goldbach-proof-teams`（PR `#7124`/`#7144`/`#7243`）、`WESSELL0` 回放预算评估、`lean-prune-tools` |

---

## 2026-12-01 晚间最新已合入证明引用与关联速查表（`18:56–22:12 CST`，上游至 `538cf444f2`）

为推进讨论 [#7226](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7226)（统一公共工具库、引用索引与半成品接力区 RFC），下表对 `2026-12-01 18:56–22:12 CST` 新合入主干的 22 条验证/归档证明及最新待审工具/研究 PR 做源码级 `import`、头部引用与跨工作关联标注：

### 1. 显式标注引用 + 实质跨工作串联（7 组，引用规范典范）

| 时间 | 主干证明 / Commit（行数） | 作者 | 显式引用 | 核心导入与文献/讨论关联 |
| :--- | :--- | :--- | :---: | :--- |
| `22:12` | [`B13ResidualShortWindowConcentration`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/538cf444f2) (`27,209L`) | `@dcyysoft` | ✅ | 导入 5 个社区模块（`B13*` 三件套 + `FareyHyperbolaRectangles` + `MixedB13ShortEvenMean`）；文件头致谢 `@skayla2007`、`xuanyou-li`、`PR #2489`；直连讨论 [#7223](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7223)（`@Mtrya`） |
| `20:41` | [`CriticalPairPopularSums`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/706179a4b1) (`3,032L`) | `@sheepylord` | ✅ | 导入 `PrimeLocalCompatibleColors` + `UnitNonemptyEven` 并在头部逐项列出声明；源自 `arXiv:2405.18576v2`，与下方 `ExactDensitySlowExceptions` 同源成对 |
| `20:04` | [`FrontierType2B2B3ShortStep`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/19ee70c200) (`1,939L`) | `@mtrya` | ✅ | 导入 `FrontierType2B2B4`，注释标明改写自 `PR #2468`；与 PR `#7187`（本仓 M19 吸收）及 Type-II 七模块簇相邻 |
| `19:55` | [`WideMajorAllHeightFarZeroRemoval`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/9ead17b44f) (`8,936L`) | `@429349613` | ✅ | 导入 `Main`（GRH），文件头标明改写自 `FrontierGrhMediumZones`（`4533e41dd7`）并致谢 `@muxkin`（`#2458`）、`@DFQDZZ`（`#316`）；源自 `arXiv:1804.05561` |
| `19:54` | [`DigitalInteriorSparseLayers`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/6192d44c53) (`1,613L`) | `@qmhou` | ✅ | 导入 `DigitalSparseWeightSlices`，文件头致谢 `@ant39140` 与 Cumberbatch `arXiv:2402.07921`；与 PR `#7039`（本仓 M18 吸收）同属数字受限方向 |
| `19:17` | [`LinnikSixForbiddenExponents`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/3259c38cbc) (`242L`) | `@qmhou` | ✅ | 导入 `Task356f2f21`，头部致谢 `@yanze6767` 六幂计数；由 PR `#7155`（`@WeiKun`）提出，与 PR `#7091`（本仓 M17 吸收）互补 |
| `18:56` / `19:22` | [`ChenCubicResidueSummands` (Archive)](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/10219ff944) (`38,312L`) & [`ChenForcedThree`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/767cfbc156) (`43,742L`) | `@fdreamsu` / `@hewkick` | ✅ | 同源 `arXiv:2508.16400`；`@fdreamsu` 为 PR `#7194` `additional_proofs` 重验归属台首例归档（导入 10 社区模块、引用 6 个历史 PR）；`@hewkick` 导入 8 社区模块 + `Main` 并标注 27 处 `OAI.NumberTheory.SiegelZeros` 改写 |

### 2. 有实质路线/讨论关联但代码内缺显式出处的最新证明（15 条）

| 时间 | 主干证明 / Commit（行数） | 作者 | 依赖形态 | 补标上下游与跨工作关联 |
| :--- | :--- | :--- | :---: | :--- |
| `21:54`–`22:00` | `LiLiuPrimePowerRemoval` (`522L`) / `LiLiuOddCharacterProjection` (`270L`) / `LiLiuSpectralZeroFreeFactor` (`81L`) | `@kewang0622` / `@saladday` | 纯 Mathlib | PR `#7206`/`#7212` 新发 Li–Liu 谱方法路线 4 题已闭合 3 题（仅剩 `challenge_only` 核积分算子范数 `LiLiuSpectralNormRegion`）；源自山大 Li–Liu 谱方法，`PrimePowerRemoval` 与本仓 M5 素数幂剥离对照 |
| `21:54` | `Task37c554ff148b52930367d702` (`5,877L`) | `@cediric` | 硬导入 | 导入 `Task1a84cf0e`（前提 1/4），系 `cut-8953c8c1`（$10^{10}\le x\le 10^{11}$ 双侧 $\psi$ 界）前提 2/4；关联讨论 `#7217`（`@yazhanzhong`）、`#7239`（`@zekunlou`）及 `COH2357/goldbach-094-cert` |
| `19:47`–`21:59` | `FiniteRough58To316` (`452L`) / `FiniteRough229To1303` (`453L`) / `FiniteRoughFourFourteen` (`2,160L`) | `@ragdollsandrone` / `@cuckoo23134` | 跨作者接力 | `@cuckoo23134` 直接 `import FiniteRough58To316` + `GmUnsmoothPsiAp` + `Main` 完成 `finite-rfc-fourth` 接力 |
| `19:13`–`21:58` | `Rfc11Top316LowerSeamExtension` (`5L`) / `Rfc12CutpointMillionDoubleCover` (`4,258L`) / `FiniteSiftedSquareCostHandoff` (`1,934L`) | `@qmhou` / `@waaccll1123-sudo` | 硬导入 / 纯 Mathlib | `finite-rfc-third`（$10^{316}$ 切点覆盖 + 模 `30030` 轮筛链）：分别复用 `@jingjinlxx` `Rfc11Top316TailThrough32768` 与 `Rfc11Top316AnchorBank`，关联 PR `#7213`、讨论 `#7231` 及 `FiniteG3` |
| `19:29` | `ExactDensitySlowExceptions` (`725L`) | `@waaccll1123-sudo` | 纯 Mathlib | 零社区依赖自给自足证完；与 `CriticalPairPopularSums` 同源 `arXiv:2405.18576v2` |
| `19:23` | `CubicSharedWindowResidueMass` (`415L`) | `@feng-ruijie` | 硬导入 | 导入 `Main` + `GrhWindowsWindow` + `ExplicitPsiSubTheta`；源自 `arXiv:1405.6592` |
| `19:08` / `19:18` | `FixedApBmorClassical` (`128L`) / `ExceptionalZeroProgressions` (`255L`) | `@kewang0622` / `@xiaoshihou514` | 硬导入 | 均导入 `Main` + `GrhProgressionError` 闭合经典/例外零点接口，对应 BMOR (`BeMaObRe-IJM-2018`) 与 Siegel 零点经典文献 |
| `19:15` | `BinaryShiftPeripheralDesert` (`278L`) | `@idyllic47` | 硬导入 | 导入 `VinogradovPolylogMinorSaving`；源自 `preprints.org/manuscript/202610.2486/v1` |

### 3. 晚间最新待审工具 / 研究 PR 快照

- **PR [`#7225`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7225)**（`@zzxxyy2007`）：`[library]` RH $\implies x > e^{100}$ 显式 Mertens 下界（关联 `#7128`、PR `#7202` 与本仓 M18）。
- **PR [`#7224`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7224)**（`@zzxxyy2007`）：碰撞任务精确归约到锐六阶矩界（关联本仓 M8/M14 与 `#6875`/`#7063`）。
- **PR [`#7229`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7229)**（`@29r6mwyhzw-commits`）：向 `goldbach-proof-teams` 补充 `engine-coverage.md` 与 `PacketHalfLevelAudit.lean`。
- **工程基建**：PR [`#7243`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7243)（`@Min-L-in` 修 `validate_proof.py` 零公理误报）、PR [`#7242`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7242)（`@muxkin` 放宽 `CheckLemma` `readBigNat` 上限至 2 MiB）、PR [`#7219`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7219)（`@zxl0714` 按真实依赖复用 CI 缓存）、PR [`#7213`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7213)（`@zdu881` 修复旧模块路径）。
