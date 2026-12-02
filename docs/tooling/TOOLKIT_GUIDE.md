# 弱哥猜与哥德巴赫工具实战引导指南 / Practitioner's Toolkit Guide

> **给谁看**：准备在 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 或独立 Lean 4.36.0 仓库里推进**弱哥猜（`1+1+1`）、显式陈氏/筛选、圆法例外集、Linnik 二幂移位、多项式能量或公共工具模块**的开发者与 AI Agent。
>
> **配合阅读**：完整工具条目、作者与 PR 链接请查 **[`COMMUNITY_TOOLS_CATALOG.md`](./COMMUNITY_TOOLS_CATALOG.md)**；底层主干大佬技巧精读请查 **[`MASTER_TECHNIQUES_HANDBOOK.md`](../MASTER_TECHNIQUES_HANDBOOK.md)**。

---

## 一、快速决策树：按你的任务选对工具链

```mermaid
flowchart TD
    Q["你要解决什么类型的任务？"] --> A["A. 弱哥猜 1+1+1 / GRH 桥接 / 有限验证"]
    Q --> B["B. 圆法主次弧 / 局部模型 / 次弧估计"]
    Q --> C["C. 轮模筛法 / 指定剩余类 / 素数对提取"]
    Q --> D["D. Linnik 二幂移位 / 多项式高阶矩与障碍"]
    Q --> E["E. 显式 psi/theta/Mertens / 中心化 BV"]
    Q --> F["F. 多 Agent 攻坚 / 编译提速 / 提交前验真"]

    A --> A1["GRH -> Platt/FiniteRH: Migrated/Adapter/GRH.lean<br/>小偶数桥: SmallEvenInputBinaryGoldbach.lean<br/>百万偶数内核证: PR #7068 FiniteMillion<br/>无枚举有限轮筛至 2.59e19: buchstab-switching PR #27"]
    B --> B1["主弧模型链: 官方 26 模块 MajorArcModelTransfer<br/>次弧倒数和 & 色散: 本仓 VinogradovReciprocalKit + KloostermanDispersionKit<br/>大筛法/短窗/振荡积分: 本仓 FejerSamplingKit + FareySobolevKit + OscillatoryIntegralSmoothingKit<br/>绕开 Perron: 本仓 AnalyticTricksKit + PlancherelMellinPrimeKit"]
    C --> C1["Selberg 筛权 & 任意无平方轮模: 本仓 SelbergSieveWheelKit (M17)<br/>二维筛权下界: SelbergTwinG1Lower + PR #6695 GsfLogPowerLower 族<br/>剩余类主项与 Vaughan: 本仓 ArithProgCircleKit + PrescribedResiduePacketsAC<br/>纤维 Plancherel & N^1/3: 本仓 FiberGaussCircleKit + CongruenceVarianceCircleKit"]
    D --> D1["Linnik 6 幂重数 (77760) & K-移位桥: 本仓 SelbergSieveWheelKit (M17)<br/>Linnik 零对角优控: 本仓 LinnikZeroDiagMajorantKit<br/>全次数 Weyl-Hua & 多项式 E3: 本仓 WeylDifferencingHuaKit + PolynomialEnergyKit<br/>二次黑盒障碍 & 剥离: 本仓 PolynomialMomentBarrierKit + QuadraticStructuralDecompKit"]
    E --> E1["psi/theta/Mertens 极限收口 & 阶跃端点 & 缺失类峰值: 本仓 ExplicitChebyshevMertensKit (M18)<br/>VdC 振荡积分 & 三角核 Mellin & Type-II 近邻: 本仓 OscillatoryIntegralSmoothingKit (M19)<br/>GRH 扭曲素数和: 本仓 lean/TwistedPrimeSumGRH/ (PR #3)<br/>0.94 壁垒证书 & 中心化 BV: goldbach-094-cert (#7183) + PR #6924 CenteredBVSubHalf"]
    F --> F1["多 Agent 编排: goldbach-proof-teams (PR #7124/#7144)<br/>本地秒级迭代: 本仓 scripts/build_grh_stub.py + compile_fast.py<br/>提交前质检 & 无头片段: 本仓 verify_full_mathlib.py + check_guards.py + to_delivery_fragment.py (21/21)<br/>大仓瘦身/预算: lean-prune-tools + WESSELL0 20min/75min 回放评估"]
```

---

## 二、六大实战场景操作手册

### 场景 A：弱哥猜（`1+1+1`）与 GRH / 有限前提桥接

1. **把 `grh-lean` 接到旧有条件证明（消除 `PlattGRH` / `FiniteRH`）**：
   - 不要自己手写一遍 `LFunction` 零点类型转换。直接参照 `lean/Migrated/Adapter/GRH.lean` 的三行模式：`LFunction_eq_zero_re_of_isPrimitive` → `PlattGRH`，`riemannZeta_eq_zero_re` → `RSBounds.Goals.FiniteRH A`。
   - 若只需要做 RH 推论而又**不想在工具模块里硬 `import Main`（防止拖垮编译或污染闭包）**：学习 `@COH2357` (`#7128`) 与 `Visio-Vanitas` `k2` 的做法——**把 `hRH` / `DirichletLNonvanishingRightOfHalf` 写成显式定理参数**，只在最终消费端一层传入 `Main` 中的证明。
2. **统一小偶数有限验证边界（$4\times 10^{18}$）**：
   - `k2` 用严格不等式 `N < 4 * 10^18`，`calr3` 用非严格不等式 `N ≤ 4 * 10^18`。直接复用 `SmallEvenInputBinaryGoldbach.lean` 的端点拆接模板，避免在下游重复写 `lt_or_eq_of_le`。
   - 如果需要完全在 Lean 内核里自证有限范围（不信任外部 C 程序）：小范围（$\le 10^6$）参考 `PR #7068` 的 `FiniteMillion`；大范围弱表示（如 `1+3` / `1+4` 至 $10^{19}$）参考 `buchstab-switching` PR `#27` / `#18` 的**轮模 `30030` 固定素数表 + 整数化 Richert 权重**（不逐个枚举偶数！）；素数阶梯至 $10^{27}$ 参考 `calr3` 的 Proth 素数 `Ladder/`。

---

### 场景 B：圆法主次弧分析与素数幂修剪

1. **主弧侧（优先复用主干 26 模块，不要重复造轮子）**：
   - 典型调用链：`MajorArcResidueSplit` → `MajorArcLocalModel` → `MajorArcRamanujanExpansion` → `MajorArcModelTransfer`。
   - **必看防坑点**：
     - `RamanujanSumBasics` 里采用 `0 ≤ a ≤ q` 约定，故 **`q = 1` 时 `cR 1 k = 2`（退化！）**，凡调用 `cR q 1 = μ(q)` 或 `‖cR q k‖ ≤ gcd(q, k)` 必须显式给 `2 ≤ q`，单独处理 `q = 1` 主弧窗口。
     - 未裁剪主弧积分和 `≠ majorU`，因为 `(1,0)` 与 `(1,1)` 两个邻域会伸出 `[0,1]`；直接用 `MajorArcLocalModel` 给出的精确边界误差 `≤ (2Q/n)(Σ|u|)²`。
2. **次弧与平滑核侧（优先用本仓纯 Mathlib 引擎）**：
   - **想彻底绕开 Perron 阶跃围道**：用 [`AnalyticTricksKit.lean`](../../lean/GoldbachCircleToolkit/AnalyticTricksKit.lean) 的指数倾斜 Dirichlet 核 `tiltedDirichletKernel`，与指数平滑素数和卷积精确还原锐截断和。
   - **要做双线性/Type-I 倒数和估计**：直接调用 [`VinogradovReciprocalKit.lean`](../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) 的 `vinogradov_reciprocal_sum`（纯 `AddCircle 1` 球堆积法，零排序痛苦）。
   - **要做主弧/离散点/任意测度上的 $L^2$ 能量**：用 [`FejerSamplingKit.lean`](../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean) 的 `circlePoly_measure_sampling` 或 [`FareySobolevKit.lean`](../../lean/GoldbachCircleToolkit/FareySobolevKit.lean) 的 `short_window_sobolev_envelope`。
   - **最后一步把 $\Lambda \ast \Lambda$ 转成真素数对**：1 行调用 [`PlancherelMellinPrimeKit.lean`](../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean) 的 `exists_prime_pair_of_mangoldtConv_gt`（任意下界 $> 4\sqrt{n}(\log n)^2$ 立即出素数对）。

---

### 场景 C：指定剩余类、轮模与加权筛法

1. **同余类等差数列哥猜（如 `#7133`）**：
   - **主项奇异级数**：用 [`PrescribedResiduePacketsAC.lean`](../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean) 的 `prescribedSingularSeries_gt_half`（全模 $> 1/2$、奇模 $> 1$）与 `prescribedMainTerm_ge`（一致 $\ge n/(2q)$）。
   - **模 $q$ 精确 Vaughan 拆分与 Type-I**：用 `PrescribedResiduePacketsAC.apMangoldtSum_vaughan_decomp` + [`ArithProgCircleKit.lean`](../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean) 的 `apTypeISum_norm_le_vinogradov`。
   - **一般模纤维与 $N^{1/3}$ 配平**：用 [`FiberGaussCircleKit.lean`](../../lean/GoldbachCircleToolkit/FiberGaussCircleKit.lean) 的无互素假设纤维 Plancherel 恒等式 `fiberGaussSum_sq_sum_eq` 与 `qScaled_grh_cubeRoot_margin`。
2. **轮模与二维筛权下界**：
   - 需要任意无平方轮模容许类精确 CRT 积与上界、或 Selberg 奇无平方筛权双和化单和恒等式：直接调用本仓纯 Mathlib [`SelbergSieveWheelKit.lean`](../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)（M17，0 社区依赖，吸收自 `PR #7147` 与 `SelbergLambdaAbsSumIdentity`）。
   - 需要奇无平方筛权和 $\sum \prod_{p\mid k} \frac{2}{p-2}$ 下界与 Mertens 乘积窗：看主干 `SelbergTwinG1Lower`（`@BFvX`）及 `@Xiaobai-cat` 的 `GsfLogPowerLower` / `DivisorEulerProducts` / `PrimeHarmonicAsymptotic`（均 0 社区依赖）。
   - 需要把非负局部卷积直接转素数对：看 `PR #6868` (`LocalizedPrimeWeightExtraction`)。

---

### 场景 D：Linnik 二幂移位、多项式高阶矩与障碍诊断

1. **Linnik 二幂移位（如 `#7134` 及 V3+ 路线）**：
   - **核心零对角优控**：用 [`LinnikZeroDiagMajorantKit.lean`](../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean) 的 `integral_normSq_expPoly_mul_re_dyadicMonomial`（偶/奇二幂单一项对角严格恒 0）与 `minor_arc_pointwise_majorant_bound`（允许 $\operatorname{Re}(H)$ 逐点取负）。
   - **有序幂和重数压缩与 $K$-移位总装桥**：直接调用本仓纯 Mathlib [`SelbergSieveWheelKit.lean`](../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)（M17）的 `card_orderedPowerReps_le` / `card_orderedPowerReps_binary_six`（吸收自 `@cyanseek` `PR #7091`，将 6 幂移位重数压至 `77,760`），以及 `exists_exact_k_pow_two_sum` / `linnik_short_interval_bridge` / `linnik_finite_goldbach_bridge`（任意 $K$ 项二幂拆分与短区间/有限 Goldbach 总装桥）。
   - **数值探索与 4D 精确证书**：直接复用本仓 [`research_handoff/tools/`](../../research_handoff/tools/) 下的 `certify_uncond_k5_k6_exact.py`、`test_k6_zero_diag_re.py`、`test_grh_k5_k6_k7_subpower.py`。
2. **多项式取值与高阶矩（如 `#5624`）**：
   - **先判障、不盲冲**：先用 [`PolynomialMomentBarrierKit.lean`](../../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean) 的 `universal_quadratic_moment_barrier` 核实当前目标指数是否撞上黑盒 $L^{2r}$ 矩 $1/2$ 壁垒；若是，必须转结构/伪随机分解，调用 [`QuadraticStructuralDecompKit.lean`](../../lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean) 的 `heavy_divisor_fiber_peeling`（贪心重整除纤维剥离）与 `shiftedAP_quadSum_inj_of_res_denom`（平移等差类无共振判据），配合 [`PolynomialEnergyKit.lean`](../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean)（通用 $E_2/E_3$、Eisenstein 范数界 $\le 6\tau(M)$、双引擎 $q_{\mathrm{res}}$ 精确对冲）与 [`WeylDifferencingHuaKit.lean`](../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)（全次数 Weyl 差分与 Hua 引理）。
   - **三次/多块 8 阶矩**：按需查阅 `@m-rui001` 的 `HuaCubicIntervalEighthMoment` / `HughesWooleyCubicEighthMoment`、`@Slouchwind` 的 `MomentLadder` / `CubicPairSumFibre` 与 `@Flatseafly` 的 `FourDistinctBlockSpectrum` / `RatioChordAndGcdBudget`。
3. **过紧命题证伪与缺失剩余类 Fourier 峰值**：
   - 怀疑某显式公式上界切题（Cut）过紧时，套 [`AnalyticTricksKit.lean`](../../lean/GoldbachCircleToolkit/AnalyticTricksKit.lean) 的 `observable_arbitrarily_late_above`（15 行 Kronecker 相位回归）。
   - 需从缺失任一剩余类反推非零有理 Fourier 峰值 $\ge (\sum w)/(d-1)$：直接调用本仓纯 Mathlib [`ExplicitChebyshevMertensKit.lean`](../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)（M18）的 `missing_residue_class_weighted_fourier_peak` / `missing_zero_class_fourier_peak_nat`。

---

### 场景 E：显式 $\psi / \theta / \text{Mertens}$ 界、振荡积分平滑核、扭曲素数和与 Type-II

- **纯 Mathlib 显式 $\psi/\theta/\text{Mertens}$ 极限收口与阶跃端点核查**：直接用本仓 [`ExplicitChebyshevMertensKit.lean`](../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)（M18，0 社区依赖）：覆盖 `chebyshev_psi_sub_theta_bounds`、`schoenfeld_theta_transfer`、`mertens_relative_error_envelope`、零广义积分极限收口 `mertens_absolute_limit_closure_of_tendsto`（内置 `c·t/log t` 与 RH 幂次 `c·t^α` 闭式界）以及 `strictSupportSum_bounds_iff_endpoints` / `closedSupportSum_bounds_Icc_of_endpoints`。
- **纯 Mathlib 振荡积分 van der Corput 检验、三角平滑核 Mellin 与 Type-II 近邻除数质量**：直接用本仓 [`OscillatoryIntegralSmoothingKit.lean`](../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)（M19，0 社区依赖）：覆盖 `vdc_first_deriv_bound` / `vdc_second_deriv_abs_bound` / `vdc_cos_second_deriv_bound`、`triSmoothMellin_eq_closed_form` / `triSmoothMellin_norm_le_min`、以及 `bilinear_closePair_mass_le` / `bilinear_nearDiag_mass_le`。
- **RH/GRH 入口、显式 $\psi/\theta/\text{Mertens}$ 常数窗口与组装实战**：直接看本仓 [`docs/GRH_EXPLICIT_BOUNDS.md`](../GRH_EXPLICIT_BOUNDS.md)（`@yanshiqwq` PR `#1`，覆盖 `New.Main` 首选入口、`RhSchoenfeldPsi` → `ExplicitPsiSubTheta` / `RhThetaBound` → `MertensAbelBridge` + `Task5ec7200ff0d3a3308cbcb1f7` 极限收口、以及 $c \in (1074, 2866)\times 10^{-9}$ 常数窗口）。
- **GRH 点态扭曲素数和（`∑ χ(n)Λ(n)e(nη)`、剩余类与有理点附近 `N^ε` 界）**：直接用本仓社区贡献模块 [`lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean`](../../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean)（`@JasperHuwww` PR `#3`，配套指南 [`docs/TWISTED_PRIME_SUMS.md`](../TWISTED_PRIME_SUMS.md) 与 Agent 技能 [`skills/twisted-prime-sums/SKILL.md`](../../skills/twisted-prime-sums/SKILL.md)），闭包仅 2 个上游模块（`GmSmoothedExplicitFormula`），可直接对接本仓 `FiberGaussCircleKit.qScaled_grh_pointwise_balance`。
- **RH 下 $x \ge 10^{19}$ 素数倒数和与 $[10^{12}, 10^{19}]$ 数值壁垒**：大区看 `@COH2357` 的 `MertensRHLimit`（`#7128`），中区 Büthe `0.94` 数值证书看 [`COH2357/goldbach-094-cert`](https://github.com/COH2357/goldbach-094-cert)（讨论 `#7183`）。
- **任意 $\sigma < 1/2$ 中心化 BV**：直接看 `@minjie703-lab` 的 `CenteredBVSubHalf`（`PR #6924`，社区依赖仅 1）。
- **Type-II `(2,3)` 格精细分析**：近邻与近对角双线性质量界直接用本仓 M19；更细格点结构可配合 `@z1074797591-spec` 的 7 个独立模块（`Type2BlockSieve` → `Type2IntegratedResidueBlock`）。

---

### 场景 F：多 Agent 攻坚、秒级开发与提交前零失误质检

推荐的标准工程工作流（结合 `goldbach-proof-teams` + 本仓 `scripts/` + `WESSELL0` 预算守则）：

1. **立项与防撞车**：
   - 用本仓 [`scripts/scan_open_gaps.py`](../../scripts/scan_open_gaps.py) 扫出真实开放题并提前算清拟复用主干模块的传递 `comm_deps`（**硬红线：`comm_deps ≤ 16`**，速查表见 [`MASTER_TECHNIQUES_HANDBOOK.md`](../MASTER_TECHNIQUES_HANDBOOK.md) 工程 D）。
   - 大命题拆解与多 Agent 协作严格按平台已合并的 **`.agents/skills/goldbach-proof-teams/SKILL.md`**（`PR #7124`/`#7144`）七步流推进：**先写可编译占位骨架 → 并行证接口引理 → 签名强绑定 `assemble.py` 拼装 → 非作者独立 `validate_proof.py` 核验**。
2. **本地秒级增量迭代（避开每次 200 秒冷加载）**：
   - 用本仓 [`scripts/build_grh_stub.py`](../../scripts/build_grh_stub.py) 生成本地 GRH 轻量桩（**严禁提交桩文件！**），再用 [`scripts/compile_fast.py`](../../scripts/compile_fast.py) 分层输出 `.olean`，单次编译从分钟级降到 10–25 秒。
   - 若本机没有 Lean/Mathlib 环境，可用 `wufangsihan-bit/goldbach-agent` 走 GitHub Actions 远程 40 秒编译。
3. **提交前四道必过门禁（零罚分保命清单）**：
   - **单文件拼装与本仓模块抄录**：[`scripts/assemble_module.py`](../../scripts/assemble_module.py)（或 `goldbach-proof-teams` 的 `assemble.py --strict`）；若把本仓纯 Mathlib 模块直接抄入 `goldbach-proofs` 单文件交付，先用 [`scripts/to_delivery_fragment.py`](../../scripts/to_delivery_fragment.py) 剥离版权注释头与局部 `import GoldbachCircleToolkit.*`（全部 21/21 模块实测通过 `local_check_proof`），归属写进提交说明而非文件注释。
   - **静态守卫与闭包**：[`scripts/check_guards.py`](../../scripts/check_guards.py) 或平台 `tools/check_goldbach_tool.py`（检查 0 处 `"`、`«»`、紧贴 `a%b`、`native_decide`、`sorry`、`partial`、文件 $\le 2\text{ MiB}$、以及 `comm_deps ≤ 16`）。
   - **全量 `import Mathlib` + 公理白名单**：[`scripts/verify_full_mathlib.py`](../../scripts/verify_full_mathlib.py)（确认 `#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]` 或空集）。
   - **Clean-Room 内核回放预算（20 分钟 vs 75 分钟，关键！）**：上游 `deploy/jenkins/verify_proof.py` 中，普通证明预算为 **`KERNEL_VERIFY_SECONDS = 20 * 60`（1,200 s）**；而只要依赖闭包触达 GRH 基座（`Lib.*` / `New.*` / `Main` / `Statements`），Stage-2 会自动切换到 **`GRH_KERNEL_VERIFY_SECONDS = 75 * 60`（4,500 s）** 与 **`GRH_PROOF_CPUS = 16`**（详见 [`docs/GRH_EXPLICIT_BOUNDS.md`](../GRH_EXPLICIT_BOUNDS.md) 第五节及 `@WESSELL0` `#7159` 教训）。组合多个含大量 `decide +kernel` 的数值证书前务必按对应配额估算回放时间。
4. **独立工具模块对外发布（不占积分任务）**：
   - 严格遵循上游 `.agents/skills/goldbach-lean-tools/SKILL.md`：三段式命名 `Conjectures.<课题>.<引理>`、公共辅助放入 `_aux` 命名空间、配套 `research/notes/` 中英双语说明，并通过 `python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py <模块> --smoke` 全检。
   - 大仓库瘦身与依赖排查可用 `Visio-Vanitas/lean-prune-tools`。

---

## 三、一键复验命令速查

```bash
# 1. 一键复验本仓全部纯 Mathlib 定理与示例（21 模块、238 条声明，严格标准三公理；单模块峰值 RSS 约 6-7 GB）
python verify.py --project "<path-to-goldbach-proofs>/lean"

# 1b. 生成可直接抄入 goldbach-proofs 交付文件的无头片段并校验上游 local_check_proof（21/21 全过）
python scripts/to_delivery_fragment.py --all --repo "<path-to-goldbach-proofs>" --drop-header --out /tmp/frag

# 2. 核验准备提交至 goldbach-proofs 的独立工具模块（上游官方四步检）
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.<Lemma> --smoke

# 3. 核验单文件证明的全量 Mathlib 编译、公理白名单与平台守卫
python scripts/verify_full_mathlib.py ./out/FinalProof.lean Conjectures.Goldbach.MyTheorem \
  --repo "<path-to-goldbach-proofs>" --stub-dir ./work/grh_stub \
  --cache-lean-path ./work/base_lean_path.txt --inject-mathlib

python scripts/check_guards.py ./out/FinalProof.lean \
  --repo "<path-to-goldbach-proofs>" \
  --module Conjectures.Goldbach.MyTheorem \
  --rel-path lean/Conjectures/Goldbach/MyTheorem.lean
```
