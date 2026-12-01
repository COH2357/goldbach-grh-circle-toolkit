# Session Handoff & Environment Migration Guide (`2026-12-01`)

本文档用于将当前研究进度、代码资产与下一步冲刺方向无缝迁移至新开发机（如公司环境）。文档聚焦核心结论、已验证产物、公开链接与一键拉起步骤，不含原始本地日志或敏感路径。

---

## 一、核心资产总览（全部已同步至 GitHub）

### 1. 本工具仓库：`Crescent12138/goldbach-grh-circle-toolkit`
- **纯 Mathlib Lean 4.36.0 数学模块（6 个核心模块 + 6 个调用示例，3,175 行，0 `sorry` / 0 警告 / 严格 LF，仅标准公理 `[propext, Classical.choice, Quot.sound]`）**：
  1. `lean/GoldbachCircleToolkit/FareySobolevKit.lean`（1,428 行）：无平方因子 Euler 乘积、完整 Farey 剖分、Gallagher–Sobolev 短窗口包络。
  2. `lean/GoldbachCircleToolkit/GreedyHittingSet.lean`（96 行）：纯 `Finset` 确定性贪心命中集。
  3. `lean/GoldbachCircleToolkit/AnalyticTricksKit.lean`（288 行）：Kronecker 相位回归、零三角函数单位圆/单位根界、指数倾斜 Dirichlet 核（绕开 Perron 积分）。
  4. `lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean`（424 行）：`AddCircle 1` 球堆积分离点与完整 Vinogradov 倒数和引理。
  5. `lean/GoldbachCircleToolkit/FejerSamplingKit.lean`（389 行）：Fejér 核恒等式/衰退界与任意有限测度 Sobolev–Gallagher 大筛法采样。
  6. `lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean`（420 行）：`L¹ ∩ L²` Plancherel、复 Mellin–Laplace 变换、竖直 Gamma 能量与素数幂裁剪 1 行 Goldbach 桥。
  7. `lean/Examples.lean` + `verify.py`：一键编译全部 7 个模块并审计 26 条公开声明。
- **内部工具书与实时路线图**：
  - [`docs/MASTER_TECHNIQUES_HANDBOOK.md`](./MASTER_TECHNIQUES_HANDBOOK.md)（第 1–4 期：含社区主干精粹、PR `#7037` 内核回放复用、零对角 `Re(G²)` 优控与 `comm_deps ≤ 16` 速查表）。
  - [`docs/LINNIK_GRH_ROADMAP.md`](./LINNIK_GRH_ROADMAP.md)（2026-12-01 09:00 实时冲刺榜 + 8 条高分陷阱排雷清单）。
- **核心研究报告与可复现数学脚本**（`research_handoff/`）：
  - [`research_handoff/reports/linnik_five_unconditional_breakthrough.md`](../research_handoff/reports/linnik_five_unconditional_breakthrough.md)（无条件 $K=5$ 与 $K=6, \eta=43/50$ 精确有理证书及 Lean 4 桥梁）
  - [`research_handoff/reports/grh_subpolynomial_linnik_six_breakthrough.md`](../research_handoff/reports/grh_subpolynomial_linnik_six_breakthrough.md)（GRH 短区间 Fejér–Gallagher 桥的亚幂次候选方案、逐点 $L^2$ 优控、无条件零点剥离与 $K=4$ $C_1^*$ 相变图）
  - `research_handoff/tools/`：7 个核心可复现 Python LP/证书/Farey X-ray 脚本及 4D 方向数据。

### 2. 上游 `CGandGameEngineLearner/goldbach-proofs` 公开成果链接
- **PR `#7017`**：https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7017 （含 `research/linnik-direct-signed-ruelle/` 完整研究路线图、Lean 4 桥梁与 3 个独立数值工具）
- **V3+ 独立讨论帖 `#7071`**：https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7071
- **原 Linnik 讨论帖 `#7018`**：https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7018
- **已合并主干的独立 GRH 底座**：`Conjectures.Goldbach.FrontierSqrtModulusArcBand`（`comm_deps = 3`）

---

## 二、核心数学结论与当前决策坐标（极简版）

1. **短区间 Fejér–Gallagher 桥与逐点 $L^2$ 优控**。目标是 GRH 下的 $K=6$ 亚幂次偏移。Lichtman 筛常数 $C_1=6.7814$ 下，逐点 LP 在有限模型中给出的样本裕度为 $+2.97\%$ 和 $+2.85\%$。完整奇异级数的尾项和四维区域上的逐点估计仍需验证。
2. **GRH $K=4$ 的精确第一道墙**：在逐点 $L^2$ 优控下所需门槛为 $C_1^* \approx 5.78$（对应分布水平 $\theta_{\mathrm{wf}} \approx 2/3$）；二元哥德巴赫 Farey X-ray 证实普通 $L^2$/大筛法对奇偶性反例 $f_{\mathrm{adv}}(n)=\Lambda(n)(1+\lambda(N-n))$ 存在不可突破的盲区。
3. **当前最值得立刻发起冲刺的 Top 3 开放主干硬题（截至 `2026-12-01 09:00`，均 `open`、`pending = 0`）**：
   - **🥇 首选**：`L-goldbach-prescribed-residues-square-root-moduli`（`1,386 pt`）——无需 Lichtman 筛，纯 GRH（`Main`）+ 模数平均大筛法，复用 `FrontierGrhMediumZones`（`comm_deps = 1`）+ `FejerSamplingKit` / `VinogradovReciprocalKit`。
   - **🥈 次选**：`L-goldbach-quadratic-values-many-prime-pairs`（`1,371 pt`）——无移动素数窗障碍，纯 GRH + `GrhGoldbachExceptionDensity`（`comm_deps = 1`）+ 二次加性能量 $E_2(A) \ll N^\varepsilon |A|^2$ + `PlancherelMellinPrimeKit`。
   - **🥉 旗舰长线**：`L-goldbach-linnik-six-subpower-shift`（`1,358 pt`）——数学已由我们的 V3+ 框架完全打通，但 Lean 形式化需配套 $C_1 < 6.92$ 上界筛。
4. **已排雷的高分陷阱（勿投入算力）**：`wheel-two-shift-floor`（1,850 pt，隐含 GRH 下哥猜间隔 $\le 2$）、`dyn-short-restricted-*`（1,714 pt，强于 Legendre 猜想）、`window-moving-prime-center`（1,335 pt，零点聚集 $\Delta\gamma \asymp X^{1/4}$ 抵消 $L$）、`centered-triangle-log-saving`（1,370 pt，公开猜想）、`romanov-*` 短窗/双带题及 `twin-primes` / `quadratic-primes` 头部开放猜想。

---

## 三、公司环境一键拉起步骤

```bash
# 1. 克隆本工具仓库（含全部纯 Mathlib Lean 模块、脚本、工具书与研究交接包）
git clone https://github.com/Crescent12138/goldbach-grh-circle-toolkit.git
cd goldbach-grh-circle-toolkit

# 2. 克隆或指向公司机上已完成 `lake build` 的 goldbach-proofs 仓库 ($GOLDBACH_REPO)
#    一键复验全部 7 个 Lean 4.36.0 模块与 26 条公开声明公理审计：
python verify.py --project "$GOLDBACH_REPO/lean"

# 3. 如需复现 V2/V3+ 数值与精确有理证书（Python 3 + numpy/scipy，精确证书脚本仅需标准库）：
python research_handoff/tools/certify_uncond_k5_k6_exact.py
python research_handoff/tools/test_pointwise_k5_k6_boost.py
python research_handoff/tools/test_k6_zero_diag_re.py
```

切换至新环境后，可直接将本文件（`docs/SESSION_HANDOFF_2026-12-01.md`）与 `docs/LINNIK_GRH_ROADMAP.md` 作为上下文交给助手，选定 `#1 L-goldbach-prescribed-residues-square-root-moduli` 或 `#2 L-goldbach-quadratic-values-many-prime-pairs` 立即开打。
