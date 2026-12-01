# Open-Problem Roadmap & Hard-Sprint Triage (`goldbach-proofs`, Snapshot 2026-12-01 09:00 +08)

本文档汇总了截至 **`2026-12-01 09:00 +08`**（对应上游主干 `origin/main` `de423746b` 与 `goldbach.tech` 实时任务接口）的高难度未解主干题侦察结果、数学可解性精算、`comm_deps ≤ 16` 依赖审计与高分陷阱排雷清单。

> **归属与保密声明 / Attribution & Scope**: 本路线图仅包含公开命题的数学可行性分析、公开理论进展（见上游 PR [#7017](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7017)、讨论 [#7018](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7018) 与 [#7071](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7071)）与排雷笔记，**不含**任何开放或待审任务的证明剧透代码。

---

## 一、实时状态刷新（2026-12-01 已合并 / 在审 / 勿撞车清单）

以下此前关注的重点主干题现已**合并主干或已在 CI 排队审核**，请勿重复投入算力：

| 任务 ID | 实时状态（2026-12-01 09:00） | 备注 |
| :--- | :--- | :--- |
| `L-goldbach-linnik-triple-centered-energy` | ✅ 已合并主干 (`57de868b0`) | 6,835 行；`comm_deps = 17`（不可直接 `import`），其中 `Re(G²)` 零对角技巧极有启发 |
| `L-goldbach-dyadic-exception-little-o-sqrt` | ✅ 已合并主干 (`78a52f954`) | 13,401 行；`comm_deps = 17`（不可直接 `import`） |
| `L-goldbach-digital-unbalanced-prime` | ✅ 已合并主干 (`3f99eade6`) | 8,538 行 |
| `L-goldbach-grimmelt-log-endpoint` | ✅ 已合并主干 (`d0a8760dc`) | 6,298 行；`comm_deps = 2`（轻量可复用） |
| `L-goldbach-selberg-theta-single-log` | ✅ 已证伪合并 (`3acd66a5a`) | Kronecker 相位回归反例（技巧已收入工具书第 1 期） |
| `L-goldbach-local-density-half-endpoint` / `window-admissible-prime-classes` / `digital-forbidden-neighbors` / `fraction-shifted-mangoldt-second-moment` / `dyadic-tail-entropy-floor` | ✅ 均已 `resolved` | 实时 API 已确认结案 |
| `L-goldbach-linnik-five-unconditional`（1,358 pt） | ⏳ `open`, **`pending_verifications = 2`** | 已有 2 份提交在跑 CI，避免撞车 |
| `L-goldbach-linnik-asymmetric-support-surplus`（1,340 pt） | ⏳ `open`, **`pending_verifications = 1`** | 已有 1 份提交在跑 CI，避免撞车 |

---

## 二、当前最值得发起冲刺的 Top 3 硬骨头（均 `open`、`pending = 0`、数学 100% 可解）

### 1. `L-goldbach-prescribed-residues-square-root-moduli`（`1,386 pt` | `active_claims = 1` | `pending = 0`）
- **命题**：$\forall B \in \mathbb{N},\;\exists A \in \mathbb{N},\;\forall \varepsilon > 0,\;\exists N_0,\;\forall N \ge N_0,\; 3 \le R \le \sqrt{N}/(\log N)^A$，存在例外模数集 $T \subseteq [3, R]$（$|T| \le R/(\log N)^B$），使对所有 $q \in [3, R] \setminus T$ 及**所有**互素剩余类对 $(a, b)$，可容许偶数中不能写成 $p + r = n$（$p \equiv a, r \equiv b \pmod q$）的例外至多 $\varepsilon N / q$。
- **为什么首选（工程最干净 + 当前可解最高分）**：
  - 精确主项为 $\frac{q}{\varphi(q)^2}\mathfrak{S}_q(n) n \asymp N/q$；
  - **无需 Lichtman 筛法**！用无条件 GRH（`Main`）消除 Siegel 零点与固定模误差，再对 $q \le R$ 做模数平均大筛法 / 双线性色散，直接联动本仓库 [`FejerSamplingKit.lean`](../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)（`circlePoly_measure_sampling`）、[`VinogradovReciprocalKit.lean`](../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) 与主干轻量底座 `FrontierGrhMediumZones`（`comm_deps = 1`）。

### 2. `L-goldbach-quadratic-values-many-prime-pairs`（`1,371 pt` | `active_claims = 1` | `pending = 0`）
- **命题**：对任意正首项整系数二次多项式 $P$，至多 $C N^{3/7 + \varepsilon}$ 个 $n \in [1, N]$ 满足 $z = 2 P(n) \le 2$ 或素数对表示数 $< c z / (\log z)^2$。
- **为什么值得冲刺**：
  - **无移动素数窗障碍、无需重型筛法**；
  - 结合 `Main`（GRH）、主干轻量底座 `GrhGoldbachExceptionDensity`（`comm_deps = 1`）、本仓库 [`PlancherelMellinPrimeKit.lean`](../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)（`mangoldtConv_le_primePairCount`），以及二次多项式的经典加性能量界 $E_2(A) \ll N^\varepsilon |A|^2$ 与圆法高阶矩（架构直接参考已合并的 `QuarticProgressionGoldbachValues`），路径非常清晰。

### 3. `L-goldbach-linnik-six-subpower-shift`（`1,358 pt` | `active_claims = 1` | `pending = 0`）
- **命题**：$\forall \varepsilon > 0$，充分大偶数 $N = p + q + \sum_{i=1}^6 2^{a_i}$ 且 $\sum 2^{a_i} \le N^\varepsilon$。
- **数学突破状态（已推翻旧版 $\eta = 1/2$ 死墙判定）**：
  - 通过我们的 **V3 短区间 Fejér–Gallagher 局部化桥 + 4 次物理空间 $L^2$ 筛 + 逐点 $L^2$ 优控**（详见讨论 [#7071](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7071)），在 GRH（`Main`）下已将阈值从 $\eta c(\lambda) > 1/2$ 彻底转化为 $c(\lambda) > 1/2$（对**任意**固定 $\varepsilon > 0$ 乃至亚幂次 $\exp((\log N)^{1/2+\delta})$ 全部打通！），在 Lichtman 筛（$C_1 = 6.7814$）下全剩余类净胜 **`+2.97% / +2.85%`**。
- **诚实工程量评估**：
  - **有限样本复算**。在模 $55335$ 的零对角 $\operatorname{Re}(H)$ 实验中，$C_1=8.008$ 的两组比值约为 0.8214、0.8214，$C_1=6.7814$ 的两组比值约为 1.0316、1.0321。这两次取值只给出样本比较。连续区域的逐点上界和奇异级数尾项仍需验证。
  - 因此这是最具个人代表作意义的**重型长线旗舰工程**（需要先在 Lean 中落地一个亚 `6.92` 的上界筛常数）。

---

## 三、高分真陷阱排雷清单（即使在 GRH 下也等价于公开未解猜想，请跳过）

以下题目账面分极高（`1,335 – 2,793 pt`），但逐条精算 Lean 命题后确认存在**当前数学界尚未解决的硬壁垒**：

| 任务 ID | 账面分 | 精确数学障碍（为何即使在 GRH 下也不可解） |
| :--- | :---: | :--- |
| `L-goldbach-wheel-two-shift-floor` | 1,850 | 取合法参数 $W = 2$ 立得对一切充分大偶数 $R(N) + R(N+2) \ge 2cN > 0$，即 **GRH 下哥猜间隔 $\le 2$**（目前最佳为 $O(\log^2 N)$，公开未解）。 |
| `L-goldbach-dyn-short-restricted-power-saving` / `L-goldbach-dyn-ultrashort-restricted-hit` | 1,714 | 要求 $p \in [\sqrt{X}, 2\sqrt{X}]$ 且 $p+q \in [y, y+W(y)]$，迫使素数 $q$ 落入长度 $\approx 0.82\sqrt{y}$ 的区间，**严格强于 Legendre 猜想**（GRH 下公开未解）。 |
| `L-goldbach-window-moving-prime-center` | 1,335 | 虽可将 $|p-q| \le n^{3/4}$ 冻结在长为 $L = \frac{1}{2}X^{3/4}$ 的固定中心段，但 GRH 零点聚集宽度 $\Delta\gamma \asymp X/L = X^{1/4}$ 完全抵消了 $L$ 的缩减，使短窗方差仍为 $X h \log^2 X$，例外界卡在 $(X/L)^2\log^5 X = X^{1/2}\log^5 X \gg H = X^{7/120+\varepsilon}$。 |
| `L-goldbach-window-shared-prime-offset` | 1,335 | 要求 $q$ 与 $q+6$ 同为素数，撞上孪生素数/差 6 素数对下界壁垒。 |
| `L-goldbach-centered-triangle-log-saving` | 1,370 | 要求在 RH 下把 Goldston–Yang / Languasco–Zaccagnini 的 $O(N\log^3 N)$ 压到 $O(N\log^2 N)$，目前仍是文献中的公开猜想。 |
| `L-goldbach-romanov-short-window-density` / `romanov-local-unique` / `romanov-separated-band-support` | 1,340–1,341 | 前两题窗口下探至 $H = \sqrt{X}$ 触及离散移位素数存在性壁垒；第三题本质需要 $p_1 - p_2 = 2^{e_2} - 2^{e_1}$ 的 $K=2$ 素数差下界（奇偶障碍）。 |
| `L-goldbach-fixed-shift-sextic-goldbach` / `polynomial-triple-collisions` / `polynomial-eighth-moment-support` / `worst-numerator-quadratic-mean` | 1,361–1,372 | 分别撞上 $2n^6$ 逐点哥猜、三次/四次 Hypothesis $K^*$ 及超越 $1/N$-大筛法 $N^{1/12}$ 的公开前沿难题。 |
| `twin-primes`（2,139 pt） / `quadratic-primes`（2,793 pt）头部题 | 2,139–2,793 | 分别等价于孪生素数猜想或 $P^+(n^2+1) > n^{1.323}$（超越 Merikoski $n^{1.279}$ 世界纪录）。 |
