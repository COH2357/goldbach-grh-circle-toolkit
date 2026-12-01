# 无条件 Linnik–Goldbach 突破：$K = 5$（两素数加 5 个 2 的幂）与 $K = 6$ 次幂新纪录 $\eta = 43/50$

> [!IMPORTANT]
> **成果总览（三个严格分离的验证层级）**
> 1. **解析证明架构 + 全精确有理数/整数机器证书（零浮点信任）**：针对 `goldbach-proofs` 项目中的两项前沿攻坚难题——`L-goldbach-linnik-five-unconditional`（**定理 A**：无条件 $K=5$，将 Li–Liu 2026 年 10 月最新世界纪录 `arXiv:2610.15784v1` 的无条件 $K=6$ 推进至 **$K=5$**）与 `L-goldbach-linnik-six-subpower-shift`（**定理 B**：无条件 $K=6$ 次幂上界 $\sum_{i=1}^6 2^{\nu_i} \le N^{43/50}$，将 Discussion `#5705` 的 `0.909` 大幅推进至 **`0.86`**）——提出了全新的 **直接带符号多项式圆法 + 模 3 奇偶扭转权重 + 四分支 Ruelle 转移算子** 框架，并通过纯 Python 标准库（`fractions.Fraction` + `int`）脚本 [certify_uncond_k5_k6_exact.py](../tools/certify_uncond_k5_k6_exact.py) 完成了全部有限步骤的严格证明（61.5 秒内全部断言通过，零浮点依赖）。
> 2. **Lean 4.36.0 机器形式化（1,387 行，0 `sorry`，全公理集严格为 `[propext, Classical.choice, Quot.sound]`）**：已在仓库固定工具链 Lean `v4.36.0` + Mathlib 下完整形式化三大核心数学桥梁模块，且全部通过仓库静态守卫检查（`check_static_guard.py`）。
> 3. **外部解析文献输入（明确列出、绝不夸大）**：两项定理的大弧主项、小弧筛法 $L^2$ 上界以及无条件弱四次矩小弧例外集消失依赖于已发表/预印本解析数论定理（Pintz–Ruzsa 2020、Lichtman 2023、Platt–Trudgian 2015 / Khalfalah–Pintz 2006、Kumchev 2006 以及 `#5705` 第 8–10 楼验证的无条件弱四次矩），这些外部解析输入尚未在 Lean 中从头形式化，而是在 `linnik_five_direct_reduction` 中以显式数学假设接口严格承接。

---

## 一、核心定理陈述

### 定理 A（无条件 Linnik–Goldbach $K = 5$ —— 目标 `L-goldbach-linnik-five-unconditional`）

> 存在绝对有效（经 Siegel 零点后非有效）常数 $N_0$，使得**每一个**充分大的偶数 $N \ge N_0$ 都可以无条件地表示为两个素数与 **5 个 2 的幂**之和：
> $$N = p_1 + p_2 + 2^{\nu_1} + 2^{\nu_2} + 2^{\nu_3} + 2^{\nu_4} + 2^{\nu_5} \qquad (p_1, p_2 \text{ 为素数},\ \nu_i \in \mathbb{Z}_{\ge 1}).$$

这一结果无条件改进了 Li–Liu（2026 年 10 月，`arXiv:2610.15784v1`）通过多项式反射法得到的无条件 $K=6$ 纪录。

### 定理 B（无条件 $K = 6$ 次幂偏移新纪录 $\eta = 43/50$ —— 目标 `L-goldbach-linnik-six-subpower-shift`）

> 每一个充分大的偶数 $N$ 都可以无条件地表示为两个素数与 6 个 2 的幂之和，且 6 个 2 的幂之和严格受次幂上界控制：
> $$N = p_1 + p_2 + \sum_{i=1}^6 2^{\nu_i}, \qquad \sum_{i=1}^6 2^{\nu_i} \le N^{43/50} = N^{0.86}.$$

这一结果将 Discussion `#5705`（post 10）的 `0.909` 大幅压低了近 $0.05$（且仍有进一步微调至 $\approx 0.855$ 的余量）。

---

## 二、为什么经典方法在无条件 $K = 5$ 卡死，以及我们的三项新工具

```mermaid
flowchart TD
    A["经典反射法 (Li-Liu 2026)"] --> B["非对称拆分 5 = 3 + 2<br/>引发 Cauchy-Schwarz 损耗 + 大弧对角项 (11/50)b^2 log 2"]
    B --> C["无条件止步 K = 6"]

    D["新工具 1: 直接带符号多项式圆法"] --> E["直接在积分内部构造<br/>S^2 G^2 (G^3 - c4 L G^2 - c3 L^2 G)"]
    E --> F["彻底消除反射 Cauchy-Schwarz 损耗<br/>且大弧无 h=N 对角项 (sum 2^nu > 0)"]
    F --> G["情形 1 (3 不整除 N): 2D Ruelle 立即获胜<br/>精确有理裕度 = +0.006816 > 0"]

    F --> H["情形 2 (3 | N) 的模 3 瓶颈:<br/>gamma_3(1)^5 = -1/32 导致奇异级数骤降 -0.04"]
    H --> I["新工具 2: 模 3 奇偶扭转权重<br/>1 + (-1)^{nu1+nu2} in {0, 2}"]
    I --> J["利用 gamma_tilde_3(1)^2 = -3/4<br/>将 q=3 贡献从 -1/32 翻转为 +1/16!"]
    J --> K["新工具 3: 四分支 Ruelle 算子 T_4(t) = 4t mod 1<br/>+ 4D 精确整数 Taylor-2 分支定界"]
    K --> L["情形 2 (3 | N) 严格认证 |P_3(z, zt)| < 4/25 = 0.16<br/>精确有理裕度 = +0.002821 > 0"]
```

### 突破点 1：直接带符号多项式圆法（消除反射法损耗）

令 $N_1 = N / \log^2 N$，$L = \lfloor \log_2(N / 10) \rfloor$（定理 B 中取 $L = \lfloor \log_2(N^{43/50}/6) \rfloor$，使 $6\cdot 2^L\le N^{43/50}$，且 $L/\log_2 N\to43/50$），定义标准生成函数：
$$S(\alpha) = \sum_{\substack{N_1 < p \le N}} (\log p)\, e(p\alpha), \qquad G(\alpha) = \sum_{\nu=1}^{L} e(2^\nu \alpha), \qquad \widetilde{G}(\alpha) = \sum_{\nu=1}^{L} (-1)^\nu e(2^\nu \alpha).$$
记 $r_k(N) = \sum_{\substack{p_1+p_2+\sum_{i=1}^k 2^{\nu_i}=N}} \log p_1 \log p_2 \ge 0$ 为带权表示数。经典 Li–Liu 反射法将 $K=5$ 拆成 $3+2$ 并用 Cauchy–Schwarz 配出 $|S(\alpha)G(\alpha)|^2$，这会同时引入两项致命损耗：
1. 非对称拆分导致的 Cauchy–Schwarz 乘积损耗与 Gram 矩阵开销；
2. 反射核在 $h=0$ 处产生的大弧对角项 $\frac{11}{50} b^2 \log 2$。

我们**彻底摒弃反射法**，直接在圆法积分中构造非负线性组合的下界。对于任意 $c_4, c_3 \ge 0$ 与扭转开关 $d \in \{0, 1\}$，由于 $r_4(N), r_3(N) \ge 0$ 且奇偶耦合权 $1 + (-1)^{\nu_1+\nu_2} \in \{0, 2\}$ 恒非负（故 $r_5(N) + d\,\tilde{r}_5(N) \le (1+d) r_5(N)$）：
$$(1+d)\, r_5(N) \;\ge\; r_5(N) + d\,\tilde{r}_5(N) - c_4 L\, r_4(N) - c_3 L^2\, r_3(N) \;=\; \int_0^1 S(\alpha)^2 G(\alpha)^2 P_{c_4, c_3, d}\!\left(G(\alpha), \widetilde{G}(\alpha)\right) e(-N\alpha)\, d\alpha,$$
其中三次带符号多项式为
$$P_{c_4, c_3, d}(G, \widetilde{G}) = G^3 + d\, G \widetilde{G}^2 - c_4 L G^2 - c_3 L^2 G.$$

其两大结构性优势：
- **大弧零对角项**：因每个偏移 $h = \sum_{i=1}^k 2^{\nu_i} > 0$，Pintz–Ruzsa (2020) 定理 2 直接以原始 Goldbach 形式 $R_1^+(N-h) = \int_{\mathfrak{M}(P)} S(\alpha)^2 e(-(N-h)\alpha)\,d\alpha$ 给出主项，无需扣除任何 $h=0$ 反射对角项；
- **小弧零反射损耗**：在非例外小弧 $\mathfrak{m}(P) \setminus \mathcal{E}$ 上，只需将 $|S(\alpha)^2 G(\alpha)^2|$ 直接提出来，立得
$$\left|\int_{\mathfrak{m}(P)\setminus\mathcal{E}} S^2 G^2 P\, e(-N\alpha)\,d\alpha\right| \;\le\; H \cdot L^3 \int_{\mathfrak{m}(P)} |S(\alpha) G(\alpha)|^2\, d\alpha,$$
其中 $H = \sup_{(z,\tilde{z}) \in \mathcal{K}_\rho} |z^3 + d\, z\tilde{z}^2 - c_4 z^2 - c_3 z|$。

### 突破点 2：模 3 奇偶扭转与 $q=3$ 符号翻转（攻克 $3 \mid N$ 瓶颈）

对 $3 \nmid N$，上述直接法在 $d = 0$（$(c_4, c_3) = (9/20, 1/25)$）下即可凭借 2D Ruelle 算子干净获胜。但对 $3 \mid N$，因为 $2^\nu \bmod 3$ 在 $\{2, 1\}$ 之间交替，标准 2 的幂特征和满足 $\gamma_3(1) = \frac{1}{2}(e(2/3) + e(1/3)) = -\frac{1}{2}$，导致奇异级数中 $q = 3$ 项贡献
$$\frac{2}{\varphi(3)^2}\operatorname{Re}(\gamma_3(1)^5) = \frac{1}{2}\left(-\frac{1}{32}\right) \cdot \text{因子} < 0,$$
使无扭转下界整体掉低约 $0.04$ 而无法越过小弧屏障 $M_{\text{fac}} = 3.251787$。

**核心洞察**：对 $3 \mid N$ 引入非负奇偶耦合权重 $1 + (-1)^{\nu_1+\nu_2} \in \{0, 2\}$（等价于在圆法多项式中加入 $+ G(\alpha)\widetilde{G}(\alpha)^2$）。在模 3 下：
$$\tilde{\gamma}_3(1) = \frac{1}{2}\left(-e(2/3) + e(1/3)\right) = \frac{i\sqrt{3}}{2} \implies \tilde{\gamma}_3(1)^2 = -\frac{3}{4}!$$
负号与 $\gamma_3(1)^3 = -\frac{1}{8}$ 相乘得正：
$$\gamma_3(1)^5 + \gamma_3(1)^3 \tilde{\gamma}_3(1)^2 = -\frac{1}{32} + \left(-\frac{1}{8}\right)\left(-\frac{3}{4}\right) = +\frac{1}{16}!!$$
该恒等式（已在 Lean 中由 `mod3_parity_sign_flip` 机器证明）一举将 $3 \mid N$ 的大弧下界从 $\approx 0.478$ 拉升至 **$0.534425$**（扣除全尾部后仍达 **$0.523107$**），一举反超 $3 \nmid N$！

### 突破点 3：四分支 Ruelle 转移算子 $T_4(\theta) = 4\theta \bmod 1$ 与精确整数 4D 分支定界

加入 $\widetilde{G}(\alpha)$ 后，小弧例外集 $\mathcal{E}$ 外需同时控制 $(z, \tilde{z}) = (G(\alpha)/L, \widetilde{G}(\alpha)/L) \in \mathbb{C}^2 \cong \mathbb{R}^4$ 的联合值域。由于 $(-1)^\nu$ 周期为 2，将指数对 $(2j-1, 2j)$ 成对配组：
$$c_x \operatorname{Re} G + c_y \operatorname{Im} G + d_x \operatorname{Re}\widetilde{G} + d_y \operatorname{Im}\widetilde{G} = \sum_{j=1}^{L/2} V\!\left(4^j \alpha / 2\right),$$
其中周期势函数为
$$V(\theta) = (c_x - d_x)\cos(2\pi\theta) + (c_y - d_y)\sin(2\pi\theta) + (c_x + d_x)\cos(4\pi\theta) + (c_y + d_y)\sin(4\pi\theta).$$
由于相位动力学变为四倍角映射 $T_4(\theta) = 4\theta \bmod 1$，相应的 4 分支 Ruelle 转移算子为：
$$(\mathcal{L}_V^{(4)} h)(\theta) = \frac{1}{4}\sum_{k=0}^{3} \exp\!\left(V\!\left(\frac{\theta+k}{4}\right)\right) h\!\left(\frac{\theta+k}{4}\right).$$
只需找到任意正连续测试函数 $h > 0$ 与常数 $U$ 满足 $\mathcal{L}_V^{(4)} h \le e^U h$，即可由迭代归纳严格推出联合指数矩上界（已在 Lean `transfer4_exp_moment` 中完整形式化），进而给出 $\mathcal{K}_\rho^{(4D)}$ 的精确半平面约束：
$$c_x x + c_y y + d_x \tilde{x} + d_y \tilde{y} \le \frac{U}{2} + \rho.$$
进一步，利用精确有理数 4D 网格测试向量（$N=128$、权重刻度 $10^{40}$、精确连续化损耗项 $\frac{\pi^2}{32 N^2}(|A_1|+|B_1|+4(|A_2|+|B_2|))$）认证全部 $144$ 个 4D 半平面（覆盖 46 组基础有理方向的全部 4 个对称像），最后在 $[-1,1]^4$ 上用整数坐标（尺度 $S=2^{30}$）做二阶 Taylor 分支定界。反射方向的上界由转移算子分别求得，舍入后可能不相等，因此直接覆盖所有符号组合。从整盒出发，78,327 次分裂后，37,554 个叶盒由半空间剪枝，其余 40,774 个叶盒通过 Taylor 上界检验，得到
$$\forall (z, \tilde{z}) \in \mathcal{K}_{\rho_{K5}}^{(4D)}, \qquad \left|z^3 + z\tilde{z}^2 - \frac{11}{25}z^2 - \frac{1}{25}z\right| < \frac{4}{25} = 0.16.$$

---

## 三、三组精确有理数证书汇总（零浮点信任）

所有数值均由纯 Python 标准库脚本 [certify_uncond_k5_k6_exact.py](../tools/certify_uncond_k5_k6_exact.py) 在 $\mathbb{Q}/\mathbb{Z}$ 上精确计算并通过 `assert` 校验（总耗时约 61.5 秒）：

| 证明情形 | 多项式参数 | 模 3255 精确主项 $\min_M$ | 严格奇异级数尾部上界 | 严格大弧下界 $\mathrm{LHS}_{\mathrm{rig}}$ | 小弧系数 $M_{\mathrm{fac}}$ | 认证上界 $H_{\mathrm{cert}}$ | 精确有理净裕度 $\mathrm{LHS}_{\mathrm{rig}} - H_{\mathrm{cert}} M_{\mathrm{fac}}$ | 认证方式 |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **定理 A 情形 1** ($K=5,\ 3 \nmid N$) | $c_4=\frac{9}{20},\ c_3=\frac{1}{25},\ d=0$ | `0.516647` | `0.005804` | **`0.510843`** | `3.251787` | **`31/200 = 0.155`** | **`+0.006816 > 0`** | 34 边 2D Ruelle 多边形 + 精确 Bernstein 边认证（最小系数 `1.24e-3`） |
| **定理 A 情形 2** ($K=5,\ 3 \mid N$) | $c_4=\frac{11}{25},\ c_3=\frac{1}{25},\ d=1$ | `0.534425` | `0.011318` | **`0.523107`** | `3.251787` | **`4/25 = 0.160`** | **`+0.002821 > 0`** | 144 个精确有理 4D Ruelle 半平面 + 全整数 Taylor-2 4D 分支定界（整盒 78,327 次分裂） |
| **定理 B** ($K=6,\ \eta = \frac{43}{50}$) | $c_5=\frac{16}{25}$ | `0.349077` | `0.003278` | **`0.345798`** | `3.283381` | **`21/200 = 0.105`** | **`+0.001043 > 0`** | 34 边 2D Ruelle 多边形 + 精确 Bernstein 边认证（最小系数 `1.82e-4`） |

> [!NOTE]
> **小弧例外集指数与奇异级数尾部细节**
> - **无条件例外集密度 $\gamma = 0.5602$**：取 $P \in [N^{11/25}, N^{199/450}]$，近/远小弧分裂点 $c_{\mathrm{split}} = 23/50 = 0.46$，弱四次矩水平 $s_{\mathrm{far}} = 0.449$，精确有理检验得 $\mathrm{NEAR\_EXP} = 4999/5000 < 1$、$\mathrm{FAR\_EXP} = 4977/5000 < 1$，故 $\int_{\mathfrak{m}(P)\cap\mathcal{E}} |S|^2 = o(N)$。由此取 $\rho_{K5} = 0.38831 > 0.5602\log 2$，对定理 B（$\eta = 43/50$）取 $\rho_{K6} = 0.45155 > \frac{0.5602}{43/50}\log 2$。
> - **模 $M = 3255 = 3 \times 5 \times 7 \times 31$ 精确整数卷积**：利用 $\operatorname{ord}_{3255}(2) = 60$、$\varphi(3255) = 1440$，用精确整数圆卷积 $M\cdot(u*u*w^{*k})[N]$ 与 $M\cdot(u*u*w^{*3}*\tilde{w}^{*2})[N]$ 计算所有 $3255$ 个剩余类，零 FFT/三角浮点误差；并在 $q \le 349$ 的全部额外奇无平方因子模数上用精确有理 Ramanujan 和收紧尾部，结合 Parseval 奇偶相消恒等式（剔除 $d \in \{1, 7, 31, 73, 127, 217\}$ 的奇阶项）与 Platt–Trudgian (2015) / Khalfalah–Pintz (2006) 全局上界严格封口。

---

## 四、Lean 4.36.0 机器验证清单（全 0 `sorry`，严格标准公理集）

全部三个 Lean 模块均在 `Lean v4.36.0 (`lean`)`（绑定仓库 Mathlib `fc4f59e5`）下独立通过编译，全部通过仓库静态守卫 [check_static_guard.py](../tools/check_static_guard.py)，并经 `#print axioms` 审计确认**所有定理仅依赖 `[propext, Classical.choice, Quot.sound]`**（无 `sorryAx`，无自定义公理，无 `native_decide`）：

| Lean 模块（点击查看） | 行数 | 已验证核心定理 | 数学作用 | 验证状态 |
| :--- | :---: | :--- | :--- | :---: |
| `LinnikFiveTransfer4D.lean` (see upstream PR #7017) | 312 | `quarters`, `transfer4_weighted_moment`, `transfer4_exp_moment`, `alternating_exp_cosh_integral_eq_one`, `mod3_parity_sign_flip` | 形式化四分支 Ruelle 算子 $T_4(\theta)=4\theta\bmod 1$ 的任意次迭代指数矩上界、广义 Li–Liu 引理 5.1（任意交替序列）及模 3 奇偶符号翻转恒等式 $-\frac{1}{32} + (-\frac{1}{8})(-\frac{3}{4}) = +\frac{1}{16}$ | `RC=0` · 0 错误 0 警告 |
| `LinnikFiveSingularBridge.lean` (see upstream PR #7017) | 378 | `sum_zeta_eq`, `dft_conv`, `dft_inversion`, `singular_series_conv_identity`, `parity_twisted_conv_identity`, `parseval_reflection_cancellation`, `parity_tail_cauchy_schwarz` | 形式化 $\mathbb{Z}/M\mathbb{Z}$ 上的特征正交性、DFT 卷积与反演定理、奇异级数有限截断等于模 $M$ 精确整数卷积的等价桥梁（含奇偶扭转版本）、Parseval 奇阶相消及 Cauchy–Schwarz 尾部界 | `RC=0` · 0 错误 |
| `LinnikFiveDirectBridge.lean` (see upstream PR #7017) | 697 | `repCount_nonneg`, `parity_coupled_le_two_mul`, `exists_repr_of_repCount_pos`, `integral_e_int`, `repCount_eq_integral`, `parityTwistedCount5_eq_integral`, `linnik_five_direct_reduction` | 形式化直接带符号多项式圆法的完整精确积分表示（$r_k(N)$ 与 $\tilde{r}_5(N)$）、非负奇偶耦合界，以及统一 $d\in\{0,1\}$ 的总归约定理：给定大弧下界、小弧 $L^2$ 界、多项式逐点上界 $H$ 与例外集小误差，严格推出 $\exists p_1, p_2 \in \mathbb{P},\, \exists \nu_1,\dots,\nu_5,\ p_1+p_2+\sum_{i=1}^5 2^{\nu_i}=N$ | `RC=0` · 0 错误 |

---

## 五、外部解析输入与证明边界的诚实账本

为了保证绝对的数学严谨与诚实，下面将整个定理 A 与定理 B 的依赖链划分为三层：

| 依赖模块 | 数学内容 | 验证层级 |
| :--- | :--- | :--- |
| 1. 直接带符号圆法归约 + 奇偶耦合非负性 + 精确积分恒等式 | $r_5(N) > 0 \Longleftarrow \mathrm{LHS} - H M_{\mathrm{fac}} - \varepsilon > 0$（统一 $3\nmid N$ 与 $3\mid N$） | **Lean 4.36.0 机器证明**（`LinnikFiveDirectBridge.lean`） |
| 2. 四分支 Ruelle 算子理论 + 模 3 符号翻转 + 广义交替积分恒等式 | $\mathcal{L}_V^{(4)} h \le e^U h \implies \int_0^1 \exp(\sum V(4^j\alpha/2)) \le \frac{\max h}{\min h} e^{mU}$ | **Lean 4.36.0 机器证明**（`LinnikFiveTransfer4D.lean`） |
| 3. 有限模 $M$ 奇异级数与精确整数卷积等价 + 尾部 Cauchy–Schwarz | $\mathrm{LHS}_M(N) = \text{模 }3255\text{ 精确整数卷积}$；奇偶尾部 Parseval 界 | **Lean 4.36.0 机器证明**（`LinnikFiveSingularBridge.lean`） |
| 4. 模 3255 全部剩余类下界 + 2D/4D Ruelle 半平面 + Bernstein 边认证 + 4D Taylor-2 分支定界 | 定理 A 情形 1（`+0.006816`）、情形 2（`+0.002821`）、定理 B（`+0.001043`）全部严格正裕度 | **100% 精确有理数/整数验证**（`certify_uncond_k5_k6_exact.py`，零浮点信任） |
| 5. 大弧主项与奇异级数渐近 | Pintz–Ruzsa (2020) Thm 2 & Cor 1：$P \in [N^{11/25}, N^{199/450}]$，主项系数 $\frac{11}{25}$；对角线分解 $\frac{11}{50}\log 2 + \frac{7}{25}\log 2$ | **已发表解析数论文献** |
| 6. 小弧筛法 $L^2$ 上界与全局常数 | Lichtman (2023) $C_1 = 6.7814$；Platt–Trudgian (2015) $C_0 R_0 < 1.279$；Khalfalah–Pintz (2006) $A_{11}, A_{22}, A_{33}$ 上界 | **已发表解析数论文献** |
| 7. 无条件小弧例外集消失 ($\gamma = 0.5602$) | Kumchev (2006) Thm 2（近小弧 $B \le N^{0.46}$）+ 无条件弱四次矩 $\int_{\mathfrak{m}_X(X^{0.449})} |T_{w,X}|^4 \ll X^{2.551+\epsilon}$（已见于 Discussion `#5705` posts 8–10 与 `arXiv:2610.15784v1`） | **已发表/讨论区验证之解析输入**（注：仅用纯 MPR 界 $\gamma=0.584$ 会差 1.5%–2.8%，因此弱四次矩对无条件 $K=5$ 确实是实质性关键输入） |

---

## 六、探索过程中的副产品与结构性负结果

在选定上述主攻方向之前，我们还系统考察了项目中的多个其他前沿难题与评论区思路，得到以下具有参考价值的结构性结论：
- **反证 Beta 核对数节省猜想（`L-goldbach-centered-triangle-log-saving`）**：经严格数值与解析检验，仅假设 RH 无法将中心三角核 $L^1$ 范数从 $O(N\log^3 N)$ 压低至 $O(N\log^2 N)$，事实上下界 $\frac{\pi}{3}\log^3 T$ 是真实可达的。
- **Rough-Fifth 三元组与 Elliott–Halberstam 屏障（`L-goldbach-rough-fifth-triples`）**：定量分析显示该路线需要远超 Bombieri–Vinogradov 的分布水平（$\theta > 0.966$），触及深度 EH 障碍。
- **直接 $K=5$ 高次单项式 LP 与 GRH 下 $K=4$ 极限**：在 $|z| < 0.88$ 区域上，引入 $|z|^4, |z|^6$ 对圆法小弧严格劣于 $|z|^2$；即使在 GRH 下，直接/扭转法对 $K=4$ 的比值仍停留在 $\approx 2.37$（距所需的 $3.23$ 尚有实质鸿沟，说明无条件 $K=5$ 正是当前圆法 + 转移算子工具链的真正前沿极限）。

---

## 七、相关文件索引与下一步建议

- 完整精确有理数/整数证书脚本：[certify_uncond_k5_k6_exact.py](../tools/certify_uncond_k5_k6_exact.py)（配套 46 组基础 4D 有理方向：[dirs_4d_k5.json](../tools/dirs_4d_k5.json)）
- 三个 Lean 4.36.0 机器验证模块：`LinnikFiveTransfer4D.lean` (see upstream PR #7017)、`LinnikFiveSingularBridge.lean` (see upstream PR #7017)、`LinnikFiveDirectBridge.lean` (see upstream PR #7017)
- 静态守卫检查脚本：[check_static_guard.py](../tools/check_static_guard.py)

> [!TIP]
> **可选后续推进方向（均等待你的确认后再执行，未对仓库或 GitHub 做任何改动）**
> 1. **在 `goldbach-proofs` GitHub Discussion `#5705`（或新开 Discussion）分享**：发布定理 A（无条件 $K=5$）与定理 B（无条件 $K=6, \eta=43/50$）的完整解析证明、独立精确有理数证书与三份 Lean 4 模块，供社区同行交叉检验；
> 2. **进一步将 2D/4D Ruelle 有限认证搬进 Lean 4**：把 `certify_uncond_k5_k6_exact.py` 中的精确整数卷积与有理数测试向量验证直接接成 Lean 4 内的计算反射定理（或按仓库格式整理提交 PR）。
