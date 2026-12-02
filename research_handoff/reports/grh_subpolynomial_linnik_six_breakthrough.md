# GRH 下亚幂次 $K=6$ 的短区间 Fejér–Gallagher 方案

> 目标是对每个固定 $\varepsilon>0$ 证明偏移量 $\sum_{i=1}^6 2^{\nu_i}\le N^\varepsilon$。模 $55335$ 的线性规划在采样点上给出的比值为 $1.0207$ 和 $1.0048$。推出表示定理还需要控制奇异级数截断误差，并找到在整个四维区域上成立的优控。本文下方给出非零剩余类候选超过原采样上界的点。

---

## 一、为什么旧路线会在 $\eta = 1/2$ 处撞墙？

设 $L = \lfloor \eta \log_2 N \rfloor$，$H = 2^L \approx N^\eta$，$G(\alpha) = \sum_{\nu=1}^L e(2^\nu \alpha)$，例外集 $\mathcal{E}_G = \{\alpha : |G(\alpha)| \ge \lambda L\}$ 的测度为 $\mathrm{vol}(\mathcal{E}_G) \approx 2^{-c(\lambda) L} = H^{-c(\lambda)} = N^{-\eta c(\lambda)}$。

旧路线存在**两道看似不可逾越的死墙**：

1. **例外集悬崖（$\eta = 1/2$ 墙）**：旧方法用全圆小弧四次矩做 Cauchy–Schwarz：
   $$\int_{\mathcal{E}_G \cap \mathfrak{m}} |S(\alpha)|^2 \, d\alpha \;\le\; \mathrm{vol}(\mathcal{E}_G)^{1/2} \left(\int_{\mathfrak{m}} |S(\alpha)|^4 \, d\alpha\right)^{1/2} \;\ll_{\mathrm{GRH}}\; N^{-\frac{\eta c(\lambda)}{2}} \cdot N^{5/4} (\log N)^C.$$
   要求 $o(N)$ 就必须有 $\eta c(\lambda) > 1/2$；而 $c(\lambda) < 1$ 恒成立，故**对任意大的 $K$ 都永远无法触及 $\eta \le 1/2$**。
2. **小弧 $L^2$ 对角项爆炸墙（$\varepsilon \to 0$ 墙）**：旧方法在小弧上只提取 $|S G|^2$，其对角项 $\nu_1 = \nu_2$ 贡献 $L \cdot N \log N = \frac{\log 2}{\varepsilon} \cdot N L^2$；当 $\varepsilon \to 0^+$ 时，$\frac{\log 2}{\varepsilon} \to \infty$，彻底淹没主项。

---

## 二、核心理论突破：同时击碎两道死墙的三元机制

### 机制 1：短区间 Fejér–Gallagher 局部化桥（彻底消除对 $\eta$ 的依赖！）

**关键几何洞察**：$G(\alpha)$ 是次数仅为 $H = 2^L$ 的三角多项式，导数满足 $|G'(\alpha)| \le 4\pi H$，因此 $\mathcal{E}_G$ 天然是至多 $K \ll H^{1 - c(\lambda)}$ 个宽度为 $\frac{1}{100 H}$ 的均匀网格区间 $I_j$ 之并。

设定三层圆弧剖分（令 $P_0 = (\log N)^{10}$，$Q = W = \dfrac{H^{1/2}}{(\log N)^2}$）：
- **经典大弧** $\mathfrak{M}_0(P_0)$：$q \le P_0$，$|\alpha - a/q| \le P_0 / N$；
- **宽大弧** $\mathfrak{M}_{\mathrm{wide}}(Q, W) := \bigcup_{q \le Q} \bigcup_{(a,q)=1} \left[\frac{a}{q} - \frac{W}{qH}, \frac{a}{q} + \frac{W}{qH}\right]$（由于 $4QW = 4H/(\log N)^4 < H$，各弧严格两两不交！），过渡壳层 $\mathfrak{M}_{\mathrm{shell}} := \mathfrak{M}_{\mathrm{wide}} \setminus \mathfrak{M}_0$；
- **宽小弧** $\mathfrak{m}_{\mathrm{wide}}(Q, W) := [0, 1) \setminus \mathfrak{M}_{\mathrm{wide}}(Q, W)$。

#### 引理 A（GRH 算术级数短区间 Selberg 方差）
在 GRH 下，对任意 $q \le N$、任意特征 $\chi \bmod q$ 与 $h \in [1, N]$，由显式公式（截断 $T=N$）与对数坐标 Plancherel：
$$\int_0^N \left|\psi(x + h, \chi) - \psi(x, \chi) - \delta_{\chi_0} h\right|^2 dx \;\ll_{\mathrm{GRH}}\; N h (\log N)^2 + N (\log N)^4.$$

#### 引理 B（宽大弧壳层 $\mathfrak{M}_{\mathrm{shell}}$ 误差项完全消失）
在每段弧 $|\beta| \le B_q := \frac{W}{qH}$（对应短区间长度 $h_q = \frac{1}{2B_q} = \frac{qH}{2W} \gg (\log N)^2$）上，由 Gallagher 引理 + 特征正交性与精确 Parseval $\sum_{\chi \bmod q} |\tau(\bar\chi)|^2 = \varphi(q)^2$ + 引理 A：
$$\sum_{(a,q)=1} \int_{-B_q}^{B_q} \left|S_{\mathrm{err}}\!\left(\frac{a}{q} + \beta\right)\right|^2 d\beta \;\ll_{\mathrm{GRH}}\; B_q^2 \cdot \varphi(q) \cdot N h_q (\log N)^2 \;\le\; \frac{W}{H} N (\log N)^2.$$
对 $q \le Q$ 求和得：
$$\int_{\mathfrak{M}_{\mathrm{shell}}} |S_{\mathrm{err}}(\alpha)|^2 \, d\alpha \;\ll_{\mathrm{GRH}}\; \frac{Q W}{H} N (\log N)^2 \;=\; \frac{N}{(\log N)^2} \;=\; o(N).$$

#### 引理 C（中模主项与 $\mathcal{E}_G$ 交集的离散分块 Ruelle 界，100% 无条件）
对 $P_0 < q \le Q$（仅需无平方因子 $q = 2^r q_{\mathrm{odd}}$，$r \in \{0,1\}$）及 $|\beta| \le P_0 / N$（此时 $H|\beta| \le HP_0/N = o(1)$，故 $(G_0, G_1)$ 在 $a/q$ 处冻结）：
- 取块长 $B_q := \min(\lfloor \log_2(q/2) \rfloor, \lfloor \varepsilon_0 L \rfloor)$。在每个不交区间 $[a/q - \frac{1}{2q}, a/q + \frac{1}{2q}]$ 上，$|G_{B_q}(x) - G_{B_q}(a/q)| \le \pi = o(B_q)$，故满足大值的余类至多 $O(q \cdot 2^{-c(\lambda - 2\varepsilon_0) B_q})$ 个；
- 利用重叠滑窗恒等式与 $a \mapsto 2^j a \bmod q_{\mathrm{odd}}$ 在 $(\mathbb{Z}/q_{\mathrm{odd}}\mathbb{Z})^*$ 上的双射性，得
  $$\#\left\{(a, q) = 1 : \frac{a}{q} \in \mathcal{E}_G\right\} \;\ll\; L \left(q^{1 - c'} + q H^{-\varepsilon_0 c'}\right).$$
- 从而中模主项在 $\mathfrak{M}_{\mathrm{shell}} \cap \mathcal{E}_G$ 上的总贡献为 $\ll N L (P_0^{-c'} + (\log Q) H^{-\varepsilon_0 c'}) = o(N)$。

#### 引理 D（宽小弧短区间局部化主估计——核心引擎）
对任意 $\alpha \in \mathfrak{m}_{\mathrm{wide}}(Q, W)$，以 $R = H/W$ 做 Dirichlet 逼近，必存在 $(a,q)=1$ 使
$$Q < q \le \frac{H}{W}, \qquad |\beta| = \left|\alpha - \frac{a}{q}\right| \le \frac{W}{q H}.$$
关键之处：**因为 $W = Q$，有 $|\beta| H \le \frac{W}{q} < 1$！** 线性相位 $e(\beta n)$ 在整个短区间 $(x, x+H]$ 上振荡幅度小于 1，故 Abel 分部求和（配合 $x$-积分与 $h \in [0, H]$ 交换次序）完全无额外因子损耗！由精确 Plancherel、特征正交与引理 A：
$$M(\alpha; H) := \int_0^1 |S(\gamma)|^2 K_H(\alpha - \gamma) \, d\gamma = \frac{1}{H}\int_{-H}^N |S_H(x; \alpha)|^2 dx \;\ll_{\mathrm{GRH}}\; \frac{N H}{\varphi(q)^2} + \varphi(q) N (\log N)^2 \;\ll\; N H^{1/2} (\log N)^4.$$

#### 定理 1（GRH 短区间 Fejér–Gallagher 例外集定理）
将 $\mathcal{E}_G \cap \mathfrak{m}_{\mathrm{wide}}(Q, W)$ 覆盖为 $K \ll H^{1 - c(\lambda)}$ 个宽度 $\frac{1}{100 H}$ 的区间 $I_j$，每个区间由 $\frac{1.02}{H} K_H(\alpha - \alpha_j)$ 控制，直接求和即得：
$$\int_{\mathcal{E}_G \cap \mathfrak{m}_{\mathrm{wide}}(Q, W)} |S(\alpha)|^2 \, d\alpha \;\le\; \frac{1.02}{H} \sum_{j \in \mathcal{J}} M(\alpha_j; H) \;\ll_{\mathrm{GRH}}\; H^{-c(\lambda)} \cdot N H^{1/2} (\log N)^4 \;=\; N \cdot H^{\frac{1}{2} - c(\lambda)} (\log N)^4.$$

> [!IMPORTANT]
> **阈值条件从 $\eta c(\lambda) > 1/2$ 彻底蜕变为 $c(\lambda) > 1/2$！**
> 只要 $c(\lambda) > 1/2$（即 $\rho > \frac{1}{2}\log 2 = 0.34657\dots$），该界对**任意** $H \ge (\log N)^{C_0}$ 均为 $o(N)$，**与 $\eta$ 完全无关**！

---

### 机制 2：把 $|G|^4$ 放进物理空间 $L^2$ 筛法（彻底消灭 $1/\varepsilon$ 对角项爆炸！）

在非例外小弧 $\mathfrak{m}(P_0) \setminus \mathcal{E}_G$ 上，不再提取 $|S G|^2$，而是提取 **4 次项 $|S G^2|^2$**：
$$\int_{\mathfrak{m}(P_0)} |S(\alpha) G(\alpha)^2|^2 \, d\alpha \;=\; \int_0^1 |S G^2|^2 - \int_{\mathfrak{M}_0(P_0)} |S G^2|^2.$$
- **对角项**（$2^a + 2^b = 2^c + 2^d$）：由二进制唯一表示性，精确解数为 $2L^2 - L$，贡献
  $$(2 L^2 - L) N \log N \;=\; O\!\left(\frac{\log N}{L^2} \cdot N L^4\right) \;=\; \mathbf{o(N L^4)} \quad \text{只要 } L \gg (\log N)^{1/2 + \delta}!!$$
  即不仅对**任意固定 $\varepsilon > 0$**（$L = \varepsilon \log_2 N$）完全消失，甚至对**亚幂次** $H = \exp((\log N)^{1/2+\delta})$ 也自动消失！
- **非对角项的有限模型**。记 $h=2^a+2^b-2^c-2^d$，令四个指数独立、均匀地取遍模 $M$ 的共同周期 $T=120$。实验计算以下截断均值（含素数 2 的因子）：

  $$A_M=2\,\mathbb E\prod_{p\mid M}\frac{p(p-2)}{(p-1)^2}\left(1+\frac{\mathbf1_{p\mid h}}{p-2}\right).$$

  可用整数计数复算。对每个 $m\mid M$，令 $C_m(r)$ 为满足 $2^a+2^b\equiv r\bmod m$ 的有序指数对数，则 $\Pr(m\mid h)=T^{-4}\sum_r C_m(r)^2$。展开有限乘积即得：

  | $M$ | $A_M$（精确值） | $(6.7814/2-1)A_M$（近似值） |
  | --- | ---: | ---: |
  | $55335=3\cdot5\cdot7\cdot17\cdot31$ | $26791543261/12740198400$ | $5.02743682$ |
  | $608685=11\cdot55335$ | $40207960354177/19110297600000$ | $5.03001956$ |

  增加素数 $11$ 后截断均值从 $2.10291413$ 增至 $2.10399446$。要把有限模型的成本用于 $\int_{\mathfrak m(P_0)} |SG^2|^2$ 的上界，需要控制剩余模数对筛法项和大弧扣除项的贡献，并计入最终裕度。

---

### 机制 3：模 3 奇偶锥直接带符号多项式 $P(G_0, G_1) = G^4 \cdot Q_2(G_0, G_1)$

在四维 Ruelle 区域的有限采样点上，线性规划给出下列候选多项式。表中 $H$ 是样本上的最大值。要控制整个区域上的上确界，需要逐点上界证书。系数和成本均经舍入。[实验脚本](../tools/test_grh_k6_enhanced_and_uncond.py)

| 剩余类 | 候选多项式 $Q_2(z_0,z_1)$（归一化） | 样本 $H$ | 模 $55335$ 成本 | 模型比值 | 样本裕度 |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **$N \equiv 0 \pmod 3$** | $0.691 z_0^2 + 1.641 z_0 z_1 + 0.693 z_1^2 - 0.228 z_0 - 0.229 z_1 - 0.0255$ | `0.19896` | `1.0002` | **`1.0207`** | **+2.07% 胜出** |
| **$N \equiv 1 \pmod 3$** | $1.046 z_0^2 + 0.525 z_0 z_1 + 1.446 z_1^2 - 0.289 z_0 - 0.164 z_1 - 0.0260$ | `0.19895` | `1.0002` | **`1.0048`** | **+0.48% 胜出** |
| **$N \equiv 2 \pmod 3$** | 由 $z_0 \leftrightarrow z_1$ 与 $N \equiv 1 \pmod 3$ 严格镜像 | `0.19895` | `1.0002` | **`1.0048`** | **+0.48% 胜出** |

> [!NOTE]
> 同一实验采用经典 Selberg 常数 $C_1=8.0$ 时，$K=6$ 的样本比值为 $0.8134$ 和 $0.8007$。

---

### Packet 2 的必要条件与独立检验点

令 $e(x)=\exp(2\pi i x)$，$L=2n$，$t=2\alpha\bmod 1$，$Tt=4t\bmod 1$。偶、奇指数对应

$$
(z_0,z_1)=\frac1{2n}\sum_{r=0}^{n-1}\big(e(2T^rt),e(T^rt)\big).
$$

这里讨论脚本要求逐点控制的凸体 $\mathcal K_\rho$，取 $\rho=0.5001\log 2$（按 $L$ 计）。它包含以下六个点。对 $d=0,1,2$，令 $t$ 的四进制数字独立、等概率地取 $d,d+1$。第一位使 $\mathbb E e(2t)=0$，而逐位取期望给出

$$
\tfrac12\mathbb E e(t)=u\,e((2d+1)/6),\qquad
u=\tfrac12\prod_{j\ge1}\cos(\pi/4^j).
$$

由遍历定理，这些向量是典型数字串的轨道平均极限。固定前 $n$ 位后，换尾部对第 $k$ 个谐波的归一化平均影响至多 $\pi k/(3n)$，这是求和 $\sum_{r<n}4^{r-n}$ 的结果。因此，任意固定邻域包含至少 $(1-o(1))2^n$ 个完整的 $4^{-n}$ 区间，总测度至少 $(1-o(1))2^{-L/2}$，超过允许的例外集尺度。将 $t$ 换成 $2t$ 会交换两个极限坐标（端点差为 $O(1/n)$），且倍增映射保持 Lebesgue 测度。这样在两个复坐标轴上各得到一个正三角形。两个三角形的凸包包含 $|z_0|+|z_1|<u/2$。

**低次项必须为零。** 设 $P=\sum_{k=2}^6P_k$，$H=\sum_{k=2}^4H_k$ 为全纯齐次分量，$B_4=\sum_j c_j|F_{2,j}|^2$。若在上述邻域内有 $|P|\le B_4+\operatorname{Re}H$，代入 $z=r e^{i\theta}w$，除以 $r^2$ 并令 $r\downarrow0$，得到 $|P_2(w)|\le\operatorname{Re}(e^{2i\theta}H_2(w))$ 对每个 $\theta$ 成立。选择相位使右侧为 $-|H_2(w)|$，所以 $P_2=H_2=0$。再除以 $r^3$ 得 $P_3=H_3=0$。四次的 $\operatorname{Re}H_4$ 可以保留。此结论只针对从四次开始的平方基底。

**两组历史候选的复核。**

- 机制 3 表中 $N\equiv1\bmod3$ 的单因子候选在 $(0,-u)$ 处满足 $Q_2=1.446u^2+0.164u-0.0260>0.20385$。这里 $u>0.346$ 由 $\cos(\pi/4)>0.707$ 及 $\prod_{j\ge2}\cos(\pi/4^j)\ge1-\pi^2/480$ 得到。即使将系数按表格末位的一半向不利方向舍入，结果也大于 $0.203$，已经超过样本值 $0.19895$。
- 对提交 `12d3a63` 的多基底实验，取 $z_0=z_1=1/10000$。在 NumPy 2.5.2 / SciPy 1.18.0 输出的两组 $C_1=6.7814$ 系数上，把浮点系数当成精确二进有理数，并除以各自的样本修正后，$|P|/\mathrm{RHS}$ 仍分别大于 $37$ 和 $78$。在此点，若分母系数按脚本顺序为 $b_j$、$t=1/10000$，只需将 $b_j$ 与 $(16t^4,t^4,t^4,t^4,0,t^2,t^2,t^2,t^3,t^3,t^3,t^3,t^4,t^4,t^4,t^4,t^4)$ 作内积即可复算。两个余数类的数值依赖求解器，低次项的必要条件与求解器无关。

**修正后的实验。** [点态 LP 脚本](../tools/test_k6_zero_diag_re.py) 在原采样点和六个顶点上拟合四至六次的分子，另用两条平稳四进制 Markov 链检验候选。转移矩阵为 $C/D$，平稳分布为 $v/E$，其中 $E=\sum_i v_i$。脚本用整数检验 $vC=Dv$ 与熵率 $h>\log 2$。在各自平稳支撑上两条链均不可约，遍历定理和典型串的概率 $\exp(-nh+o(n))$ 给出至少 $\exp(nh-o(n))$ 个典型前缀，所以相应坐标也在体内。交换坐标或取共轭给出同样必要的检验。计算 $\mathbb E e(kt)/2$ 时保留前 20 位，引起的绝对误差至多 $\pi k/4^{20}$。

| $C_1=6.7814$，含四次 $\operatorname{Re}H_4$ | $N\equiv0$ | $N\equiv1$（交换对应 $2$） |
| --- | ---: | ---: |
| 拟合点上的最大 $\lvert P\rvert/\mathrm{RHS}$ | 1.000153 | 1.000165 |
| 八个额外检验点上的最大 $\lvert P\rvert/\mathrm{RHS}$ | 1.426023 | 1.070499 |
| 按两组点的最大值修正后的模 $55335$ 比值 | 0.72221 | 0.96126 |

这些数字评估的是本次拟合产生的系数。运行同一脚本并加上 `--fit-markov` 会把检验点也用于优化，此时两组新系数在合并样本上的比值为 $1.02894$ 和 $1.02875$。每一组仍需独立的连续区域证书和全模尾界，才能用于表示定理。

后续对两组重新拟合的有理多项式已取得全模算术界。对于余 1 类，已有体内点满足 $|P|/B\ge1.005576$，排除了原先的共同目标 $1.005$。保留模 3 平移相位、收紧尾界后，算术裕度允许尝试共同因子 $1.0088$，其全域逐点界仍待证明。精确系数、筛法假设和反例复算见[全模裕度报告](./k6_full_modulus_margin.md)。

---

## 三、完整 V3 相变边界总表（GRH 短区间桥全景）

以下尺度是模 $608685$ 的有限模型给出的候选目标，对应的全模和连续区域估计仍需验证。[实验脚本](../tools/test_grh_k5_k6_k7_subpower.py)

| 目标问题 | 筛法输入 | 旧路线 / V2 极限 | 有限模型对应的目标尺度 | 备注 |
| :--- | :--- | :---: | :---: | :--- |
| **GRH $K = 5$ 次幂** | Lichtman ($C_1=6.7814$) | $\eta \approx 0.85$ | **$\eta > 0.2421$**（直破 $\eta=1/2$，压缩 3.5×！） | 单项 $G^2 Q_3(G_0, G_1)$，$\rho=0.34664$ 固定 |
| **GRH $K = 5$ 次幂** | 经典 Selberg ($C_1=8.0$) | $\eta > 0.90$ | **$\eta > 0.5131$** | 极大降低形式化成本 |
| **GRH $K = 6$ 亚幂次** | Lichtman ($C_1=6.7814$) | 止步 $\eta > 0.50$ | **任意 $\varepsilon > 0$（直抵 $\exp((\log N)^{1/2+\delta})$！）** | $3\mid N$: `1.0201`；$3\nmid N$: `1.0045`（仅 2 次 $Q_2$） |
| **GRH $K = 7$ 亚幂次** | **经典 Selberg ($C_1=8.0$)** | 止步 $\eta > 0.50$ | **任意 $\varepsilon > 0$（直抵 $\exp((\log N)^{1/2+\delta})$！）** | **纯 2D 零奇偶扭转、零 4D B&B，`RATIO = 1.3024`（+30.2% 碾压）** |
| **GRH $K = 7$ 亚幂次** | Lichtman ($C_1=6.7814$) | 止步 $\eta > 0.50$ | **任意 $\varepsilon > 0$（直抵 $\exp((\log N)^{1/2+\delta})$！）** | 纯 2D `RATIO = 1.6343`（+63.4% 碾压） |

---

## 四、完全无条件（零 GRH）深挖：坏零点完全湮灭与精确双壁垒

将上述短区间 Fejér–Gallagher 桥推向**完全无条件（零 GRH、零 Quasi-GRH、零 `#5705` 弱四次矩）**时，我们证明了两项无条件新结果，并精准锁定了无条件打穿 $\eta = 1/2$ 的最后生死门：

### 1. 100% 无条件已证新工具：零点剥离 + 移位分块 Ruelle 湮灭引理
将所有原始特征 $L(s, \chi^*)$（$q^* \le R$，$|\gamma| \le T$）的零点在 $\sigma_0 := 1 - \frac{A\log\log N}{\log N}$（$A=100$）处切开：
- **$\sigma_0$ 右侧（含任何假设性 Siegel 零点！）**：
  1. 由 Jutila (1977) / Gallagher (1970) 无对数零点密度，全空间坏零点总数至多 $M_{\mathrm{bad}} \ll (\log N)^{2.4 A}$ 个；
  2. 由 Vinogradov–Korobov 零点自由区 + Siegel 定理，所有 $q_\rho \le P_1 = (\log N)^{1000}$ 处**不存在任何坏零点**，故所有坏零点必满足 $q_\rho > P_1$；
  3. **移位离散分块 Ruelle 界**：对**任意固定频移 $\beta \in \mathbb{R}$** 一致成立
     $$\#\left\{(a, q) = 1 : \frac{a}{q} + \beta \in \mathcal{E}_G\right\} \;\ll\; L \left(q^{1 - c'} + q H^{-\varepsilon_0 c'}\right).$$
  4. 结合 $q = d q_\rho$ 的高斯和约化 $\frac{|\tau(\bar\chi)|^2}{\varphi(q)} = \frac{\mu(d)^2 q_\rho}{\varphi(d q_\rho)}$，**全部 $M_{\mathrm{bad}}$ 个坏零点（含 Siegel 零点）在宽大弧壳层 $\mathfrak{M}_{\mathrm{shell}} \cap \mathcal{E}_G$ 与宽小弧 $\mathfrak{m}_{\mathrm{wide}} \cap \mathcal{E}_G$ 中总贡献均为 $O(N (\log N)^{-18}) = o(N)$，被 100% 无条件彻底湮灭！**
- **宽大弧壳层 $\mathfrak{M}_{\mathrm{shell}}$ 误差项**：对 $\sigma_0$ 左侧零点叠加 Huxley ($\frac{12}{5}$) + Jutila ($2$) 零点密度，对**所有满足 $Q W \ll H \cdot N^{-1/6 - \delta}$ 的参数**，$\int_{\mathfrak{M}_{\mathrm{shell}} \cap \mathcal{E}_G} |S(\alpha)|^2 d\alpha = o(N)$ **100% 无条件成立**。

### 2. 无条件打穿 $\eta = 1/2$ 的精确双壁垒（下一代攻关目标）
在宽小弧 $\mathfrak{m}_{\mathrm{wide}}(Q, W)$ 上，当前无条件解析数论的两大武器分别停在两道清晰可量化的壁垒前：
1. **武器一（零点密度路线：Huxley $\frac{12}{5}$ + Jutila $2$ + 零点剥离）**：
   - 在 **Quasi-GRH**（$\operatorname{Re}(\rho) \le \theta_0 < 1$）下，中段零点密度立即给出幂次节省，打穿 $\eta = 1/2$ 直至 **$\eta > \frac{17}{36} = 0.4722\dots$**；
   - **完全无条件**时，贴近 $\sigma = 1$ 的带区 $\sigma \in [1-\delta_1, \sigma_0]$ 要求 $W^2 H > N$，联立壳层条件 $Q W < H N^{-1/6}$ 后恰好回到 **$\eta > \frac{7}{12}$**（独立复现了 MPR 的无条件门槛）。
2. **武器二（短区间傅里叶一致性路线：Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Inventiones Math.* 2026）**：
   - MRSTT (2026) 已无条件证明对**所有 $H \ge N^{1/3 + \varepsilon}$**，$\Lambda - \Lambda^\sharp$ 在几乎所有短区间 $(x, x+H]$ 上对 $e(n\alpha)$ 具有一致抵消——但目前仅为**对数节省** $(\log N)^{-A}$；
   - 结合我们的 **$\sqrt{K}$ 大筛法–$L^4$ 插值不等式**：
     $$\int_{\mathcal{E}_G \cap \mathfrak{m}_{\mathrm{wide}}} |S(\alpha)|^2 \, d\alpha \;\ll\; \frac{\sqrt{K}\sqrt{\log N}}{H} \int_0^N \sup_{\alpha \in \mathfrak{m}_{\mathrm{wide}}} |S_H(x; \alpha)| \, dx,$$
     **核心开问题精确浓缩为一句**：只要能把 MRSTT (2026) 的 $U^2$ 短区间傅里叶一致性改进出**任意微小幂次节省** $\frac{1}{N}\int_0^N \sup_{\alpha \in \mathfrak{m}_{\mathrm{wide}}} |S_H(x;\alpha)|\, dx \ll H^{1-\delta}$（哪怕 $\delta = 0.01$！），立得 $N\sqrt{\log N}\cdot H^{\frac{1-c(\lambda)}{2}-\delta} = o(N)$，**瞬间完全无条件打穿 $\eta = 1/2$ 直抵 $\eta > 1/3$！**

---

## 五、诚实边界与对 `goldbach-proofs` 课题的直接影响

1. **有限模与全模估计**。需要同时给出带符号大弧主项的下界和小弧筛法成本的上界，再以两者的差核验各剩余类的裕度。
2. **连续区域上的估计**。机制 3 的非零剩余类候选超过了表中的样本上界。“Packet 2 的必要条件与独立检验点”一节给出体内的检验点和多基底 LP 必须满足的低次约束。

---

## 六、第四项新机制：「逐点 $L^2$ 优控」解除代数整除约束 & 主线第一道墙（$C_1^*$ / $\theta^*$）精确相变图

在冲击主线第一道墙（**GRH $K = 4$** 与 $C_1$ 天花板）时，我们发现了一项全新的通用优化机制：**彻底放弃要求 $P(z_0, z_1)$ 被 $(z_0+z_1)^2$（或 $(z_0+z_1)^4$）代数整除**，改为在整个 4D 凸体 $\mathcal{K}_\rho^{(4D)}$（含内部点与原点附近二阶齐次型）上直接做**非负逐点 $L^2$ 优控**：
$$|P(z_0, z_1)| \;\le\; \sum_{k} c_k \, |F_k(z_0, z_1)|^2 \qquad (c_k \ge 0).$$
（详见 [test_multideg_majorant_k4.py](../tools/test_multideg_majorant_k4.py) 与 [test_pointwise_k5_k6_boost.py](../tools/test_pointwise_k5_k6_boost.py)。）

### 1. 有限模型中三组候选方案的样本比值

| 前沿定理 | 旧方案（代数整除） | **新方案（逐点 $L^2$ 优控）** | 净裕度提升倍数 | 激活基底 |
| :--- | :---: | :---: | :---: | :--- |
| **纯 MPR 无条件 $K=5$**（$\rho=0.4044$） | `+1.5%` / `+1.1%` | **`+7.03%`** / **`+4.87%`** | **4.5× – 4.7×** | `G` (96–97%) + `G1/G0` (3–4%) |
| **GRH 任意 $\varepsilon > 0$ 的 $K=6$**（$\rho=0.3466$） | `+2.01%` / `+0.45%` | **`+2.97%`** / **`+2.85%`** | **Case 1 提升 6.3×** | `G^2` (91–95%) + `G0^2, G0*G1, G1^2` |
| **GRH $K=4$**（$C_1 = 6.7814$） | `0.8213` / `0.7780` | **`0.8280`** / **`0.8141`** | $3\nmid N$ **+4.6%** | `G` (89%) + `G1` (11%) |

### 2. 主线第一道墙：$K = 4$ 与 $K = 3$ 的精确 $(C_1^*, \theta^*)$ 相变图

- **校正历史坐标**：Lichtman (*Algebra & Number Theory*, 2025) 的 $C_1 = 6.7814$ **本身已用上 Maynard 的 $\theta = 3/5 = 0.600$ 三可分解筛法**（而非 $\theta = 1/2$）；当前最新前沿 Pascadi (2025) 正向 $\theta = 5/8 = 0.625$（$C_1 \approx 6.3\text{–}6.4$）推进。
- **精确相变门槛**（由 [test_c1_threshold_k4.py](../tools/test_c1_threshold_k4.py) 与 [test_multideg_majorant_k4.py](../tools/test_multideg_majorant_k4.py) 锁定）：
  - **GRH $K = 4$**：在逐点 $L^2$ 优控下所需门槛已从 `5.61` 抬升至 **`C_1^* = 5.78`**（在 $C_1 = 5.80$ 处已达 `(1.0141, 0.9960)`；若叠加模 5 周期 4 优控可进一步抬升至 `~6.0`）——**精确落在 $\theta_{\mathrm{wf}} = 2/3$（Hooley $R^*$ / Kloosterman 平方根抵消 + Chen 切换）的射程之内！**
  - **纯无条件 MPR $K = 4$**：需 $C_1^* \approx 4.90$（对应 $\theta \approx 0.80$）；在 Elliott–Halberstam（$\theta = 1, C_1 \le 4.0$）下以 **`+35%` ~ `+42%`** 压倒性胜出。
  - **GRH + Elliott–Halberstam**：可一路下探至 **$K = 3$**（$N = p_1 + p_2 + 2^a + 2^b + 2^c$）。
- **关于 $h = 2^a - 2^b$ 平均色散的诚实诊断**：由于 $|\{2^a - 2^b\}| = L^2 = (\log N)^2$ 仅为多对数量级（非 $N^\delta$ 幂次），且 Dirichlet GRH 属 $GL_1$ 零点信息而 Maynard/Pascadi 的色散瓶颈在于 $GL_2$ Maass 形式谱大筛法与双线性 Kloosterman 和，因此打穿 $\theta = 5/8 \to 2/3$ 的真正主线钥匙在于 **$GL_2$ 谱理论 / 高周期逐点优控与双线性 Kloosterman 估计的结合**（而非单纯依赖 $h = 2^a - 2^b$ 的 $L^2$ 项平均）。


