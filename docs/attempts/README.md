# `docs/attempts/` — 平台任务尝试记录

本目录记录我们在 `goldbach-proofs` 平台上**领取并尝试过**的任务：命题原文、领取/释放状态、已有弹药、实际尝试路径、失败报错与复核建议。

目的有两个：

1. **不重复踩坑**：把“看起来能省力、实际定量失败”的路线和数字写死（例如二阶矩只能到 `n log n`、逐原子取绝对值会到 `n^(21/16)`）。
2. **可续接**：每次尝试都尽量留下能编译的归约/接口文件，后来者可以从断点继续，而不是从零重读题。

| 日期 | 任务 | 状态 | 记录 |
| :--- | :--- | :--- | :--- |
| 2026-12-01 | `L-goldbach-frontier-type2-b1-b1`（Type-II 格点 (1,1)，2861 pt） | 未完成，已释放 | [2026-12-01-frontier-type2-b1-b1.md](./2026-12-01-frontier-type2-b1-b1.md) |
| 2026-12-01 | `L-goldbach-cut-56fe4d3c93ba2d0b10e28a6b`（bulk-288 的 `n≡4 mod 6` 下界，1245 pt） | 未完成，13 刀拆分后释放 | [2026-12-01-cut-56fe4d3c.md](./2026-12-01-cut-56fe4d3c.md) |
| 2026-12-01 | `L-goldbach-cut-4d63a19702e4921661ef4543`（按奇偶拆带的 child 1，1349 pt） | 坏题（常数倒挂 0.59%），已释放 | [2026-12-01-cut-4d63a197.md](./2026-12-01-cut-4d63a197.md) |
| 2026-12-01 | `L-goldbach-cut-b664f921e8f212184b4e75cd`（窗口 Goldbach 质量下界，1477 pt） | 真但不可证（dyadic Goldbach），`missing_lemma` 归还 | [2026-12-01-cut-b664f921.md](./2026-12-01-cut-b664f921.md) |

### #10 的一个短区间特例

取 $P(x)=x^3$，对任意 $A\subseteq[1,M]\cap[R,R+H]$，若 $H\ge1$ 且 $4H^2\le R$，则六阶矩及题面截断积分均为 $O_\varepsilon(M^\varepsilon |A|^3)$。常数只依赖于 $\varepsilon$。形式化还给出一般整系数三次多项式在相应系数不等式下的结论。[Lean 源码及复现命令](./2026-12-02-cut-91bc15b6/CubicShortInterval.lean) · [题面与已有等差类特例](https://github.com/Crescent12138/goldbach-grh-circle-toolkit/issues/10)

将一对碰撞三元组的每个元素写成 $R+u$，记 $\Delta_j$ 为两组 $u$ 的 $j$ 次幂和之差。对立方相位，$3R^2\Delta_1=-3R\Delta_2-\Delta_3$。由 $|\Delta_j|\le3H^j$ 及 $9RH^2+3H^3<3R^2$ 得整数 $\Delta_1=0$。因此所有碰撞都落入已有的线性和之差为零的情形。取六阶矩的傅里叶正交恒等式，再逐点以上界 $|S_A|^6$ 控制截断积分。一般支撑的估计仍待解决。
