# GRH 入口与显式界组装：ψ / θ / Mertens 的常数窗口与内核预算

> **给谁看**：要在 `goldbach-proofs` 上做「RH/GRH ⇒ 显式界」类命题（素数倒数和、θ/ψ 误差、Mertens 常数）的开发者与 Agent。
> **本文所有数字与签名都在 2026-12-01 的 `main` 上逐条核对过**；引用模块请以仓库当时版本为准。

---

## 一、入口选择：`New.Main` 比 `Main` 更实用

| 入口 | CLI 守卫 | CI 基座构建 | 触发 GRH 配额 | 建议 |
| :--- | :--- | :--- | :--- | :--- |
| `import New.Main` | ✅ `New.*` 属 `base_ok`，无需 `gap.imports` | ✅ 在 `lakefile.toml` 的 `globs=["Lib.+","New.+","Main","Statements"]` 内 | ✅ 匹配 `GRH_MODULE` | **首选** |
| `import Main` | ✅ `base_ok` | ✅ 已列入 `roots` 与 `globs`（早期版本本地 `lake build +Main` 曾报 `unknown module`） | ✅ | 备选 |
| `import ResearchSupport.GRHSource.*` | ❌ 需 `gap.imports` 含字面量 `ResearchSupport.GRH` | — | 间接 | 仅当任务登记了该导入 |

**要点**：`New.Main` 同时满足「客户端放行 + CI 可构建 + 触发 Stage-2 的 **4500 s 内核预算**（普通证明只有 1200 s）」，是三者交集里最稳的入口。

`New.Main` 提供（`lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Main.lean`）：
```lean
lemma New.zeros_on_line      (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine
lemma New.zeta_zeros_on_line (h : DirichletLNonvanishingRightOfHalf) : RiemannZetaZerosOnLine
```
以及由 `New.Reduction.OneSidedBound` 导出的无条件主定理 `New.grh : DirichletLNonvanishingRightOfHalf`（定义于 `namespace New` 内；调用时传入 `New.zeros_on_line New.grh` 或 `New.zeta_zeros_on_line New.grh`）。

---

## 二、RH ⇒ ψ/θ 显式界的现成链条（均已合并、可 import）

```lean
-- 1) Schoenfeld：RH ⇒ |ψ(x) − x| ≤ √x log²x / (8π)
Conjectures.Goldbach.RhSchoenfeldPsi :
  ((∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    ∀ x : ℝ, 73.2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x|
        ≤ Real.sqrt x * (Real.log x)^2 / (8 * Real.pi))

-- 2) 无条件 ψ−θ 桥（模块 Conjectures.Goldbach.ExplicitPsiSubTheta；主定理用显式 Finset.Icc 求和，
--    Chebyshev.psi / Chebyshev.theta 形式位于内部辅助定理 ExplicitPsiSubTheta_aux.bound）
Conjectures.Goldbach.ExplicitPsiSubTheta :
  let ψ := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
  let θ := fun x : ℝ => ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)
  ∀ x : ℝ, 2 ≤ x →
    0 ≤ ψ x - θ x ∧
    ψ x - θ x ≤ Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x

-- 3) 已封装的 θ 版本（注意：可 import 的模块名为 Conjectures.Goldbach.RhThetaBound，
--    内部定理全名为 Conjectures.Goldbach.RhTheta.rh_theta_bound，左侧为显式 Finset.Icc 求和）
Conjectures.Goldbach.RhTheta.rh_theta_bound :
  (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) → ∀ x : ℝ, 73.2 ≤ x →
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - x|
      ≤ Real.sqrt x * (Real.log x)^2 / (8 * Real.pi)
        + Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x
```

RH 前提由 `New.zeta_zeros_on_line New.grh`（或 `Main.riemannHypothesis`）供给，无需 `axiom`。

---

## 三、常数窗口：`6605e-9` **不能直接用于双向命题**

要把 `|θ(t) − t| ≤ c · t / log t`（`t > 1e19`）转成 `Σ_{p≤x} 1/p` 的显式界，`c` 的可用区间是**开区间**，两侧都不宽松（实测于 2026-12-01）：

| 量 | 值 |
| :--- | :--- |
| Rh/Schoenfeld 路径可证上界 | `Ceff(1e19) ≈ 1073.6e-9`（随 t 单调下降） |
| 可用于冻结命题的窗口 | **`c ∈ (1074, 2866) × 10⁻⁹`** |
| `c = 6605e-9` | **上界侧 1.0006×（刀尖，`nlinarith` 必挂）**；**下界侧 0.43×（不成立）** |
| 实用取值 `c = 2400e-9` | 上界余量 3.30×、下界 1.19× |

**教训**：`6605e-9` 是从上界反推出来的巧合值，与下界所需的 `2964e-9` 不同源；直接拿它做双向使用的是常见错误。

---

## 四、Mertens 组装的正确架构（相对桥 + 极限）

主定理 `Conjectures.Goldbach.MertensAbelBridge` 给的是带误差包络 `E` 的**相对**桥（同文件中的 `GoldbachMertensSum.abel_reciprocal_sum` 是不含 `E` 的精确 Abel 恒等式）：
```lean
∀ (x₀ x : ℝ) (E : ℝ → ℝ), 2 ≤ x₀ → x₀ ≤ x →
  ContinuousOn E (Icc x₀ x) → (∀ t ∈ Icc x₀ x, |θ t - t| ≤ E t) →
  |(∑ p ∈ Ioc ⌊x₀⌋₊ ⌊x⌋₊ with Prime, 1/p) - (log log x - log log x₀)|
    ≤ E x/(x log x) + E x₀/(x₀ log x₀) + ∫ t in x₀..x, E t (log t+1)/(t² log² t)
```
它**不含** Mertens 常数 `M0`。因此「取一个有限 `x₀` 再配一个已知的 `F(x₀)`」必然失败（仓库里最现成的锚 `assembleGrid` 只到 `e^10`，且其常数 `2.964e-6` 比预算大 20 倍）。

**正确做法**：把桥推到 `b → ∞` 取极限，配上 Mertens 第二定理（渐近形式，成品可 import）：
```lean
Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7 :
  Tendsto (fun x => ∑ p ≤ x with Prime, 1/p - Real.log (Real.log x)) atTop
    (𝓝 (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1/p) + 1/p)))
```
极限收口用 `Tendsto.const_sub` + `Filter.Tendsto.le_of_tendsto`（`Mathlib.Order.OrderClosed`），**绕开反常积分收敛性**。

---

## 五、内核预算事实（决定重型证明能否过）

`deploy/jenkins/verify_proof.py`：
```python
KERNEL_VERIFY_SECONDS     = 20 * 60      # 普通
GRH_KERNEL_VERIFY_SECONDS = 75 * 60      # 闭包触达 Lib.*/New.*/Main/Statements
GRH_PROOF_CPUS / GRH_MEMORY              # 也有更高配额
```
即：**只要闭包里出现 GRH 基座模块，Stage-2 内核预算就是 75 分钟**；这是重闭包证明（数百个 `decide +kernel`）能否通过的关键，也是「为什么同类证明别人能过而我们卡 20 分钟」的常见原因。

---

## 六、踩坑清单（实测）

1. `import Main` 在本地 `lake build +Main` 可能报 `unknown module`（`globs` 不含根模块），但**生产 CI 与客户端守卫都接受**；交付前以 `New.Main` 为准更稳。
2. `RhSchoenfeldPsi` 的前提是 `∀ s, 1/2 < s.re → s ≠ 1 → ζ s ≠ 0`；从 `RiemannZetaZerosOnLine` 推它需要 3–5 行（平凡零点 `re < 0`，`s = 1` 单独排除）。
3. 大上下文里 `nlinarith` 容易超时：把数值闭包拆成只含实变量的小引理，多项式 vs 指数比较可用 `Real.sum_le_exp_of_nonneg` 绕开导数与单调性。
4. `∑ … with p, f x − g` 的绑定范围：`−g` 可能被解析到求和号**外**，务必加括号或先写 `(∑ … , f x) − g`。
5. `simp [F]` 不会展开裸常量；`linarith` 不认 `1/a` 与 `a⁻¹`、`(2c)/d` 与 `2(c/d)` 的等价。

---

## 七、复现

```lean
-- 在 goldbach-proofs/lean 下导入并逐条 #check
import New.Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.RhThetaBound
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7

#check New.zeros_on_line New.grh
#check New.zeta_zeros_on_line New.grh
#check Conjectures.Goldbach.RhSchoenfeldPsi
#check Conjectures.Goldbach.ExplicitPsiSubTheta
#check Conjectures.Goldbach.RhTheta.rh_theta_bound
#check Conjectures.Goldbach.MertensAbelBridge
#check Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7
```

> 归属：上述 `Conjectures.*` 模块由 `goldbach-proofs` 社区作者提交并已合入 main；本文由 `@yanshiqwq` 汇总（PR `#1`，并经主干 `9eaa39e38` 复核勘误模块名与签名），不含上游证明源码。
