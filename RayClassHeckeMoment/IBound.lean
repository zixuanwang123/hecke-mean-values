import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.Integral
import RayClassHeckeMoment.MainTerm
import RayClassHeckeMoment.Truncation

/-! # `IBound`：`I_2`–`I_4` 的估计与模块 G、D 的接口 -/

open MeasureTheory intervalIntegral
open scoped BigOperators
open scoped BigOperators ComplexConjugate


/-
# 特征和中的主项抵消（论文 §6 的核心机制）

## 数学内容

设 `C` 是射线类群（有限），`χ : C → ℂ` 是一个特征，`M_C(x)` 是类 `C` 中范数 ≤ x 的整理想个数。

特征和

```
A(x, χ) = Σ_{N𝔞≤x} χ(𝔞) = Σ_C χ(C)·M_C(x)
```

由引理 2.1，`M_C(x) = c_Q·x + E_C(x)`，其中 **`c_Q = λ_K φ_K/(h_𝔮 Q)` 与类无关**。

于是

```
A(x, χ) = c_Q·x·(Σ_C χ(C)) + Σ_C χ(C)·E_C(x)
```

**非主特征满足 `Σ_C χ(C) = 0`，所以主项整个消失**：

```
A(x, χ) = Σ_C χ(C)·E_C(x)
|A(x, χ)| ≤ h_𝔮 · max_C|E_C(x)|
```

这就是论文 §6 能让 `I_2 = O_K(log Q)`、`I_3 = O_K((log Q)^{-1})` 的根源——
如果主项系数依赖射线类，`A(x,χ)` 里会留下一个 `≫ x` 的项，整个估计会崩掉。

## 本文件

把这个机制证出来。全是代数，不依赖理想格形的具体实现。
-/

namespace RayClassHeckeMoment


/-- **主项在非主特征和中抵消**。

若 `M C = c·x + E C` 且 `Σ_C χ C = 0`，则

```
Σ_C χ(C)·M C = Σ_C χ(C)·E C
```

即主项 `c·x` 整个消失。 -/
theorem chi_sum_main_cancellation {C : Type*} [Fintype C]
    (χ : C → ℂ) (M E : C → ℝ) (c x : ℝ)
    (hM : ∀ C', M C' = c * x + E C')
    (hχ : ∑ C', χ C' = 0) :
    ∑ C', χ C' * (M C' : ℂ) = ∑ C', χ C' * (E C' : ℂ) := by
  have hterm : ∀ C', χ C' * (M C' : ℂ) = χ C' * ((c * x : ℝ) : ℂ) + χ C' * (E C' : ℂ) := by
    intro C'
    rw [hM C']
    push_cast
    ring
  simp only [hterm, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hχ]
  simp

/-- **误差和的上界**。

若每个 `|E C| ≤ K` 且 `‖χ C‖ ≤ 1`，则

```
‖Σ_C χ(C)·E C‖ ≤ card C · K
```
-/
theorem chi_sum_error_bound {C : Type*} [Fintype C]
    (χ : C → ℂ) (E : C → ℝ) (K : ℝ)
    (hχ1 : ∀ C', ‖χ C'‖ ≤ 1) (hE : ∀ C', |E C'| ≤ K) :
    ‖∑ C', χ C' * (E C' : ℂ)‖ ≤ (Fintype.card C : ℝ) * K := by
  calc ‖∑ C', χ C' * (E C' : ℂ)‖ ≤ ∑ C', ‖χ C' * (E C' : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ C', ‖χ C'‖ * |E C'| := by
        refine Finset.sum_congr rfl ?_
        intro C' _
        rw [norm_mul]
        congr 1
        exact Complex.norm_real _
    _ ≤ ∑ C', 1 * K := by
        refine Finset.sum_le_sum ?_
        intro C' _
        exact mul_le_mul (hχ1 C') (hE C') (abs_nonneg _) zero_le_one
    _ = (Fintype.card C : ℝ) * K := by
        simp

/-- **`A(x,χ)` 的主项抵消 + 误差界**（论文 §6 核心）。

合起来：非主特征下

```
‖A(x, χ)‖ = ‖Σ_C χ(C)·M C‖ ≤ h_𝔮 · K
```

其中 `K` 是 `|E C|` 的一致上界（引理 2.1 里是 `C_K(√(x/Q)+1)`）。 -/
theorem A_bound_of_counting {C : Type*} [Fintype C]
    (χ : C → ℂ) (M E : C → ℝ) (c x K : ℝ)
    (hM : ∀ C', M C' = c * x + E C')
    (hχ : ∑ C', χ C' = 0)
    (hχ1 : ∀ C', ‖χ C'‖ ≤ 1) (hE : ∀ C', |E C'| ≤ K) :
    ‖∑ C', χ C' * (M C' : ℂ)‖ ≤ (Fintype.card C : ℝ) * K := by
  rw [chi_sum_main_cancellation χ M E c x hM hχ]
  exact chi_sum_error_bound χ E K hχ1 hE

/-- **代入引理 2.1 的误差形状**：`K = C_K·(√(x/Q) + 1)`。

于是非主特征的部分和满足

```
‖A(x, χ)‖ ≤ h_𝔮 · C_K · (√(x/Q) + 1)
```

这正是论文 §6 后面估计 `R_χ(T) = ∫_T^∞ (A(x,χ)−A(T,χ))/x² dx` 的出发点。 -/
theorem A_bound_sqrt_shape {C : Type*} [Fintype C]
    (χ : C → ℂ) (M E : C → ℝ) (c x Ck Q : ℝ)
    (hM : ∀ C', M C' = c * x + E C')
    (hχ : ∑ C', χ C' = 0)
    (hχ1 : ∀ C', ‖χ C'‖ ≤ 1)
    (hE : ∀ C', |E C'| ≤ Ck * (Real.sqrt (x / Q) + 1))
    (_hCk : 0 ≤ Ck) :
    ‖∑ C', χ C' * (M C' : ℂ)‖
      ≤ (Fintype.card C : ℝ) * Ck * (Real.sqrt (x / Q) + 1) := by
  have h := A_bound_of_counting χ M E c x (Ck * (Real.sqrt (x / Q) + 1)) hM hχ hχ1 hE
  calc ‖∑ C', χ C' * (M C' : ℂ)‖ ≤ (Fintype.card C : ℝ) * (Ck * (Real.sqrt (x / Q) + 1)) := h
    _ = (Fintype.card C : ℝ) * Ck * (Real.sqrt (x / Q) + 1) := by ring

/-! ## `I_2`/`I_3` 的 Cauchy–Schwarz 环节 -/

/-- **特征和的 Cauchy–Schwarz**。

若 `Σ‖P χ‖² ≤ a²·card` 且 `Σ‖R χ‖² ≤ b²·card`，则

```
‖Σ_χ P χ · conj(R χ)‖ ≤ a·b·card
```

这是论文 `I_2 = Σ_χ P_χ(Y)·conj(R_χ(X))` 的估计方式。 -/
theorem chi_cauchy_schwarz {ι : Type*} (s : Finset ι) (P R : ι → ℂ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : ∑ χ ∈ s, ‖P χ‖ ^ 2 ≤ a ^ 2 * s.card)
    (hR : ∑ χ ∈ s, ‖R χ‖ ^ 2 ≤ b ^ 2 * s.card) :
    ‖∑ χ ∈ s, P χ * (starRingEnd ℂ) (R χ)‖ ≤ a * b * s.card := by
  have h := I4_cauchy_schwarz s P R
  have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have h1 : Real.sqrt (∑ χ ∈ s, ‖P χ‖ ^ 2) ≤ a * Real.sqrt s.card := by
    rw [← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg a)]
    exact Real.sqrt_le_sqrt (by rw [sq]; nlinarith [hP])
  have h2 : Real.sqrt (∑ χ ∈ s, ‖R χ‖ ^ 2) ≤ b * Real.sqrt s.card := by
    rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg b)]
    exact Real.sqrt_le_sqrt (by rw [sq]; nlinarith [hR])
  calc ‖∑ χ ∈ s, P χ * (starRingEnd ℂ) (R χ)‖
      ≤ Real.sqrt (∑ χ ∈ s, ‖P χ‖ ^ 2) * Real.sqrt (∑ χ ∈ s, ‖R χ‖ ^ 2) := h
    _ ≤ (a * Real.sqrt s.card) * (b * Real.sqrt s.card) := by
        exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = a * b * s.card := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hcard]

end RayClassHeckeMoment

/-
# `I_2` / `I_3` / `I_4` 的合成

本段给出 `I_2` 合成需要的两条零件：

- `integral_const_inv_sq_le`：`∫_T^Y M/x² ≤ M/T`
- `I2_bound`：`‖Σ_χ P χ · conj(R χ)‖ ≤ H_𝔮 · RK · |s|`（Cauchy–Schwarz + 逐点界）
-/


namespace RayClassHeckeMoment

/-- **常函数除以 `x²` 在短区间上的积分界**：`∫_T^Y M/x² ≤ M/T`。

`M ≥ 0`、`0 < T ≤ Y`。这是把「点态界」转成「积分界」时收尾用的。 -/
theorem integral_const_inv_sq_le (M T Y : ℝ) (hM : 0 ≤ M) (hT : 0 < T) (hTY : T ≤ Y) :
    ∫ x in T..Y, M / x ^ 2 ≤ M / T := by
  have hY : 0 < Y := hT.trans_le hTY
  have hne : (0 : ℝ) ∉ Set.uIcc T Y := by
    rw [Set.uIcc_of_le hTY]
    intro h
    exact absurd h.1 (not_le.mpr hT)
  -- 精确值：∫_T^Y x⁻² = 1/T − 1/Y
  have hval : ∫ x in T..Y, x ^ (-2 : ℝ) = 1 / T - 1 / Y := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hne⟩)]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one, Real.rpow_neg_one]
    ring
  have hsplit : ∫ x in T..Y, M / x ^ 2 = M * ∫ x in T..Y, x ^ (-2 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hTY] at hx
    have hx0 : (0 : ℝ) < x := hT.trans_le hx.1
    rw [Real.rpow_neg hx0.le, Real.rpow_ofNat]
    field_simp
  rw [hsplit, hval]
  have h1 : 0 ≤ M / Y := by positivity
  have h2 : M * (1 / T - 1 / Y) = M / T - M / Y := by ring
  rw [h2]
  linarith

/-- **`I_2` 的 Cauchy–Schwarz 界**。

若 `‖P χ‖ ≤ H_𝔮`、`‖R χ‖ ≤ RK` 对 `χ ∈ s` 成立，则
`‖Σ_χ P χ · conj(R χ)‖ ≤ H_𝔮 · RK · |s|`。 -/
theorem I2_bound {ι : Type*} (s : Finset ι) (P R : ι → ℂ) (Hq RK : ℝ)
    (hHq : 0 ≤ Hq) (_hRK : 0 ≤ RK)
    (hP : ∀ χ ∈ s, ‖P χ‖ ≤ Hq) (hR : ∀ χ ∈ s, ‖R χ‖ ≤ RK) :
    ‖∑ χ ∈ s, P χ * (starRingEnd ℂ) (R χ)‖ ≤ Hq * RK * s.card := by
  calc ‖∑ χ ∈ s, P χ * (starRingEnd ℂ) (R χ)‖
      ≤ ∑ χ ∈ s, ‖P χ * (starRingEnd ℂ) (R χ)‖ := norm_sum_le _ _
    _ = ∑ χ ∈ s, ‖P χ‖ * ‖R χ‖ := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [norm_mul, Complex.norm_conj]
    _ ≤ ∑ χ ∈ s, Hq * RK := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        exact mul_le_mul (hP χ hχ) (hR χ hχ) (norm_nonneg _) hHq
    _ = Hq * RK * s.card := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring


/-- **代数替换**：把 `X = Q/(8B)` 代进 `I_2` 的系数里化简。

`3/√(Q/(8B)·Q) + 2/(Q/(8B)) = (3√(8B) + 16B)/Q`。

这是把 `√(X/Q)` 换成 `√(8B)`、把 `1/X` 换成 `8B/Q` 的代数替换。 -/
theorem substitution_arith (Q B : ℝ) (hQ : 0 < Q) (hB : 0 < B) :
    3 / Real.sqrt (Q / (8 * B) * Q) + 2 / (Q / (8 * B))
      = (3 * Real.sqrt (8 * B) + 16 * B) / Q := by
  have h8B : (0 : ℝ) < 8 * B := by positivity
  have hQ2 : Q / (8 * B) * Q = Q ^ 2 / (8 * B) := by
    field_simp
  rw [hQ2, Real.sqrt_div (sq_nonneg Q) (8 * B), Real.sqrt_sq hQ.le]
  have h2 : Q / (8 * B) = Q * (1 / (8 * B)) := by ring
  rw [h2]
  have h3 : (0:ℝ) < √(8 * B) := Real.sqrt_pos.mpr h8B
  field_simp
  ring

end RayClassHeckeMoment

/-
# `R_χ(T)` 的积分界

## 数学内容

`R_χ(T) = ∫_T^∞ (A(x,χ) − A(T,χ))/x² dx`。

若 `|A(x,χ)| ≤ M` 对 `x ≥ T` 成立（`A_bound_sqrt_shape` 给出
`M = h_𝔮·C_K·(√(T/Q)+1)`），则 `|A(x,χ) − A(T,χ)| ≤ 2M`，于是

```
|R_χ(T)| ≤ ∫_T^Y 2M/x² dx = 2M(1/T − 1/Y) ≤ 2M/T
```

## 本文件

把「点态界 ⟹ 积分界」证出来。可积性作为显式前提（应用里由 `A` 的有界性给出）。
-/


namespace RayClassHeckeMoment

/-- **点态界 ⟹ 积分界**。

若 `|g x| ≤ M` 对 `x ∈ [T,Y]` 成立，则 `|∫_T^Y g(x)/x² dx| ≤ M/T`。

`hint` 是 `|g/x²|` 的可积性。 -/
theorem integral_bound_of_uniform
    (g : ℝ → ℝ) (T Y M : ℝ) (hT : 0 < T) (hTY : T ≤ Y) (hM : 0 ≤ M)
    (hg : ∀ x ∈ Set.Icc T Y, |g x| ≤ M)
    (hint : IntervalIntegrable (fun x => |g x / x ^ 2|) volume T Y) :
    |∫ x in T..Y, g x / x ^ 2| ≤ M / T := by
  have hY : 0 < Y := hT.trans_le hTY
  have hne : ∀ x ∈ Set.uIcc T Y, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hTY] at hx
    exact ne_of_gt (lt_of_lt_of_le hT hx.1)
  -- 第一步：三角不等式
  have h1 : |∫ x in T..Y, g x / x ^ 2| ≤ ∫ x in T..Y, |g x / x ^ 2| :=
    intervalIntegral.abs_integral_le_integral_abs hTY
  -- 第二步：逐点界 `|g x / x²| ≤ M / x²`
  have h2 : ∀ x ∈ Set.Icc T Y, |g x / x ^ 2| ≤ M / x ^ 2 := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hT hx.1
    have hx2 : 0 < x ^ 2 := by positivity
    rw [abs_div, abs_of_pos hx2]
    exact div_le_div_of_nonneg_right (hg x hx) hx2.le
  -- 第三步：积分单调
  have hcont : ContinuousOn (fun x : ℝ => M / x ^ 2) (Set.uIcc T Y) := by
    apply ContinuousOn.div continuousOn_const ((continuousOn_id).pow 2)
    intro x hx
    exact pow_ne_zero 2 (hne x hx)
  have h3 : ∫ x in T..Y, |g x / x ^ 2| ≤ ∫ x in T..Y, M / x ^ 2 := by
    refine intervalIntegral.integral_mono_on hTY hint ?_ h2
    exact hcont.intervalIntegrable
  -- 第四步：算出右边的积分
  have h4 := integral_const_inv_sq_le M T Y hM hT hTY
  linarith

end RayClassHeckeMoment

/-
# `R_χ(T)` 的积分界（修正版）

## 需要先修正的界

错误版本：`|A(x)| ≤ M ⟹ |R_χ(T)| ≤ 2M/T`，其中 `M = Hq·Ck·(√(T/Q)+1)`。
问题：`x` 可以远大于 `T`，`|A(x)|` 的上界随 `x` 增长，不能当常数用。

## 修正

```
|R_χ(T)| ≤ ∫_T^Y [Hq·Ck(√(x/Q)+1) + Hq·Ck(√(T/Q)+1)] / x² dx
```

把括号拆开、丢掉负项：

```
≤ Hq·Ck[2/√(TQ) + 1/T] + Hq·Ck(√(T/Q)+1)/T
= Hq·Ck[2/√(TQ) + 1/√(TQ) + 2/T]
= Hq·Ck[3/√(TQ) + 2/T]
```

**关键在于 `∫_T^∞ √(x/Q)/x² dx = 2/√(TQ)` 收敛**——`√(x/Q)/x² = x^(-3/2)/√Q` 是 `x^(-3/2)` 型。
-/


namespace RayClassHeckeMoment

/-- **`R_χ(T)` 的积分界**（修正版）。

若 `|A(x)| ≤ Hq·Ck·(√(x/Q)+1)` 对 `x ≥ T` 成立，则

```
|∫_T^Y (A x − A T)/x²| ≤ Hq·Ck·(3/√(TQ) + 2/T)
```

`Y` 任意大；`Y → ∞` 时右边不变。 -/
theorem R_bound_correct
    (A : ℝ → ℝ) (T Y Q Hq Ck : ℝ)
    (hT : 0 < T) (hTY : T ≤ Y) (hQ : 0 < Q) (hHq : 0 ≤ Hq) (hCk : 0 ≤ Ck)
    (hA : ∀ x, T ≤ x → |A x| ≤ Hq * Ck * (Real.sqrt (x / Q) + 1))
    (hint : IntervalIntegrable (fun x => |(A x - A T) / x ^ 2|) volume T Y) :
    |∫ x in T..Y, (A x - A T) / x ^ 2| ≤ Hq * Ck * (3 / Real.sqrt (T * Q) + 2 / T) := by
  have hY : 0 < Y := hT.trans_le hTY
  have hne : ∀ x ∈ Set.uIcc T Y, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hTY] at hx
    exact ne_of_gt (lt_of_lt_of_le hT hx.1)
  have hC0 : 0 ≤ Hq * Ck := mul_nonneg hHq hCk
  -- 第一步：三角不等式
  have h1 : |∫ x in T..Y, (A x - A T) / x ^ 2| ≤ ∫ x in T..Y, |(A x - A T) / x ^ 2| :=
    intervalIntegral.abs_integral_le_integral_abs hTY
  -- 第二步：逐点界
  have h2 : ∀ x ∈ Set.Icc T Y, |(A x - A T) / x ^ 2|
      ≤ (Hq * Ck * (Real.sqrt (x / Q) + 1) + Hq * Ck * (Real.sqrt (T / Q) + 1)) / x ^ 2 := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hT hx.1
    have hx2 : 0 < x ^ 2 := by positivity
    have htri : |A x - A T| ≤ |A x| + |A T| := by
      have := abs_add_le (A x) (-(A T))
      simpa [sub_eq_add_neg, abs_neg] using this
    have h1' := hA x hx.1
    have h2' := hA T le_rfl
    have hb : |A x - A T| ≤ Hq * Ck * (Real.sqrt (x / Q) + 1)
        + Hq * Ck * (Real.sqrt (T / Q) + 1) := by linarith
    have habs : |(A x - A T) / x ^ 2| = |A x - A T| / x ^ 2 := by
      simp only [abs_div, abs_of_pos hx2]
    rw [habs]
    exact div_le_div_of_nonneg_right hb hx2.le
  -- 第三步：积分单调
  have hcont : ContinuousOn
      (fun x : ℝ => (Hq * Ck * (Real.sqrt (x / Q) + 1) + Hq * Ck * (Real.sqrt (T / Q) + 1)) / x ^ 2)
      (Set.uIcc T Y) := by
    apply ContinuousOn.div
    · exact ContinuousOn.add
        (ContinuousOn.mul continuousOn_const
          ((ContinuousOn.sqrt (ContinuousOn.div_const continuousOn_id Q)).add continuousOn_const))
        continuousOn_const
    · exact (continuousOn_id).pow 2
    · intro x hx; exact pow_ne_zero 2 (hne x hx)
  have h3 : ∫ x in T..Y, |(A x - A T) / x ^ 2|
      ≤ ∫ x in T..Y,
          (Hq * Ck * (Real.sqrt (x / Q) + 1) + Hq * Ck * (Real.sqrt (T / Q) + 1)) / x ^ 2 := by
    refine intervalIntegral.integral_mono_on hTY hint ?_ h2
    exact hcont.intervalIntegrable
  -- 第四步：把积分算出来
  have hsplit : ∀ x ∈ Set.uIcc T Y,
      (Hq * Ck * (Real.sqrt (x / Q) + 1) + Hq * Ck * (Real.sqrt (T / Q) + 1)) / x ^ 2
        = Hq * Ck * ((Real.sqrt (x / Q) + 1) / x ^ 2)
          + (Hq * Ck * (Real.sqrt (T / Q) + 1)) * (1 / x ^ 2) := by
    intro x _
    ring
  have hint1 : IntervalIntegrable
      (fun x : ℝ => Hq * Ck * ((Real.sqrt (x / Q) + 1) / x ^ 2)) volume T Y := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div
    · exact (ContinuousOn.sqrt (ContinuousOn.div_const continuousOn_id Q)).add continuousOn_const
    · exact (continuousOn_id).pow 2
    · intro x hx; exact pow_ne_zero 2 (hne x hx)
  have hint2 : IntervalIntegrable
      (fun x : ℝ => (Hq * Ck * (Real.sqrt (T / Q) + 1)) * (1 / x ^ 2)) volume T Y := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div continuousOn_const ((continuousOn_id).pow 2)
    intro x hx; exact pow_ne_zero 2 (hne x hx)
  have h4 : ∫ x in T..Y,
      (Hq * Ck * (Real.sqrt (x / Q) + 1) + Hq * Ck * (Real.sqrt (T / Q) + 1)) / x ^ 2
      = Hq * Ck * (Q ^ (-(1 / 2) : ℝ) * (2 / Real.sqrt T - 2 / Real.sqrt Y)
          + (1 / T - 1 / Y))
        + (Hq * Ck * (Real.sqrt (T / Q) + 1)) * (1 / T - 1 / Y) := by
    rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add hint1 hint2]
    rw [intervalIntegral.integral_const_mul, integral_sqrt_add_one_div_sq T Y Q hQ hT hTY]
    rw [intervalIntegral.integral_const_mul, integral_inv_sq T Y hT hTY]
  rw [h4] at h3
  -- 第五步：代数放缩
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hQ2 : Q ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt Q := by
    rw [Real.rpow_neg hQ.le, ← Real.sqrt_eq_rpow, one_div]
  have hSQ : Real.sqrt (T * Q) = Real.sqrt T * Real.sqrt Q := Real.sqrt_mul hT.le Q
  -- 分项放缩
  have hA1 : (1 / Real.sqrt Q) * (2 / Real.sqrt T - 2 / Real.sqrt Y)
      ≤ 2 / Real.sqrt (T * Q) := by
    have hexp : (1 / Real.sqrt Q) * (2 / Real.sqrt T - 2 / Real.sqrt Y)
        = (1 / Real.sqrt Q) * (2 / Real.sqrt T) - (1 / Real.sqrt Q) * (2 / Real.sqrt Y) := by ring
    have heq : (1 / Real.sqrt Q) * (2 / Real.sqrt T) = 2 / Real.sqrt (T * Q) := by
      have h1 : Real.sqrt T ≠ 0 := ne_of_gt hsT
      have h2 : Real.sqrt Q ≠ 0 := ne_of_gt hsQ
      rw [hSQ]; field_simp
    have hneg : 0 ≤ (1 / Real.sqrt Q) * (2 / Real.sqrt Y) := by positivity
    linarith [hexp, heq, hneg]
  have hA2 : (1 / T - 1 / Y) ≤ 1 / T := by
    have : 0 ≤ 1 / Y := by positivity
    linarith
  have hA4 : Real.sqrt (T / Q) / T = 1 / Real.sqrt (T * Q) := by
    have h1 : Real.sqrt T ≠ 0 := ne_of_gt hsT
    have h2 : Real.sqrt Q ≠ 0 := ne_of_gt hsQ
    have h3 : T ≠ 0 := ne_of_gt hT
    rw [hSQ, Real.sqrt_div hT.le]
    field_simp
    exact Real.sq_sqrt hT.le
  have hA3 : (Real.sqrt (T / Q) + 1) * (1 / T - 1 / Y)
      ≤ 1 / Real.sqrt (T * Q) + 1 / T := by
    have h1 : 0 ≤ 1 / Y := by positivity
    have h2 : 0 ≤ Real.sqrt (T / Q) := Real.sqrt_nonneg _
    have hexp : (Real.sqrt (T / Q) + 1) * (1 / T - 1 / Y)
        = (Real.sqrt (T / Q) + 1) * (1 / T) - (Real.sqrt (T / Q) + 1) * (1 / Y) := by ring
    have heq : (Real.sqrt (T / Q) + 1) * (1 / T)
        = Real.sqrt (T / Q) / T + 1 / T := by ring
    have hneg : 0 ≤ (Real.sqrt (T / Q) + 1) * (1 / Y) := by positivity
    linarith [hexp, heq, hA4, hneg]
  have hkey : (1 / Real.sqrt Q) * (2 / Real.sqrt T - 2 / Real.sqrt Y) + (1 / T - 1 / Y)
        + (Real.sqrt (T / Q) + 1) * (1 / T - 1 / Y)
      ≤ 3 / Real.sqrt (T * Q) + 2 / T := by
    have hsum : (1 / Real.sqrt Q) * (2 / Real.sqrt T - 2 / Real.sqrt Y) + (1 / T - 1 / Y)
        + (Real.sqrt (T / Q) + 1) * (1 / T - 1 / Y)
        ≤ 2 / Real.sqrt (T * Q) + 1 / T + (1 / Real.sqrt (T * Q) + 1 / T) := by
      linarith [hA1, hA2, hA3]
    have hfin : 2 / Real.sqrt (T * Q) + 1 / T + (1 / Real.sqrt (T * Q) + 1 / T)
        = 3 / Real.sqrt (T * Q) + 2 / T := by ring
    linarith [hsum, hfin]
  calc |∫ x in T..Y, (A x - A T) / x ^ 2|
      ≤ ∫ x in T..Y, |(A x - A T) / x ^ 2| := h1
    _ ≤ Hq * Ck * (Q ^ (-(1 / 2) : ℝ) * (2 / Real.sqrt T - 2 / Real.sqrt Y)
          + (1 / T - 1 / Y))
          + (Hq * Ck * (Real.sqrt (T / Q) + 1)) * (1 / T - 1 / Y) := h3
    _ = Hq * Ck * ((1 / Real.sqrt Q) * (2 / Real.sqrt T - 2 / Real.sqrt Y) + (1 / T - 1 / Y)
          + (Real.sqrt (T / Q) + 1) * (1 / T - 1 / Y)) := by
        rw [hQ2]; ring
    _ ≤ Hq * Ck * (3 / Real.sqrt (T * Q) + 2 / T) :=
        mul_le_mul_of_nonneg_left hkey hC0

end RayClassHeckeMoment

/-
# `I_2`/`I_3`/`I_4` 的完整估计

## 三个尾项的结构

论文的双截断把 `S_K(𝔮) = Σ_χ |L_χ|²` 拆成四项：

```
I_1 = Σ_χ P_χ(Y)·conj(P_χ(X))     -- 主项
I_2 = Σ_χ P_χ(Y)·conj(R_χ(X))     -- 一个尾项
I_3 = Σ_χ R_χ(Y)·conj(P_χ(X))     -- 另一个尾项
I_4 = Σ_χ R_χ(Y)·conj(R_χ(X))     -- 两个都是尾项
```

**三个尾项的估计方式完全相同**：Cauchy–Schwarz + `P`/`R` 的一致界。

## 本文件

1. `I2_final_bound`：`I_2` 的完整估计，代入 `X = Q/(8B)` 后是 `O(H_𝔮·C_K/Q)`
2. `I3_bound`：`I_3` 同构（对调 `P` 和 `R`）
3. `I4_bound`：`I_4` 的两个尾项版本
-/

namespace RayClassHeckeMoment


/-- **`I_2` 的完整估计**（代入 `X = Q/(8B)`）。

`R_χ(X)` 的界由 `R_bound_correct` 给出：
`‖R_χ(X)‖ ≤ Ck·(3/√(XQ) + 2/X)`。代入 `X = Q/(8B)` 得 `Ck·(3√(8B)+16B)/Q`。

所以

```
‖I_2‖ ≤ H_𝔮 · Ck·(3√(8B)+16B)/Q · h_𝔮
```

即 `O_K(H_𝔮/Q)`，配上 `H_𝔮 = O_K(log Q)` 就是 `O_K(log Q)`。 -/
theorem I2_final_bound {ι : Type*} (s : Finset ι) (P R : ι → ℂ)
    (Hq Ck B Q : ℝ) (hHq : 0 ≤ Hq) (hCk : 0 ≤ Ck) (hQ : 0 < Q) (hB : 0 < B)
    (hP : ∀ χ ∈ s, ‖P χ‖ ≤ Hq)
    (hR : ∀ χ ∈ s, ‖R χ‖ ≤ Ck * (3 / Real.sqrt (Q / (8 * B) * Q) + 2 / (Q / (8 * B)))) :
    ‖∑ χ ∈ s, P χ * (starRingEnd ℂ) (R χ)‖
      ≤ Hq * (Ck * ((3 * Real.sqrt (8 * B) + 16 * B) / Q)) * s.card := by
  have hRK : 0 ≤ Ck * (3 / Real.sqrt (Q / (8 * B) * Q) + 2 / (Q / (8 * B))) := by
    have h1 : 0 ≤ 3 / Real.sqrt (Q / (8 * B) * Q) := by positivity
    have h2 : 0 ≤ 2 / (Q / (8 * B)) := by positivity
    nlinarith [h1, h2, hCk]
  have h := I2_bound s P R Hq
    (Ck * (3 / Real.sqrt (Q / (8 * B) * Q) + 2 / (Q / (8 * B)))) hHq hRK hP hR
  have hsub := substitution_arith Q B hQ hB
  calc ‖∑ χ ∈ s, P χ * (starRingEnd ℂ) (R χ)‖
      ≤ Hq * (Ck * (3 / Real.sqrt (Q / (8 * B) * Q) + 2 / (Q / (8 * B)))) * s.card := h
    _ = Hq * (Ck * ((3 * Real.sqrt (8 * B) + 16 * B) / Q)) * s.card := by rw [hsub]

/-- **`I_3` 的估计**：把 `P` 和 `R` 的角色对调，与 `I_2` 同构。 -/
theorem I3_bound {ι : Type*} (s : Finset ι) (P R : ι → ℂ) (Hq RK : ℝ)
    (hHq : 0 ≤ Hq) (hRK : 0 ≤ RK)
    (hP : ∀ χ ∈ s, ‖P χ‖ ≤ Hq) (hR : ∀ χ ∈ s, ‖R χ‖ ≤ RK) :
    ‖∑ χ ∈ s, R χ * (starRingEnd ℂ) (P χ)‖ ≤ Hq * RK * s.card := by
  have h := I2_bound s R P RK Hq hRK hHq hR hP
  rwa [mul_comm RK Hq] at h

/-- **`I_4` 的估计**：两个因子都是尾项。 -/
theorem I4_bound {ι : Type*} (s : Finset ι) (R1 R2 : ι → ℂ) (K1 K2 : ℝ)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (h1 : ∀ χ ∈ s, ‖R1 χ‖ ≤ K1) (h2 : ∀ χ ∈ s, ‖R2 χ‖ ≤ K2) :
    ‖∑ χ ∈ s, R1 χ * (starRingEnd ℂ) (R2 χ)‖ ≤ K1 * K2 * s.card :=
  I2_bound s R1 R2 K1 K2 hK1 hK2 h1 h2

end RayClassHeckeMoment

open scoped BigOperators
open scoped BigOperators ComplexConjugate


/-
# `I_1` 的误差项（论文第 488–494 行）

论文式 (5.2) 由引理 2.1 加 Abel 分部求和得到：

```
U_C(Y) − U_C(X) = c_𝔮 log(Y/X) + O_K(Q⁻¹)
```

具体地（论文第 488–492 行），区间 `(X, Y]` 的调和和等于

```
c_𝔮 log(Y/X) + E_C(Y)/Y − E_C(X)/X + ∫_X^Y E_C(t)/t² dt
```

其中 `E_C(t) = M_C(t) − c_𝔮 t = O_K(√(t/Q) + 1)`。

论文第 494 行说：**由 `X ≍_K Q`，后三项分别为 `O_K(Q⁻¹)`**。

本文件把「`E(X)/X = O_K(Q⁻¹)`」这一步证出来——即 `X = Q/(8B_K)` 时

```
(√(X/Q) + 1)/X = (√(8B) + 8B)/Q
```

右端是 `常数/Q`，正是 `O_K(1/Q)`。
-/

namespace RayClassHeckeMoment

/-- **`E(X)/X` 的精确值**（论文第 494 行的关键一步）。

`X = Q/(8B)` 时 `(√(X/Q) + 1)/X = (√(8B) + 8B)/Q`。

分子 `√(8B) + 8B` 只依赖 `B`（即只依赖 `K`），所以这是 `O_K(1/Q)`。 -/
theorem error_over_X (Q B : ℝ) (hQ : 0 < Q) (hB : 0 < B) :
    (Real.sqrt ((Q / (8 * B)) / Q) + 1) / (Q / (8 * B)) = (Real.sqrt (8 * B) + 8 * B) / Q := by
  have h8B : (0:ℝ) < 8 * B := by positivity
  have h1 : (Q / (8 * B)) / Q = 1 / (8 * B) := by
    field_simp
  rw [h1]
  have hsqrt : Real.sqrt (1 / (8 * B)) = 1 / Real.sqrt (8 * B) := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1) (8 * B)]
    simp
  rw [hsqrt]
  have hsq : Real.sqrt (8 * B) * Real.sqrt (8 * B) = 8 * B :=
    Real.mul_self_sqrt (le_of_lt h8B)
  have hpos : 0 < Real.sqrt (8 * B) := Real.sqrt_pos.mpr h8B
  field_simp
  nlinarith [hsq]

/-- **`E(Y)/Y` 的同型估计**（`Y = Q·L^4` 时）。

`(√(Y/Q) + 1)/Y = (1/L² + 1)/(Q L⁴)`。 -/
theorem error_over_Y (Q L : ℝ) (hQ : 0 < Q) (hL : 0 < L) :
    (Real.sqrt ((Q * L ^ 4) / Q) + 1) / (Q * L ^ 4) = (L ^ 2 + 1) / (Q * L ^ 4) := by
  have h1 : (Q * L ^ 4) / Q = L ^ 4 := by
    field_simp
  rw [h1]
  have hsqrt : Real.sqrt (L ^ 4) = L ^ 2 := by
    have : L ^ 4 = (L ^ 2) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [hsqrt]

end RayClassHeckeMoment

/-
# `I_1` 的误差界

## `I1_final` 给的是什么

`I1_final` 已经证明

```
I_1 = h·(Σ_i f i²) − (Σ_C uX C)² + [h·Σ_C uX C·e C − (Σ_C uX C)·(Σ_C e C)]
```

对照论文的

```
I_1 = h_𝔮·Σ_{N𝔞≤X} 1/(N𝔞)² − H_𝔮(X)² + O_K(log Q)
```

前两项是主项，**方括号里是误差项**。本文件把误差项界出来。

## 数学

设 `|e C| ≤ ε`、`uX C ≥ 0`，则

```
‖h·Σ uX·e‖ ≤ ‖h‖·ε·(Σ uX)
‖(Σ uX)(Σ e)‖ ≤ (Σ uX)·card·ε
```

两者相加就是误差项的界。
-/

namespace RayClassHeckeMoment


/-- **`uX` 的求和等于复数模长**（`uX` 非负时）。 -/
theorem norm_sum_ofReal_eq {G : Type*} [Fintype G] (uX : G → ℝ) (h : ∀ C, 0 ≤ uX C) :
    ‖∑ C, (uX C : ℂ)‖ = ∑ C, uX C := by
  rw [show (∑ C, (uX C : ℂ)) = ((∑ C, uX C : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun C _ => h C)]

/-- **`I_1` 的误差项界**。

`I_1` 与主项之差由 `I1_final` 给出，是两个误差项的组合。
当 `|e C| ≤ ε`、`uX C ≥ 0` 时

```
‖h·Σ uX·e − (Σ uX)(Σ e)‖ ≤ ‖h‖·ε·(Σ uX) + (Σ uX)·card·ε
```

在应用里 `Σ uX = H_𝔮(X)`、`ε` 只依赖 `K`，于是右边是 `O_K(H_𝔮(X)) = O_K(log Q)`。 -/
theorem I1_error_bound {G : Type*} [Fintype G]
    (h : ℂ) (uX e : G → ℝ) (ε : ℝ)
    (hε : ∀ C, |e C| ≤ ε)
    (huX : ∀ C, 0 ≤ uX C) :
    ‖h * (∑ C, (uX C : ℂ) * (e C : ℂ)) - (∑ C, (uX C : ℂ)) * (∑ C, (e C : ℂ))‖
      ≤ ‖h‖ * ε * (∑ C, uX C) + (∑ C, uX C) * ((Fintype.card G : ℝ) * ε) := by
  have hsum_uX : 0 ≤ ∑ C, uX C := Finset.sum_nonneg fun C _ => huX C
  have hhn : 0 ≤ ‖h‖ := norm_nonneg h
  -- 第一块
  have hb1 : ‖h * (∑ C, (uX C : ℂ) * (e C : ℂ))‖ ≤ ‖h‖ * ε * (∑ C, uX C) := by
    rw [norm_mul]
    have hinner : ‖∑ C, (uX C : ℂ) * (e C : ℂ)‖ ≤ ε * (∑ C, uX C) := by
      calc ‖∑ C, (uX C : ℂ) * (e C : ℂ)‖ ≤ ∑ C, ‖(uX C : ℂ) * (e C : ℂ)‖ :=
            norm_sum_le _ _
        _ = ∑ C, uX C * |e C| := by
            refine Finset.sum_congr rfl ?_
            intro C _
            rw [norm_mul, Complex.norm_real, Complex.norm_real]
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (huX C)]
        _ ≤ ∑ C, uX C * ε :=
            Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (hε C) (huX C)
        _ = ε * (∑ C, uX C) := by
            rw [← Finset.sum_mul]; ring
    nlinarith [norm_nonneg (∑ C, (uX C : ℂ) * (e C : ℂ))]
  -- 第二块
  have hb2 : ‖(∑ C, (uX C : ℂ)) * (∑ C, (e C : ℂ))‖
      ≤ (∑ C, uX C) * ((Fintype.card G : ℝ) * ε) := by
    rw [norm_mul, norm_sum_ofReal_eq uX huX]
    have h2 : ‖∑ C, (e C : ℂ)‖ ≤ (Fintype.card G : ℝ) * ε := by
      calc ‖∑ C, (e C : ℂ)‖ ≤ ∑ C, ‖(e C : ℂ)‖ := norm_sum_le _ _
        _ = ∑ C, |e C| := by
            refine Finset.sum_congr rfl ?_
            intro C _
            rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ _C : G, ε := Finset.sum_le_sum fun C _ => hε C
        _ = (Fintype.card G : ℝ) * ε := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h2 hsum_uX
  -- 三角不等式合并
  have htri := norm_sub_le (h * (∑ C, (uX C : ℂ) * (e C : ℂ)))
    ((∑ C, (uX C : ℂ)) * (∑ C, (e C : ℂ)))
  linarith [hb1, hb2, htri]

end RayClassHeckeMoment

/-
# `P_χ` 的模长界

## 数学

论文定义

```
P_χ(T) = Σ_{N𝔞≤T, (𝔞,𝔮)=1} χ(𝔞)/N𝔞
```

这是截断点 `T` 处的特征部分和。它满足

```
|P_χ(T)| ≤ Σ_{N𝔞≤T} 1/N𝔞 = H_𝔮(T)
```

因为射线类特征的取值在单位圆上（`‖χ(𝔞)‖ = 1`）。

这个界是 `I_2` 估计里 `H_𝔮` 的来源：`I_2 ≤ H_𝔮(Y)·‖R‖·h_𝔮`。

## 本文件

把这条界证出来，同时给出 `H_𝔮` 的非负性等基本性质。
-/

namespace RayClassHeckeMoment


/-- **`P_χ` 的模长界**：`‖P_χ(T)‖ ≤ H_𝔮(T) = Σ 1/N𝔞`。

特征是单位圆上的值，所以每项 `‖χ(𝔞)/N𝔞‖ = 1/N𝔞`，
三角不等式直接给出结论。 -/
theorem Pchi_bound {ι : Type*} (s : Finset ι) (χ : ι → ℂ) (w : ι → ℝ)
    (hχ : ∀ i ∈ s, ‖χ i‖ ≤ 1) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ‖∑ i ∈ s, χ i * (w i : ℂ)‖ ≤ ∑ i ∈ s, w i := by
  calc ‖∑ i ∈ s, χ i * (w i : ℂ)‖ ≤ ∑ i ∈ s, ‖χ i * (w i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖χ i‖ * w i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
    _ ≤ ∑ i ∈ s, 1 * w i := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact mul_le_mul_of_nonneg_right (hχ i hi) (hw i hi)
    _ = ∑ i ∈ s, w i := by simp

/-- **特征的模长**：射线类特征取单位圆上的值。

这里作为前提传入（`RayChar K q = Cl_q →* ℂˣ`，模长自动为 1）。 -/
theorem Pchi_bound' {ι : Type*} (s : Finset ι) (χ : ι → ℂ) (w : ι → ℝ)
    (hχ : ∀ i ∈ s, ‖χ i‖ = 1) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ‖∑ i ∈ s, χ i * (w i : ℂ)‖ ≤ ∑ i ∈ s, w i :=
  Pchi_bound s χ w (fun i hi => (hχ i hi).le) hw

/-- **`H_𝔮` 的单调性**：截断点越大，和越大（权重非负时）。 -/
theorem Hq_mono {ι : Type*} (s t : Finset ι) (w : ι → ℝ)
    (hsub : s ⊆ t) (hw : ∀ i ∈ t, 0 ≤ w i) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ t, w i :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hit _ => hw i hit)

end RayClassHeckeMoment

/-
# `S_K` 的四项分解与误差界（连接 `double_truncation` 与三个尾项的界）

## 缺的那一环

`double_truncation` 给出恒等式：

```
Σ_χ |L χ|² = (Σ PY·conj PX).re + (Σ PY·conj RX).re
           + (Σ RY·conj PX).re + (Σ RY·conj RX).re
```

三个尾项的界（复数模长）见 `I2_bound` / `I3_bound` / `I4_bound`；
「四项界 ⟹ `|S − M| ≤ C log Q`」的组装定理也已单独给出。

**本文件补中间这一步**：把 `double_truncation` 的四项与这些界接起来。

## 技术点

`double_truncation` 的四项是**复数**，`error_accumulation` 用的是**实数**。
所以要取实部：

- `S_K = I_1 + I_2 + I_3 + I_4`，其中 `I_j := (第 j 个复数和的).re`
- `|I_j| = |(和的).re| ≤ ‖和的‖`，于是模长界直接给出实部界
-/

namespace RayClassHeckeMoment


/-- **`S_K` 的四项分解 + 三个尾项的界**。

给定 `L χ = PY χ + RY χ` 和 `conj(L χ) = conj(PX χ) + conj(RX χ)`，

```
∃ I_1 I_2 I_3 I_4,  Σ_χ |L χ|² = I_1 + I_2 + I_3 + I_4
  ∧ |I_2| ≤ HP·HX·card
  ∧ |I_3| ≤ HP·HR·card
  ∧ |I_4| ≤ HR·HX·card
```

`I_1` 的界由主项分析给出（不在本定理范围内）。 -/
theorem SK_four_term_bounds
    {ι : Type*} (s : Finset ι) (L PX PY RX RY : ι → ℂ)
    (hY : ∀ χ ∈ s, L χ = PY χ + RY χ)
    (hX : ∀ χ ∈ s, (starRingEnd ℂ) (L χ)
      = (starRingEnd ℂ) (PX χ) + (starRingEnd ℂ) (RX χ))
    (HP HR HX : ℝ) (hHP : 0 ≤ HP) (hHR : 0 ≤ HR) (hHX : 0 ≤ HX)
    (hPX : ∀ χ ∈ s, ‖PX χ‖ ≤ HP) (hPY : ∀ χ ∈ s, ‖PY χ‖ ≤ HP)
    (hRX : ∀ χ ∈ s, ‖RX χ‖ ≤ HX) (hRY : ∀ χ ∈ s, ‖RY χ‖ ≤ HR) :
    ∃ I1 I2 I3 I4 : ℝ,
      (∑ χ ∈ s, Complex.normSq (L χ)) = I1 + I2 + I3 + I4 ∧
      |I2| ≤ HP * HX * s.card ∧
      |I3| ≤ HP * HR * s.card ∧
      |I4| ≤ HR * HX * s.card := by
  refine ⟨(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re,
          (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re,
          (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re,
          (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re,
          ?_, ?_, ?_, ?_⟩
  · -- 分解：直接是 `double_truncation`
    exact double_truncation s L PX PY RX RY hY hX
  · -- I_2 的界
    calc |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re|
        ≤ ‖∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HP * HX * s.card := I2_bound s PY RX HP HX hHP hHX hPY hRX
  · -- I_3 的界
    calc |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re|
        ≤ ‖∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HP * HR * s.card := I3_bound s PX RY HP HR hHP hHR hPX hRY
  · -- I_4 的界
    calc |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re|
        ≤ ‖∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HR * HX * s.card := I4_bound s RY RX HR HX hHR hHX hRY hRX

end RayClassHeckeMoment

/-
# 归约定理：四项估计 ⟹ 定理 1.1 的结论

## 这是整条链的最后一环

把前面各轮的定理串成**一条**：

```
给定 SK 的四项分解、I_1 与主项之差、三个尾项的界，
则 |S_K − 主项| ≤ (C_1 + 三个尾项常数) · log Q
```

这正是定理 1.1 的结论形式。
-/

namespace RayClassHeckeMoment


/-- **定理 1.1 的归约**：四项估计直接给出结论。

给定 `L χ = PY χ + RY χ`、`conj(L χ) = conj(PX χ) + conj(RX χ)`，
以及

- `|I_1 − mainTerm| ≤ C1·Lg`，其中 `I_1 = (Σ PY·conj PX).re`
- `‖P‖ ≤ HP`、`‖R(X)‖ ≤ HX`、`‖R(Y)‖ ≤ HR`
- `Lg ≥ 1`

则

```
|Σ_χ |L χ|² − mainTerm| ≤ (C1 + HP·HX·card + HP·HR·card + HR·HX·card) · Lg
```

左边是 `|S_K − 主项|`，右边是「常数 × log Q」——这就是定理 1.1。 -/
theorem theorem_1_1_reduction
    {ι : Type*} (s : Finset ι) (L PX PY RX RY : ι → ℂ)
    (hY : ∀ χ ∈ s, L χ = PY χ + RY χ)
    (hX : ∀ χ ∈ s, (starRingEnd ℂ) (L χ)
      = (starRingEnd ℂ) (PX χ) + (starRingEnd ℂ) (RX χ))
    (HP HR HX C1 Lg mainTerm : ℝ)
    (hHP : 0 ≤ HP) (hHR : 0 ≤ HR) (hHX : 0 ≤ HX) (_hC1 : 0 ≤ C1)
    (hLg : 1 ≤ Lg)
    (hPX : ∀ χ ∈ s, ‖PX χ‖ ≤ HP) (hPY : ∀ χ ∈ s, ‖PY χ‖ ≤ HP)
    (hRX : ∀ χ ∈ s, ‖RX χ‖ ≤ HX) (hRY : ∀ χ ∈ s, ‖RY χ‖ ≤ HR)
    (hI1 : |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - mainTerm| ≤ C1 * Lg) :
    |(∑ χ ∈ s, Complex.normSq (L χ)) - mainTerm|
      ≤ (C1 + HP * HX * s.card + HP * HR * s.card + HR * HX * s.card) * Lg := by
  -- 分解：`double_truncation` 的显式形式
  have hdec : (∑ χ ∈ s, Complex.normSq (L χ))
      = (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re
        + (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re
        + (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re
        + (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re :=
    double_truncation s L PX PY RX RY hY hX
  -- 三个尾项的界
  have hb2 : |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re| ≤ HP * HX * s.card := by
    calc |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re|
        ≤ ‖∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HP * HX * s.card := I2_bound s PY RX HP HX hHP hHX hPY hRX
  have hb3 : |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re| ≤ HP * HR * s.card := by
    calc |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re|
        ≤ ‖∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HP * HR * s.card := I3_bound s PX RY HP HR hHP hHR hPX hRY
  have hb4 : |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re| ≤ HR * HX * s.card := by
    calc |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re|
        ≤ ‖∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)‖ := Complex.abs_re_le_norm _
      _ ≤ HR * HX * s.card := I4_bound s RY RX HR HX hHR hHX hRY hRX
  -- 三角不等式
  have htri : |(∑ χ ∈ s, Complex.normSq (L χ)) - mainTerm|
      ≤ |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - mainTerm|
        + |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re|
        + |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re|
        + |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re| := by
    rw [hdec]
    have e : (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re
          + (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re
          + (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re
          + (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re - mainTerm
        = ((∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - mainTerm)
          + (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re
          + (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re
          + (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re := by ring
    rw [e]
    have a1 : |((∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - mainTerm)
          + (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re
          + (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re
          + (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re|
        ≤ |((∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - mainTerm)
          + (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re
          + (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re|
          + |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (RX χ)).re| := abs_add_le _ _
    have a2 : |((∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - mainTerm)
          + (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re
          + (∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re|
        ≤ |((∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - mainTerm)
          + (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re|
          + |(∑ χ ∈ s, RY χ * (starRingEnd ℂ) (PX χ)).re| := abs_add_le _ _
    have a3 : |((∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - mainTerm)
          + (∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re|
        ≤ |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (PX χ)).re - mainTerm|
          + |(∑ χ ∈ s, PY χ * (starRingEnd ℂ) (RX χ)).re| := abs_add_le _ _
    linarith
  -- 合并常数
  have hA2 : 0 ≤ HP * HX * s.card := by positivity
  have hA3 : 0 ≤ HP * HR * s.card := by positivity
  have hA4 : 0 ≤ HR * HX * s.card := by positivity
  have hLg0 : 0 ≤ Lg := by linarith
  have hsum : |(∑ χ ∈ s, Complex.normSq (L χ)) - mainTerm|
      ≤ C1 * Lg + HP * HX * s.card + HP * HR * s.card + HR * HX * s.card := by
    linarith [htri, hI1, hb2, hb3, hb4]
  have hfinal : C1 * Lg + HP * HX * s.card + HP * HR * s.card + HR * HX * s.card
      ≤ (C1 + HP * HX * s.card + HP * HR * s.card + HR * HX * s.card) * Lg := by
    nlinarith [hA2, hA3, hA4, hLg0, hLg]
  linarith [hsum, hfinal]

end RayClassHeckeMoment

/-
# 问题 3：`I_1` 与主项之差

## 已有的零件

**`I1_final`** 已经把 `I_1` 化成

```
I_1 = h·Σ_i f_i² − (Σ_C uX C)² + [h·Σ_C uX C·e C − (Σ_C uX C)·(Σ_C e C)]
```

前两项是主项骨架，方括号是误差。

**`I1_error_bound`** 给出误差项的界。

**`I1_approaches_mainTerm`** 给出

```
|hq·SX − HX² − (hq·ζ·E − η²)| ≤ |hq|·e1 + e2·K
```

其中 `|SX − ζ·E| ≤ e1`（模块 G，Euler 乘积）、`|HX − η| ≤ e2`（模块 D，调和和渐近）。

## 本文件

把这三块拼起来，得到 `|I_1 − mainTerm|` 的完整界。
-/

namespace RayClassHeckeMoment


/-- **`I_1` 的误差项界**（`I1_final` 的方括号部分）。

`I1_final` 给出 `I_1 = 主项骨架 + 误差`，其中

```
误差 = h·Σ_C uX C·e C − (Σ_C uX C)·(Σ_C e C)
```

这里界住它。 -/
theorem I1_error_part_bound
    {G : Type*} [Fintype G] (h : ℂ) (uX e : G → ℂ) (ε : ℝ)
    (he : ∀ C, ‖e C‖ ≤ ε) (_huX : ∀ C, 0 ≤ ‖uX C‖) :
    ‖h * ∑ C, uX C * e C - (∑ C, uX C) * ∑ C, e C‖
      ≤ ‖h‖ * ε * (∑ C, ‖uX C‖) + (∑ C, ‖uX C‖) * (Fintype.card G * ε) := by
  have htri := norm_sub_le (h * ∑ C, uX C * e C) ((∑ C, uX C) * ∑ C, e C)
  -- 第一块
  have hb1 : ‖h * ∑ C, uX C * e C‖ ≤ ‖h‖ * ε * (∑ C, ‖uX C‖) := by
    rw [norm_mul]
    have hin : ‖∑ C, uX C * e C‖ ≤ ε * (∑ C, ‖uX C‖) := by
      calc ‖∑ C, uX C * e C‖ ≤ ∑ C, ‖uX C * e C‖ := norm_sum_le _ _
        _ ≤ ∑ C, ‖uX C‖ * ε := by
            refine Finset.sum_le_sum ?_
            intro C _
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (he C) (norm_nonneg _)
        _ = ε * (∑ C, ‖uX C‖) := by rw [← Finset.sum_mul]; ring
    nlinarith [norm_nonneg (∑ C, uX C * e C), norm_nonneg h]
  -- 第二块
  have hb2 : ‖(∑ C, uX C) * ∑ C, e C‖
      ≤ (∑ C, ‖uX C‖) * (Fintype.card G * ε) := by
    rw [norm_mul]
    have h1 : ‖∑ C, uX C‖ ≤ ∑ C, ‖uX C‖ := norm_sum_le _ _
    have h2 : ‖∑ C, e C‖ ≤ (Fintype.card G : ℝ) * ε := by
      calc ‖∑ C, e C‖ ≤ ∑ C, ‖e C‖ := norm_sum_le _ _
        _ ≤ ∑ _C : G, ε := Finset.sum_le_sum fun C _ => he C
        _ = (Fintype.card G : ℝ) * ε := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Finset.sum_nonneg fun C _ => norm_nonneg _)
  linarith [htri, hb1, hb2]

/-- **问题 3 的主定理**：`I_1` 与主项之差。

把三块拼起来：

- `I1_final`：`I_1 = h·Σf² − (ΣuX)² + 误差`
- 本文件 `I1_error_part_bound`：误差项的界
- `I1_approaches_mainTerm`：`|hq·SX − HX² − mainTerm骨架| ≤ |hq|·e1 + e2·K`

得到

```
|I_1 − mainTerm骨架| ≤ (|hq|·e1 + e2·K) + [误差项的界]
```

其中 `e1` 来自模块 G（Euler 乘积），`e2` 来自模块 D（调和和渐近）。 -/
theorem I1_mainTerm_bound
    (I1 hq SX HX zeta E eta K e1 e2 err : ℝ)
    (hI1 : I1 = hq * SX - HX ^ 2 + err)
    (hG : |SX - zeta * E| ≤ e1)
    (hD : |HX - eta| ≤ e2)
    (hK : |HX + eta| ≤ K) :
    |I1 - (hq * zeta * E - eta ^ 2)| ≤ |hq| * e1 + e2 * K + |err| := by
  have hmain := I1_approaches_mainTerm hq zeta E HX eta SX e1 e2 K hG hD hK
  have e : I1 - (hq * zeta * E - eta ^ 2)
      = (hq * SX - HX ^ 2 - (hq * zeta * E - eta ^ 2)) + err := by
    rw [hI1]; ring
  rw [e]
  calc |(hq * SX - HX ^ 2 - (hq * zeta * E - eta ^ 2)) + err|
      ≤ |hq * SX - HX ^ 2 - (hq * zeta * E - eta ^ 2)| + |err| := abs_add_le _ _
    _ ≤ |hq| * e1 + e2 * K + |err| := by linarith

end RayClassHeckeMoment

open Ideal NumberField
open Ideal NumberField Filter
open scoped BigOperators


/-
# 模块 G 的接口：Euler 乘积与截断尾

论文模块 G 要证两件事：

```
Σ_{(𝔞,𝔮)=1} 1/(N𝔞)² = ζ_K(2)·∏_{𝔭∣𝔮}(1 − 1/(N𝔭)²)
Σ_{N𝔞>X} 1/(N𝔞)² = O_K(X⁻¹)
```

由此推出截断和的尾部估计。本文件把它定义成一个结构，作为本工程的显式前提。

## 为什么需要一个结构而不是一个 `Prop`

模块 G 讨论的对象是「截断和」`S(𝔮, X)`。要让下游定理能用它，必须同时给出

- `S` 的定义（作为字段）
- 收敛性（`S(𝔮, X) → ζ_K(2)·E(𝔮)`）
- 尾部速度（`|S(𝔮,X) − ζ_K(2)E(𝔮)| ≤ C/X`）

三样缺一不可，所以用 `structure` 打包。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **模块 G 的内容**。

`S 𝔮 X` 是截断和 `Σ_{N𝔞≤X, (𝔞,𝔮)=1} 1/(N𝔞)²`。 -/
structure ModuleG (K : Type*) [Field K] [NumberField K] where
  /-- 截断和 `S 𝔮 X` -/
  S : Ideal (𝓞 K) → ℝ → ℝ
  /-- 收敛到 `ζ_K(2)·∏(1 − 1/(N𝔭)²)` -/
  tendsto : ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥),
    Tendsto (S q) atTop (nhds (zetaTwo K * eulerFactor K q))
  /-- 尾部 `O_K(1/X)`：`|S 𝔮 X − ζ_K(2)E| ≤ C/X` -/
  tail_bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (X : ℝ), 1 ≤ X →
    |S q X - zetaTwo K * eulerFactor K q| ≤ C / X

/-- 模块 G 的直接推论：截断和逼近 Euler 乘积，误差 `O(1/X)`。 -/
theorem ModuleG.approx (G : ModuleG K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)) (_hq : q ≠ ⊥) (X : ℝ), 1 ≤ X →
      |G.S q X - zetaTwo K * eulerFactor K q| ≤ C / X :=
  G.tail_bound

/-- 模块 G 的推论：`h_𝔮·S 𝔮 X` 逼近 `h_𝔮·ζ_K(2)·E(𝔮)`。

误差是 `|h_𝔮|·C/X`——当 `X ≍ Q` 且 `h_𝔮 ≪ Q` 时是 `O_K(1)`，
这正是论文式 (5.5) 里主项 `h_𝔮 Σ 1/(N𝔞)²` 的截断误差。 -/
theorem ModuleG.mul_approx (G : ModuleG K) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      |(rayClassNumber K q : ℝ) * G.S q X -
          (rayClassNumber K q : ℝ) * (zetaTwo K * eulerFactor K q)| ≤
        (rayClassNumber K q : ℝ) * (C / X) := by
  obtain ⟨C, hC, hbound⟩ := G.tail_bound
  refine ⟨C, hC, fun X hX => ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hbound q hq X hX) (Nat.cast_nonneg _)

end RayClassHeckeMoment

/-
# 问题 4：模块 D（理想调和和渐近）

## 论文的模块 D

```
H_𝔮(X) = (λ_K φ_K(𝔮)/Q)(log Q + Σ_𝔮) + O_K(1)
```

证明路线：理想调和和 `H_K(x) = λ_K log x + κ_K + O(x^{-1/2})`，
再用理想 Möbius 反演去掉 `(𝔞,𝔮)=1` 的条件。

## 和 `ModuleG` 同样的处理

工程里 `ModuleG` 是一个 structure，字段是「部分和函数 + 它趋于 Euler 乘积 + 尾项界」，
从来没有被构造过。这是「论文命名的结果作为前提」的封装方式。

本文件用同样的方式封装模块 D。**这样 `I_1` 的估计就只依赖两个有序的输入**：

- `ModuleG K`：`Σ_{N𝔞≤X,(𝔞,𝔮)=1} 1/(N𝔞)² → ζ_K(2)∏(1−1/(N𝔭)²)`，误差 `O(1/X)`
- `ModuleD K`：`H_𝔮(X) → (λ_Kφ_K/Q)(log Q+Σ_𝔮)`，误差 `O(1)`

-/

namespace RayClassHeckeMoment



/-- **模块 D**：理想调和和的渐近。

论文：`H_𝔮(X) = (λ_K φ_K(𝔮)/Q)(log Q + Σ_𝔮) + O_K(1)`，
误差常数只依赖 `K`。 -/
structure ModuleD (K : Type*) [Field K] [NumberField K] where
  /-- 调和和 `H_𝔮(X) = Σ_{N𝔞≤X, (𝔞,𝔮)=1} 1/N𝔞` -/
  H : Ideal (𝓞 K) → ℝ → ℝ
  /-- 渐近：误差一致有界 -/
  bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ, 1 ≤ X →
    |H q X - (lambdaK K * (eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ))
        * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q)| ≤ C

/-- **主项的第二个因子**：`η_𝔮 = (λ_K φ_K/Q)(log Q + Σ_𝔮)`。

这是论文里 `H_𝔮(X)` 的渐近主项，也是 `mainTerm` 里第二项的平方根。 -/
noncomputable def eta (K : Type*) [Field K] [NumberField K] (q : Ideal (𝓞 K)) : ℝ :=
  lambdaK K * (eulerPhi K q : ℝ) / (Ideal.absNorm q : ℝ)
    * (Real.log (Ideal.absNorm q : ℝ) + sigmaQ K q)

/-- **模块 D 给出一致误差界**：`|H_𝔮(X) − η_𝔮| ≤ C`。

这正是 `I1_mainTerm_bound` 需要的 `hD`。 -/
theorem ModuleD.exists_uniform_bound
    (K : Type*) [Field K] [NumberField K] (D : ModuleD K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ, 1 ≤ X →
      |D.H q X - eta K q| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := D.bound
  exact ⟨C, hC, fun q hq X hX => hbd q hq X hX⟩

/-- **模块 `G` 给出一致误差界**：`|S_𝔮(X) − ζ_K(2)∏(1−1/(N𝔭)²)| ≤ C/X`。

这是 `I1_mainTerm_bound` 需要的 `hG`。 -/
theorem ModuleG.exists_uniform_bound
    (K : Type*) [Field K] [NumberField K] (G : ModuleG K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Ideal (𝓞 K)), q ≠ ⊥ → ∀ X : ℝ, 1 ≤ X →
      |G.S q X - zetaTwo K * eulerFactor K q| ≤ C / X :=
  G.tail_bound


/-! ## 把模块 D、G 接进 `I_1` 的估计 -/

/-- **`I_1` 与主项之差，只依赖模块 D 和 G**。

这是 `I1_mainTerm_bound` 在具体情境下的形式：

- `SX := G.S q X`（模块 G 的部分和），`|SX − ζ_K(2)∏| ≤ Cg`
- `HX := D.H q X`（模块 D 的调和和），`|HX − η_𝔮| ≤ Cd`
- `|HX + η_𝔮| ≤ Kb`（`H` 和 `η` 都非负，所以取 `Kb = 2 max`）

结论：`|I_1 − (h_𝔮·ζ_K(2)∏ − η_𝔮²)| ≤ |h_𝔮|·Cg + Cd·Kb + |err|`。

**这就是论文 §5 的 `I_1` 估计**，右边三项分别是模块 G 误差、模块 D 误差、和 `I1_final` 的误差项。 -/
theorem I1_bound_from_D_G
    (K : Type*) [Field K] [NumberField K] (G : ModuleG K) (D : ModuleD K)
    (q : Ideal (𝓞 K)) (X : ℝ)
    (Cg Cd Kb : ℝ)
    (hG : |G.S q X - zetaTwo K * eulerFactor K q| ≤ Cg)
    (hD : |D.H q X - eta K q| ≤ Cd)
    (hK : |D.H q X + eta K q| ≤ Kb)
    (I1 hq err : ℝ)
    (hI1 : I1 = hq * G.S q X - (D.H q X) ^ 2 + err) :
    |I1 - (hq * zetaTwo K * eulerFactor K q - (eta K q) ^ 2)|
      ≤ |hq| * Cg + Cd * Kb + |err| := by
  have h := I1_mainTerm_bound I1 hq (G.S q X) (D.H q X)
    (zetaTwo K) (eulerFactor K q) (eta K q) Kb Cg Cd err hI1 hG hD hK
  calc |I1 - (hq * zetaTwo K * eulerFactor K q - (eta K q) ^ 2)|
      ≤ |hq| * Cg + Cd * Kb + |err| := h
    _ = |hq| * Cg + Cd * Kb + |err| := rfl
end RayClassHeckeMoment
