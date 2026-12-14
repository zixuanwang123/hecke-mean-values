import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# `I_1` 误差的积分界（论文第 490–494 行）

论文式 (5.2) 的第三项是 `∫_X^Y E_C(t)/t² dt`，其中 `E_C(t) = O_K(√(t/Q) + 1)`。
论文说这一项是 `O_K(Q⁻¹)`。

本文件先做其中不含 `√` 的部分：`∫_X^Y 1/t² dt = 1/X − 1/Y`。
-/

open MeasureTheory intervalIntegral
open scoped ComplexConjugate


namespace RayClassHeckeMoment

/-- **`∫_X^Y 1/t² dt = 1/X − 1/Y`**（`0 < X ≤ Y`）。

-/
theorem integral_inv_sq (X Y : ℝ) (hX : 0 < X) (hXY : X ≤ Y) :
    ∫ t in X..Y, 1 / t ^ 2 = 1 / X - 1 / Y := by
  have hY : 0 < Y := hX.trans_le hXY
  have hne : ∀ t ∈ Set.uIcc X Y, t ≠ 0 := by
    intro t ht
    simp only [Set.uIcc, Set.mem_Icc] at ht
    rw [min_eq_left hXY] at ht
    have h1 : 0 < t := lt_of_lt_of_le hX ht.1
    exact ne_of_gt h1
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.uIcc X Y) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
    intro t ht
    exact pow_ne_zero 2 (hne t ht)
  have hderiv : ∀ t ∈ Set.uIcc X Y, HasDerivAt (fun t : ℝ => -(1 / t)) (1 / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := hne t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / t ^ 2)) t := by
      simpa using hasDerivAt_inv ht0
    simpa using h1.neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  linarith [h]

/-- 推论：`∫_X^Y 1/t² dt ≤ 1/X`（`0 < X ≤ Y`）。 -/
theorem integral_inv_sq_le (X Y : ℝ) (hX : 0 < X) (hXY : X ≤ Y) :
    ∫ t in X..Y, 1 / t ^ 2 ≤ 1 / X := by
  rw [integral_inv_sq X Y hX hXY]
  have hY : 0 < Y := hX.trans_le hXY
  have h : 0 ≤ 1 / Y := by positivity
  linarith

end RayClassHeckeMoment

/-
# `I_1` 误差的 `√` 积分（论文第 490–494 行）

`I_1` 误差的第三项是 `∫_X^Y E_C(t)/t² dt`，其中 `E_C(t) = O_K(√(t/Q) + 1)`。
拆成两半：`∫ 1/t²` 和 `∫ √(t/Q)/t²`。

后者的核心是 `∫_X^Y t^(-3/2) dt`，因为

```
√(t/Q)/t² = t^(1/2)/(√Q · t²) = Q^(-1/2) · t^(-3/2)
```

本文件做 `∫_X^Y t^(-3/2) dt = 2/√X − 2/√Y`。
-/


namespace RayClassHeckeMoment

/-- **`∫_X^Y t^(-3/2) dt = 2/√X − 2/√Y`**（`0 < X ≤ Y`）。

这是 `I_1` 误差里 `∫ √(t/Q)/t²` 的核心，因为 `√(t/Q)/t² = Q^(-1/2)·t^(-3/2)`。 -/
theorem integral_rpow_neg_three_halves (X Y : ℝ) (hX : 0 < X) (hXY : X ≤ Y) :
    ∫ t in X..Y, t ^ (-(3 / 2) : ℝ) = 2 / Real.sqrt X - 2 / Real.sqrt Y := by
  have hY : 0 < Y := hX.trans_le hXY
  -- `0` 不在 `uIcc X Y` 里
  have h0 : (0:ℝ) ∉ Set.uIcc X Y := by
    simp only [Set.uIcc, Set.mem_Icc, not_and, not_le]
    intro h
    rw [min_eq_left hXY] at h
    linarith
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  -- `-3/2 + 1 = -1/2`
  have e1 : (-(3 / 2 : ℝ) + 1) = -(1 / 2) := by norm_num
  rw [e1]
  -- `y^(-1/2) = 1/√y`
  have hYr : Y ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt Y := by
    rw [Real.rpow_neg (le_of_lt hY), Real.sqrt_eq_rpow]
    simp only [one_div]
  have hXr : X ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt X := by
    rw [Real.rpow_neg (le_of_lt hX), Real.sqrt_eq_rpow]
    simp only [one_div]
  rw [hYr, hXr]
  field_simp
  ring

/-- 推论：`∫_X^Y t^(-3/2) dt ≤ 2/√X`（`0 < X ≤ Y`）。 -/
theorem integral_rpow_neg_three_halves_le (X Y : ℝ) (hX : 0 < X) (hXY : X ≤ Y) :
    ∫ t in X..Y, t ^ (-(3 / 2) : ℝ) ≤ 2 / Real.sqrt X := by
  rw [integral_rpow_neg_three_halves X Y hX hXY]
  have hY : 0 < Y := hX.trans_le hXY
  have h : 0 ≤ 2 / Real.sqrt Y := by positivity
  linarith

end RayClassHeckeMoment

/-
# `I_1` 误差积分的代数核心

`I_1` 误差的第三项是 `∫_X^Y E_C(t)/t² dt`，`E_C(t) = O_K(√(t/Q) + 1)`。
要拆成两个积分，需要恒等式

```
√(t/Q)/t² = Q^(-1/2) · t^(-3/2)      (t > 0, Q > 0)
```

本文件证这个纯代数恒等式，接上 `∫ t^(-3/2) = 2/√X − 2/√Y`。
-/

namespace RayClassHeckeMoment

/-- **`√(t/Q)/t² = Q^(-1/2) · t^(-3/2)`**（`t > 0, Q > 0`）。

于是 `∫_X^Y √(t/Q)/t² dt = Q^(-1/2) · (2/√X − 2/√Y)`。 -/
theorem sqrt_div_sq_eq_rpow (Q t : ℝ) (hQ : 0 < Q) (ht : 0 < t) :
    Real.sqrt (t / Q) / t ^ 2 = Q ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 2) : ℝ) := by
  -- `√(t/Q) = t^(1/2) · Q^(-1/2)`
  have h1 : Real.sqrt (t / Q) = t ^ (1 / 2 : ℝ) * Q ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_div (le_of_lt ht) Q, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_neg (le_of_lt hQ)]
    ring
  -- `t^(1/2)/t² = t^(-3/2)`
  have htinv : t ^ (1 / 2 : ℝ) / t ^ (2 : ℝ) = t ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_sub ht (1 / 2 : ℝ) (2 : ℝ)]
    norm_num
  rw [h1, mul_comm (t ^ (1 / 2 : ℝ)) (Q ^ (-(1 / 2) : ℝ)), mul_div_assoc]
  rw [show t ^ 2 = t ^ (2 : ℝ) from (Real.rpow_natCast t 2).symm, htinv]

end RayClassHeckeMoment

/-
# `I_4` 的 Cauchy–Schwarz 步（论文第 646–651 行）

论文对 `I_4` 用 Cauchy–Schwarz：

```
|I_4| ≤ (Σ_{χ≠1}|R_χ(Y)|²)^{1/2} · (Σ_{χ≠1}|R_χ(X)|²)^{1/2}
```

本文件把这步的**代数核心**证出来：对任意两族复数 `R1 R2`，

```
‖Σ_χ R1 χ · conj(R2 χ)‖ ≤ √(Σ_χ ‖R1 χ‖²) · √(Σ_χ ‖R2 χ‖²)
```

证明分三步：
1. 三角不等式：`‖Σ z‖ ≤ Σ ‖z‖`
2. `‖z · conj w‖ = ‖z‖ · ‖w‖`
3. 实数列的 Cauchy–Schwarz：`(Σ a_i b_i)² ≤ (Σ a_i²)(Σ b_i²)`
-/

namespace RayClassHeckeMoment


/-- **`I_4` 的 Cauchy–Schwarz 步**。

```
‖Σ_χ R1 χ · conj(R2 χ)‖ ≤ √(Σ_χ ‖R1 χ‖²) · √(Σ_χ ‖R2 χ‖²)
``` -/
theorem I4_cauchy_schwarz {ι : Type*} (s : Finset ι) (R1 R2 : ι → ℂ) :
    ‖∑ χ ∈ s, R1 χ * (starRingEnd ℂ) (R2 χ)‖
      ≤ Real.sqrt (∑ χ ∈ s, ‖R1 χ‖ ^ 2) * Real.sqrt (∑ χ ∈ s, ‖R2 χ‖ ^ 2) := by
  -- 第一步 + 第二步：三角不等式与乘性
  have h1 : ‖∑ χ ∈ s, R1 χ * (starRingEnd ℂ) (R2 χ)‖
      ≤ ∑ χ ∈ s, ‖R1 χ‖ * ‖R2 χ‖ := by
    calc ‖∑ χ ∈ s, R1 χ * (starRingEnd ℂ) (R2 χ)‖
        ≤ ∑ χ ∈ s, ‖R1 χ * (starRingEnd ℂ) (R2 χ)‖ := norm_sum_le _ _
      _ = ∑ χ ∈ s, ‖R1 χ‖ * ‖R2 χ‖ := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [Complex.norm_mul, Complex.norm_conj]
  -- 第三步：实数列 Cauchy–Schwarz
  have h2 : (∑ χ ∈ s, ‖R1 χ‖ * ‖R2 χ‖) ^ 2
      ≤ (∑ χ ∈ s, ‖R1 χ‖ ^ 2) * (∑ χ ∈ s, ‖R2 χ‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun χ => ‖R1 χ‖) (fun χ => ‖R2 χ‖)
  -- 右端的平方
  have hA : 0 ≤ ∑ χ ∈ s, ‖R1 χ‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ ∑ χ ∈ s, ‖R2 χ‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hBsq : (Real.sqrt (∑ χ ∈ s, ‖R1 χ‖ ^ 2) * Real.sqrt (∑ χ ∈ s, ‖R2 χ‖ ^ 2)) ^ 2
      = (∑ χ ∈ s, ‖R1 χ‖ ^ 2) * (∑ χ ∈ s, ‖R2 χ‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hCS : 0 ≤ Real.sqrt (∑ χ ∈ s, ‖R1 χ‖ ^ 2) * Real.sqrt (∑ χ ∈ s, ‖R2 χ‖ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hleft : 0 ≤ ∑ χ ∈ s, ‖R1 χ‖ * ‖R2 χ‖ := Finset.sum_nonneg fun _ _ => by positivity
  have hsq : (∑ χ ∈ s, ‖R1 χ‖ * ‖R2 χ‖) ^ 2
      ≤ (Real.sqrt (∑ χ ∈ s, ‖R1 χ‖ ^ 2) * Real.sqrt (∑ χ ∈ s, ‖R2 χ‖ ^ 2)) ^ 2 := by
    rw [hBsq]
    exact h2
  calc ‖∑ χ ∈ s, R1 χ * (starRingEnd ℂ) (R2 χ)‖
      ≤ ∑ χ ∈ s, ‖R1 χ‖ * ‖R2 χ‖ := h1
    _ ≤ Real.sqrt (∑ χ ∈ s, ‖R1 χ‖ ^ 2) * Real.sqrt (∑ χ ∈ s, ‖R2 χ‖ ^ 2) := by
        nlinarith [hsq, hCS, hleft]

end RayClassHeckeMoment

/-
# `I_4` 的离散 Minkowski 不等式

论文第 652–656 行用**积分形式的 Minkowski 不等式**：

```
(Σ_χ |R_χ(T)|²)^{1/2} ≤ ∫_T^∞ (Σ_χ |A(x,χ) − A(T,χ)|²)^{1/2} / x² dx
```

其有限维核心是下面的**离散 Minkowski**：`L²` 范数满足三角不等式。

```
√(Σ_i ‖a_i + b_i‖²) ≤ √(Σ_i ‖a_i‖²) + √(Σ_i ‖b_i‖²)
```

证明：展开 `‖a+b‖² = ‖a‖² + ‖b‖² + 2Re(a·conj b)`，
对交叉项用 Cauchy–Schwarz，得
`Σ‖a+b‖² ≤ A + B + 2√A√B = (√A + √B)²`，再开方。
-/

namespace RayClassHeckeMoment


/-- **离散 Minkowski**：`L²` 范数的三角不等式。

`√(Σ ‖a_i + b_i‖²) ≤ √(Σ ‖a_i‖²) + √(Σ ‖b_i‖²)`。

这是论文 `I_4` 估计里积分形式 Minkowski 的有限维核心。 -/
theorem sqrt_sum_norm_sq_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    Real.sqrt (∑ i ∈ s, ‖a i + b i‖ ^ 2)
      ≤ Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) + Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) := by
  set A := ∑ i ∈ s, ‖a i‖ ^ 2 with hAdef
  set B := ∑ i ∈ s, ‖b i‖ ^ 2 with hBdef
  set C := ∑ i ∈ s, (a i * (starRingEnd ℂ) (b i)).re with hCdef
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  -- 逐点展开
  have hpoint : ∀ i ∈ s,
      ‖a i + b i‖ ^ 2 = ‖a i‖ ^ 2 + ‖b i‖ ^ 2 + 2 * (a i * (starRingEnd ℂ) (b i)).re := by
    intro i _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
  -- 求和
  have hsum : ∑ i ∈ s, ‖a i + b i‖ ^ 2 = A + B + 2 * C := by
    rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    try simp only [hAdef, hBdef, hCdef]
  -- 交叉项的 Cauchy–Schwarz
  have hCS : C ≤ Real.sqrt A * Real.sqrt B := by
    have h1 : C ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc (a i * (starRingEnd ℂ) (b i)).re
          ≤ ‖a i * (starRingEnd ℂ) (b i)‖ := Complex.re_le_norm _
        _ = ‖a i‖ * ‖b i‖ := by rw [Complex.norm_mul, Complex.norm_conj]
    have hnn : 0 ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := Finset.sum_nonneg fun _ _ => by positivity
    have hcs : (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 ≤ A * B := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖)
      simpa [hAdef, hBdef] using h
    have hAB : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    have hAB' : 0 ≤ Real.sqrt A * Real.sqrt B :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
      rw [hAB]; exact hcs
    nlinarith [hsq, hnn, hAB']
  -- 合并
  have hmain : ∑ i ∈ s, ‖a i + b i‖ ^ 2 ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    rw [hsum]
    nlinarith [hCS, Real.mul_self_sqrt hA, Real.mul_self_sqrt hB]
  have hnonneg : 0 ≤ ∑ i ∈ s, ‖a i + b i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc Real.sqrt (∑ i ∈ s, ‖a i + b i‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) := Real.sqrt_le_sqrt hmain
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (by positivity)

end RayClassHeckeMoment

/-
# `I_2`/`I_3` 的积分计算

## 论文用的积分

`I_2 = ∫_X^∞ J_2(x)/x² dx`。由 `J2_bound_from_counting`，
`|J_2(x)| ≤ C·H_𝔮(Y)·(√(x/Q) + 1)`。所以需要算

```
∫_X^∞ (√(x/Q) + 1)/x² dx = 2/√(QX) + 1/X
```

代入 `X = Q/(8B)` 得 `(2√(8B) + 8B)/Q`，即 `O(1/Q)`。

## 本文件

把这两个初等积分算出来（有限区间版本，`Y` 可取大）：

```
∫_X^Y √(t/Q)/t² dt = Q^(-1/2)·(2/√X − 2/√Y)
∫_X^Y 1/t² dt      = 1/X − 1/Y
```

用 rpow 恒等式 `√(t/Q)/t² = Q^(-1/2)·t^(-3/2)`、`∫ t^(-3/2)` 与 `∫ 1/t²`。
-/


namespace RayClassHeckeMoment

/-- **`∫_X^Y √(t/Q)/t² dt = Q^(-1/2)·(2/√X − 2/√Y)`**（`0 < X ≤ Y`，`Q > 0`）。 -/
theorem integral_sqrt_div_sq (X Y Q : ℝ) (hQ : 0 < Q) (hX : 0 < X) (hXY : X ≤ Y) :
    ∫ t in X..Y, Real.sqrt (t / Q) / t ^ 2
      = Q ^ (-(1 / 2) : ℝ) * (2 / Real.sqrt X - 2 / Real.sqrt Y) := by
  have hpoint : ∀ t ∈ Set.uIcc X Y,
      Real.sqrt (t / Q) / t ^ 2 = Q ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 2) : ℝ) := by
    intro t ht
    rw [Set.uIcc_of_le hXY] at ht
    exact sqrt_div_sq_eq_rpow Q t hQ (lt_of_lt_of_le hX ht.1)
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_const_mul,
    integral_rpow_neg_three_halves X Y hX hXY]

/-- **`∫_X^Y (√(t/Q) + 1)/t² dt` 的显式值**。 -/
theorem integral_sqrt_add_one_div_sq (X Y Q : ℝ) (hQ : 0 < Q) (hX : 0 < X) (hXY : X ≤ Y) :
    ∫ t in X..Y, (Real.sqrt (t / Q) + 1) / t ^ 2
      = Q ^ (-(1 / 2) : ℝ) * (2 / Real.sqrt X - 2 / Real.sqrt Y) + (1 / X - 1 / Y) := by
  have hY : 0 < Y := hX.trans_le hXY
  have hne : ∀ t ∈ Set.uIcc X Y, t ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_le hXY] at ht
    exact ne_of_gt (lt_of_lt_of_le hX ht.1)
  -- 拆成两个积分
  have hsplit : ∀ t ∈ Set.uIcc X Y,
      (Real.sqrt (t / Q) + 1) / t ^ 2 = Real.sqrt (t / Q) / t ^ 2 + 1 / t ^ 2 := by
    intro t _
    ring
  rw [intervalIntegral.integral_congr hsplit]
  rw [intervalIntegral.integral_add]
  · rw [integral_sqrt_div_sq X Y Q hQ hX hXY, integral_inv_sq X Y hX hXY]
  · -- 第一块可积
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · apply ContinuousOn.sqrt
      exact ContinuousOn.div_const continuousOn_id Q
    · exact (continuousOn_id).pow 2
    · intro t ht
      exact pow_ne_zero 2 (hne t ht)
  · -- 第二块可积
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const ((continuousOn_id).pow 2)
    intro t ht
    exact pow_ne_zero 2 (hne t ht)

end RayClassHeckeMoment
