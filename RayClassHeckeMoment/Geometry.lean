import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.ClassGroup
import Mathlib.RingTheory.FractionalIdeal.Inverse
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.Tactic
import RayClassHeckeMoment.Basic
import RayClassHeckeMoment.DiscGeneral
import RayClassHeckeMoment.MixedSpaceComplex

/-
Copyright (c) 2025 RayClassHeckeMoment. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

open NumberField MeasureTheory
open NumberField.mixedEmbedding
open scoped Classical
open scoped nonZeroDivisors


/-!
# 引理 2.1（强形式）：虚二次域的理想格与协体积

设 `K` 是完全虚的二次域（`r₁ = 0`，`r₂ = 1`）。对非零整理想 `𝔮, 𝔟`，本文件处理

```
Λ = (𝔮 𝔟⁻¹) ⊂ K
```

在混合嵌入下的像 `mixedEmbedding.idealLattice K (rayLattice q b)`，以及它的协体积。

## 主要结论

* `covolume_integerLattice_imaginaryQuadratic`、`covolume_idealLattice_imaginaryQuadratic`：
  `covol(𝓞_K) = √|D_K|/2`，`covol(I) = (√|D_K|/2)·N(I)`；
* `rayLattice`：射线格 `𝔮𝔟⁻¹`，看作分式理想单位；
* `absNorm_mk0_val`、`absNorm_units_val_inv`、`absNorm_rayLattice`：绝对范数的计算规则；
* `covolume_rayLattice`、`covolume_rayLattice'`：`covol(𝔮𝔟⁻¹) = (√|D_K|/2)·(N𝔮/N𝔟)`；
* `covolume_idealLattice_pos`、`covolume_rayLattice_pos`：协体积为正；
* `covolume_ideal_as_lattice`：理想格的协体积；
* `disc_area_div_covolume_formula`、`disc_area_div_covolume_rayLattice`：
  圆盘面积除以协体积的闭形式 `2πx/(√|D_K|·N𝔮)`。

本文件的证明全部是纯记账：协体积的解析公式由 Mathlib 给出
（`NumberField.mixedEmbedding.covolume_integerLattice`、`covolume_idealLattice`），
这里只代入 `r₂ = 1` 并把绝对范数搬到射线上。
-/


namespace RayClassHeckeMoment

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- 虚二次域中整数环的协体积：`covol(𝓞_K) = √|D_K| / 2`。

Mathlib 的一般公式是 `covol(𝓞_K) = (2⁻¹)^{r₂}·√|D_K|`，代入 `r₂ = 1` 即得。 -/
theorem covolume_integerLattice_imaginaryQuadratic
    (h2 : InfinitePlace.nrComplexPlaces K = 1) :
    ZLattice.covolume (mixedEmbedding.integerLattice K) volume = √|(discr K : ℝ)| / 2 := by
  rw [NumberField.mixedEmbedding.covolume_integerLattice, h2, pow_one]
  ring

/-- 虚二次域中分式理想 `I` 的协体积：`covol(I) = (√|D_K|/2)·N(I)`。 -/
theorem covolume_idealLattice_imaginaryQuadratic
    (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (mixedEmbedding.idealLattice K I) volume =
      √|(discr K : ℝ)| / 2 *
        ↑(FractionalIdeal.absNorm (↑I : FractionalIdeal (𝓞 K)⁰ K)) := by
  rw [NumberField.mixedEmbedding.covolume_idealLattice, h2, pow_one]
  ring

/-- 射线格 `𝔮𝔟⁻¹`，作为分式理想单位。

取 `q` 与 `b` 的逆相乘：`(𝔮)·(𝔟)⁻¹`。 -/
def rayLattice (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (FractionalIdeal.mk0 K) ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩ *
    ((FractionalIdeal.mk0 K) ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩)⁻¹

/-- 整理想的绝对范数，经 `mk0` 变成分式理想后不变。 -/
theorem absNorm_mk0_val (I : (Ideal (𝓞 K))⁰) :
    FractionalIdeal.absNorm (↑((FractionalIdeal.mk0 K) I) : FractionalIdeal (𝓞 K)⁰ K) =
      ↑(Ideal.absNorm (↑I : Ideal (𝓞 K))) := by
  rw [FractionalIdeal.coe_mk0]
  exact FractionalIdeal.coeIdeal_absNorm (↑I : Ideal (𝓞 K))

/-- 绝对范数对单位取逆是取逆：`N(u⁻¹) = (N u)⁻¹`。 -/
theorem absNorm_units_val_inv (u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.absNorm (↑(u⁻¹) : FractionalIdeal (𝓞 K)⁰ K) =
      (FractionalIdeal.absNorm (↑u : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
  have h : FractionalIdeal.absNorm (↑u : FractionalIdeal (𝓞 K)⁰ K) *
      FractionalIdeal.absNorm (↑(u⁻¹) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  exact eq_inv_of_mul_eq_one_right h

/-- `rayLattice` 作为分式理想就是 `↑𝔮 · (↑𝔟)⁻¹`。 -/
theorem rayLattice_coe (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) :
    (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K) =
      (↑((FractionalIdeal.mk0 K) ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩) :
          FractionalIdeal (𝓞 K)⁰ K) *
        (↑(((FractionalIdeal.mk0 K) ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩)⁻¹) :
            FractionalIdeal (𝓞 K)⁰ K) := by
  unfold rayLattice
  rw [Units.val_mul]

/-- 射线格的绝对范数：`N(𝔮𝔟⁻¹) = N𝔮 / N𝔟`。 -/
theorem absNorm_rayLattice (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) :
    ↑(FractionalIdeal.absNorm
        (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K)) =
      (Ideal.absNorm q : ℝ) / (Ideal.absNorm b : ℝ) := by
  have h : FractionalIdeal.absNorm (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K) =
      ((Ideal.absNorm q : ℚ) / (Ideal.absNorm b : ℚ)) := by
    rw [rayLattice_coe, map_mul, absNorm_units_val_inv,
      absNorm_mk0_val, absNorm_mk0_val, div_eq_mul_inv]
  have h' : ((FractionalIdeal.absNorm
        (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
      ((Ideal.absNorm q : ℚ) : ℝ) / ((Ideal.absNorm b : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  exact h'

/-- 射线格的协体积：`covol(𝔮𝔟⁻¹) = (√|D_K|/2)·(N𝔮/N𝔟)`。 -/
theorem covolume_rayLattice (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) :
    ZLattice.covolume (mixedEmbedding.idealLattice K (rayLattice q b hq hb)) volume =
      √|(discr K : ℝ)| / 2 * ((Ideal.absNorm q : ℝ) / (Ideal.absNorm b : ℝ)) := by
  rw [covolume_idealLattice_imaginaryQuadratic h2, absNorm_rayLattice]

/-- 射线格的协体积（约分形式）：`covol(𝔮𝔟⁻¹) = √|D_K|·N𝔮 / (2·N𝔟)`。 -/
theorem covolume_rayLattice' (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) :
    ZLattice.covolume (mixedEmbedding.idealLattice K (rayLattice q b hq hb)) volume =
      √|(discr K : ℝ)| * (Ideal.absNorm q : ℝ) / (2 * (Ideal.absNorm b : ℝ)) := by
  rw [covolume_rayLattice h2, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-- 理想格的协体积为正。 -/
theorem covolume_idealLattice_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    0 < ZLattice.covolume (mixedEmbedding.idealLattice K I) volume :=
  ZLattice.covolume_pos _ _

/-- 射线格的协体积为正。 -/
theorem covolume_rayLattice_pos (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) :
    0 < ZLattice.covolume (mixedEmbedding.idealLattice K (rayLattice q b hq hb)) volume :=
  covolume_idealLattice_pos _

/-- 整理想 `𝔮` 所对应的理想格，其协体积是 `(√|D_K|/2)·N𝔮`。 -/
theorem covolume_ideal_as_lattice (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) :
    ZLattice.covolume
        (mixedEmbedding.idealLattice K
          ((FractionalIdeal.mk0 K) ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩)) volume =
      √|(discr K : ℝ)| / 2 * (Ideal.absNorm q : ℝ) := by
  rw [covolume_idealLattice_imaginaryQuadratic h2, absNorm_mk0_val]
  push_cast
  ring

/-- **圆盘面积除以协体积**（论文第 182–186 行）。

`πR²/covol(Λ) = (2π/√|D_K|)·(x/Q)`，其中 `R = x/Nb`、`covol = √D/2·(Q/Nb)`。 -/
theorem disc_area_div_covolume_formula (D Q Nb x : ℝ) (hD : 0 < √D) (hQ : 0 < Q)
    (hNb : 0 < Nb) :
    Real.pi * (x / Nb) / (√D / 2 * (Q / Nb)) = 2 * Real.pi * x / (√D * Q) :=
  disc_area_div_covolume D Q x Nb hD (ne_of_gt hQ) (ne_of_gt hNb)

/-- 射线格的圆盘面积除以协体积：`π·(x/N𝔟)/covol(𝔮𝔟⁻¹) = 2πx/(√|D_K|·N𝔮)`。

把 `D = |D_K|`、`Q = N𝔮`、`Nb = N𝔟` 代入 `disc_area_div_covolume_formula`，
再用 `covolume_rayLattice` 换掉协体积。 -/
theorem disc_area_div_covolume_rayLattice (h2 : InfinitePlace.nrComplexPlaces K = 1)
    (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) (x : ℝ)
    (hD : 0 < √|(discr K : ℝ)|) (hQ : 0 < (Ideal.absNorm q : ℝ))
    (hNb : 0 < (Ideal.absNorm b : ℝ)) :
    Real.pi * (x / (Ideal.absNorm b : ℝ)) /
        ZLattice.covolume (mixedEmbedding.idealLattice K (rayLattice q b hq hb)) volume =
      2 * Real.pi * x / (√|(discr K : ℝ)| * (Ideal.absNorm q : ℝ)) := by
  rw [covolume_rayLattice h2]
  exact disc_area_div_covolume_formula |(discr K : ℝ)| (Ideal.absNorm q : ℝ)
    (Ideal.absNorm b : ℝ) x hD hQ hNb

end

end RayClassHeckeMoment

/-
Copyright (c) 2025 RayClassHeckeMoment. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

open NumberField MeasureTheory
open NumberField.mixedEmbedding
open scoped Classical
open scoped nonZeroDivisors


/-!
# 最短向量与直径界：虚二次域中的 `λ₁ ≥ √(NΛ)`

设 `K` 是完全虚的二次域。对射线格 `Λ = 𝔮𝔟⁻¹`（`rayLattice`），本文件证明：

```
λ₁(Λ) ≥ √(N Λ) = √(N𝔮 / N𝔟)
```

也就是说，`Λ` 中任何非零元素的混合嵌入范数都不小于 `Λ` 的协体积平方根的量级。
这是引理 2.2（短向量）与「圆盘格点计数」之间的桥梁：它把格点计数误差统一成
只依赖 `x/Q` 的形状（见 `Measure.lean`）。

## 主要结论

* `num_mul_den_le`：`I ≤ J` 时 `I.num * span{J.den} ≤ J.num * span{I.den}`；
* `absNorm_le_absNorm_of_le`：**大的理想范数小**，即 `I ≤ J → N(J) ≤ N(I)`；
* `absNorm_rayLattice_le_absNorm_spanSingleton`：格点元素的绝对范数至少是 `N(Λ)`；
* `mixedEmbedding_norm_eq_norm_sq`：唯一复素位下混合范数等于上确界范数的平方；
* `lambda1_ge_sqrt_absNorm`：`√(NΛ) ≤ ‖α‖` 对所有非零 `α ∈ Λ` 成立；
* `lambda1_ge_sqrt_absNorm_ratio`：代入 `N(𝔮𝔟⁻¹) = N𝔮/N𝔟` 的形式。
-/


namespace RayClassHeckeMoment

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- 分式理想的分子与分母的比较：若 `I ≤ J`，则

`I.num * span{J.den} ≤ J.num * span{I.den}`。

证明是「乘以 `den` 消去分母」：`span{I.den} * I = I.num`，两边同乘
`span{I.den} * span{J.den}` 后用乘法单调性。 -/
theorem num_mul_den_le {I J : FractionalIdeal (𝓞 K)⁰ K} (h : I ≤ J) :
    I.num * Ideal.span {(J.den : 𝓞 K)} ≤ J.num * Ideal.span {(I.den : 𝓞 K)} := by
  rw [← FractionalIdeal.coeIdeal_le_coeIdeal K]
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
  let sI : FractionalIdeal (𝓞 K)⁰ K :=
    FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) (I.den : 𝓞 K))
  let sJ : FractionalIdeal (𝓞 K)⁰ K :=
    FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) (J.den : 𝓞 K))
  have hI : sI * I = (I.num : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.den_mul_self_eq_num' (𝓞 K)⁰ K I
  have hJ : sJ * J = (J.num : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.den_mul_self_eq_num' (𝓞 K)⁰ K J
  rw [← hI, ← hJ]
  calc sI * I * sJ = sI * sJ * I := by ac_rfl
    _ ≤ sI * sJ * J := mul_le_mul_right h (sI * sJ)
    _ = sJ * J * sI := by ac_rfl

/-- **大的理想范数小**：若 `I ≤ J`，则 `N(J) ≤ N(I)`。

这是本文件方向性最容易搞反的一条：`I ≤ J` 表示 `I` 是 `J` 的倍数（在理想整除意义下），
所以 `N(I)` 反而更大。反例：`K = ℚ` 时 `(2) ≤ (1)`，但 `N(2) = 2 > 1 = N(1)`。 -/
theorem absNorm_le_absNorm_of_le {I J : FractionalIdeal (𝓞 K)⁰ K} (h : I ≤ J) (hI : I ≠ 0) :
    FractionalIdeal.absNorm J ≤ FractionalIdeal.absNorm I := by
  have hcont : I.num * Ideal.span {(J.den : 𝓞 K)} ≤ J.num * Ideal.span {(I.den : 𝓞 K)} :=
    num_mul_den_le h
  have hdvd : Ideal.absNorm (J.num * Ideal.span {(I.den : 𝓞 K)}) ∣
      Ideal.absNorm (I.num * Ideal.span {(J.den : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le hcont
  have hnumI : I.num ≠ 0 := fun h0 => hI (FractionalIdeal.num_eq_zero_iff.mp h0)
  have hspanJ : Ideal.span {(J.den : 𝓞 K)} ≠ ⊥ := by
    intro hbot
    rw [Ideal.span_singleton_eq_bot] at hbot
    exact nonZeroDivisors.coe_ne_zero J.den hbot
  have hspanI : Ideal.span {(I.den : 𝓞 K)} ≠ ⊥ := by
    intro hbot
    rw [Ideal.span_singleton_eq_bot] at hbot
    exact nonZeroDivisors.coe_ne_zero I.den hbot
  have hNnum : Ideal.absNorm I.num ≠ 0 := by
    rwa [Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_ne_zero]
  have hNspanJ : Ideal.absNorm (Ideal.span {(J.den : 𝓞 K)}) ≠ 0 := by
    rwa [Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_ne_zero]
  have hApos : 0 < Ideal.absNorm (I.num * Ideal.span {(J.den : 𝓞 K)}) := by
    rw [map_mul]
    exact Nat.pos_iff_ne_zero.mpr (mul_ne_zero hNnum hNspanJ)
  have hnat : Ideal.absNorm (J.num * Ideal.span {(I.den : 𝓞 K)}) ≤
      Ideal.absNorm (I.num * Ideal.span {(J.den : 𝓞 K)}) :=
    Nat.le_of_dvd hApos hdvd
  have hQ : (Ideal.absNorm (J.num * Ideal.span {(I.den : 𝓞 K)}) : ℚ) ≤
      (Ideal.absNorm (I.num * Ideal.span {(J.den : 𝓞 K)}) : ℚ) := by
    exact_mod_cast hnat
  rw [map_mul, map_mul, Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton] at hQ
  rw [Nat.cast_mul, Nat.cast_mul] at hQ
  have hdj : (0 : ℚ) < ((Algebra.norm ℤ (J.den : 𝓞 K)).natAbs : ℚ) := by
    have h : (0 : ℕ) < Ideal.absNorm (Ideal.span {(J.den : 𝓞 K)}) :=
      Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hspanJ)
    rw [Ideal.absNorm_span_singleton] at h
    exact_mod_cast h
  have hdi : (0 : ℚ) < ((Algebra.norm ℤ (I.den : 𝓞 K)).natAbs : ℚ) := by
    have h : (0 : ℕ) < Ideal.absNorm (Ideal.span {(I.den : 𝓞 K)}) :=
      Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hspanI)
    rw [Ideal.absNorm_span_singleton] at h
    exact_mod_cast h
  have hdenJ : ((|(Algebra.norm ℤ (J.den : 𝓞 K))| : ℤ) : ℚ) =
      ((Algebra.norm ℤ (J.den : 𝓞 K)).natAbs : ℚ) := by
    rw [Int.abs_eq_natAbs, Int.cast_natCast]
  have hdenI : ((|(Algebra.norm ℤ (I.den : 𝓞 K))| : ℤ) : ℚ) =
      ((Algebra.norm ℤ (I.den : 𝓞 K)).natAbs : ℚ) := by
    rw [Int.abs_eq_natAbs, Int.cast_natCast]
  rw [FractionalIdeal.absNorm_eq, FractionalIdeal.absNorm_eq, hdenJ, hdenI]
  rw [div_le_div_iff₀ hdj hdi]
  exact hQ

/-- 射线格中非零元素的绝对范数不小于 `N(Λ)`。

由 `spanSingleton α ≤ Λ` 与「大的理想范数小」得到 `N(Λ) ≤ N((α)) = |N_{K/ℚ} α|`。 -/
theorem absNorm_rayLattice_le_absNorm_spanSingleton (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (hb : b ≠ ⊥) :
    ∀ α ∈ (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K), α ≠ 0 →
      FractionalIdeal.absNorm (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K) ≤
        |Algebra.norm ℚ α| := by
  intro α hα hα0
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ α ≤
      (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr hα
  have hne : FractionalIdeal.spanSingleton (𝓞 K)⁰ α ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hα0
  calc FractionalIdeal.absNorm (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K)
      ≤ FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ α) :=
        absNorm_le_absNorm_of_le hle hne
    _ = |Algebra.norm ℚ α| := FractionalIdeal.absNorm_span_singleton (𝓞 K) α

/-- 唯一复素位下，混合范数等于上确界范数的平方。

`mixedEmbedding.norm` 是 `∏ w, (normAtPlace w x) ^ mult w`。这里只有一个无穷素位
`w₀`（且必为复素位，`mult = 2`），所以乘积只剩一项
`(‖x.2 w₀‖)²`，而上确界范数正是 `‖x.2 w₀‖`。 -/
theorem mixedEmbedding_norm_eq_norm_sq (h1 : InfinitePlace.nrRealPlaces K = 0)
    (h2 : InfinitePlace.nrComplexPlaces K = 1) (α : K) :
    mixedEmbedding.norm ((mixedEmbedding K) α) = ‖(mixedEmbedding K) α‖ ^ 2 := by
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h1, h2, zero_add]
  obtain ⟨w₀, hw₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have hnotreal : ¬ w₀.IsReal := by
    intro hreal
    haveI : IsEmpty { w : InfinitePlace K // w.IsReal } := isEmpty_realPlaces h1
    exact isEmptyElim (⟨w₀, hreal⟩ : { w : InfinitePlace K // w.IsReal })
  have hw₀c : w₀.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hnotreal
  have hmult : w₀.mult = 2 := InfinitePlace.mult_isComplex ⟨w₀, hw₀c⟩
  have huniv : (Finset.univ : Finset (InfinitePlace K)) = {w₀} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨Finset.mem_univ w₀, fun w _ => hw₀ w⟩
  rw [mixedEmbedding.norm_apply, huniv, Finset.prod_singleton, hmult]
  rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw₀c]
  have hxnorm : ‖(mixedEmbedding K) α‖ =
      ‖((mixedEmbedding K) α).2 ⟨w₀, hw₀c⟩‖ := by
    rw [norm_mixedSpace_eq_snd h1]
    exact norm_pi_eq_of_forall_eq ((mixedEmbedding K) α).2 (fun u => Subtype.ext (hw₀ u.1))
  rw [hxnorm]

/-- **最短向量下界**：`√(NΛ) ≤ ‖α‖` 对 `Λ = 𝔮𝔟⁻¹` 中每个非零 `α` 成立。

证明把 `mixedEmbedding.norm_eq_norm`（`‖α‖` 的范数乘积等于 `|N_{K/ℚ} α|`）、
`mixedEmbedding_norm_eq_norm_sq`（唯一复素位时乘积范数等于上确界范数平方）与
`absNorm_rayLattice_le_absNorm_spanSingleton` 拼起来。 -/
theorem lambda1_ge_sqrt_absNorm [NumberField.IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) :
    ∀ α ∈ (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K), α ≠ 0 →
      √(↑(FractionalIdeal.absNorm
          (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K))) ≤
        ‖(mixedEmbedding K) α‖ := by
  intro α hα hα0
  have h1 : InfinitePlace.nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := nrComplexPlaces_eq_one hfin
  have halg := absNorm_rayLattice_le_absNorm_spanSingleton q b hq hb α hα hα0
  have hnormeq := mixedEmbedding.norm_eq_norm α
  have hnorm := mixedEmbedding_norm_eq_norm_sq h1 h2 α
  have hcast : (↑(FractionalIdeal.absNorm
        (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K)) : ℝ) ≤
      ((|Algebra.norm ℚ α| : ℚ) : ℝ) :=
    (Rat.cast_le (K := ℝ)).mpr halg
  have hsq : (↑(FractionalIdeal.absNorm
        (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K)) : ℝ) ≤
      mixedEmbedding.norm ((mixedEmbedding K) α) := by
    rw [hnormeq]
    exact hcast
  calc √(↑(FractionalIdeal.absNorm
        (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K)))
      ≤ √(mixedEmbedding.norm ((mixedEmbedding K) α)) := Real.sqrt_le_sqrt hsq
    _ = √(‖(mixedEmbedding K) α‖ ^ 2) := by rw [hnorm]
    _ = ‖(mixedEmbedding K) α‖ := Real.sqrt_sq (norm_nonneg _)

/-- 代入 `N(𝔮𝔟⁻¹) = N𝔮 / N𝔟` 后的最短向量下界：

`√(N𝔮/N𝔟) ≤ ‖α‖` 对 `Λ = 𝔮𝔟⁻¹` 中每个非零 `α` 成立。 -/
theorem lambda1_ge_sqrt_absNorm_ratio [NumberField.IsTotallyComplex K]
    (hfin : Module.finrank ℚ K = 2) (q b : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hb : b ≠ ⊥) :
    ∀ α ∈ (↑(rayLattice q b hq hb) : FractionalIdeal (𝓞 K)⁰ K), α ≠ 0 →
      √((Ideal.absNorm q : ℝ) / (Ideal.absNorm b : ℝ)) ≤ ‖(mixedEmbedding K) α‖ := by
  intro α hα hα0
  rw [← absNorm_rayLattice q b hq hb]
  exact lambda1_ge_sqrt_absNorm hfin q b hq hb α hα hα0

end

end RayClassHeckeMoment

open NumberField



/-!
# 主分式理想的乘性消去

`toPrincipalIdeal : Kˣ →* FI K` 是群同态，所以它在乘法下可消去：对它乘同一个
分式理想后再比较，等价于直接比较。

论文在说明「同一个主理想乘以同一个分式理想」时用到这一步：乘性消去把等式
从 `FI K` 拉回到 `Kˣ` 上。
-/

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **主分式理想可右消去**：若 `(α)·𝔟 = (β)·𝔟`，则 `(α) = (β)`。

因为 `FI K` 是群，直接对等式右边乘 `𝔟⁻¹`，或者用 `mul_right_cancel`。 -/
theorem principal_mul_cancel (α β : Kˣ) (b : FI K)
    (h : (toPrincipalIdeal (𝓞 K) K) α * b = (toPrincipalIdeal (𝓞 K) K) β * b) :
    (toPrincipalIdeal (𝓞 K) K) α = (toPrincipalIdeal (𝓞 K) K) β :=
  mul_right_cancel h

/-- **主分式理想可右消去（不等形式）**：若 `(α) ≠ (β)`，则对任意 `𝔟` 有
`(α)·𝔟 ≠ (β)·𝔟`。

这是上一条的逆否命题，用来把「主理想不相等」推到「乘上 `𝔟` 之后不相等」。 -/
theorem principal_mul_ne_of_ne (α β : Kˣ) (b : FI K)
    (h : (toPrincipalIdeal (𝓞 K) K) α ≠ (toPrincipalIdeal (𝓞 K) K) β) :
    (toPrincipalIdeal (𝓞 K) K) α * b ≠ (toPrincipalIdeal (𝓞 K) K) β * b :=
  fun heq => h (principal_mul_cancel K α β b heq)

end RayClassHeckeMoment

open NumberField


/-!
# 主分式理想相等与模 `𝔮` 同余

两个主分式理想 `(α)`、`(β)` 相等时，`α/β` 是整数环里的一个单位乘以整系数；
把这一点用进 `α ≡ 1 (mod 𝔮)` 的同余类，就得到射线主理想子群 `P(𝔮)` 上的
除法良定义性。

文件里有两个结论：

* `exists_int_of_principal_eq`：`(α) = (β)` 则 `α = c·β`，其中 `c` 来自整数环；
* `quotient_isOneMod`：`α ≡ 1`、`β ≡ 1` 推出 `α/β ≡ 1`。
-/


namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **主分式理想相等时的整系数表示**：若 `(α) = (β)`，则存在整数环里的元素 `c`
使 `α = c·β`。

证明：由 `coe_toPrincipalIdeal`，`(α) = (β)` 就是单项生成的分式理想相等，
即 `spanSingleton α = spanSingleton β`。于是 `α` 属于 `spanSingleton β`，
`mem_spanSingleton` 给出整系数 `c`，满足 `c • β = α`，也就是
`algebraMap c * β = α`。 -/
theorem exists_int_of_principal_eq (α β : Kˣ)
    (h : (toPrincipalIdeal (𝓞 K) K) α = (toPrincipalIdeal (𝓞 K) K) β) :
    ∃ c : 𝓞 K, (α : K) = (algebraMap (𝓞 K) K) c * (β : K) := by
  -- 把单位群的相等翻译成分式理想的相等
  have h' : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (α : K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (β : K) := by
    rw [← coe_toPrincipalIdeal α, ← coe_toPrincipalIdeal β]
    exact congrArg (fun x : FI K => (x : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) h
  -- `α` 落在由 `β` 生成的分式理想里
  have hmem : (α : K) ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (β : K) := by
    rw [← h']
    exact (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 K))).mpr ⟨1, one_smul _ _⟩
  obtain ⟨c, hc⟩ :=
    (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 K))).mp hmem
  refine ⟨c, ?_⟩
  rw [Algebra.smul_def] at hc
  exact hc.symm

/-- **同余类对除法封闭**：若 `α ≡ 1 (mod 𝔮)`、`β ≡ 1 (mod 𝔮)`，则
`α/β ≡ 1 (mod 𝔮)`。

证明：`α/β = α·β⁻¹`，而同余类对乘法、取逆都封闭。取逆需要 `β ≠ 0`，
由 `β` 是单位保证。 -/
theorem quotient_isOneMod (q : Ideal (𝓞 K)) (α β : Kˣ)
    (hα : IsOneMod K q (α : K)) (hβ : IsOneMod K q (β : K)) :
    IsOneMod K q ((α : K) / (β : K)) := by
  rw [div_eq_mul_inv]
  exact isOneMod_mul K q hα (isOneMod_inv K q (Units.ne_zero β) hβ)

end RayClassHeckeMoment
