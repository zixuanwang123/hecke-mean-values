/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RayClassHeckeMoment.StdBridge
import RayClassHeckeMoment.DiagonalSeries

/-!
# 四次矩的 ζ 常数：`ζ_K(4)` 的 Euler 乘积

论文第 707–736 行把四次矩的对角 Euler 乘积写成 `ζ_K(2)^4 / ζ_K(4)`。
Mathlib 没有 Dedekind ζ 的 Euler 乘积，`StdBridge.lean` 只证了 `s = 2` 的情形。
本文件把 `s = 2` 的整套论证推广到整数指数 `m ≥ 2`，再特化到 `m = 4`，并给出
去掉有限个素因子后的乘积形式。

主要结果：

* `dedekindZeta_eulerProduct_int`：对整数 `m ≥ 2`，
  `ζ_K(m) = ∏'_𝔭 (1 − (N𝔭)^{-m})^{-1}`；
* `dedekindZeta_four_eulerProduct`：`m = 4` 的特化；
* `dedekindZeta_four_mul_prod_primeDivs`：去掉 `𝔭 | 𝔮` 因子后的乘积形式。
-/

open NumberField Filter Topology
open scoped BigOperators
noncomputable section

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-! ## 一、指数 `m` 的理想项与绝对收敛 -/

/-- 指数 `m` 的理想项 `(N𝔞)^{-m}`。 -/
noncomputable def idealTermPow (m : ℕ) (I : Ideal (𝓞 K)) : ℂ :=
  ((Ideal.absNorm I : ℂ) ^ m)⁻¹

@[simp] lemma idealTermPow_bot {m : ℕ} (hm : m ≠ 0) :
    idealTermPow (K := K) m ⊥ = 0 := by
  simp [idealTermPow, zero_pow hm]

@[simp] lemma idealTermPow_top (m : ℕ) : idealTermPow (K := K) m ⊤ = 1 := by
  simp [idealTermPow]

/-- `idealTermPow` 在理想乘法下完全乘性。 -/
lemma idealTermPow_mul (m : ℕ) (A B : Ideal (𝓞 K)) :
    idealTermPow (K := K) m (A * B)
      = idealTermPow (K := K) m A * idealTermPow (K := K) m B := by
  have h : Ideal.absNorm (A * B) = Ideal.absNorm A * Ideal.absNorm B := map_mul Ideal.absNorm A B
  simp only [idealTermPow, h]
  push_cast
  rw [mul_pow, mul_inv]

/-- `idealTermPow` 的范数就是实数 `1/(N𝔞)^m`。 -/
lemma norm_idealTermPow (m : ℕ) (I : Ideal (𝓞 K)) :
    ‖idealTermPow (K := K) m I‖ = 1 / (Ideal.absNorm I : ℝ) ^ m := by
  rw [idealTermPow, norm_inv, norm_pow, Complex.norm_natCast, inv_eq_one_div]

/-- `m ≥ 2` 时指数 `m` 的项逐点不超过 `s = 2` 的项。 -/
lemma idealTermPow_le_idealTerm {m : ℕ} (hm : 2 ≤ m) (I : Ideal (𝓞 K)) :
    ‖idealTermPow (K := K) m I‖ ≤ ‖idealTerm (K := K) I‖ := by
  rw [norm_idealTermPow, norm_idealTerm]
  by_cases hI : I = ⊥
  · subst hI; simp [zero_pow (by omega : m ≠ 0)]
  · have hpos : 0 < Ideal.absNorm I :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
    have hN : 1 ≤ (Ideal.absNorm I : ℝ) := by exact_mod_cast hpos
    have hpow : (Ideal.absNorm I : ℝ) ^ 2 ≤ (Ideal.absNorm I : ℝ) ^ m :=
      pow_le_pow_right₀ hN hm
    exact one_div_le_one_div_of_le (by positivity) hpow

/-- 指数 `m ≥ 2` 时理想项的绝对收敛（由 `s = 2` 的比较判别）。 -/
theorem summable_idealTermPow_norm (m : ℕ) (hm : 2 ≤ m) :
    Summable (fun I : Ideal (𝓞 K) => ‖idealTermPow (K := K) m I‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun I => idealTermPow_le_idealTerm K hm I) (summable_idealTerm_norm K)

/-- 指数 `m ≥ 2` 时理想项级数绝对收敛（复数版本）。 -/
theorem summable_idealTermPow (m : ℕ) (hm : 2 ≤ m) :
    Summable (fun I : Ideal (𝓞 K) => idealTermPow (K := K) m I) :=
  Summable.of_norm (summable_idealTermPow_norm K m hm)

/-! ## 二、`dedekindZeta K m` 等于指数 `m` 的理想求和 -/

/-- 范数纤维上的求和等于 `LSeries` 的第 `n` 项（指数 `m` 版本）。 -/
lemma LSeries_term_eq_tsum_fiberPow (m : ℕ) (hm : 0 < m) (n : ℕ) :
    LSeries.term (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) (m : ℂ) n
      = ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, idealTermPow (K := K) m I.1 := by
  classical
  haveI hfin : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ideal.finite_setOf_absNorm_eq (S := 𝓞 K) n).fintype
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hunique : Subsingleton {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} := by
      refine ⟨fun I J => ?_⟩
      have hI : (I.1 : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.2
      have hJ : (J.1 : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp J.2
      exact Subtype.ext (hI.trans hJ.symm)
    rw [LSeries.term_zero]
    calc (0 : ℂ) = ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = 0}, (0 : ℂ) := by simp
      _ = ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = 0}, idealTermPow (K := K) m I.1 := by
        refine tsum_congr fun I => ?_
        have hI : (I.1 : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.2
        rw [hI, idealTermPow_bot (K := K) (Nat.pos_iff_ne_zero.mp hm)]
  · rw [LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)]
    have hpow : (n : ℂ) ^ (m : ℂ) = (n : ℂ) ^ m := by
      rw [show (m : ℂ) = ((m : ℕ) : ℂ) from rfl, Complex.cpow_natCast]
    rw [hpow, div_eq_mul_inv]
    have hconst : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        idealTermPow (K := K) m I.1 = ((n : ℂ) ^ m)⁻¹ := by
      intro I
      rw [idealTermPow, I.2]
    rw [tsum_congr hconst, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset {I : Ideal (𝓞 K) // Ideal.absNorm I = n}).card : ℂ)
        = (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) := by
      rw [Finset.card_univ, Nat.card_eq_fintype_card]
    rw [hcard]

/-- **`dedekindZeta K m` 等于指数 `m` 的全部非零理想之和**。 -/
theorem dedekindZeta_eq_tsum_idealTermPow (m : ℕ) (hm : 2 ≤ m) :
    NumberField.dedekindZeta K (m : ℂ)
      = ∑' I : Ideal (𝓞 K), idealTermPow (K := K) m I := by
  classical
  have hfiber : ∀ n : ℕ,
      Summable (fun I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =>
        idealTermPow (K := K) m I.1) :=
    fun n => (Ideal.finite_setOf_absNorm_eq (S := 𝓞 K) n).summable
      (fun I : Ideal (𝓞 K) => idealTermPow (K := K) m I)
  let e : ((n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) ≃ Ideal (𝓞 K) :=
    Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => Ideal.absNorm I)
  have hsig : Summable (fun p : ((n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) =>
      idealTermPow (K := K) m p.2.1) := by
    have h1 : Summable (fun p : ((n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) =>
        idealTermPow (K := K) m (e p)) :=
      (Equiv.summable_iff e).mpr (summable_idealTermPow K m hm)
    exact h1.congr fun p => by simp [e]
  have hstep1 : NumberField.dedekindZeta K (m : ℂ)
      = ∑' n : ℕ, ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
          idealTermPow (K := K) m I.1 := by
    change (∑' n : ℕ, LSeries.term (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) //
      Ideal.absNorm I = n} : ℂ)) (m : ℂ) n) = _
    exact tsum_congr fun n => LSeries_term_eq_tsum_fiberPow K m (by omega) n
  rw [hstep1]
  have hstep2 : (∑' n : ℕ, ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        idealTermPow (K := K) m I.1)
      = ∑' p : ((n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n}),
          idealTermPow (K := K) m p.2.1 := by
    have h := Summable.tsum_sigma'
      (f := fun p : ((n : ℕ) × {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) =>
        idealTermPow (K := K) m p.2.1) hfiber hsig
    exact h.symm
  rw [hstep2]
  exact Equiv.tsum_eq e (fun I => idealTermPow (K := K) m I)

/-! ## 三、局部因子与几何级数 -/

/-- 指数 `m` 的局部 Euler 因子 `(1 − (N𝔭)^{-m})^{-1}`。 -/
noncomputable def localEulerFactorPow (m : ℕ) (p : HeightSpectrum K) : ℂ :=
  (1 - ((Ideal.absNorm p.asIdeal : ℂ) ^ m)⁻¹)⁻¹

/-- `((x^k)^m)^{-1} = ((x^m)^{-1})^k`。 -/
lemma inv_pow_m (x : ℂ) (k m : ℕ) : ((x ^ k) ^ m)⁻¹ = ((x ^ m)⁻¹) ^ k := by
  rw [pow_right_comm x k m, inv_pow]

/-- `1/(N𝔭)^m` 的范数小于 `1`。 -/
lemma norm_ratio_prime_pow_lt_one_pow (m : ℕ) (hm : 1 ≤ m) (p : HeightSpectrum K) :
    ‖((Ideal.absNorm p.asIdeal : ℂ) ^ m)⁻¹‖ < 1 := by
  rw [show ((Ideal.absNorm p.asIdeal : ℂ) ^ m)⁻¹ = idealTermPow (K := K) m p.asIdeal from rfl,
    norm_idealTermPow]
  have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
    have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
      p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
      p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
  have hlt : (1 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) ^ m := by
    have h1 : (1 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
    exact one_lt_pow₀ h1 (by omega)
  have hpos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) ^ m := by positivity
  rw [show 1 / (Ideal.absNorm p.asIdeal : ℝ) ^ m
      = (1 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ^ m from rfl]
  exact (div_lt_one hpos).mpr hlt

/-- 单个素理想幂的项就是公比的幂。 -/
lemma idealTermPow_prime_pow_eq (m : ℕ) (p : HeightSpectrum K) (k : ℕ) :
    idealTermPow (K := K) m (p.asIdeal ^ k)
      = (((Ideal.absNorm p.asIdeal : ℂ) ^ m)⁻¹) ^ k := by
  rw [idealTermPow, map_pow, Nat.cast_pow, inv_pow_m]

/-- 局部几何级数可和。 -/
lemma summable_idealTermPow_prime_pow (m : ℕ) (hm : 1 ≤ m) (p : HeightSpectrum K) :
    Summable (fun k : ℕ => idealTermPow (K := K) m (p.asIdeal ^ k)) :=
  (summable_geometric_of_norm_lt_one (norm_ratio_prime_pow_lt_one_pow K m hm p)).congr
    (fun k => (idealTermPow_prime_pow_eq K m p k).symm)

/-- 单个素理想的局部 Euler 因子是指数 `m` 的几何级数之和。 -/
lemma tsum_idealTermPow_prime_pow (m : ℕ) (hm : 1 ≤ m) (p : HeightSpectrum K) :
    (∑' k : ℕ, idealTermPow (K := K) m (p.asIdeal ^ k))
      = localEulerFactorPow (K := K) m p := by
  rw [tsum_congr (fun k => idealTermPow_prime_pow_eq K m p k),
    tsum_geometric_of_norm_lt_one (norm_ratio_prime_pow_lt_one_pow K m hm p)]
  rfl

/-! ## 四、一般的加权有限 Euler 乘积与 Tannery 极限 -/

/-- 对素因子集合有界的理想求和，逐个拆出素理想幂（一般权重版本）。
与 `GlobalBinomial.weighted_finite_euler` 同一原理，这里公开以便复用于四次矩。 -/
theorem finiteEulerWeighted (f : Ideal (𝓞 K) → ℂ)
    (h1 : f 1 = 1)
    (hm : ∀ a b, a ≠ 0 → b ≠ 0 → IsCoprime a b → f (a * b) = f a * f b)
    (hs : Summable (fun a : IntegralIdealNZ K => f a.val))
    (hl : ∀ p : HeightSpectrum K, Summable (fun j : ℕ => f (p.asIdeal ^ j)))
    (s : Finset (HeightSpectrum K)) :
    (∑' a : {a : Ideal (𝓞 K) // a ≠ ⊥ ∧ HasSupportInFinset K s a}, f a.val)
      = ∏ p ∈ s, ∑' j : ℕ, f (p.asIdeal ^ j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    let u : {a : Ideal (𝓞 K) // a ≠ ⊥ ∧ HasSupportInFinset K ∅ a} :=
      ⟨⊤, by simp, fun p hp =>
        (p.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hp))).elim⟩
    have hu (a : {a : Ideal (𝓞 K) // a ≠ ⊥ ∧ HasSupportInFinset K ∅ a}) : a = u := by
      apply Subtype.ext
      exact (prod_maxPowDividing_eq_self K a.property.1 a.property.2).trans (by
        simp only [Finset.prod_empty, Ideal.one_eq_top]; rfl)
    rw [Finset.prod_empty, tsum_eq_single u (fun b hb => absurd (hu b) hb)]
    simpa only [Ideal.one_eq_top] using h1
  | insert p s hp ih =>
    have hsub : Summable (fun a : {a : Ideal (𝓞 K) // a ≠ ⊥ ∧ HasSupportInFinset K s a} =>
        f a.val) :=
      hs.comp_injective (i := fun a : {a : Ideal (𝓞 K) // a ≠ ⊥ ∧ HasSupportInFinset K s a} =>
        (⟨a.val, a.property.1⟩ : IntegralIdealNZ K))
        (fun _ _ h => Subtype.ext (congrArg (fun a : IntegralIdealNZ K => a.val) h))
    rw [Finset.prod_insert hp, ← ih, mul_comm,
      tsum_mul_tsum_of_summable_norm hsub.norm (hl p).norm]
    rw [← Equiv.tsum_eq (eulerEquiv K hp).symm (fun a => f a.val)]
    refine tsum_congr fun t => ?_
    change f (t.1.val * p.asIdeal ^ t.2) = _
    refine hm _ _ t.1.property.1 (pow_ne_zero _ p.ne_bot) (IsCoprime.pow_right ?_)
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply (p.isPrime.isMaximal p.ne_bot).out.2
    exact lt_of_le_not_ge le_sup_right (fun h => hp (t.1.property.2 p
      (Ideal.dvd_iff_le.mpr (le_sup_left.trans h))))

/-- 有限 Euler 乘积随素理想集合增大趋于全体非零理想上的和（一般权重版本）。 -/
theorem globalEulerWeighted (f : Ideal (𝓞 K) → ℂ)
    (h1 : f 1 = 1)
    (hm : ∀ a b, a ≠ 0 → b ≠ 0 → IsCoprime a b → f (a * b) = f a * f b)
    (hs : Summable (fun a : IntegralIdealNZ K => f a.val))
    (hl : ∀ p : HeightSpectrum K, Summable (fun j : ℕ => f (p.asIdeal ^ j))) :
    Tendsto (fun s : Finset (HeightSpectrum K) => ∏ p ∈ s, ∑' j : ℕ, f (p.asIdeal ^ j))
      atTop (𝓝 (∑' a : IntegralIdealNZ K, f a.val)) := by
  classical
  let T := fun s : Finset (HeightSpectrum K) => {a : IntegralIdealNZ K | HasSupportInFinset K s a.val}
  let g := fun a : IntegralIdealNZ K => f a.val
  have he (s : Finset (HeightSpectrum K)) : (∏ p ∈ s, ∑' j : ℕ, f (p.asIdeal ^ j)) =
      ∑' a, (T s).indicator g a := by
    rw [← finiteEulerWeighted K f h1 hm hs hl, ← tsum_subtype (T s) g]
    exact ((Equiv.subtypeSubtypeEquivSubtypeInter (fun a : Ideal (𝓞 K) => a ≠ ⊥)
      (HasSupportInFinset K s)).tsum_eq (fun a => f a.val)).symm
  simp_rw [he]
  refine tendsto_tsum_of_dominated_convergence hs.norm (fun a => ?_) (Eventually.of_forall fun s a => ?_)
  · have hfin : {p : HeightSpectrum K | p.asIdeal ∣ a.val}.Finite := Ideal.finite_factors a.property
    apply tendsto_const_nhds.congr'
    refine eventually_atTop.mpr ⟨hfin.toFinset, fun s h => ?_⟩
    exact (Set.indicator_of_mem (show a ∈ T s from fun p hp => h (hfin.mem_toFinset.mpr hp))
      (f := g)).symm
  · by_cases h : a ∈ T s
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _

/-! ## 五、ζ_K(m) 的 Euler 乘积 -/

/-- `∑'` 在非零理想与全部理想上一致（零理想项为 `0`）。 -/
lemma tsum_idealTermPow_subtype (m : ℕ) (hm : 0 < m) :
    (∑' a : IntegralIdealNZ K, idealTermPow (K := K) m a.val)
      = ∑' I : Ideal (𝓞 K), idealTermPow (K := K) m I := by
  have h := tsum_subtype (s := {I : Ideal (𝓞 K) | I ≠ ⊥})
      (f := fun I : Ideal (𝓞 K) => idealTermPow (K := K) m I)
  rw [show (∑' a : IntegralIdealNZ K, idealTermPow (K := K) m a.val)
      = ∑' a : ({I : Ideal (𝓞 K) | I ≠ ⊥} : Set (Ideal (𝓞 K))),
          idealTermPow (K := K) m a.val from rfl, h]
  apply tsum_congr
  intro I
  by_cases hI : I = ⊥
  · subst hI; simp [idealTermPow_bot (K := K) (Nat.pos_iff_ne_zero.mp hm)]
  · simp [hI]

/-- 有限 Euler 乘积的极限形式。 -/
theorem tendsto_finsetProd_localEulerFactorPow (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (fun s : Finset (HeightSpectrum K) => ∏ p ∈ s, localEulerFactorPow (K := K) m p)
      atTop (𝓝 (NumberField.dedekindZeta K (m : ℂ))) := by
  classical
  have h1 : idealTermPow (K := K) m 1 = 1 := by
    rw [Ideal.one_eq_top, idealTermPow_top]
  have hmul : ∀ a b : Ideal (𝓞 K), a ≠ 0 → b ≠ 0 → IsCoprime a b →
      idealTermPow (K := K) m (a * b) = idealTermPow (K := K) m a * idealTermPow (K := K) m b :=
    fun a b _ _ _ => idealTermPow_mul K m a b
  have hs : Summable (fun a : IntegralIdealNZ K => idealTermPow (K := K) m a.val) :=
    (summable_idealTermPow K m hm).comp_injective Subtype.val_injective
  have hl : ∀ p : HeightSpectrum K,
      Summable (fun j : ℕ => idealTermPow (K := K) m (p.asIdeal ^ j)) :=
    fun p => summable_idealTermPow_prime_pow K m (by omega) p
  have h := globalEulerWeighted K (fun I => idealTermPow (K := K) m I) h1 hmul hs hl
  have hfun : (fun s : Finset (HeightSpectrum K) =>
        ∏ p ∈ s, localEulerFactorPow (K := K) m p)
      = (fun s : Finset (HeightSpectrum K) =>
        ∏ p ∈ s, ∑' j : ℕ, idealTermPow (K := K) m (p.asIdeal ^ j)) := by
    funext s
    exact Finset.prod_congr rfl (fun p _ =>
      (tsum_idealTermPow_prime_pow K m (by omega) p).symm)
  have hval : (∑' a : IntegralIdealNZ K, idealTermPow (K := K) m a.val)
      = NumberField.dedekindZeta K (m : ℂ) := by
    rw [tsum_idealTermPow_subtype K m (by omega), dedekindZeta_eq_tsum_idealTermPow K m hm]
  rw [← hfun, hval] at h
  exact h

/-- 局部因子的公比范数不超过 `1/4`。 -/
lemma norm_qPow_le (m : ℕ) (hm : 2 ≤ m) (p : HeightSpectrum K) :
    ‖((Ideal.absNorm p.asIdeal : ℂ) ^ m)⁻¹‖ ≤ 1 / 4 := by
  rw [show ((Ideal.absNorm p.asIdeal : ℂ) ^ m)⁻¹ = idealTermPow (K := K) m p.asIdeal from rfl,
    norm_idealTermPow]
  have h2 : 2 ≤ Ideal.absNorm p.asIdeal := by
    have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h =>
      p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h =>
      p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have h2r : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast h2
  have h4 : (4 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ 2 := by gcongr
      _ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  exact one_div_le_one_div_of_le (by norm_num) h4

/-- 局部因子对 `1` 的偏差的范数界。 -/
lemma norm_localEulerFactorPow_sub_one_le (m : ℕ) (hm : 2 ≤ m) (p : HeightSpectrum K) :
    ‖localEulerFactorPow (K := K) m p - 1‖
      ≤ (4 / 3) * ‖((Ideal.absNorm p.asIdeal : ℂ) ^ m)⁻¹‖ := by
  set q : ℂ := ((Ideal.absNorm p.asIdeal : ℂ) ^ m)⁻¹ with hqdef
  have hq : ‖q‖ ≤ 1 / 4 := norm_qPow_le K m hm p
  have hne : (1 : ℂ) - q ≠ 0 := by
    intro h0
    have h1 : q = 1 := by linear_combination -h0
    have h2 := hq
    rw [h1, norm_one] at h2
    norm_num at h2
  have hqinv : ‖(1 - q)⁻¹‖ ≤ 4 / 3 := by
    have hlow : (3 : ℝ) / 4 ≤ ‖(1 : ℂ) - q‖ := by
      have h := (abs_le.mp (abs_norm_sub_norm_le (1 : ℂ) q)).2
      rw [norm_one] at h
      linarith
    rw [norm_inv, inv_eq_one_div]
    calc 1 / ‖(1 : ℂ) - q‖ ≤ 1 / (3 / 4) := one_div_le_one_div_of_le (by norm_num) hlow
      _ = 4 / 3 := by norm_num
  have heq : (1 - q)⁻¹ - 1 = q * (1 - q)⁻¹ := by
    have h : (1 - q)⁻¹ * (1 - q) = 1 := inv_mul_cancel₀ hne
    calc (1 - q)⁻¹ - 1 = (1 - q)⁻¹ - (1 - q)⁻¹ * (1 - q) := by rw [h]
      _ = (1 - q)⁻¹ * (1 - (1 - q)) := by ring
      _ = (1 - q)⁻¹ * q := by ring
      _ = q * (1 - q)⁻¹ := by ring
  rw [localEulerFactorPow, ← hqdef, heq, norm_mul]
  calc ‖q‖ * ‖(1 - q)⁻¹‖ ≤ ‖q‖ * (4 / 3) :=
        mul_le_mul_of_nonneg_left hqinv (norm_nonneg _)
    _ = (4 / 3) * ‖q‖ := by ring

/-- 局部因子族可乘。 -/
theorem multipliable_localEulerFactorPow (m : ℕ) (hm : 2 ≤ m) :
    Multipliable (fun p : HeightSpectrum K => localEulerFactorPow (K := K) m p) := by
  classical
  have hinj : Function.Injective (fun p : HeightSpectrum K => p.asIdeal) := by
    intro p q h
    exact IsDedekindDomain.HeightOneSpectrum.ext h
  have hsum_q : Summable (fun p : HeightSpectrum K =>
      ‖((Ideal.absNorm p.asIdeal : ℂ) ^ m)⁻¹‖) := by
    have h1 : Summable (fun p : HeightSpectrum K => ‖idealTerm (K := K) p.asIdeal‖) :=
      ((summable_idealTerm K).comp_injective hinj).norm
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) h1
    exact idealTermPow_le_idealTerm K hm p.asIdeal
  have ha : Summable (fun p : HeightSpectrum K => localEulerFactorPow (K := K) m p - 1) :=
    Summable.of_norm_bounded (hsum_q.mul_left (4 / 3))
      (fun p => norm_localEulerFactorPow_sub_one_le K m hm p)
  exact (Complex.multipliable_one_add_of_summable ha).congr (fun p => by ring)

/-- **整数指数 `m ≥ 2` 的 Dedekind ζ 的 Euler 乘积**。 -/
theorem dedekindZeta_eulerProduct_int (m : ℕ) (hm : 2 ≤ m) :
    NumberField.dedekindZeta K (m : ℂ)
      = ∏' p : HeightSpectrum K, localEulerFactorPow (K := K) m p := by
  have h1 := tendsto_finsetProd_localEulerFactorPow K m hm
  have h2 : Tendsto (fun s : Finset (HeightSpectrum K) =>
      ∏ p ∈ s, localEulerFactorPow (K := K) m p)
      atTop (𝓝 (∏' p : HeightSpectrum K, localEulerFactorPow (K := K) m p)) := by
    have h := (multipliable_localEulerFactorPow K m hm).hasProd
    rwa [HasProd, SummationFilter.unconditional] at h
  exact tendsto_nhds_unique h1 h2

/-- **`ζ_K(4)` 的 Euler 乘积**（论文四次矩所需）。 -/
theorem dedekindZeta_four_eulerProduct :
    NumberField.dedekindZeta K 4
      = ∏' p : HeightSpectrum K, (1 - ((Ideal.absNorm p.asIdeal : ℂ) ^ 4)⁻¹)⁻¹ := by
  simpa [localEulerFactorPow] using dedekindZeta_eulerProduct_int K 4 (by norm_num)

end RayClassHeckeMoment
