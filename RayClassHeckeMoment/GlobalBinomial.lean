import RayClassHeckeMoment.DivisorSummable
import RayClassHeckeMoment.LocalBinomial
import RayClassHeckeMoment.PinnedMul

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

private abbrev supportedIdeals (s : Finset (HeightSpectrum K)) :=
  {a : Ideal (𝓞 K) // a ≠ ⊥ ∧ HasSupportInFinset K s a}

/-- 对素因子集合有界的理想求和，逐个拆出素理想幂。 -/
private theorem weighted_finite_euler (f : Ideal (𝓞 K) → ℂ)
    (h1 : f 1 = 1) (hm : ∀ a b, a ≠ 0 → b ≠ 0 → IsCoprime a b → f (a*b) = f a * f b)
    (hs : Summable (fun a : IntegralIdealNZ K => f a.val))
    (hl : ∀ p : HeightSpectrum K, Summable (fun j : ℕ => f (p.asIdeal ^ j)))
    (s : Finset (HeightSpectrum K)) :
    (∑' a : supportedIdeals K s, f a.val) = ∏ p ∈ s, ∑' j : ℕ, f (p.asIdeal ^ j) := by
  induction s using Finset.induction with
  | empty =>
    let u : supportedIdeals K ∅ := ⟨⊤, by simp, fun p hp =>
      (p.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hp))).elim⟩
    have hu (a : supportedIdeals K ∅) : a = u := by
      apply Subtype.ext
      exact (prod_maxPowDividing_eq_self K a.property.1 a.property.2).trans (by
        simp only [Finset.prod_empty, Ideal.one_eq_top]; rfl)
    rw [Finset.prod_empty, tsum_eq_single u (fun b hb => absurd (hu b) hb)]
    simpa only [Ideal.one_eq_top] using h1
  | insert p s hp ih =>
    have hsub : Summable (fun a : supportedIdeals K s => f a.val) :=
      hs.comp_injective (i := fun a : supportedIdeals K s =>
        (⟨a.val, a.property.1⟩ : IntegralIdealNZ K)) (fun _ _ h => Subtype.ext (congrArg (fun a : IntegralIdealNZ K => a.val) h))
    rw [Finset.prod_insert hp, ← ih, mul_comm, tsum_mul_tsum_of_summable_norm hsub.norm (hl p).norm]
    rw [← Equiv.tsum_eq (eulerEquiv K hp).symm (fun a => f a.val)]
    refine tsum_congr fun t => ?_
    change f (t.1.val * p.asIdeal ^ t.2) = _
    refine hm _ _ t.1.property.1 (pow_ne_zero _ p.ne_bot) (IsCoprime.pow_right ?_)
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply (p.isPrime.isMaximal p.ne_bot).out.2
    exact lt_of_le_not_ge le_sup_right (fun h => hp (t.1.property.2 p
      (Ideal.dvd_iff_le.mpr (le_sup_left.trans h))))

/-- 让有限素理想集合增大，绝对可和性保证有限 Euler 乘积趋于全体非零理想上的和。 -/
private theorem weighted_global_euler (f : Ideal (𝓞 K) → ℂ)
    (h1 : f 1 = 1) (hm : ∀ a b, a ≠ 0 → b ≠ 0 → IsCoprime a b → f (a*b) = f a * f b)
    (hs : Summable (fun a : IntegralIdealNZ K => f a.val))
    (hl : ∀ p : HeightSpectrum K, Summable (fun j : ℕ => f (p.asIdeal ^ j))) :
    Tendsto (fun s : Finset (HeightSpectrum K) => ∏ p ∈ s, ∑' j : ℕ, f (p.asIdeal ^ j))
      atTop (𝓝 (∑' a : IntegralIdealNZ K, f a.val)) := by
  let T := fun s : Finset (HeightSpectrum K) => {a : IntegralIdealNZ K | HasSupportInFinset K s a.val}
  let g := fun a : IntegralIdealNZ K => f a.val
  have he (s : Finset (HeightSpectrum K)) : (∏ p ∈ s, ∑' j : ℕ, f (p.asIdeal ^ j)) =
      ∑' a, (T s).indicator g a := by
    rw [← weighted_finite_euler K f h1 hm hs hl, ← tsum_subtype]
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

private def binomialTerm (z σ : ℝ) (w : Ideal (𝓞 K) → ℂ) (a : Ideal (𝓞 K)) : ℂ :=
  ((divisorK K z a / (Ideal.absNorm a : ℝ) ^ σ : ℝ) : ℂ) * w a

private def binomialRatio (σ : ℝ) (w : Ideal (𝓞 K) → ℂ) (p : HeightSpectrum K) : ℂ :=
  w p.asIdeal / (((Ideal.absNorm p.asIdeal : ℝ) ^ σ : ℝ) : ℂ)

theorem summable_divisorK_weight (z σ : ℝ) (hz : 0 ≤ z) (hσ : 1 < σ)
    (w : Ideal (𝓞 K) → ℂ) (hw : ∀ a, a ≠ 0 → ‖w a‖ ≤ 1) :
    Summable (fun a : IntegralIdealNZ K =>
      ((divisorK K z a.val / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) * w a.val) := by
  apply Summable.of_norm_bounded (summable_divisorK_rpow K z σ hz hσ)
  intro a
  have hnon := div_nonneg (divisorK_nonneg K hz a.val)
    (Real.rpow_nonneg (Nat.cast_nonneg (Ideal.absNorm a.val)) σ)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnon]
  exact mul_le_of_le_one_right hnon (hw a.val a.property)

private theorem binomialRatio_lt (σ : ℝ) (hσ : 1 < σ) (w : Ideal (𝓞 K) → ℂ)
    (hw : ∀ a, a ≠ 0 → ‖w a‖ ≤ 1) (p : HeightSpectrum K) : ‖binomialRatio K σ w p‖ < 1 := by
  have hn : 1 < Ideal.absNorm p.asIdeal := by
    have hn0 := mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot
    have hn1 := mt Ideal.absNorm_eq_one_iff.mp p.isPrime.ne_top
    omega
  have ht := Real.one_lt_rpow (show (1:ℝ) < Ideal.absNorm p.asIdeal by exact_mod_cast hn)
    (zero_lt_one.trans hσ)
  unfold binomialRatio
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht.le)]
  exact (div_lt_one (zero_lt_one.trans ht)).mpr ((hw _ p.ne_bot).trans_lt ht)

private theorem binomialTerm_prime_pow (z σ : ℝ) (w : Ideal (𝓞 K) → ℂ) (hw1 : w 1 = 1)
    (hwmul : ∀ a b, a ≠ 0 → b ≠ 0 → w (a*b) = w a * w b) (p : HeightSpectrum K) (j : ℕ) :
    binomialTerm K z σ w (p.asIdeal ^ j) = (divisorLocal z j : ℂ) * binomialRatio K σ w p ^ j := by
  have hp := (Ideal.prime_iff_isPrime p.ne_bot).mpr p.isPrime
  have hpow : w (p.asIdeal ^ j) = w p.asIdeal ^ j := by
    induction j with
    | zero => simp only [pow_zero, hw1]
    | succ j ih => rw [pow_succ, hwmul _ _ (pow_ne_zero j hp.ne_zero) hp.ne_zero, ih, pow_succ]
  unfold binomialTerm binomialRatio
  rw [hpow, divisorK_prime_pow K z hp, map_pow, Nat.cast_pow,
    ← Real.rpow_natCast_mul (by positivity), mul_comm (j : ℝ), Real.rpow_mul_natCast (by positivity),
    Complex.ofReal_div, Complex.ofReal_pow, div_pow]
  ring

private theorem binomial_tendsto (z σ : ℝ) (hz : 0 ≤ z) (hσ : 1 < σ)
    (w : Ideal (𝓞 K) → ℂ) (hw1 : w 1 = 1)
    (hwmul : ∀ a b, a ≠ 0 → b ≠ 0 → w (a*b) = w a * w b) (hw : ∀ a, a ≠ 0 → ‖w a‖ ≤ 1) :
    Tendsto (fun s : Finset (HeightSpectrum K) => ∏ p ∈ s, ‖1 - binomialRatio K σ w p‖ ^ (-z))
      atTop (𝓝 ‖∑' a : IntegralIdealNZ K, binomialTerm K z σ w a.val‖) := by
  have ho : binomialTerm K z σ w 1 = 1 := by
    unfold binomialTerm
    rw [hw1, map_one, Ideal.one_eq_top, divisorK_top]
    simp
  have hm : ∀ a b, a ≠ 0 → b ≠ 0 → IsCoprime a b → binomialTerm K z σ w (a*b) =
      binomialTerm K z σ w a * binomialTerm K z σ w b := by
    intro a b ha hb hab
    unfold binomialTerm
    rw [divisorK_mul K z ha hb hab, hwmul a b ha hb, map_mul, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity), mul_div_mul_comm, Complex.ofReal_mul]
    ring
  have hl (p : HeightSpectrum K) : Summable (fun j : ℕ => binomialTerm K z σ w (p.asIdeal ^ j)) := by
    simp_rw [binomialTerm_prime_pow K z σ w hw1 hwmul]
    exact summable_divisorLocal z (binomialRatio_lt K σ hσ w hw p)
  have h := (weighted_global_euler K _ ho hm (summable_divisorK_weight K z σ hz hσ w hw) hl).norm
  refine h.congr' (Eventually.of_forall fun s => ?_)
  rw [norm_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp_rw [binomialTerm_prime_pow K z σ w hw1 hwmul]
  exact norm_tsum_divisorLocal z (binomialRatio_lt K σ hσ w hw p)

/-- 论文第 839–843 行。先对有限 Euler 乘积比较模长，再对实数幂取极限。 -/
theorem norm_tsum_divisorK_weight (z σ : ℝ) (hz : 0 < z) (hσ : 1 < σ)
    (w : Ideal (𝓞 K) → ℂ) (hw1 : w 1 = 1)
    (hwmul : ∀ a b, a ≠ 0 → b ≠ 0 → w (a*b) = w a * w b) (hw : ∀ a, a ≠ 0 → ‖w a‖ ≤ 1) :
    ‖∑' a : IntegralIdealNZ K, ((divisorK K z a.val / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) * w a.val‖ =
      ‖∑' a : IntegralIdealNZ K, ((divisorK K 1 a.val / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) * w a.val‖ ^ z := by
  have h := (binomial_tendsto K 1 σ zero_le_one hσ w hw1 hwmul hw).rpow_const (Or.inr hz.le)
  refine tendsto_nhds_unique (binomial_tendsto K z σ hz.le hσ w hw1 hwmul hw)
    (h.congr' (Eventually.of_forall fun s => ?_))
  rw [← Real.finsetProd_rpow _ _ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Real.rpow_mul (norm_nonneg _), neg_one_mul]

/-- 权重取标准射线类特征，包括主特征。 -/
theorem norm_tsum_divisorK_pinnedWStd (z σ : ℝ) (hz : 0 < z) (hσ : 1 < σ)
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (χ : RayCharStd K q) :
    ‖∑' a : IntegralIdealNZ K, ((divisorK K z a.val / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) *
      pinnedWStd K q χ a.val‖ =
      ‖∑' a : IntegralIdealNZ K, ((divisorK K 1 a.val / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) *
        pinnedWStd K q χ a.val‖ ^ z :=
  norm_tsum_divisorK_weight K z σ hz hσ (pinnedWStd K q χ) (pinnedWStd_one K q χ)
    (pinnedWStd_mul K q χ) (fun a _ => norm_pinnedWStd_le_one K q
      (finite_rayClassGroupStd_of_ne_bot K q hq) χ a)

end RayClassHeckeMoment
