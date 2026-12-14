import RayClassHeckeMoment.FinalGap

open NumberField
namespace RayClassHeckeMoment

/-- Theorem 1.1 for every integral ideal of norm at least two. -/
theorem theorem_1_1_full_range (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Ideal (𝓞 K), 2 ≤ Ideal.absNorm q →
      |SKStd K q - mainTermStd K q| ≤ C * Real.log (Ideal.absNorm q : ℝ) := by
  classical
  obtain ⟨C, hC, Q₀, _, h⟩ := theorem_1_1_complete K hfin
  obtain ⟨N, hN⟩ := exists_nat_gt Q₀
  let s := (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) N).toFinset
  let err := fun q : Ideal (𝓞 K) => |SKStd K q - mainTermStd K q|
  let B := ∑ q ∈ s, err q
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max C (B / Real.log 2), hC.trans_le (le_max_left _ _), ?_⟩
  intro q hq
  have hQ : (2 : ℝ) ≤ Ideal.absNorm q := by exact_mod_cast hq
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hQ
  have hp := (h₂.trans_le hl).le
  by_cases hbig : Q₀ ≤ (Ideal.absNorm q : ℝ)
  · have hn : q ≠ ⊥ := fun he => by rw [Ideal.absNorm_eq_zero_iff.mpr he] at hq; omega
    exact (h q hn hbig).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  · have hs : q ∈ s := by
      rw [show s = _ from rfl, Set.Finite.mem_toFinset]
      change Ideal.absNorm q ≤ N
      exact_mod_cast ((lt_of_not_ge hbig).trans hN).le
    have hb : err q ≤ B := Finset.single_le_sum (f := err) (fun _ _ => abs_nonneg _) hs
    have hm : B ≤ max C (B / Real.log 2) * Real.log 2 :=
      (div_le_iff₀ h₂).mp (le_max_right _ _)
    exact hb.trans (hm.trans (mul_le_mul_of_nonneg_left hl (hC.le.trans (le_max_left _ _))))

end RayClassHeckeMoment
