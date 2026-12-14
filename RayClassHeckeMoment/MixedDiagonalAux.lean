import RayClassHeckeMoment.SharpDivisor
import RayClassHeckeMoment.MixedError
import RayClassHeckeMoment.ShortLimit

open NumberField Real
noncomputable section
namespace RayClassHeckeMoment.DiagTail
variable (K : Type*) [Field K] [NumberField K]

/-- 在 Q^b 处分段。前段保留精确指数，后段用可和级数吸收 Q。 -/
lemma term_bound (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ A B s : ℝ, 0 < A ∧ 0 < B ∧ 1 < s ∧ ∀ Q : ℝ, 3 ≤ Q →
      ∀ a : IntegralIdealNZ K, ∀ u v : ℕ, u ≤ m → v ≤ m →
      mixedTerm K u v a ≤ A * mixedError m ε Q * (1 / (Ideal.absNorm a.val : ℝ)^2) +
        B / Q * (1 / (Ideal.absNorm a.val : ℝ)^s) := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hl := log_nonneg hm'
  let δ := ε / (4 * (log m + 1))
  have hd : 0 < δ := by unfold δ; positivity
  let b := 1 + δ
  have hb : 1 < b := by unfold b; linarith
  have hb' := zero_lt_one.trans hb
  have hc : 2 * (b * log m + ε / 4) ≤ 2 * log m + ε := by
    have h : δ * (4 * (log m + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    unfold b
    nlinarith
  let t : ℝ := b⁻¹
  have ht : t < 1 := inv_lt_one_of_one_lt₀ hb
  have ht0 : 0 < t := inv_pos.mpr hb'
  let η := (1-t)/3
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨C,hC,hsharp⟩ := Sharp.sharp_uniform K hm' hb' (show 0 < ε/4 by positivity)
  obtain ⟨D,hD,hrough⟩ := divisorK_bound K m η (Nat.cast_nonneg _) hη
  refine ⟨C^2,D^2,1+η,by positivity,by positivity,by linarith,?_⟩
  intro Q hQ a u v hu hv
  have hQ' : 0 < Q := by linarith
  let N := (Ideal.absNorm a.val : ℝ)
  have hn : 0 < N := zero_lt_one.trans_le (one_le_idealNorm K a)
  have hlog := mixed_log_gt_one hQ
  have hlog' := zero_lt_one.trans hlog
  have hll := log_pos hlog
  have he' := mixedError_pos m ε Q
  refine (mixedTerm_le K hu hv a).trans ?_
  change divisorK K m a.val ^ 2 / N ^ 2 ≤ C^2 * mixedError m ε Q * (1 / N^2) + D^2 / Q * (1 / N^(1+η))
  by_cases h : N ≤ Q^b
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hn' : log N ≤ b * log Q := by simpa only [log_rpow hQ'] using log_le_log hn h
    have hs := hsharp _ hlog a.val a.property hn'
    rw [← mul_div_assoc, mul_one]
    refine div_le_div_of_nonneg_right ((pow_le_pow_left₀ (divisorK_nonneg K (Nat.cast_nonneg _) _) hs 2).trans ?_) (sq_nonneg _)
    rw [mul_pow, sq (exp _), ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _)
    rw [← add_div, ← add_mul, ← two_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hlog'.le) hll.le
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hQN : Q ≤ N^t := by
      have ht' := Real.rpow_le_rpow (by positivity : 0 ≤ Q^b) (le_of_not_ge h) ht0.le
      rw [← Real.rpow_mul hQ'.le, show b*t = 1 from mul_inv_cancel₀ hb'.ne', Real.rpow_one] at ht'
      exact ht'
    refine (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (divisorK_nonneg K (Nat.cast_nonneg _) _) (hrough a.val a.property) 2)
      (sq_nonneg N)).trans ?_
    calc
      _ = D^2 / N^t * (1 / N^(1+η)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_natCast N 2,
          mul_div_assoc, ← Real.rpow_sub hn, show η * (↑(2 : ℕ)) - (↑(2 : ℕ)) = -(t+(1+η)) by
            push_cast; unfold η; ring, Real.rpow_neg hn.le, Real.rpow_add hn]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg D) hQ' hQN) (by positivity)

lemma square_tail : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    ∀ s : Finset (IntegralIdealNZ K), (∀ a ∈ s, X < Ideal.absNorm a.val) →
    (∑ a ∈ s, 1 / (Ideal.absNorm a.val : ℝ)^2) ≤ C / X := by
  classical
  obtain ⟨C,hC,h⟩ := HqCoprimeSq_tail_diff K
  refine ⟨C,hC,fun X hX s hs => ?_⟩
  let N := fun a : IntegralIdealNZ K => Ideal.absNorm a.val
  let Y := max X (s.sup N)
  have hXY : X ≤ Y := le_max_left _ _
  have hm (T : ℕ) (a : Ideal (𝓞 K)) : a ∈ coprimeIdealsUpTo K 1 T ↔ a ≠ ⊥ ∧ Ideal.absNorm a ≤ T := by
    rw [mem_coprimeIdealsUpTo, mem_idealsUpTo]
    simp only [primeDivs, UniqueFactorizationMonoid.factors_one, Multiset.toFinset_zero,
      Finset.notMem_empty, false_implies, implies_true, and_true, Ideal.zero_eq_bot]
  have hsub : coprimeIdealsUpTo K 1 X ⊆ coprimeIdealsUpTo K 1 Y := by
    intro a ha
    obtain ⟨ha,hx⟩ := (hm _ _).mp ha
    exact (hm _ _).mpr ⟨ha,hx.trans hXY⟩
  have hs' : s.image Subtype.val ⊆ coprimeIdealsUpTo K 1 Y \ coprimeIdealsUpTo K 1 X := by
    intro a himg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp himg
    exact Finset.mem_sdiff.mpr ⟨(hm _ _).mpr ⟨a.property, (Finset.le_sup (f := N) ha).trans (le_max_right _ _)⟩,
      fun hx => (hs a ha).not_ge ((hm _ _).mp hx).2⟩
  have hh := h 1 one_ne_zero X Y hX hXY
  rw [HqCoprimeSq_eq_sum_coprimeIdealsUpTo, HqCoprimeSq_eq_sum_coprimeIdealsUpTo,
    ← Finset.sum_sdiff_eq_sub hsub] at hh
  have hi := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a : Ideal (𝓞 K) =>
    1 / (Ideal.absNorm a : ℝ)^2) hs' (fun _ _ _ => by positivity)
  rw [Finset.sum_image Subtype.val_injective.injOn] at hi
  exact hi.trans hh

end RayClassHeckeMoment.DiagTail
