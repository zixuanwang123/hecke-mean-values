import RayClassHeckeMoment.MixedLargeAux
import RayClassHeckeMoment.RayProjection
import RayClassHeckeMoment.UniformTail
import RayClassHeckeMoment.MixedMass
import RayClassHeckeMoment.ClassHarmonic
import RayClassHeckeMoment.InducedTail
import RayClassHeckeMoment.SharpDivisor

open NumberField Real
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

/-- 只要求卷积差由该射线类中越过短截断的理想之和控制。 -/
def MixedCrossInput (m : ℕ) : Prop :=
  ∀ (q d : IntegralIdealNZ K) [Fintype (rayClassGroupStd K d.val)] (hdq : d.val ∣ q.val),
    3 ≤ Ideal.absNorm q.val → 8 * gapB K ≤ (Ideal.absNorm d.val : ℝ) →
    ∀ n : ℕ, n < m → ∀ x : rayClassGroupStd K d.val,
      ∃ s : Finset (Ideal (𝓞 K)),
      (∀ a ∈ s, gapX K d.val < Ideal.absNorm a ∧ (Ideal.absNorm a : ℝ) ≤ (Ideal.absNorm q.val : ℝ)^2 ∧
        classOfIdealStd K d.val a = some x) ∧
      ‖mixedConv (mixedShortP K q d hdq) (mixedShortA K q d hdq n) x - mixedShortA K q d hdq (n+1) x‖ ≤
        ∑ a ∈ s, divisorK K (↑(n+1 : ℕ)) a / (Ideal.absNorm a : ℝ)

open scoped Classical in
theorem mixedCrossInput_of_bound (m : ℕ)
    (h : ∀ (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val) [Fintype (rayClassGroupStd K d.val)]
      (r : ℕ) (x : rayClassGroupStd K d.val),
      ‖mixedConv (mixedShortP K q d hdq) (mixedShortA K q d hdq r) x - mixedShortA K q d hdq (r+1) x‖ ≤
        ∑ a ∈ (idealsUpTo K ((Ideal.absNorm q.val)^2)).filter
          (fun a => gapX K d.val < Ideal.absNorm a ∧ classOfIdealStd K d.val a = some x),
          divisorK K (↑(r+1 : ℕ)) a / (Ideal.absNorm a : ℝ)) : MixedCrossInput K m := by
  intro q d inst hdq _ _ n _ x
  refine ⟨_, ?_, h q d hdq n x⟩
  intro a ha
  obtain ⟨ha', hx, hx'⟩ := Finset.mem_filter.mp ha
  exact ⟨hx, by exact_mod_cast ((mem_idealsUpTo K).mp ha').2, hx'⟩

variable [IsTotallyComplex K]

private theorem mixed_cross_est (hfin : Module.finrank ℚ K = 2) (m : ℕ) (hm : 1 ≤ m)
    (ε : ℝ) (he : 0 < ε) (hcross : MixedCrossInput K m) :
    ∃ U : ℝ, 0 < U ∧ ∀ (q d : IntegralIdealNZ K) [Fintype (rayClassGroupStd K d.val)]
      (hdq : d.val ∣ q.val), 3 ≤ Ideal.absNorm q.val → 8 * gapB K ≤ (Ideal.absNorm d.val : ℝ) →
      ∀ n : ℕ, n < m → ∀ x : rayClassGroupStd K d.val,
      ‖mixedConv (mixedShortP K q d hdq) (mixedShortA K q d hdq n) x - mixedShortA K q d hdq (n+1) x‖ ≤
        U * mixedError m (ε/2) (Ideal.absNorm q.val) * log (Ideal.absNorm q.val) / (Ideal.absNorm d.val : ℝ) := by
  obtain ⟨A,hA,hs⟩ := divisorK_sharp_sq K m (ε/2) hm (half_pos he)
  obtain ⟨B,hB,hc⟩ := class_harmonic_bound K hfin
  refine ⟨A*B,by positivity,?_⟩
  intro q d inst hdq hQ hD n hn x
  obtain ⟨s,ha,h⟩ := hcross q d hdq hQ hD n hn x
  have hQ' : 3 ≤ (Ideal.absNorm q.val : ℝ) := by exact_mod_cast hQ
  have hDQ : (Ideal.absNorm d.val : ℝ) ≤ (Ideal.absNorm q.val : ℝ) := Nat.cast_le.mpr
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp q.property)) (Ideal.absNorm.map_dvd hdq))
  let F := mixedError m (ε/2) (Ideal.absNorm q.val)
  have hF : 0 < F := mixedError_pos _ _ _
  refine h.trans ?_
  calc
    _ ≤ ∑ a ∈ s, A * F * (1 / (Ideal.absNorm a : ℝ)) := by
      refine Finset.sum_le_sum fun a hmem => ?_
      have h0 : a ≠ 0 := by
        have hx := (ha a hmem).1
        intro heq
        rw [heq, map_zero] at hx
        exact Nat.not_lt_zero _ hx
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right ((divisorK_mono K (Nat.cast_nonneg (n+1))
        (Nat.cast_le.mpr hn) a).trans (hs _ hQ' a h0 (ha a hmem).2.1)) (Nat.cast_nonneg _)
    _ ≤ A * F * (B * log (Ideal.absNorm q.val) / (Ideal.absNorm d.val : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hc d _ hD hQ' hDQ x s ha) (by positivity)
    _ = _ := by unfold F; ring

set_option maxHeartbeats 1600000 in
theorem mixed_large_coeff (hfin : Module.finrank ℚ K = 2) (m : ℕ) (hm : 1 ≤ m)
    (ε : ℝ) (he : 0 < ε) (hcross : MixedCrossInput K m)
    (large_p_transform : ∀ (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
      [Fintype (rayClassGroupStd K d.val)] (ψ : RayCharStd K d.val),
      mixedFT (mixedShortP K q d hdq) ψ = Pchi K (inducedWeight K q.val d.val ψ) (gapX K q.val)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (q d : IntegralIdealNZ K) [Fintype (rayClassGroupStd K d.val)]
      (hdq : d.val ∣ q.val), 3 ≤ Ideal.absNorm q.val → 8 * gapB K ≤ (Ideal.absNorm d.val : ℝ) →
      ∃ a : rayClassGroupStd K d.val → ℂ, ∃ E : ℝ, 0 ≤ E ∧
        (∀ ψ : RayCharStd K d.val, ψ ≠ 1 → mixedFT a ψ = LK K (inducedWeight K q.val d.val ψ)) ∧
        (∑ x, ‖a x‖ ≤ R * log (Ideal.absNorm q.val)) ∧
        (∀ n : ℕ, n ≤ m → ∑ x, ‖mixedShortA K q d hdq n x‖ ≤ (R * log (Ideal.absNorm q.val))^n) ∧
        (∀ n : ℕ, n < m → ∀ x, ‖mixedConv a (mixedShortA K q d hdq n) x - mixedShortA K q d hdq (n+1) x‖ ≤ E) ∧
        (rayClassNumberStd K d.val : ℝ) * E ≤ R * mixedError m (ε/2) (Ideal.absNorm q.val) *
          (log (Ideal.absNorm q.val))^(m+1) := by
  obtain ⟨A,hA,hmass⟩ := mixedClassCoeff_mass_log K
  obtain ⟨B,hB,htail⟩ := induced_tail_fourier K hfin
  obtain ⟨U,hU,hc⟩ := mixed_cross_est K hfin m hm ε he hcross
  let J := (classNumber K : ℝ)
  have hJ : 0 ≤ J := Nat.cast_nonneg _
  let R := max (A + J*B) (J*U + J*A^m*B)
  have hAR : A ≤ R := (le_add_of_nonneg_right (mul_nonneg hJ hB.le)).trans (le_max_left _ _)
  refine ⟨R, hA.trans hAR, ?_⟩
  intro q d inst hdq hq hd
  let D := (Ideal.absNorm d.val : ℝ)
  let L := log (Ideal.absNorm q.val : ℝ)
  let F := mixedError m (ε/2) (Ideal.absNorm q.val)
  let H := (rayClassNumberStd K d.val : ℝ)
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have hHD : H ≤ J*D := rayClassNumberStd_le K hfin d.val d.property
  have hD : 0 < D := zero_lt_one.trans_le (one_le_idealNorm K d)
  have hQ : 3 ≤ (Ideal.absNorm q.val : ℝ) := by exact_mod_cast hq
  have hL : 1 ≤ L := (mixed_log_gt_one hQ).le
  have hF : 1 ≤ F := mixedError_ge_one hm (half_pos he).le hQ
  have hF0 := zero_lt_one.trans_le hF
  have hL0 := zero_lt_one.trans_le hL
  have hA0 := zero_lt_one.trans_le hA
  have hAL : 1 ≤ A*L := one_le_mul_of_one_le_of_one_le hA hL
  let p := mixedShortP K q d hdq
  have hp : ∑ x, ‖p x‖ ≤ A * L := by
    simpa only [pow_one] using hmass q d hdq 1 _ _ hq (gapX_le_absNorm K q)
  have hs (n : ℕ) : ∑ x, ‖mixedShortA K q d hdq n x‖ ≤ (A*L)^n :=
    hmass q d hdq n _ _ hq ((gapX_mono_of_dvd K hdq).trans (gapX_le_absNorm K q))
  obtain ⟨b,hft,hb⟩ := htail q d hq hdq hd
  let E := U*F*L/D + (A*L)^m*(B*L/D)
  refine ⟨fun x => p x + b x, E, by unfold E; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ
    unfold p
    rw [mixedFT_add_coeff, large_p_transform, ← hft ψ hψ, add_sub_cancel]
  · have hcard : (Fintype.card (rayClassGroupStd K d.val) : ℝ) = H := by
      unfold H rayClassNumberStd
      rw [Nat.card_eq_fintype_card]
    refine (mixed_coeff_mass_add p b hp hb).trans ?_
    rw [hcard]
    calc
      _ ≤ A*L + J*D*(B*L/D) := add_le_add le_rfl (mul_le_mul_of_nonneg_right hHD (by positivity : 0 ≤ B*L/D))
      _ = (A + J*B)*L := by field_simp
      _ ≤ R*L := mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le
  · exact fun n _ => (hs n).trans (pow_le_pow_left₀ (zero_le_one.trans hAL)
      (mul_le_mul_of_nonneg_right hAR hL0.le) n)
  · intro n hn x
    exact mixed_coeff_perturb p b _ _ (by positivity : 0 ≤ B*L/D) hb
      ((hs n).trans (pow_le_pow_right₀ hAL hn.le)) (hc q d hdq hq hd n hn) x
  · exact (mixed_coeff_error_bound (m := m) hF hL hD hH hB.le hJ hA0.le hU.le hHD).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hF0.le) (pow_nonneg hL0.le _))

end RayClassHeckeMoment
