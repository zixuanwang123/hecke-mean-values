import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

namespace RayClassHeckeMoment
variable {ι : Type*}

private theorem small_mean (s : Finset ι) {h α : ℝ} (hh : 0 < h) (hc : (s.card : ℝ) ≤ h)
    (ha : 0 < α) (ha' : α ≤ 1) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∑ i ∈ s, d i ^ α) / h ≤ ((∑ i ∈ s, d i ^ 2) / h) ^ (α / 2) := by
  let p := 2 / α
  have hp : 1 ≤ p := (one_le_div ha).mpr (by linarith)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hs : 0 ≤ ∑ i ∈ s, d i ^ α := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hd i) _
  have hs' : 0 ≤ ∑ i ∈ s, d i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.rpow_le_rpow_iff (div_nonneg hs hh.le) (Real.rpow_nonneg (div_nonneg hs' hh.le) _) hp0).mp
  rw [← Real.rpow_mul (div_nonneg hs' hh.le), show α / 2 * p = 1 by unfold p; field_simp,
    Real.rpow_one, Real.div_rpow hs hh.le]
  have haux := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s (f := fun i => d i ^ α)
    hp (fun i _ => Real.rpow_nonneg (hd i) _)
  have heq (i : ι) : (d i ^ α) ^ p = d i ^ 2 := by
    rw [← Real.rpow_mul (hd i), show α * p = 2 by unfold p; field_simp, Real.rpow_two]
  simp only [heq] at haux
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hh p)).mpr
  refine haux.trans ((mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hc (sub_nonneg.mpr hp)) hs').trans ?_)
  rw [Real.rpow_sub_one hh.ne']
  exact le_of_eq (by ring)

private theorem large_point {α : ℝ} (ha : 1 < α) (x y : ℂ) :
    ‖x‖ ^ α - ‖y‖ ^ α ≤ α * (‖x-y‖ * ‖x‖ ^ (α-1)) := by
  have hα : 0 < α := zero_lt_one.trans ha
  by_cases hx : ‖x‖ = 0
  · rw [hx, Real.zero_rpow hα.ne']
    exact le_trans (sub_nonpos.mpr (by positivity)) (by positivity)
  have hp := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
  have hy : 0 ≤ ‖y‖ / ‖x‖ := by positivity
  have ht := one_add_mul_self_le_rpow_one_add (show -1 ≤ ‖y‖ / ‖x‖ - 1 by linarith) ha.le
  rw [show 1 + (‖y‖ / ‖x‖ - 1) = ‖y‖ / ‖x‖ by ring, Real.div_rpow (norm_nonneg _) hp.le] at ht
  have ht' := (le_div_iff₀ (Real.rpow_pos_of_pos hp α)).mp ht
  have hxy : ‖x‖ - ‖y‖ ≤ ‖x-y‖ := (le_abs_self _).trans (abs_norm_sub_norm_le x y)
  calc
    _ ≤ ‖x‖ ^ α - (1 + α * (‖y‖ / ‖x‖ - 1)) * ‖x‖ ^ α := sub_le_sub_left ht' _
    _ = α * ((‖x‖ - ‖y‖) * ‖x‖ ^ (α-1)) := by rw [Real.rpow_sub_one hx]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxy (by positivity)) hα.le

private theorem lower_moment (s : Finset ι) {h α B : ℝ} {k : ℕ}
    (hh : 0 < h) (hc : (s.card : ℝ) ≤ h) (ha : 1 < α) (hka : α-1 ≤ (k:ℝ))
    (F : ι → ℂ) (hF : (∑ i ∈ s, ‖F i‖ ^ (2*k)) / h ≤ B) :
    (∑ i ∈ s, (‖F i‖ ^ (α-1)) ^ 2) / h ≤ 1 + |B| := by
  have hi (i : ι) : (‖F i‖ ^ (α-1)) ^ 2 ≤ 1 + ‖F i‖ ^ (2*k) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    rcases le_total ‖F i‖ 1 with hl | hl
    · exact (Real.rpow_le_one (norm_nonneg _) hl (by push_cast; nlinarith)).trans
        (le_add_of_nonneg_right (by positivity))
    · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      rw [← Real.rpow_natCast ‖F i‖ (2*k)]
      exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hi i)) hh.le).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, add_div]
  exact add_le_add ((div_le_one hh).mpr hc) (hF.trans (le_abs_self _))

private theorem mean_power_one_side (α : ℝ) (k : ℕ) (B : ℝ) (hα : 0 < α)
    (hka : α-1 ≤ (k:ℝ)) (s : Finset ι) (h : ℝ) (hh : 0 < h) (hc : (s.card : ℝ) ≤ h)
    (F G : ι → ℂ) (hF : (∑ i ∈ s, ‖F i‖ ^ (2*k)) / h ≤ B) :
    (∑ i ∈ s, ‖F i‖ ^ α) / h - (∑ i ∈ s, ‖G i‖ ^ α) / h ≤
      max 1 (α * Real.sqrt (1 + |B|)) * ((∑ i ∈ s, ‖F i - G i‖^2) / h) ^ (min α 1 / 2) := by
  rw [← sub_div, ← Finset.sum_sub_distrib]
  rcases le_or_gt α 1 with ha | ha
  · rw [min_eq_left ha]
    refine le_trans ?_ (le_mul_of_one_le_left (Real.rpow_nonneg (div_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hh.le) _) (le_max_left _ _))
    refine le_trans ?_ (small_mean s hh hc hα ha (fun i => ‖F i - G i‖) (fun _ => norm_nonneg _))
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => ?_)) hh.le
    have hi' : ‖F i‖ ≤ ‖F i - G i‖ + ‖G i‖ := by simpa using norm_add_le (F i-G i) (G i)
    exact sub_le_iff_le_add.mpr ((Real.rpow_le_rpow (norm_nonneg _) hi' hα.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hα.le ha))
  · let d := fun i => ‖F i - G i‖
    let u := fun i => ‖F i‖ ^ (α-1)
    rw [min_eq_right ha.le, ← Real.sqrt_eq_rpow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    calc
      _ ≤ (∑ i ∈ s, α * (d i * u i)) / h := div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => large_point ha (F i) (G i)) hh.le
      _ ≤ α * (Real.sqrt (∑ i ∈ s, d i ^ 2) * Real.sqrt (∑ i ∈ s, u i ^ 2)) / h := by
        rw [← Finset.mul_sum]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sum_mul_le_sqrt_mul_sqrt s d u) hα.le) hh.le
      _ = α * Real.sqrt ((∑ i ∈ s, u i ^ 2) / h) * Real.sqrt ((∑ i ∈ s, d i ^ 2) / h) := by
        rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hroot := Real.sq_sqrt hh.le
        have hpos := Real.sqrt_pos.mpr hh
        field_simp
        rw [hroot]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (lower_moment s hh hc ha hka F hF)) hα.le) (Real.sqrt_nonneg _)

/-- 论文第 781–798 行。常数对有限集、分母和两组函数一致。 -/
theorem mean_power_difference (α : ℝ) (k : ℕ) (B : ℝ) (hα : 0 < α)
    (_hk : 0 < k) (hka : α - 1 ≤ (k : ℝ)) (s : Finset ι) (h : ℝ)
    (hh : 0 < h) (hcard : (s.card : ℝ) ≤ h) (F G : ι → ℂ)
    (hF : (∑ i ∈ s, ‖F i‖ ^ (2*k)) / h ≤ B) (hG : (∑ i ∈ s, ‖G i‖ ^ (2*k)) / h ≤ B) :
    |(∑ i ∈ s, ‖F i‖ ^ α) / h - (∑ i ∈ s, ‖G i‖ ^ α) / h| ≤
      max 1 (α * Real.sqrt (1 + |B|)) * ((∑ i ∈ s, ‖F i - G i‖^2) / h) ^ (min α 1 / 2) := by
  refine abs_sub_le_iff.mpr ⟨mean_power_one_side α k B hα hka s h hh hcard F G hF, ?_⟩
  simpa only [norm_sub_rev (G _) (F _)] using mean_power_one_side α k B hα hka s h hh hcard G F hG

end RayClassHeckeMoment
