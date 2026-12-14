import RayClassHeckeMoment.MixedBasic
open Filter Real Topology
namespace RayClassHeckeMoment

theorem mixedError_pos (m : ℕ) (ε Q : ℝ) : 0 < mixedError m ε Q := Real.exp_pos _

theorem mixed_log_gt_one {Q : ℝ} (hQ : 3 ≤ Q) : 1 < Real.log Q :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_three.trans_le hQ)

theorem mixedError_ge_one {m : ℕ} (hm : 1 ≤ m) {ε Q : ℝ} (he : 0 ≤ ε) (hQ : 3 ≤ Q) :
    1 ≤ mixedError m ε Q := by
  have h := mixed_log_gt_one hQ
  have hl := Real.log_pos h
  have hq := zero_lt_one.trans h
  have hm' := Real.log_nonneg (show 1 ≤ (m:ℝ) by exact_mod_cast hm)
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem log_pow_absorb (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 3 ≤ Q → Real.log Q ^ k ≤
      C * Real.exp (ε * Real.log Q / Real.log (Real.log Q)) := by
  have ht := (((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero).comp
    Real.tendsto_log_atTop).const_mul (k:ℝ)
  simp only [Function.comp_def, Real.rpow_one, Real.rpow_two, mul_zero] at ht
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  let C := (Real.log (max 3 M))^k
  have hc : 1 ≤ C := one_le_pow₀ (mixed_log_gt_one (le_max_left _ _)).le
  refine ⟨C,zero_lt_one.trans_le hc,fun Q hQ => ?_⟩
  have h := mixed_log_gt_one hQ
  have h1 := zero_lt_one.trans h
  have h2 := Real.log_pos h
  by_cases hq : M ≤ Q
  · refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le hc)
    rw [← Real.exp_log (pow_pos h1 k), Real.log_pow, Real.exp_le_exp, le_div_iff₀ h2]
    have h' : (k:ℝ) * (Real.log (Real.log Q)^2 / Real.log Q) < ε := hM Q hq
    rw [← mul_div_assoc, div_lt_iff₀ h1] at h'
    nlinarith
  · refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans hc) (Real.one_le_exp_iff.mpr (by positivity)))
    exact pow_le_pow_left₀ h1.le (Real.log_le_log (by linarith) ((not_le.mp hq).le.trans (le_max_right _ _))) k

theorem mixedError_absorb (m k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 3 ≤ Q → mixedError m (ε/2) Q * Real.log Q ^ k ≤ C * mixedError m ε Q := by
  obtain ⟨C,hC,h⟩ := log_pow_absorb k (half_pos he)
  refine ⟨C,hC,fun Q hQ => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (h Q hQ) (mixedError_pos m _ Q).le) ?_
  rw [mul_left_comm, mixedError, ← Real.exp_add, mixedError]
  exact le_of_eq (by congr 2; ring)

end RayClassHeckeMoment
