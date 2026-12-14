import RayClassHeckeMoment.MixedError

open Real
namespace RayClassHeckeMoment

/-- 将截断混合矩中的非对角项和主特征项统一到同一个误差界。 -/
theorem mixed_arithmetic (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 3 ≤ Q → ∀ h E : ℝ, 0 ≤ h →
      h * E ≤ R * mixedError m (ε/2) Q * (log Q)^(m+1) →
      h * (2 * (R * log Q)^m * (m * (R * log Q)^m * E)) + ((R * log Q)^m)^2 ≤
        C * mixedError m ε Q := by
  obtain ⟨A,hA,habs⟩ := mixedError_absorb m (3*m+1) he
  have hr := zero_lt_one.trans_le hR
  let B := 2 * (m:ℝ) * (R^m)^2 * R
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨(B + (R^m)^2) * A, by positivity, ?_⟩
  intro Q hQ h E _ hE
  have hl := (mixed_log_gt_one hQ).le
  have hl' := zero_lt_one.trans_le hl
  let F := mixedError m (ε/2) Q
  have hf : 1 ≤ F := mixedError_ge_one hm (half_pos he).le hQ
  have h1 : h * (2 * (R * log Q)^m * (m * (R * log Q)^m * E)) ≤ B * (F * log Q ^ (3*m+1)) := by
    calc
      _ = (2 * (m:ℝ) * ((R * log Q)^m)^2) * (h*E) := by ring
      _ ≤ (2 * (m:ℝ) * ((R * log Q)^m)^2) * (R*F*log Q^(m+1)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by
        unfold B
        rw [show 3*m+1 = m+m+(m+1) by omega, pow_add _ (m+m) (m+1),
          pow_add _ m m, mul_pow R (log Q) m]
        ring
  have h2 : ((R * log Q)^m)^2 ≤ (R^m)^2 * (F * log Q ^ (3*m+1)) := by
    rw [mul_pow, mul_pow, ← pow_mul (log Q)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hl (by omega : m*2 ≤ 3*m+1)).trans
      (le_mul_of_one_le_left (by positivity) hf)) (sq_nonneg _)
  refine (add_le_add h1 h2).trans ?_
  rw [← add_mul, mul_assoc (B + (R^m)^2)]
  exact mul_le_mul_of_nonneg_left (habs Q hQ) (by positivity)

end RayClassHeckeMoment
