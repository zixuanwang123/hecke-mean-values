import RayClassHeckeMoment.MixedFourier

namespace RayClassHeckeMoment
variable {G : Type*} [CommGroup G] [Fintype G]

theorem mixedFT_add_coeff (p b : G → ℂ) (ψ : G →* ℂˣ) :
    mixedFT (fun x => p x + b x) ψ = mixedFT p ψ + mixedFT b ψ := by
  simp only [mixedFT, add_mul, Finset.sum_add_distrib]

theorem mixed_coeff_mass_add (p b : G → ℂ) {A B : ℝ} (hp : ∑ x, ‖p x‖ ≤ A)
    (hb : ∀ x, ‖b x‖ ≤ B) :
    ∑ x, ‖p x + b x‖ ≤ A + (Fintype.card G : ℝ) * B := by
  refine (Finset.sum_le_sum fun x _ => (norm_add_le (p x) (b x)).trans
    (add_le_add le_rfl (hb x))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact add_le_add hp le_rfl

theorem mixed_coeff_perturb (p b A A' : G → ℂ) {B H U : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖b x‖ ≤ B) (hA : ∑ x, ‖A x‖ ≤ H)
    (hc : ∀ x, ‖mixedConv p A x - A' x‖ ≤ U) (x : G) :
    ‖mixedConv (fun y => p y + b y) A x - A' x‖ ≤ U + H*B := by
  have h : mixedConv (fun y => p y + b y) A x = mixedConv p A x + mixedConv b A x := by
    simp only [mixedConv, add_mul, Finset.sum_add_distrib]
  rw [h, add_sub_right_comm, mixedConv_comm b A]
  exact (norm_add_le _ _).trans (add_le_add (hc x)
    ((mixedConv_bound A b hb x).trans (mul_le_mul_of_nonneg_right hA hB)))

/-- 若单个尾系数至多 B log Q / D，则卷积后的贡献乘以类数至多是对数幂。 -/
theorem mixed_coeff_error_bound {m : ℕ} {F L D H B J A U : ℝ} (hF : 1 ≤ F)
    (hL : 1 ≤ L) (hD : 0 < D) (hH : 0 ≤ H) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hA : 0 ≤ A)
    (hU : 0 ≤ U) (hHD : H ≤ J * D) :
    H * (U * F * L / D + (A * L)^m * (B * L / D)) ≤
      (J * U + J * A^m * B) * F * L^(m+1) := by
  have hL0 := zero_le_one.trans hL
  have hF0 := zero_le_one.trans hF
  have hpow : L ≤ L^(m+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left hL0 (one_le_pow₀ hL)
  calc
    _ ≤ J * D * (U * F * L / D + (A * L)^m * (B * L / D)) :=
      mul_le_mul_of_nonneg_right hHD (by positivity)
    _ = J*U*F*L + J*A^m*B*L^(m+1) := by rw [pow_succ, mul_pow]; field_simp
    _ ≤ J*U*F*L^(m+1) + J*A^m*B*L^(m+1)*F := add_le_add
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (le_mul_of_one_le_right (by positivity) hF)
    _ = _ := by ring

end RayClassHeckeMoment
