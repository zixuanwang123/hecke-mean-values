import RayClassHeckeMoment.MixedBasic

open scoped ComplexConjugate
noncomputable section
namespace RayClassHeckeMoment
variable {G : Type*} [CommGroup G] [Fintype G]

def mixedFT (a : G → ℂ) (χ : G →* ℂˣ) : ℂ := ∑ x, a x * (χ x : ℂ)

def mixedConv (a b : G → ℂ) (x : G) : ℂ := ∑ y, a y * b (y⁻¹ * x)

theorem mixedFT_conv (a b : G → ℂ) (χ : G →* ℂˣ) :
    mixedFT (mixedConv a b) χ = mixedFT a χ * mixedFT b χ := by
  unfold mixedFT mixedConv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun x => ?_
  simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, map_inv]
  have h : (χ y : ℂ) * (↑(χ y)⁻¹ : ℂ) = 1 := Units.mul_inv _
  linear_combination -a y * b (y⁻¹ * x) * (χ x : ℂ) * h

theorem mixedConv_comm (a b : G → ℂ) : mixedConv a b = mixedConv b a := by
  funext x
  unfold mixedConv
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ fun y => ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, mul_inv_rev, inv_inv]
  rw [show x⁻¹ * y * x = y by rw [mul_comm _ y, mul_assoc, inv_mul_cancel, mul_one], mul_comm]

theorem mixedConv_bound (a b : G → ℂ) {B : ℝ} (hb : ∀ x, ‖b x‖ ≤ B) (x : G) :
    ‖mixedConv a b x‖ ≤ (∑ y, ‖a y‖) * B := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun y _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))

theorem mixedConv_mass (a b : G → ℂ) :
    ∑ x, ‖mixedConv a b x‖ ≤ (∑ x, ‖a x‖) * ∑ x, ‖b x‖ := by
  calc
    _ ≤ ∑ x, ∑ y, ‖a y * b (y⁻¹ * x)‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp_rw [norm_mul, ← Finset.mul_sum]
      exact congrArg (fun z => ‖a y‖ * z) (Equiv.sum_comp (Equiv.mulLeft y⁻¹) (fun x => ‖b x‖))

variable [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)]

theorem mixedFT_orth (a b : G → ℂ) :
    ∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, mixedFT a χ * conj (mixedFT b χ) =
      (Nat.card G : ℂ) * (∑ x, a x * conj (b x)) - (∑ x, a x) * conj (∑ x, b x) := by
  classical
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  unfold mixedFT
  rw [diagonalization_generic b a, card_monoidHom_units_eq, Nat.card_eq_fintype_card]
  simp

theorem mixedFT_perturb (a b A B : G → ℂ) (H E : ℝ) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (ha : ∑ x, ‖a x‖ ≤ H) (hb : ∑ x, ‖b x‖ ≤ H) (hA : ∑ x, ‖A x‖ ≤ H)
    (hδa : ∀ x, ‖a x - A x‖ ≤ E) (hδb : ∀ x, ‖b x - B x‖ ≤ E) :
    ‖(∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, mixedFT a χ * conj (mixedFT b χ)) -
      (Nat.card G : ℂ) * ∑ x, A x * conj (B x)‖ ≤ (Nat.card G : ℝ) * (2*H*E) + H^2 := by
  have he : ‖(∑ x, a x * conj (b x)) - ∑ x, A x * conj (B x)‖ ≤ 2*H*E := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ x, (E * ‖b x‖ + ‖A x‖ * E) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [show a x * conj (b x) - A x * conj (B x) =
          (a x - A x) * conj (b x) + A x * conj (b x - B x) by rw [map_sub]; ring]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_conj]
        exact add_le_add (mul_le_mul_of_nonneg_right (hδa x) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hδb x) (norm_nonneg _))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        nlinarith [mul_le_mul_of_nonneg_left hb hE, mul_le_mul_of_nonneg_right hA hE]
  rw [mixedFT_orth, sub_right_comm, ← mul_sub]
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_conj, sq]
  exact add_le_add (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    (mul_le_mul ((norm_sum_le _ _).trans ha) ((norm_sum_le _ _).trans hb) (norm_nonneg _) hH)

end RayClassHeckeMoment
