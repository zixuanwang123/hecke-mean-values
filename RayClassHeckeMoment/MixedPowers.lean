import RayClassHeckeMoment.MixedFourier

open scoped ComplexConjugate
noncomputable section
namespace RayClassHeckeMoment
variable {G : Type*} [CommGroup G] [Fintype G]

/-- 从零次短和开始，每一步只对越界部分用逐点界。 -/
def mixedPow (a e : G → ℂ) : ℕ → G → ℂ
  | 0 => e
  | n+1 => mixedConv a (mixedPow a e n)

theorem mixedPow_FT (a e : G → ℂ) (χ : G →* ℂˣ) (he : mixedFT e χ = 1) (n : ℕ) :
    mixedFT (mixedPow a e n) χ = mixedFT a χ ^ n := by
  induction n with
  | zero => simpa [mixedPow] using he
  | succ n ih => rw [mixedPow, mixedFT_conv, ih, pow_succ']

theorem mixedPow_mass (a e : G → ℂ) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∑ x, ‖a x‖ ≤ H) (he : ∑ x, ‖e x‖ ≤ 1) (n : ℕ) :
    ∑ x, ‖mixedPow a e n x‖ ≤ H ^ n := by
  induction n with
  | zero => simpa [mixedPow] using he
  | succ n ih =>
    rw [mixedPow, pow_succ']
    exact (mixedConv_mass _ _).trans (mul_le_mul ha ih (by positivity) hH)

theorem mixedPow_error (a : G → ℂ) (A : ℕ → G → ℂ) (m : ℕ) {H E : ℝ}
    (hH : 1 ≤ H) (hE : 0 ≤ E) (ha : ∑ x, ‖a x‖ ≤ H)
    (hstep : ∀ n < m, ∀ x, ‖mixedConv a (A n) x - A (n+1) x‖ ≤ E)
    (n : ℕ) (hn : n ≤ m) (x : G) :
    ‖mixedPow a (A 0) n x - A n x‖ ≤ n * H^n * E := by
  have hH0 := zero_le_one.trans hH
  induction n generalizing x with
  | zero => simp [mixedPow]
  | succ n ih =>
    let d := fun y => mixedPow a (A 0) n y - A n y
    have hd : ∀ y, ‖d y‖ ≤ n * H^n * E := ih (by omega)
    have hsplit : mixedPow a (A 0) (n+1) x - A (n+1) x =
        mixedConv a d x + (mixedConv a (A n) x - A (n+1) x) := by
      simp only [mixedPow, mixedConv, d, mul_sub, Finset.sum_sub_distrib]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add ((mixedConv_bound a d hd x).trans
      (mul_le_mul_of_nonneg_right ha (by positivity))) (hstep n hn x)).trans ?_)
    have h := le_mul_of_one_le_left hE (one_le_pow₀ (n := n+1) hH)
    push_cast
    rw [pow_succ] at h ⊢
    linarith

theorem mixedPow_estimate [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)]
    (a : G → ℂ) (A : ℕ → G → ℂ) (m u v : ℕ) (hu : u ≤ m) (hv : v ≤ m)
    {H E : ℝ} (hH : 1 ≤ H) (hE : 0 ≤ E) (ha : ∑ x, ‖a x‖ ≤ H)
    (he : ∀ χ, mixedFT (A 0) χ = 1)
    (hA : ∀ n ≤ m, ∑ x, ‖A n x‖ ≤ H ^ n)
    (hstep : ∀ n < m, ∀ x, ‖mixedConv a (A n) x - A (n+1) x‖ ≤ E) :
    ‖(∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, mixedFT a χ ^ u * conj (mixedFT a χ) ^ v) -
      (Nat.card G : ℂ) * ∑ x, A u x * conj (A v x)‖ ≤
      (Nat.card G : ℝ) * (2 * H^m * (m * H^m * E)) + (H^m)^2 := by
  have hH0 := zero_le_one.trans hH
  have h0 : ∑ x, ‖A 0 x‖ ≤ 1 := by simpa using hA 0 (Nat.zero_le _)
  have hl (n : ℕ) (hn : n ≤ m) : ∑ x, ‖mixedPow a (A 0) n x‖ ≤ H^m :=
    (mixedPow_mass a _ hH0 ha h0 n).trans (pow_le_pow_right₀ hH hn)
  have hd (n : ℕ) (hn : n ≤ m) (x : G) : ‖mixedPow a (A 0) n x - A n x‖ ≤ m * H^m * E :=
    (mixedPow_error a A m hH hE ha hstep n hn x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr hn) (pow_le_pow_right₀ hH hn) (by positivity) (by positivity)) hE)
  have h := mixedFT_perturb _ _ _ _ _ _ (pow_nonneg hH0 m) (by positivity : 0 ≤ (m:ℝ)*H^m*E)
    (hl u hu) (hl v hv) ((hA u hu).trans (pow_le_pow_right₀ hH hu)) (hd u hu) (hd v hv)
  simpa only [mixedPow_FT a _ _ (he _), map_pow] using h

end RayClassHeckeMoment
