import RayClassHeckeMoment.MixedBasic

open NumberField
open scoped ComplexConjugate
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

theorem inducedWeight_self (q : Ideal (𝓞 K)) (χ : RayCharStd K q) :
    inducedWeight K q q χ = pinnedWStd K q χ := by
  classical
  funext a
  unfold inducedWeight
  split_ifs with h
  · rfl
  symm
  unfold pinnedWStd
  apply dif_neg
  rintro ⟨ha,hc⟩
  change IsCoprimeTo K q (unitToFrac a ha) at hc
  rw [unitToFrac_eq] at hc
  exact h (isCoprime_of_isCoprimeTo q a ha hc)

theorem mixedMoment_self (k : ℕ) (q : IntegralIdealNZ K) :
    mixedMoment K k k q q = ((∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖LK K (pinnedWStd K q.val χ)‖ ^ (2*k) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  unfold mixedMoment
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [inducedWeight_self, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    pow_mul]
  simp only [Complex.ofReal_pow]

theorem mixedMoment_pure (k : ℕ) (q : IntegralIdealNZ K) :
    mixedMoment K k 0 q q = ∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
      LK K (pinnedWStd K q.val χ) ^ k := by
  simp only [mixedMoment, inducedWeight_self, pow_zero, mul_one]

variable [IsTotallyComplex K]

theorem ordinary_even_of_mixed (hfin : Module.finrank ℚ K = 2) (H : Theorem12StdStatement K)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val →
      |(∑ χ ∈ nonPrincipalCharsStd K q.val q.property, ‖LK K (pinnedWStd K q.val χ)‖ ^ (2*k)) -
        (rayClassNumberStd K q.val : ℝ) * diagonalK K k q.val| ≤ C * mixedError k ε (Ideal.absNorm q.val) := by
  obtain ⟨C,hC,h⟩ := H hfin k hk ε he
  refine ⟨C,hC,fun q hq => ?_⟩
  have hh := h k k (max_self _) q q hq dvd_rfl
  rw [mixedMoment_self, mixedDiagonal_self, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

theorem ordinary_pure_of_mixed (hfin : Module.finrank ℚ K = 2) (H : Theorem12StdStatement K)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val →
      ‖(∑ χ ∈ nonPrincipalCharsStd K q.val q.property, LK K (pinnedWStd K q.val χ) ^ k) -
        (rayClassNumberStd K q.val : ℂ)‖ ≤ C * mixedError k ε (Ideal.absNorm q.val) := by
  obtain ⟨C,hC,h⟩ := H hfin k hk ε he
  refine ⟨C,hC,fun q hq => ?_⟩
  simpa only [mixedMoment_pure, mixedDiagonal_zero_right, Complex.ofReal_one, mul_one] using
    h k 0 (max_eq_left (Nat.zero_le _)) q q hq dvd_rfl

end RayClassHeckeMoment
