import RayClassHeckeMoment.PrimitiveMoments
import RayClassHeckeMoment.IdealMoebius
open NumberField
open scoped Classical ComplexConjugate
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

def JK (q : IntegralIdealNZ K) : ℤ := primitiveJ K q (muRatio K q.val)

theorem muRatio_cancellation (q : IntegralIdealNZ K) : rayCancellation K q (muRatio K q.val) := by
  intro f hf
  refine Eq.trans ?_ (sum_muRatio_filter_dvd K q.val f q.property hf)
  refine Finset.sum_bij (fun d _ => d.val) (fun d hd => Finset.mem_preimage.mp hd)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  intro d hd
  have hdq := (mem_idealDivisors K q.property).mp hd
  have h0 : d ≠ 0 := fun h => q.property (zero_dvd_iff.mp (h ▸ hdq))
  exact ⟨⟨d,h0⟩,Finset.mem_preimage.mpr hd,rfl⟩

theorem JK_eq_card (q : IntegralIdealNZ K) (hq : 3 ≤ Ideal.absNorm q.val) :
    JK K q = ((primitiveCharsStd K q).card : ℤ) :=
  primitiveJ_card K q hq _ (muRatio_cancellation K q)

theorem primitive_moebius (u v : ℕ) (q : IntegralIdealNZ K) (hq : 3 ≤ Ideal.absNorm q.val) :
    primitiveMixed K u v q = ∑ d ∈ nzDivisors K q, (muRatio K q.val d.val : ℂ) * mixedMoment K u v q d :=
  primitive_inversion K u v q hq _ (muRatio_cancellation K q)

variable [IsTotallyComplex K]

theorem primitive_mixed_std (hfin : Module.finrank ℚ K = 2) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ, max u v = m → ∀ q : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val →
      ‖primitiveMixed K u v q - (JK K q : ℂ) * (mixedDiagonal K u v q.val : ℂ)‖ ≤
        C * primitiveError m ε (Ideal.absNorm q.val) := by
  obtain ⟨C,hC,h⟩ := primitive_weighted K hfin m hm ε he
  exact ⟨C,hC,fun u v hmax q hq => h u v hmax q hq _ (abs_muRatio_le_one K q.val) (muRatio_cancellation K q)⟩

/-- 论文推论 (3)。 -/
theorem primitive_even_std (hfin : Module.finrank ℚ K = 2) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val →
      |(∑ χ ∈ primitiveCharsStd K q, ‖LK K (pinnedWStd K q.val χ)‖^(2*k)) -
        (JK K q : ℝ) * diagonalK K k q.val| ≤ C * primitiveError k ε (Ideal.absNorm q.val) := by
  obtain ⟨C,hC,h⟩ := primitive_mixed_std K hfin k hk ε he
  refine ⟨C,hC,fun q hq => ?_⟩
  have hh := h k k (max_self _) q hq
  rw [primitiveMixed_even, mixedDiagonal_self, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

/-- 论文推论 (4)。 -/
theorem primitive_pure_std (hfin : Module.finrank ℚ K = 2) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val →
      ‖(∑ χ ∈ primitiveCharsStd K q, LK K (pinnedWStd K q.val χ)^k) - (JK K q : ℂ)‖ ≤
        C * primitiveError k ε (Ideal.absNorm q.val) := by
  obtain ⟨C,hC,h⟩ := primitive_mixed_std K hfin k hk ε he
  refine ⟨C,hC,fun q hq => ?_⟩
  simpa only [primitiveMixed, pow_zero, mul_one, mixedDiagonal_zero_right, Complex.ofReal_one] using
    h k 0 (max_eq_left (Nat.zero_le _)) q hq

end RayClassHeckeMoment
