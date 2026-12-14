import RayClassHeckeMoment.InducedSum
import RayClassHeckeMoment.PrimitiveCharacter
open NumberField
open scoped Classical ComplexConjugate
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

/-- 导子恰为当前模的全部特征。单位模时包含主特征。 -/
def primitiveCharsStd (q : IntegralIdealNZ K) : Finset (RayCharStd K q.val) :=
  (insert 1 (nonPrincipalCharsStd K q.val q.property)).filter (RayPrimitive K q.val)

@[simp] theorem mem_primitiveCharsStd (q : IntegralIdealNZ K) (χ : RayCharStd K q.val) :
    χ ∈ primitiveCharsStd K q ↔ RayPrimitive K q.val χ := by
  simp only [primitiveCharsStd, Finset.mem_filter, Finset.mem_insert, mem_nonPrincipalCharsStd]
  tauto

/-- 权重在每个特征的可诱导模上求和，得到原特征的指示函数。 -/
theorem ray_filter_inversion {R : Type*} [CommRing R] (q : IntegralIdealNZ K)
    (w : Ideal (𝓞 K) → ℤ) (F : RayCharStd K q.val → R)
    (hw : ∀ χ : RayCharStd K q.val,
      (∑ d ∈ nzDivisors K q, if RayFactors K q.val χ d.val then w d.val else 0) =
        if RayPrimitive K q.val χ then 1 else 0) :
    (∑ d ∈ nzDivisors K q, (w d.val : R) *
      ∑ χ ∈ (nonPrincipalCharsStd K q.val q.property).filter (fun χ => RayFactors K q.val χ d.val), F χ) =
      ∑ χ ∈ (nonPrincipalCharsStd K q.val q.property).filter (RayPrimitive K q.val), F χ := by
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  have e := congrArg (fun z : ℤ => (z : R) * F χ) (hw χ)
  simpa only [Int.cast_sum, apply_ite (fun z : ℤ => (z : R)), Int.cast_one, Int.cast_zero,
    Finset.sum_mul, ite_mul, mul_ite, one_mul, zero_mul, mul_zero] using e

theorem primitive_filter_eq (q : IntegralIdealNZ K) (h : ¬ RayPrimitive K q.val 1) :
    (nonPrincipalCharsStd K q.val q.property).filter (RayPrimitive K q.val) = primitiveCharsStd K q := by
  ext χ
  rw [Finset.mem_filter, mem_nonPrincipalCharsStd, mem_primitiveCharsStd]
  exact ⟨And.right, fun hp => ⟨fun e => h (e ▸ hp),hp⟩⟩

def primitiveJ (q : IntegralIdealNZ K) (w : Ideal (𝓞 K) → ℤ) : ℤ :=
  ∑ d ∈ nzDivisors K q, w d.val * (rayClassNumberStd K d.val : ℤ)

def rayCancellation (q : IntegralIdealNZ K) (w : Ideal (𝓞 K) → ℤ) : Prop :=
  ∀ f : Ideal (𝓞 K), f ∣ q.val → (∑ d ∈ nzDivisors K q, if f ∣ d.val then w d.val else 0) =
    if f = q.val then 1 else 0

theorem ray_indicator (q : IntegralIdealNZ K) (w : Ideal (𝓞 K) → ℤ) (hc : rayCancellation K q w)
    (χ : RayCharStd K q.val) :
    (∑ d ∈ nzDivisors K q, if RayFactors K q.val χ d.val then w d.val else 0) =
      if RayPrimitive K q.val χ then 1 else 0 := by
  refine Eq.trans ?_ (hc _ (conductor_dvd_level K q.val q.property χ))
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [rayFactors_iff_dvd K q.val q.property χ ((mem_nzDivisors K q d).mp hd)]

theorem principal_not_primitive (q : IntegralIdealNZ K) (hq : 3 ≤ Ideal.absNorm q.val) :
    ¬ RayPrimitive K q.val 1 := by
  unfold RayPrimitive
  rw [rayConductor_one K q.val q.property]
  intro h
  rw [← h, map_one] at hq
  omega

theorem primitiveJ_card (q : IntegralIdealNZ K) (hq : 3 ≤ Ideal.absNorm q.val)
    (w : Ideal (𝓞 K) → ℤ) (hc : rayCancellation K q w) :
    primitiveJ K q w = ((primitiveCharsStd K q).card : ℤ) := by
  have hn := principal_not_primitive K q hq
  have hw := ray_indicator K q w hc
  have ht := ray_filter_inversion K q w (fun _ => (1:ℤ)) hw
  rw [primitive_filter_eq K q hn] at ht
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Int.cast_id] at ht
  have hzero : ∑ d ∈ nzDivisors K q, w d.val = 0 := by
    have h := hw 1
    have hall (d : IntegralIdealNZ K) (hd : d ∈ nzDivisors K q) : RayFactors K q.val 1 d.val :=
      ⟨(mem_nzDivisors K q d).mp hd,1,by ext; simp [induceStd]⟩
    rw [if_neg hn] at h
    exact (Finset.sum_congr rfl fun d hd => (if_pos (hall d hd)).symm).trans h
  unfold primitiveJ
  rw [← ht]
  refine Eq.trans ?_ (congrArg (fun z : ℤ => z + _) hzero |>.trans (zero_add _))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [rayClassNumberStd_eq_factor_card K q d ((mem_nzDivisors K q d).mp hd), mul_add, mul_one]

def primitiveMixed (u v : ℕ) (q : IntegralIdealNZ K) : ℂ :=
  ∑ χ ∈ primitiveCharsStd K q, LK K (pinnedWStd K q.val χ)^u * conj (LK K (pinnedWStd K q.val χ))^v

theorem primitive_inversion (u v : ℕ) (q : IntegralIdealNZ K) (hq : 3 ≤ Ideal.absNorm q.val)
    (w : Ideal (𝓞 K) → ℤ) (hc : rayCancellation K q w) :
    primitiveMixed K u v q = ∑ d ∈ nzDivisors K q, (w d.val : ℂ) * mixedMoment K u v q d := by
  unfold primitiveMixed
  rw [← primitive_filter_eq K q (principal_not_primitive K q hq),
    ← ray_filter_inversion K q w _ (ray_indicator K q w hc)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mixedMoment_eq_factor_sum K u v q d ((mem_nzDivisors K q d).mp hd)]

theorem primitive_weighted [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ, max u v = m → ∀ q : IntegralIdealNZ K,
      3 ≤ Ideal.absNorm q.val → ∀ w : Ideal (𝓞 K) → ℤ, (∀ d, |w d| ≤ 1) → rayCancellation K q w →
      ‖primitiveMixed K u v q - (primitiveJ K q w : ℂ) * (mixedDiagonal K u v q.val : ℂ)‖ ≤
        C * primitiveError m ε (Ideal.absNorm q.val) := by
  obtain ⟨C,hC,h⟩ := weighted_mixed_error K hfin m hm ε he
  refine ⟨C,hC,fun u v huv q hq w hw hc => ?_⟩
  rw [primitive_inversion K u v q hq w hc]
  simpa only [primitiveJ, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h u v huv q hq w hw

theorem primitiveMixed_even (k : ℕ) (q : IntegralIdealNZ K) :
    primitiveMixed K k k q = ((∑ χ ∈ primitiveCharsStd K q,
      ‖LK K (pinnedWStd K q.val χ)‖ ^ (2*k) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  unfold primitiveMixed
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
  simp only [Complex.ofReal_pow]

end RayClassHeckeMoment
