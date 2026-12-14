import RayClassHeckeMoment.Theorem12
import RayClassHeckeMoment.SharpDivisor

open NumberField Real
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

/-- 非零模理想的全部除理想，保留非零证明以便直接用于混合矩。 -/
def nzDivisors (q : IntegralIdealNZ K) : Finset (IntegralIdealNZ K) :=
  (idealDivisors K q.val).preimage Subtype.val Subtype.val_injective.injOn

@[simp] theorem mem_nzDivisors (q d : IntegralIdealNZ K) :
    d ∈ nzDivisors K q ↔ d.val ∣ q.val := by
  rw [nzDivisors, Finset.mem_preimage, mem_idealDivisors K q.property]

theorem card_nzDivisors (q : IntegralIdealNZ K) :
    ((nzDivisors K q).card : ℝ) = divisorK K 2 q.val := by
  have hc : (nzDivisors K q).card = (idealDivisors K q.val).card := by
    refine Finset.card_bij (fun a _ => a.val) (fun a ha => Finset.mem_preimage.mp ha)
      (fun _ _ _ _ h => Subtype.ext h) ?_
    intro a ha
    have hd := (mem_idealDivisors K q.property).mp ha
    have h0 : a ≠ 0 := fun h => q.property (zero_dvd_iff.mp (h ▸ hd))
    exact ⟨⟨a,h0⟩, Finset.mem_preimage.mpr ha, rfl⟩
  rw [hc]
  simpa using divisorK_convolution K 1 q.val q.property

/-- 原特征推论中对除模求和付出的指数为 log 2。 -/
def primitiveError (m : ℕ) (ε Q : ℝ) : ℝ :=
  exp ((2 * log (m:ℝ) + log 2 + ε) * log Q / log (log Q))

private theorem card_nzDivisors_bound (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val →
      ((nzDivisors K q).card : ℝ) ≤ B * exp ((log 2 + ε) * log (Ideal.absNorm q.val) /
        log (log (Ideal.absNorm q.val))) := by
  obtain ⟨A,hA,hs⟩ := divisorK_sharp K 2 ε (by norm_num) he
  obtain ⟨D,hD,hr⟩ := divisorK_bound K 2 1 (by norm_num) one_pos
  refine ⟨max A (D * exp (exp 1)), hA.trans_le (le_max_left _ _), fun q hq => ?_⟩
  rw [card_nzDivisors]
  by_cases h : exp (exp 1) ≤ (Ideal.absNorm q.val : ℝ)
  · exact (hs _ q.property h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  have hl := mixed_log_gt_one (show 3 ≤ (Ideal.absNorm q.val : ℝ) by exact_mod_cast hq)
  have hl' := zero_lt_one.trans hl
  have hll := log_pos hl
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have hrough := hr q.val q.property
  rw [rpow_one] at hrough
  exact (hrough.trans (mul_le_mul_of_nonneg_left (le_of_not_ge h) hD.le)).trans
    ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))))

/-- 论文第 688–703 行。常数与权重的选择无关，允许按 q 选择 Möbius 权。 -/
theorem weighted_mixed_error [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ, max u v = m → ∀ q : IntegralIdealNZ K,
      3 ≤ Ideal.absNorm q.val → ∀ w : Ideal (𝓞 K) → ℤ, (∀ d, |w d| ≤ 1) →
      ‖(∑ d ∈ nzDivisors K q, (w d.val : ℂ) * mixedMoment K u v q d) -
        (∑ d ∈ nzDivisors K q, (w d.val : ℂ) * (rayClassNumberStd K d.val : ℂ)) *
          (mixedDiagonal K u v q.val : ℂ)‖ ≤ C * primitiveError m ε (Ideal.absNorm q.val) := by
  obtain ⟨A,hA,h⟩ := theorem_1_2_std K hfin m hm (ε/2) (half_pos he)
  obtain ⟨B,hB,hcard⟩ := card_nzDivisors_bound K (ε/2) (half_pos he)
  refine ⟨B*A, by positivity, fun u v huv q hq w hw => ?_⟩
  let Q := (Ideal.absNorm q.val : ℝ)
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ nzDivisors K q, A * mixedError m (ε/2) Q := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hw' : ‖(w d.val : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast hw d.val
      rw [mul_assoc, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans
        (h u v huv q d hq ((mem_nzDivisors K q d).mp hd))
    _ ≤ B * exp ((log 2 + ε/2) * log Q / log (log Q)) * (A * mixedError m (ε/2) Q) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard q hq) (mul_nonneg hA.le (mixedError_pos _ _ _).le)
    _ = B*A * primitiveError m ε Q := by
      rw [mixedError, mul_mul_mul_comm, ← exp_add, primitiveError]
      congr 2
      ring

end RayClassHeckeMoment
