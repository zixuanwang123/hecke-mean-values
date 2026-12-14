import RayClassHeckeMoment.MixedSmall
import RayClassHeckeMoment.MixedDiagonalTail

open NumberField
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

/-- 大模情形的截断对角主项与混合矩之差。 -/
def MixedLargeStatement : Prop :=
  ∀ [IsTotallyComplex K], Module.finrank ℚ K = 2 → ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ, u ≤ m → v ≤ m → ∀ q d : IntegralIdealNZ K,
      3 ≤ Ideal.absNorm q.val → d.val ∣ q.val → 8 * gapB K ≤ (Ideal.absNorm d.val : ℝ) →
      ‖mixedMoment K u v q d - (rayClassNumberStd K d.val : ℂ) *
        ((∑ a ∈ shortCoprime K q.val (gapX K d.val), mixedTerm K u v (forgetCoprime K q.val a) : ℝ) : ℂ)‖ ≤
        C * mixedError m ε (Ideal.absNorm q.val : ℝ)

/-- 小模直接应用已有估计，大模将截断对角和补全。 -/
theorem theorem_1_2_of_large (H : MixedLargeStatement K) : Theorem12StdStatement K := by
  intro inst hfin m hm ε he
  obtain ⟨A,hA,hlarge⟩ := H hfin m hm ε he
  obtain ⟨B,hB,htail⟩ := mixed_diagonal_tail K hfin m hm ε he
  obtain ⟨C,hC,hsmall⟩ := mixed_small K hfin m hm ε he
  refine ⟨A+B+C, by positivity, ?_⟩
  intro u v huv q d hq hdq
  obtain ⟨hu,hv⟩ := max_le_iff.mp huv.le
  have hE := (mixedError_pos m ε (Ideal.absNorm q.val : ℝ)).le
  rcases lt_or_ge (Ideal.absNorm d.val : ℝ) (8 * gapB K) with hd | hd
  · exact (hsmall u v hu hv q d hq hdq hd).trans (mul_le_mul_of_nonneg_right (by linarith) hE)
  let S := ∑ a ∈ shortCoprime K q.val (gapX K d.val), mixedTerm K u v (forgetCoprime K q.val a)
  have hdiff : ‖(rayClassNumberStd K d.val : ℂ) * (S : ℂ) -
      (rayClassNumberStd K d.val : ℂ) * (mixedDiagonal K u v q.val : ℂ)‖ ≤
      B * mixedError m ε (Ideal.absNorm q.val : ℝ) := by
    rw [← mul_sub, norm_mul, Complex.norm_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm]
    exact htail u v hu hv q d hq hdq
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((rayClassNumberStd K d.val : ℂ) * (S : ℂ)) _).trans ?_
  refine (add_le_add (hlarge u v hu hv q d hq hdq hd) hdiff).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hE

end RayClassHeckeMoment
