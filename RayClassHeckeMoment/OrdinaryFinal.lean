/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RayClassHeckeMoment.OrdinaryMoments
import RayClassHeckeMoment.FourthDiagonal

/-!
# 普通特征四次矩的显式推论

论文第 707–736 行。以 `Theorem12StdStatement K`（定理 1.2）为前提，取 `k = 2`：
`OrdinaryMoments.ordinary_even_of_mixed` 把四次矩写成
`h_𝔮 · diagonalK K 2 𝔮 + O(mixedError 2 ε Q)`；再用 `FourthDiagonal` 的
`diagonalK_two_eq_zeta_ratio` 把 `diagonalK K 2 𝔮` 换成
`ζ_K(2)^4/ζ_K(4) · ∏_{𝔭|𝔮}(1−x_𝔭)^3/(1+x_𝔭)`，其中 `x_𝔭 = (N𝔭)^{-2}`。
-/

open NumberField
open scoped ComplexConjugate
noncomputable section

namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- **普通特征四次矩的显式推论**（论文第 707–736 行）：以定理 1.2 为前提，
把 `diagonalK K 2 q` 展开成论文的 `ζ_K(2)^4/ζ_K(4)` 常数形式。 -/
theorem fourth_of_mixed [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (H : Theorem12StdStatement K) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val →
      |(∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
          ‖LK K (pinnedWStd K q.val χ)‖ ^ 4) -
        (rayClassNumberStd K q.val : ℝ) *
          ((NumberField.dedekindZeta K 2).re ^ 4 / (NumberField.dedekindZeta K 4).re *
            ∏ p ∈ primeDivs K q.val,
              ((1 - ((Ideal.absNorm p : ℝ) ^ 2)⁻¹) ^ 3 /
                (1 + ((Ideal.absNorm p : ℝ) ^ 2)⁻¹)))| ≤
        C * mixedError 2 ε (Ideal.absNorm q.val : ℝ) := by
  obtain ⟨C, hC, h⟩ := ordinary_even_of_mixed K hfin H 2 (by norm_num) ε he
  refine ⟨C, hC, fun q hq => ?_⟩
  have hq' := h q hq
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at hq'
  rw [diagonalK_two_eq_zeta_ratio K q.val q.property] at hq'
  simpa using hq'

end RayClassHeckeMoment
