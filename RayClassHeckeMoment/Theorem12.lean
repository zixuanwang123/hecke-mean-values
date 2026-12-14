import RayClassHeckeMoment.MixedAssembly
import RayClassHeckeMoment.MixedCoeff
import RayClassHeckeMoment.MixedLargeCoeff
import RayClassHeckeMoment.MixedShort
import RayClassHeckeMoment.OrdinaryFinal
open NumberField
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

private theorem class_product_bridge (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    (b c : CoprimeIdealNZ K q.val) :
    classOfIdealStd K d.val (b.val * c.val) = some (coprimeClass K d.val (toCoprimeD K q d hdq b) *
      coprimeClass K d.val (toCoprimeD K q d hdq c)) := by
  have valD (a : CoprimeIdealNZ K q.val) : (toCoprimeD K q d hdq a).val = a.val :=
    congrArg (fun t : CoprimeIdealNZ K d.val => t.val) (toCoprimeD.eq_def K q d hdq a)
  have e (a b : CoprimeIdealNZ K d.val) : classOfIdealStd K d.val (a.val * b.val) =
      some (coprimeClass K d.val a * coprimeClass K d.val b) := by
    rw [coprimeClass_mul]
    exact classOfIdealStd_coprimeClass K d.val (mulCoprime K d.val a b)
  have h := e (toCoprimeD K q d hdq b) (toCoprimeD K q d hdq c)
  rw [valD, valD] at h
  exact h

theorem mixed_large_proof : MixedLargeStatement K := by
  intro inst hfin m hm ε he
  have hc := mixedCrossInput_of_bound K m (fun q d hdq _ =>
    mixedShort_conv_bound K q d hdq (class_product_bridge K q d hdq))
  obtain ⟨R,hR,hr⟩ := mixed_large_coeff K hfin m hm ε he hc (mixedShortP_transform K)
  obtain ⟨C,hC,hc'⟩ := mixed_arithmetic m hm ε he R hR
  refine ⟨C,hC,?_⟩
  intro u v hu hv q d hq hdq hd
  letI : Finite (rayClassGroupStd K d.val) := finite_rayClassGroupStd_of_ne_bot K _ d.property
  letI : Fintype (rayClassGroupStd K d.val) := Fintype.ofFinite _
  obtain ⟨a,E,hE,hL,ha,hA,hstep,herr⟩ := hr q d hdq hq hd
  have hQ : 3 ≤ (Ideal.absNorm q.val : ℝ) := by exact_mod_cast hq
  have h := mixed_std_estimate K q d a (mixedShortA K q d hdq) m u v hu hv
    (one_le_mul_of_one_le_of_one_le hR (mixed_log_gt_one hQ).le) hE hL ha
    (mixedShort_zero K q d hdq (gapX_pos K hd)) hA hstep
  rw [mixedShort_inner K q d hdq hfin u v] at h
  exact h.trans (hc' _ hQ _ E (Nat.cast_nonneg _) herr)

theorem theorem_1_2_complete_statement : Theorem12StdStatement K :=
  theorem_1_2_of_large K (mixed_large_proof K)

theorem theorem_1_2_std [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ, max u v = m → ∀ q d : IntegralIdealNZ K,
      3 ≤ Ideal.absNorm q.val → d.val ∣ q.val →
      ‖mixedMoment K u v q d - (rayClassNumberStd K d.val : ℂ) * (mixedDiagonal K u v q.val : ℂ)‖ ≤
        C * mixedError m ε (Ideal.absNorm q.val : ℝ) :=
  theorem_1_2_complete_statement K hfin m hm ε he

variable [IsTotallyComplex K]

theorem ordinary_even_std (hfin : Module.finrank ℚ K = 2) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val →
      |(∑ χ ∈ nonPrincipalCharsStd K q.val q.property, ‖LK K (pinnedWStd K q.val χ)‖ ^ (2*k)) -
        (rayClassNumberStd K q.val : ℝ) * diagonalK K k q.val| ≤ C * mixedError k ε (Ideal.absNorm q.val) :=
  ordinary_even_of_mixed K hfin (theorem_1_2_complete_statement K) k hk ε he

theorem ordinary_pure_std (hfin : Module.finrank ℚ K = 2) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val →
      ‖(∑ χ ∈ nonPrincipalCharsStd K q.val q.property, LK K (pinnedWStd K q.val χ) ^ k) -
        (rayClassNumberStd K q.val : ℂ)‖ ≤ C * mixedError k ε (Ideal.absNorm q.val) :=
  ordinary_pure_of_mixed K hfin (theorem_1_2_complete_statement K) k hk ε he

theorem ordinary_fourth_std (hfin : Module.finrank ℚ K = 2) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val →
      |(∑ χ ∈ nonPrincipalCharsStd K q.val q.property, ‖LK K (pinnedWStd K q.val χ)‖ ^ 4) -
        (rayClassNumberStd K q.val : ℝ) *
          ((dedekindZeta K 2).re ^ 4 / (dedekindZeta K 4).re *
            ∏ p ∈ primeDivs K q.val, ((1 - ((Ideal.absNorm p : ℝ) ^ 2)⁻¹) ^ 3 /
              (1 + ((Ideal.absNorm p : ℝ) ^ 2)⁻¹)))| ≤ C * mixedError 2 ε (Ideal.absNorm q.val) :=
  fourth_of_mixed K hfin (theorem_1_2_complete_statement K) ε he

end RayClassHeckeMoment
