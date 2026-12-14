import RayClassHeckeMoment.InducedTail
import RayClassHeckeMoment.WeightedMean
import RayClassHeckeMoment.MixedError

open NumberField Real
open scoped ComplexConjugate
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]

private theorem small_induced_bound (hfin : Module.finrank ℚ K = 2) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ q d : IntegralIdealNZ K, 3 ≤ Ideal.absNorm q.val → d.val ∣ q.val →
      (Ideal.absNorm d.val : ℝ) < 8 * gapB K → ∀ ψ ∈ nonPrincipalCharsStd K d.val d.property,
        ‖LK K (inducedWeight K q.val d.val ψ)‖ ≤ A * log (Ideal.absNorm q.val : ℝ) := by
  classical
  let S := shortSet K ⌊8 * gapB K⌋₊
  let g (d : IntegralIdealNZ K) := ∑ ψ ∈ nonPrincipalCharsStd K d.val d.property,
    ‖LK K (pinnedWStd K d.val ψ)‖
  have hg (d) : 0 ≤ g d := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let M := ∑ d ∈ S, g d
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => hg _
  obtain ⟨C,hC,hH⟩ := exists_Hq_log_bound K
  refine ⟨1 + 2*C*M, le_add_of_nonneg_right (by positivity), ?_⟩
  intro q d hq hdq hd ψ hψ
  have hs : d ∈ S := (mem_shortSet K _ _).mpr (Nat.le_floor hd.le)
  have hL : ‖LK K (pinnedWStd K d.val ψ)‖ ≤ M :=
    (Finset.single_le_sum (f := fun χ => ‖LK K (pinnedWStd K d.val χ)‖) (fun _ _ => norm_nonneg _) hψ).trans
      (Finset.single_le_sum (f := g) (fun _ _ => hg _) hs)
  have hw := norm_pinnedWStd_le_one K d.val (finite_rayClassGroupStd_of_ne_bot K _ d.property) ψ
  have hlog := mixed_log_gt_one (show 3 ≤ (Ideal.absNorm q.val : ℝ) by exact_mod_cast hq)
  rw [LK_inducedWeight K hfin q.val d.val hdq q.property ψ ((mem_nonPrincipalCharsStd K _ d.property).mp hψ)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ (extraPrimes K q.val d.val).powerset, 1 / (Ideal.absNorm (sieveIdeal K s) : ℝ) * M := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
      exact mul_le_mul (div_le_div_of_nonneg_right (hw _) (Nat.cast_nonneg _)) hL (norm_nonneg _) (by positivity)
    _ ≤ C * (log (Ideal.absNorm q.val : ℝ) + 1) * M := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((sieveIdeal_mass K q d).trans (hH _ (by omega))) hM
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC.le hM) (sub_nonneg.mpr hlog.le)]

/-- 论文第 503–512 行，适用于所有有界的除模，包括单位理想。 -/
theorem mixed_small (hfin : Module.finrank ℚ K = 2) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ, u ≤ m → v ≤ m → ∀ q d : IntegralIdealNZ K,
      3 ≤ Ideal.absNorm q.val → d.val ∣ q.val → (Ideal.absNorm d.val : ℝ) < 8*gapB K →
      ‖mixedMoment K u v q d - (rayClassNumberStd K d.val : ℂ) * (mixedDiagonal K u v q.val : ℂ)‖ ≤
        C * mixedError m ε (Ideal.absNorm q.val : ℝ) := by
  obtain ⟨A,hA,hL⟩ := small_induced_bound K hfin
  obtain ⟨B,hB,hE⟩ := mixedError_absorb m (2*m) he
  let H := (classNumber K : ℝ) * (8 * gapB K)
  have hg := gapB_pos K
  have hH : 0 ≤ H := by unfold H; positivity
  let M := ∑' a : IntegralIdealNZ K, divisorK K m a.val ^ 2 / (Ideal.absNorm a.val : ℝ)^2
  have hM : 0 ≤ M := tsum_nonneg fun _ => by positivity
  have hA0 := zero_lt_one.trans_le hA
  refine ⟨1 + (H * A^(2*m) * B + H * M), by positivity, ?_⟩
  intro u v hu hv q d hq hdq hd
  let Q := (Ideal.absNorm q.val : ℝ)
  have hQ : 3 ≤ Q := by unfold Q; exact_mod_cast hq
  have hl := (mixed_log_gt_one hQ).le
  have hpow : log Q ^ (2*m) ≤ B * mixedError m ε Q :=
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hl) _)
      (mixedError_ge_one hm (half_pos he).le hQ)).trans (hE Q hQ)
  have hclass : (rayClassNumberStd K d.val : ℝ) ≤ H :=
    (rayClassNumberStd_le K hfin d.val d.property).trans (mul_le_mul_of_nonneg_left hd.le (by positivity))
  have hsum : ‖mixedMoment K u v q d‖ ≤ H * A^(2*m) * B * mixedError m ε Q := by
    unfold mixedMoment
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ψ ∈ nonPrincipalCharsStd K d.val d.property, (A * log Q)^(2*m) := by
        refine Finset.sum_le_sum fun ψ hψ => ?_
        rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hL q d hq hdq hd ψ hψ) _).trans
          (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hA hl) (by omega))
      _ ≤ H * (A^(2*m) * (B * mixedError m ε Q)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
        exact mul_le_mul ((Nat.cast_le.mpr (nonPrincipal_card_le K d)).trans hclass)
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (mul_nonneg (by positivity)
            (pow_nonneg (zero_le_one.trans hl) _)) hH
      _ = _ := by ring
  have he1 := mixedError_ge_one hm he.le hQ
  have hmain : ‖(rayClassNumberStd K d.val : ℂ) * (mixedDiagonal K u v q.val : ℂ)‖ ≤ H*M := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mixedDiagonal_nonneg K u v q.val)]
    exact mul_le_mul hclass (mixedDiagonal_le K hu hv _) (mixedDiagonal_nonneg K u v _) hH
  refine (norm_sub_le _ _).trans ((add_le_add hsum (hmain.trans
    (le_mul_of_one_le_right (mul_nonneg hH hM) he1))).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans he1)

end RayClassHeckeMoment
