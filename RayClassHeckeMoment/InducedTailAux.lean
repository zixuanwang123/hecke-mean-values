import RayClassHeckeMoment.InducedEuler
import RayClassHeckeMoment.MixedFourier

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical

private theorem ft_compact_limit {G : Type*} [CommGroup G] [Fintype G]
    (f : ℕ → G → ℂ) (L : (G →* ℂˣ) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ n x, ‖f n x‖ ≤ B)
    (hl : ∀ χ : G →* ℂˣ, χ ≠ 1 → Tendsto (fun n => mixedFT (f n) χ) atTop (𝓝 (L χ))) :
    ∃ b : G → ℂ, (∀ χ : G →* ℂˣ, χ ≠ 1 → L χ = mixedFT b χ) ∧ ∀ x, ‖b x‖ ≤ B := by
  have hmem (n : ℕ) : f n ∈ Metric.closedBall (0 : G → ℂ) B := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB]
    exact hf n
  obtain ⟨b,hb,φ,hφ,ht⟩ := (isCompact_closedBall (0 : G → ℂ) B).tendsto_subseq hmem
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB] at hb
  refine ⟨b, fun χ hχ => ?_, hb⟩
  apply tendsto_nhds_unique ((hl χ hχ).comp hφ.tendsto_atTop)
  exact tendsto_finsetSum _ fun x _ => ((tendsto_pi_nhds.mp ht) x).mul_const (χ x : ℂ)

variable (K : Type*) [Field K] [NumberField K]

private theorem tail_ft_finite (d : IntegralIdealNZ K) [Fintype (rayClassGroupStd K d.val)]
    (N T : ℕ) (m : ℝ) (ψ : RayCharStd K d.val) (hψ : ψ ≠ 1) :
    mixedFT (fun x => ((uStd K d.val N x - uStd K d.val T x - m : ℝ) : ℂ)) ψ =
      Pchi K (pinnedWStd K d.val ψ) N - Pchi K (pinnedWStd K d.val ψ) T := by
  have hu : classesStd K d.val d.property = Finset.univ :=
    Finset.eq_univ_of_forall (mem_classesStd K d.val d.property)
  rw [Pchi_eq_sum_uStd K d.val d.property, Pchi_eq_sum_uStd K d.val d.property, hu]
  unfold mixedFT
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, sum_char_eq_zero_of_ne_one ψ hψ, mul_zero, sub_zero]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

variable [IsTotallyComplex K]

omit [IsTotallyComplex K] in
private theorem tail_mainCoeff_le (d : IntegralIdealNZ K) [Fintype (rayClassGroupStd K d.val)] :
    |moduleEMainCoeff (K := K) d.val| ≤ lambdaK K := by
  have hp : (1 : ℝ) ≤ rayClassNumberStd K d.val := by
    exact_mod_cast (Nat.card_pos (α := rayClassGroupStd K d.val))
  have hD := absNorm_pos_real K d.property
  have hl := (lambdaK_pos K).le
  have hc : (eulerPhi K d.val : ℝ) ≤ (Ideal.absNorm d.val : ℝ) := by
    exact_mod_cast eulerPhi_le_absNorm K d.val d.property
  unfold moduleEMainCoeff
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (hc.trans (le_mul_of_one_le_left hD.le hp)) hl

/-- 对任意不小于 gapX 的截断点，非主特征尾项有统一有界的逐类 Fourier 系数。 -/
theorem ordinary_tail_fourier (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : IntegralIdealNZ K) [Fintype (rayClassGroupStd K d.val)],
      8 * gapB K ≤ (Ideal.absNorm d.val : ℝ) → ∀ T : ℕ, gapX K d.val ≤ T →
      ∃ b : rayClassGroupStd K d.val → ℂ, (∀ ψ : RayCharStd K d.val, ψ ≠ 1 →
        LK K (pinnedWStd K d.val ψ) - Pchi K (pinnedWStd K d.val ψ) T = mixedFT b ψ) ∧
        ∀ x, ‖b x‖ ≤ C / (Ideal.absNorm d.val : ℝ) := by
  obtain ⟨K₀, hK₀, hcount⟩ := classCountStd_bound_uniform K hfin
  let A := (K₀ + lambdaK K) * (256 * gapB K)
  have hA : 0 < A := mul_pos (add_pos_of_nonneg_of_pos hK₀ (lambdaK_pos K))
    (mul_pos (by norm_num) (gapB_pos K))
  refine ⟨2*A, by positivity, ?_⟩
  intro d inst hD T hT
  let X := gapX K d.val
  let m := fun n : ℕ => moduleEMainCoeff (K := K) d.val * Real.log ((n : ℝ) / X)
  let e := fun (n : ℕ) (x : rayClassGroupStd K d.val) => uStd K d.val n x - uStd K d.val X x - m n
  have he (n : ℕ) (hn : X ≤ n) (x : rayClassGroupStd K d.val) :
      |e n x| ≤ A / (Ideal.absNorm d.val : ℝ) := by
    refine (uStd_abel_error_uniform K hfin d.val d.property hD K₀ hK₀
      (hcount d.val d.property) hn x).trans ?_
    unfold A
    rw [mul_div_assoc (K₀ + lambdaK K)]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (tail_mainCoeff_le K d))
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) (gapB_pos K).le) (Nat.cast_nonneg _))
  let f := fun (n : ℕ) (x : rayClassGroupStd K d.val) =>
    ((uStd K d.val (n+T) x - uStd K d.val T x - (m (n+T) - m T) : ℝ) : ℂ)
  refine ft_compact_limit f (fun ψ => LK K (pinnedWStd K d.val ψ) - Pchi K (pinnedWStd K d.val ψ) T)
    _ (by positivity) ?_ ?_
  · intro n x
    have hn : X ≤ n+T := hT.trans (Nat.le_add_left _ _)
    have hx : f n x = ((e (n+T) x - e T x : ℝ) : ℂ) := by
      unfold f e
      congr 1
      ring
    rw [hx, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ((add_le_add (he _ hn x) (he T hT x)).trans ?_)
    exact le_of_eq (by ring)
  · intro ψ hψ
    have ht : Tendsto (fun n : ℕ => n+T) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n T) tendsto_id
    have h := (tendsto_pchi_sub_pchi K hfin d.val d.property hψ T).comp ht
    exact h.congr' (Eventually.of_forall fun n => (tail_ft_finite K d (n+T) T _ ψ hψ).symm)

end RayClassHeckeMoment
