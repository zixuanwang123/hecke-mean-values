import RayClassHeckeMoment.MomentIncrement
import RayClassHeckeMoment.LongPartial
import RayClassHeckeMoment.AbelTransfer
import RayClassHeckeMoment.IntervalTail

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]

theorem longLimit_uniform (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : IntegralIdealNZ K in modulusLimit K, ∀ σ : ℝ, 1 ≤ σ →
      ∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
        ‖momentL K σ q χ - momentP K σ q χ (gapX K q.val)‖ ^ 2 ≤ C := by
  obtain ⟨C,hC,H⟩ := longPartial_uniform K hfin
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with q hq
  intro σ hσ
  let X := gapX K q.val
  let s := nonPrincipalCharsStd K q.val q.property
  let A := fun (n : ℕ) (χ : RayCharStd K q.val) => Pchi K (pinnedWStd K q.val χ) n -
    Pchi K (pinnedWStd K q.val χ) X
  have ht : Tendsto (fun n : ℕ => ∑ χ ∈ s, ‖momentP K σ q χ n - momentP K σ q χ X‖ ^ 2)
      atTop (𝓝 (∑ χ ∈ s, ‖momentL K σ q χ - momentP K σ q χ X‖ ^ 2)) := by
    refine tendsto_finsetSum _ fun χ hχ => ?_
    exact ((momentP_tendsto K hfin hσ q χ ((mem_nonPrincipalCharsStd K _ _).mp hχ)).sub
      tendsto_const_nhds).norm.pow 2
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop X] with N hN
  have ha : A X = 0 := by funext χ; exact sub_self _
  have he : 1 - σ ≤ 0 := sub_nonpos.mpr hσ
  have hp : ∀ n : ℕ, X < n → 1 ≤ (n : ℝ) := fun n hn => by exact_mod_cast (show 1 ≤ n by omega)
  have hw := abel_weighted_sq_sum_le s A X N hN ha C hq (fun n => (n : ℝ) ^ (1-σ))
    (fun n _ => by positivity) (fun n hn => Real.rpow_le_one_of_one_le_of_nonpos (hp n hn) he)
    (fun n hn => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hp n hn))
      (by exact_mod_cast Nat.le_succ n) he)
  simp only [momentP_interval K σ q _ X N hN]
  exact hw

theorem uniformMomentTail_proof (hfin : Module.finrank ℚ K = 2) : UniformMomentTail K := by
  obtain ⟨A,hA,ha⟩ := longLimit_uniform K hfin
  obtain ⟨B,hB,hb⟩ := interval_tail_bounds K hfin
  let C := 2 * (A+B+1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hlog : Tendsto (fun q : IntegralIdealNZ K => Real.log (Ideal.absNorm q.val : ℝ))
      (modulusLimit K) atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_comap)
  refine ⟨C,hC,?_⟩
  filter_upwards [ha,hb,hlog.eventually (eventually_ge_atTop 1)] with q hq hqb hl
  intro σ hσ T hT ht
  obtain ⟨hs,hm⟩ := hqb σ hσ T hT ht
  let x := fun χ => momentL K σ q χ - momentP K σ q χ (gapX K q.val)
  let y := fun χ => momentP K σ q χ (gapX K q.val) - momentP K σ q χ T
  have he (χ) : momentL K σ q χ - momentP K σ q χ T = x χ + y χ := by unfold x y; abel
  have hx : ∑ χ ∈ nonPrincipalCharsStd K q.val q.property, ‖x χ‖^2 ≤ A := hq σ hσ
  have hn := classNumberStd_pos K q
  have ht' : 0 < (T : ℝ) := by exact_mod_cast hT
  constructor
  · intro χ hχ
    rw [he]
    have hu := (Finset.single_le_sum (f := fun i => ‖x i‖^2) (fun i _ => sq_nonneg _) hχ).trans hx
    have hx' : ‖x χ‖ ≤ A+1 := by nlinarith [sq_nonneg (‖x χ‖-1)]
    apply le_trans (norm_add_le _ _)
    have hy : ‖y χ‖ ≤ B * Real.log (Ideal.absNorm q.val : ℝ) := hm χ
    have hle : A+1 ≤ (C-B)*Real.log (Ideal.absNorm q.val : ℝ) := by
      exact le_trans (by unfold C; linarith : A+1 ≤ C-B)
        (le_mul_of_one_le_right (by unfold C; linarith) hl)
    linarith
  · simp only [he]
    have hxy : ∀ χ, ‖x χ + y χ‖^2 ≤ 2*‖x χ‖^2 + 2*‖y χ‖^2 := by
      intro χ
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖x χ‖ - ‖y χ‖)])
    refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun χ _ => hxy χ)) hn.le) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hy : ∑ χ ∈ nonPrincipalCharsStd K q.val q.property, ‖y χ‖^2 ≤
        B * (rayClassNumberStd K q.val : ℝ) / T := hs
    apply le_trans (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))) hn.le)
    field_simp
    unfold C
    nlinarith [mul_nonneg hA hn.le, mul_nonneg hB ht'.le]

end RayClassHeckeMoment
