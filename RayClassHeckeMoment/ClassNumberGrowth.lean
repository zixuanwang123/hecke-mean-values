import RayClassHeckeMoment.DiagonalSeries

open NumberField Filter
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

/-- 每个局部因子 (v + 1)(1 - 1/Np) 至少为 1。 -/
theorem norm_le_divisorK_mul_eulerPhi (q : IntegralIdealNZ K) :
    (Ideal.absNorm q.val : ℝ) ≤ divisorK K 2 q.val * eulerPhi K q.val := by
  have hn := zero_lt_one.trans_le (one_le_idealNorm K q)
  rw [← one_le_div hn, mul_div_assoc, eulerPhi_div_absNorm_eq_prod_primeDivs q.val q.property]
  have hd := divisorK_nat_succ K 1 q.val
  norm_num only [Nat.cast_add, Nat.cast_one, one_add_one_eq_two, Nat.choose_one_right] at hd
  rw [hd, ← Finset.prod_mul_distrib]
  apply Finset.one_le_prod
  intro p hp
  have hp2 : (2 : ℝ) ≤ Ideal.absNorm p := by exact_mod_cast primeDivs_absNorm_ge_two K hp
  have hv : 0 < multIn K q.val p := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
  have hv' : (1 : ℝ) ≤ multIn K q.val p := by exact_mod_cast hv
  have hrec := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
  calc
    (1 : ℝ) = 2 * (1 - 1/2) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)

variable [IsTotallyComplex K]

theorem eulerPhi_le_rayClassNumberStd_mul (hfin : Module.finrank ℚ K = 2)
    (q : IntegralIdealNZ K) : (eulerPhi K q.val : ℝ) ≤
      (rayClassNumberStd K q.val : ℝ) * NumberField.Units.torsionOrder K := by
  have ht : (0 : ℝ) < NumberField.Units.torsionOrder K := by
    exact_mod_cast NumberField.Units.torsionOrder_pos K
  have hc : (1 : ℝ) ≤ classNumber K := by exact_mod_cast classNumber_pos K
  have hw : (1 : ℝ) ≤ wq K q.val := by exact_mod_cast wq_pos_imaginaryQuadratic hfin q.val
  rw [card_rayClassGroupStd_real K hfin q.val q.property, div_mul_cancel₀ _ ht.ne']
  exact (le_mul_of_one_le_left (by positivity) hc).trans (le_mul_of_one_le_right (by positivity) hw)

/-- 对任意 ε > 0，射线类数至少为常数倍的 Q^(1-ε)。 -/
theorem rayClassNumberStd_lower (hfin : Module.finrank ℚ K = 2) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : IntegralIdealNZ K,
      (Ideal.absNorm q.val : ℝ) ^ (1-ε) / C ≤ (rayClassNumberStd K q.val : ℝ) := by
  obtain ⟨C,hC,h⟩ := divisorK_bound K 2 ε (by norm_num) he
  have ht : (0 : ℝ) < NumberField.Units.torsionOrder K := by
    exact_mod_cast NumberField.Units.torsionOrder_pos K
  refine ⟨C * NumberField.Units.torsionOrder K, by positivity, fun q => ?_⟩
  have hn := zero_lt_one.trans_le (one_le_idealNorm K q)
  rw [div_le_iff₀ (by positivity), Real.rpow_sub hn, Real.rpow_one, div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := norm_le_divisorK_mul_eulerPhi K q
    _ ≤ (C * (Ideal.absNorm q.val : ℝ) ^ ε) *
        ((rayClassNumberStd K q.val : ℝ) * NumberField.Units.torsionOrder K) :=
      mul_le_mul (h q.val q.property) (eulerPhi_le_rayClassNumberStd_mul K hfin q)
        (by positivity) (by positivity)
    _ = _ := by ring

theorem rayClassNumberStd_tendsto (hfin : Module.finrank ℚ K = 2) :
    Tendsto (fun q : IntegralIdealNZ K => (rayClassNumberStd K q.val : ℝ))
      (comap (fun q : IntegralIdealNZ K => Ideal.absNorm q.val) atTop) atTop := by
  obtain ⟨C,hC,h⟩ := rayClassNumberStd_lower K hfin (ε := 1/2) (by norm_num)
  apply tendsto_atTop_mono h
  exact (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-1/2)).comp
    tendsto_natCast_atTop_atTop).comp tendsto_comap).atTop_div_const hC

end RayClassHeckeMoment
