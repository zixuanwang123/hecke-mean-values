import RayClassHeckeMoment.ShortLimit

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

private theorem log_power_over_lower (m : ℕ) (A : IntegralIdealNZ K → ℝ)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hl : ∀ᶠ q in modulusLimit K, (Ideal.absNorm q.val : ℝ) ^ r / C ≤ A q) :
    Tendsto (fun q : IntegralIdealNZ K => Real.log (Ideal.absNorm q.val : ℝ) ^ m * (1 / A q))
      (modulusLimit K) (𝓝 0) := by
  have hQ : Tendsto (fun q : IntegralIdealNZ K => (Ideal.absNorm q.val : ℝ))
      (modulusLimit K) atTop := tendsto_natCast_atTop_atTop.comp tendsto_comap
  have hlim := ((isLittleO_log_rpow_rpow_atTop (m : ℝ) hr).tendsto_div_nhds_zero.comp hQ).mul_const C
  simp only [zero_mul, Function.comp_def, Real.rpow_natCast] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hl] with q hq
    have hlog := Real.log_nonneg (one_le_idealNorm K q)
    have hpos := zero_lt_one.trans_le (one_le_idealNorm K q)
    have hA : 0 < A q := lt_of_lt_of_le (by positivity) hq
    exact mul_nonneg (pow_nonneg hlog _) (by positivity)
  · filter_upwards [hl] with q hq
    have hlog := Real.log_nonneg (one_le_idealNorm K q)
    have hpos := zero_lt_one.trans_le (one_le_idealNorm K q)
    refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hq)
      (pow_nonneg hlog m)).trans ?_
    rw [div_div_eq_mul_div, one_mul]
    exact le_of_eq (by ring)

/-- 论文第 767–773 行的整数截断及高阶矩余项。 -/
theorem high_cutoff_exists [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : IntegralIdealNZ K → ℕ,
      (∀ᶠ q in modulusLimit K, 1 ≤ T q ∧ (T q)^k ≤ gapX K q.val) ∧
      Tendsto (fun q : IntegralIdealNZ K => (Real.log (Ideal.absNorm q.val : ℝ))^(2*k-2) *
        (1 / (T q : ℝ) + 1 / (rayClassNumberStd K q.val : ℝ))) (modulusLimit K) (𝓝 0) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let r := (k : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr hk0
  let R := fun q : IntegralIdealNZ K => gapXreal K q.val ^ r
  let T := fun q : IntegralIdealNZ K => ⌊R q⌋₊
  have hB : 0 < 8 * gapB K := mul_pos (by norm_num) (gapB_pos K)
  have hX : Tendsto (fun q : IntegralIdealNZ K => gapXreal K q.val) (modulusLimit K) atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_comap).atTop_div_const hB
  have hR : Tendsto R (modulusLimit K) atTop := (tendsto_rpow_atTop hr).comp hX
  have htwo : ∀ᶠ q in modulusLimit K, 2 ≤ R q := hR.eventually (eventually_ge_atTop _)
  refine ⟨T, ?_, ?_⟩
  · filter_upwards [htwo] with q hq
    refine ⟨(Nat.one_le_floor_iff _).mpr (by linarith), Nat.le_floor ?_⟩
    rw [Nat.cast_pow]
    have hx : 0 ≤ gapXreal K q.val := div_nonneg (Nat.cast_nonneg _) hB.le
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (show 0 ≤ R q by linarith)) k).trans_eq
      (Real.rpow_inv_natCast_pow hx (by omega))
  · have hlow : ∀ᶠ q in modulusLimit K,
        (Ideal.absNorm q.val : ℝ)^r / (2 * (8 * gapB K)^r) ≤ (T q : ℝ) := by
      filter_upwards [htwo] with q hq
      have hlt : R q < (T q : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [mul_comm (2 : ℝ), div_mul_eq_div_div, ← Real.div_rpow (by positivity) hB.le]
      change R q / 2 ≤ (T q : ℝ)
      linarith
    obtain ⟨C, hC, hclass⟩ := rayClassNumberStd_lower K hfin (ε := 1/2) (by norm_num)
    have ht := log_power_over_lower K (2*k-2) (fun q => (T q : ℝ)) hr (by positivity) hlow
    have hh := log_power_over_lower K (2*k-2) (fun q => (rayClassNumberStd K q.val : ℝ))
      (by norm_num : (0 : ℝ) < 1-1/2) hC (Eventually.of_forall hclass)
    simpa only [mul_add, zero_add] using ht.add hh

end RayClassHeckeMoment
