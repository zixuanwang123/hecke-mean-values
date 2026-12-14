import RayClassHeckeMoment.DiagonalSeries

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

abbrev CoprimeIdealNZ (q : Ideal (𝓞 K)) := {a : Ideal (𝓞 K) // a ≠ ⊥ ∧ IsCoprime a q}

def forgetCoprime (q : Ideal (𝓞 K)) (a : CoprimeIdealNZ K q) : IntegralIdealNZ K :=
  ⟨a.val,a.property.1⟩

theorem forgetCoprime_inj (q : Ideal (𝓞 K)) : Function.Injective (forgetCoprime K q) :=
  fun _ _ h => Subtype.ext (congrArg (fun a : IntegralIdealNZ K => a.val) h)

def diagTerm (z σ : ℝ) (a : IntegralIdealNZ K) : ℝ :=
  divisorK K z a.val ^ 2 / (Ideal.absNorm a.val : ℝ) ^ (2*σ)

def diagonalSigma (z σ : ℝ) (q : Ideal (𝓞 K)) : ℝ :=
  ∑' a : CoprimeIdealNZ K q, diagTerm K z σ (forgetCoprime K q a)

theorem diagTerm_le (z : ℝ) {σ : ℝ} (hσ : 1 ≤ σ) (a : IntegralIdealNZ K) :
    diagTerm K z σ a ≤ diagTerm K z 1 a := by
  have h := one_le_idealNorm K a
  have hp := zero_lt_one.trans_le h
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le h (by linarith))

theorem diagTerm_nonneg (z σ : ℝ) (a : IntegralIdealNZ K) : 0 ≤ diagTerm K z σ a := by
  unfold diagTerm
  positivity

theorem diagTerm_sum {z σ : ℝ} (hz : 0 ≤ z) (hσ : 1 ≤ σ) : Summable (diagTerm K z σ) := by
  refine Summable.of_nonneg_of_le (diagTerm_nonneg K z σ) (diagTerm_le K z hσ) ?_
  unfold diagTerm
  simpa only [mul_one, Real.rpow_two] using summable_diagonalK K z hz

theorem diagonalSigma_one (z : ℝ) (q : Ideal (𝓞 K)) : diagonalSigma K z 1 q = diagonalK K z q := by
  simp only [diagonalSigma, diagTerm, forgetCoprime, diagonalK, mul_one, Real.rpow_two]

theorem diagTerm_diff_tendsto {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun σ : ℝ => ∑' a, (diagTerm K z 1 a - diagTerm K z σ a)) (𝓝[>] 1) (𝓝 0) := by
  have h0 : (∑' _a : IntegralIdealNZ K, (0:ℝ)) = 0 := tsum_zero
  rw [← h0]
  refine tendsto_tsum_of_dominated_convergence (diagTerm_sum K hz le_rfl) ?_ ?_
  · intro a
    have hp := zero_lt_one.trans_le (one_le_idealNorm K a)
    have h : Continuous (fun σ : ℝ => diagTerm K z 1 a - diagTerm K z σ a) := by
      unfold diagTerm
      fun_prop (disch := first | positivity | intro x; positivity)
    simpa using (h.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  · filter_upwards [self_mem_nhdsWithin] with σ hσ a
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (diagTerm_le K z (le_of_lt hσ) a))]
    exact sub_le_self _ (diagTerm_nonneg K z σ a)

theorem realMoment_I2 {z ε : ℝ} (hz : 0 ≤ z) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ → ∀ q : Ideal (𝓞 K),
      |diagonalSigma K z σ q - diagonalK K z q| < ε / 3 := by
  have h := (diagTerm_diff_tendsto K hz).eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨min 1 (r/2), by positivity, min_le_left _ _, ?_⟩
  intro σ hs hu q
  have hd : dist σ 1 < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs)]
    linarith [min_le_right (1:ℝ) (r/2)]
  have h1 := diagTerm_sum K hz (le_refl 1)
  have hσ := diagTerm_sum K hz hs.le
  have hj := forgetCoprime_inj K q
  have h₁ : Summable (fun a => diagTerm K z 1 (forgetCoprime K q a)) := h1.comp_injective hj
  have h₂ : Summable (fun a => diagTerm K z σ (forgetCoprime K q a)) := hσ.comp_injective hj
  rw [← diagonalSigma_one, abs_sub_comm]
  unfold diagonalSigma
  rw [abs_of_nonneg (sub_nonneg.mpr (h₂.tsum_le_tsum (fun a => diagTerm_le K z hs.le _) h₁)), ← h₁.tsum_sub h₂]
  exact lt_of_le_of_lt (Summable.tsum_le_tsum_of_inj (forgetCoprime K q) hj
    (fun a _ => sub_nonneg.mpr (diagTerm_le K z hs.le a)) (fun _ => le_rfl)
    (h₁.sub h₂) (h1.sub hσ)) (hr' ⟨hd,hs⟩)

end RayClassHeckeMoment
