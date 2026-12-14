import RayClassHeckeMoment.ShortLimit
import RayClassHeckeMoment.WeightedTail

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

theorem nonPrincipal_card_le (q : IntegralIdealNZ K) :
    (nonPrincipalCharsStd K q.val q.property).card ≤ rayClassNumberStd K q.val := by
  classical
  haveI : Finite (rayClassGroupStd K q.val) := finite_rayClassGroupStd_of_ne_bot K _ q.property
  haveI : Fintype (rayClassGroupStd K q.val) := Fintype.ofFinite _
  haveI : Fintype (RayCharStd K q.val) := instFintypeRayCharStd K q.val
  have hc : Nat.card (RayCharStd K q.val) = Nat.card (rayClassGroupStd K q.val) := by
    rw [@Nat.card_eq_fintype_card _ (instFintypeRayCharStd K q.val),
      @Nat.card_eq_fintype_card _ (Fintype.ofFinite (rayClassGroupStd K q.val))]
    exact @card_monoidHom_units_eq _ (instCommGroupRayClassGroupStd K q.val)
      (Fintype.ofFinite _) (instFintypeRayCharStd K q.val)
  unfold rayClassNumberStd
  rw [← hc, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

theorem classNumberStd_pos (q : IntegralIdealNZ K) : 0 < (rayClassNumberStd K q.val : ℝ) := by
  haveI : Finite (rayClassGroupStd K q.val) := finite_rayClassGroupStd_of_ne_bot K _ q.property
  exact_mod_cast (Nat.card_pos (α := rayClassGroupStd K q.val))

def weightedValue (f : IntegralIdealNZ K → ℝ) (q : IntegralIdealNZ K) (χ : RayCharStd K q.val) : ℂ :=
  ∑' a, (f a : ℂ) * pinnedWStd K q.val χ a.val

def weightedShortValue (f : IntegralIdealNZ K → ℝ) (q : IntegralIdealNZ K) (χ : RayCharStd K q.val) : ℂ :=
  ∑ a ∈ shortSet K (gapX K q.val), (f a : ℂ) * pinnedWStd K q.val χ a.val

theorem weightedShortValue_eq (f : IntegralIdealNZ K → ℝ) (q : IntegralIdealNZ K) (χ : RayCharStd K q.val) :
    weightedShortValue K f q χ = ∑ a ∈ shortCoprime K q.val (gapX K q.val),
      (f (forgetCoprime K q.val a) : ℂ) * pinnedWStd K q.val χ a.val := by
  classical
  let t := shortCoprime K q.val (gapX K q.val)
  let e := forgetCoprime K q.val
  let g := fun a : IntegralIdealNZ K => (f a : ℂ) * pinnedWStd K q.val χ a.val
  have h : t.image e ⊆ shortSet K (gapX K q.val) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_preimage.mp hb
  change ∑ a ∈ shortSet K (gapX K q.val), g a = ∑ a ∈ t, g (e a)
  rw [← Finset.sum_image (forgetCoprime_inj K q.val).injOn]
  refine (Finset.sum_subset h ?_).symm
  intro a ha hn
  have hc : ¬ IsCoprime a.val q.val := by
    intro hd
    exact hn (Finset.mem_image.mpr ⟨⟨a.val,a.property,hd⟩, Finset.mem_preimage.mpr ha,rfl⟩)
  have he : classOfIdealStd K q.val a.val = none := by
    apply (classOfIdealStd_eq_none_iff K a.property).mpr
    rw [unitToFrac_eq]
    exact mt (isCoprime_of_isCoprimeTo q.val a.val a.property) hc
  simp [g, pinnedWStd_eq_classOfIdealStd, he]

private theorem weighted_square_error {ι : Type*} (s : Finset ι) (h : ℝ) (hh : 0 < h)
    (hc : (s.card : ℝ) ≤ h) (A B : ι → ℂ) (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (ha : ∀ i, ‖A i‖ ≤ M) (hb : ∀ i, ‖B i‖ ≤ M) (he : ∀ i, ‖A i - B i‖ ≤ E) :
    |(∑ i ∈ s, ‖A i‖ ^ 2) / h - (∑ i ∈ s, ‖B i‖ ^ 2) / h| ≤ 2*M*E := by
  rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ s, 2*M*E := by
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (by linarith [ha i,hb i]) ((abs_norm_sub_norm_le _ _).trans (he i))
        (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm _ h]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

def squareAvg (q : IntegralIdealNZ K) (F : RayCharStd K q.val → ℂ) : ℝ :=
  (∑ χ ∈ nonPrincipalCharsStd K q.val q.property, ‖F χ‖ ^ 2) / (rayClassNumberStd K q.val : ℝ)

theorem weighted_avg_error {f : IntegralIdealNZ K → ℝ} (hf : ∀ a, 0 ≤ f a) (hs : Summable f) :
    Tendsto (fun q : IntegralIdealNZ K => squareAvg K q (weightedValue K f q) -
      squareAvg K q (weightedShortValue K f q)) (modulusLimit K) (𝓝 0) := by
  let M := ∑' a, f a
  have hM : 0 ≤ M := tsum_nonneg hf
  have hl := (short_remainder K hs).const_mul (2*M)
  rw [mul_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hl.neg) hl
  all_goals
    intro q
    let s := shortSet K (gapX K q.val)
    have hc : ((nonPrincipalCharsStd K q.val q.property).card : ℝ) ≤ rayClassNumberStd K q.val := by
      exact_mod_cast nonPrincipal_card_le K q
    have hw := norm_pinnedWStd_le_one K q.val (finite_rayClassGroupStd_of_ne_bot K q.val q.property)
    have hb (χ : RayCharStd K q.val) (a : IntegralIdealNZ K) :
        ‖(f a : ℂ) * pinnedWStd K q.val χ a.val‖ ≤ f a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf a)]
      exact mul_le_of_le_one_right (hf a) (hw χ _)
    have ht : ∑ a ∈ s, f a ≤ M := hs.sum_le_tsum _ (fun a _ => hf a)
    have he := weighted_square_error _ _ (classNumberStd_pos K q) hc
      (weightedValue K f q) (weightedShortValue K f q) M _ hM (sub_nonneg.mpr ht)
      (fun χ => (norm_tsum_le_tsum_norm (hs.of_norm_bounded (hb χ)).norm).trans
        ((hs.of_norm_bounded (hb χ)).norm.tsum_le_tsum (hb χ) hs))
      (fun χ => (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun a _ => hb χ a)).trans ht))
      (fun χ => weighted_tail_le K f hf hs s (fun a => pinnedWStd K q.val χ a.val) (fun a => hw χ _))
    first | exact (abs_le.mp he).1 | exact (abs_le.mp he).2

def mainCorrection (f : IntegralIdealNZ K → ℝ) (q : IntegralIdealNZ K) : ℝ :=
  ‖∑ a ∈ shortCoprime K q.val (gapX K q.val), (f (forgetCoprime K q.val a) : ℂ)‖ ^ 2 /
    (rayClassNumberStd K q.val : ℝ)

theorem mainCorrection_tendsto [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    {f : IntegralIdealNZ K → ℝ} (hf : ∀ a, 0 ≤ f a) (hs : Summable f) :
    Tendsto (mainCorrection K f) (modulusLimit K) (𝓝 0) := by
  have ht := (rayClassNumberStd_tendsto K hfin).inv_tendsto_atTop.const_mul ((∑' a, f a)^2)
  rw [mul_zero] at ht
  refine squeeze_zero (fun q => by unfold mainCorrection; positivity) (fun q => ?_) ht
  simp only [mainCorrection, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  have hc : Summable (fun a => f (forgetCoprime K q.val a)) := hs.comp_injective (forgetCoprime_inj K q.val)
  have hu := Summable.tsum_le_tsum_of_inj (forgetCoprime K q.val) (forgetCoprime_inj K q.val)
    (fun a _ => hf a) (fun a => le_rfl) hc hs
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) ((hc.sum_le_tsum _ (fun _ _ => hf _)).trans hu))
  intro a _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf _)]

theorem weighted_short_square [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (f : IntegralIdealNZ K → ℝ) (q : IntegralIdealNZ K) :
    squareAvg K q (weightedShortValue K f q) =
      (∑ a ∈ shortCoprime K q.val (gapX K q.val), f (forgetCoprime K q.val a) ^ 2) - mainCorrection K f q := by
  have h := weighted_short_std K hfin q.val q.property (shortCoprime K q.val (gapX K q.val))
    (fun a ha => (mem_shortCoprime K _ _ a).mp ha) (fun a => (f (forgetCoprime K q.val a) : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  unfold squareAvg mainCorrection
  simp only [weightedShortValue_eq]
  rw [h, sub_div, mul_div_cancel_left₀ _ (classNumberStd_pos K q).ne']

theorem weighted_mean_tendsto [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    {f : IntegralIdealNZ K → ℝ} (hf : ∀ a, 0 ≤ f a) (hs : Summable f)
    (hsq : Summable (fun a => f a ^ 2)) :
    Tendsto (fun q : IntegralIdealNZ K => squareAvg K q (weightedValue K f q) -
      ∑' a, f (forgetCoprime K q.val a) ^ 2) (modulusLimit K) (𝓝 0) := by
  have h := ((weighted_avg_error K hf hs).sub (mainCorrection_tendsto K hfin hf hs)).sub
    (tendsto_short_coprime_remainder K (fun a => sq_nonneg (f a)) hsq)
  rw [sub_zero, sub_zero] at h
  apply h.congr'
  filter_upwards with q
  rw [weighted_short_square K hfin]
  ring

end RayClassHeckeMoment
