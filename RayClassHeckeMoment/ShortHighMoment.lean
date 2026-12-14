import RayClassHeckeMoment.WeightedMean
import RayClassHeckeMoment.OrderedFactors
import RayClassHeckeMoment.PinnedMul

open NumberField
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

private abbrev ShortTuple (k T : ℕ) := Fin k → ↥(shortSet K T)

private def tupleIdeal {k T : ℕ} (x : ShortTuple K k T) : IntegralIdealNZ K :=
  ⟨∏ i, (x i).val.val, Finset.prod_ne_zero_iff.mpr (fun i _ => (x i).val.property)⟩

private theorem tupleIdeal_norm {k T : ℕ} (x : ShortTuple K k T) :
    Ideal.absNorm (tupleIdeal K x).val ≤ T ^ k := by
  change Ideal.absNorm (∏ i, (x i).val.val) ≤ _
  rw [map_prod]
  calc
    _ ≤ ∏ _i : Fin k, T := Finset.prod_le_prod' fun i _ => (mem_shortSet K T _).mp (x i).property
    _ = _ := by simp

/-- 截断卷积系数，按有序元组的乘积分组。 -/
def shortMultiplicity (k T : ℕ) (a : IntegralIdealNZ K) : ℕ :=
  (Finset.univ.filter (fun x : ShortTuple K k T => tupleIdeal K x = a)).card

theorem shortMultiplicity_le (k T : ℕ) (a : IntegralIdealNZ K) :
    (shortMultiplicity K k T a : ℝ) ≤ divisorK K k a.val := by
  rw [← orderedFactors_card K k a.property, Nat.cast_le]
  refine Finset.card_le_card_of_injOn (fun x : ShortTuple K k T => List.ofFn (fun i => (x i).val.val)) ?_ ?_
  · intro x hx
    refine (mem_orderedFactors K k a.property _).mpr ⟨List.length_ofFn, ?_⟩
    rw [List.prod_ofFn]
    exact congrArg (fun a : IntegralIdealNZ K => a.val) (Finset.mem_filter.mp hx).2
  · intro x _ y _ h
    have he := List.ofFn_injective h
    exact funext fun i => Subtype.ext (Subtype.ext (congrFun he i))

private theorem tuple_pinned_prod {k T : ℕ} (x : ShortTuple K k T) (q : IntegralIdealNZ K)
    (χ : RayCharStd K q.val) (s : Finset (Fin k)) :
    ∏ i ∈ s, pinnedWStd K q.val χ (x i).val.val =
      pinnedWStd K q.val χ (∏ i ∈ s, (x i).val.val) := by
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, pinnedWStd_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, pinnedWStd_mul K _ _ _ _
      (x i).val.property (Finset.prod_ne_zero_iff.mpr (fun j _ => (x j).val.property))]

private theorem tuple_prod {k T : ℕ} (x : ShortTuple K k T) (q : IntegralIdealNZ K)
    (χ : RayCharStd K q.val) (σ : ℝ) :
    ∏ i, ((1 / (Ideal.absNorm (x i).val.val : ℝ)^σ : ℝ) : ℂ) * pinnedWStd K q.val χ (x i).val.val =
      ((1 / (Ideal.absNorm (tupleIdeal K x).val : ℝ)^σ : ℝ) : ℂ) *
        pinnedWStd K q.val χ (tupleIdeal K x).val := by
  rw [Finset.prod_mul_distrib, tuple_pinned_prod, ← Complex.ofReal_prod, Finset.prod_div_distrib,
    Finset.prod_const_one, Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  simp only [tupleIdeal, map_prod, Nat.cast_prod]

theorem short_power_expansion (k : ℕ) (q : IntegralIdealNZ K) (T : ℕ) (σ : ℝ)
    (hT : T ^ k ≤ gapX K q.val) (χ : RayCharStd K q.val) :
    (∑ a ∈ shortSet K T, ((1 / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) * pinnedWStd K q.val χ a.val)^k =
      weightedShortValue K (fun a => (shortMultiplicity K k T a : ℝ) / (Ideal.absNorm a.val : ℝ)^σ) q χ := by
  have hm (x : ShortTuple K k T) (_ : x ∈ Finset.univ) : tupleIdeal K x ∈ shortSet K (gapX K q.val) :=
    (mem_shortSet K _ _).mpr ((tupleIdeal_norm K x).trans hT)
  rw [← Finset.sum_coe_sort, Fintype.sum_pow, ← Finset.sum_fiberwise_of_maps_to hm]
  unfold weightedShortValue
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => (tuple_prod K x q χ σ).trans
    (congrArg (fun b : IntegralIdealNZ K => ((1 / (Ideal.absNorm b.val : ℝ)^σ : ℝ) : ℂ) *
      pinnedWStd K q.val χ b.val) (Finset.mem_filter.mp hx).2))]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [shortMultiplicity, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one]
  ring

/-- 论文第 769 行。右侧的对角级数只依赖 K 和 k。 -/
theorem short_high_moment [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (k : ℕ) (q : IntegralIdealNZ K) (T : ℕ) (σ : ℝ)
    (hT : T ^ k ≤ gapX K q.val) (hσ : 1 ≤ σ) :
    ∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
      ‖∑ a ∈ shortSet K T, ((1 / (Ideal.absNorm a.val : ℝ)^σ : ℝ) : ℂ) * pinnedWStd K q.val χ a.val‖^(2*k) ≤
    (rayClassNumberStd K q.val : ℝ) *
      ∑' a : IntegralIdealNZ K, divisorK K k a.val ^ 2 / (Ideal.absNorm a.val : ℝ) ^ 2 := by
  let f := fun a : IntegralIdealNZ K => (shortMultiplicity K k T a : ℝ) / (Ideal.absNorm a.val : ℝ)^σ
  let F := fun a : IntegralIdealNZ K => divisorK K k a.val ^ 2 / (Ideal.absNorm a.val : ℝ) ^ 2
  have hb (a : IntegralIdealNZ K) : f a ^ 2 ≤ F a := by
    unfold F f
    rw [← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hn := one_le_idealNorm K a
    exact div_le_div₀ (divisorK_nonneg K (by positivity) _) (shortMultiplicity_le K k T a)
      (zero_lt_one.trans_le hn) (by simpa using Real.rpow_le_rpow_of_exponent_le hn hσ)
  have hs : Summable F := summable_diagonalK K k (by positivity)
  have hc : Summable (fun a => F (forgetCoprime K q.val a)) := hs.comp_injective (forgetCoprime_inj K q.val)
  have hu := Summable.tsum_le_tsum_of_inj (forgetCoprime K q.val) (forgetCoprime_inj K q.val)
    (fun a _ => by unfold F; positivity) (fun _ => le_rfl) hc hs
  have h := weighted_short_std K hfin q.val q.property (shortCoprime K q.val (gapX K q.val))
    (fun a ha => (mem_shortCoprime K _ _ a).mp ha) (fun a => (f (forgetCoprime K q.val a) : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  simp only [Nat.mul_comm 2 k, pow_mul, ← norm_pow, short_power_expansion K k q T σ hT,
    weightedShortValue_eq]
  simp only [norm_pow]
  change ∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
    ‖∑ a ∈ shortCoprime K q.val (gapX K q.val), (f (forgetCoprime K q.val a) : ℂ) *
      pinnedWStd K q.val χ a.val‖ ^ 2 ≤ _
  rw [h]
  refine (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (Finset.sum_le_sum (fun a _ => hb (forgetCoprime K q.val a))).trans
    ((hc.sum_le_tsum _ (fun a _ => by unfold F; positivity)).trans hu)

end RayClassHeckeMoment
