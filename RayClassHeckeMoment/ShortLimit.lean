import RayClassHeckeMoment.WeightedShort
import RayClassHeckeMoment.ClassNumberGrowth
import RayClassHeckeMoment.DivisorSummable

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

abbrev modulusLimit := comap (fun q : IntegralIdealNZ K => Ideal.absNorm q.val) atTop

theorem gapX_atTop : Tendsto (fun q : IntegralIdealNZ K => gapX K q.val) (modulusLimit K) atTop := by
  have h : Tendsto (fun q : IntegralIdealNZ K => gapXreal K q.val) (modulusLimit K) atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_comap).atTop_div_const (by have := gapB_pos K; positivity)
  exact tendsto_nat_floor_atTop.comp h

open scoped Classical in
def shortSet (X : ℕ) : Finset (IntegralIdealNZ K) :=
  ((Ideal.finite_setOf_absNorm_le (S := 𝓞 K) X).preimage
    (Subtype.val_injective (p := fun a : Ideal (𝓞 K) => a ≠ ⊥)).injOn).toFinset

theorem mem_shortSet (X : ℕ) (a : IntegralIdealNZ K) :
    a ∈ shortSet K X ↔ Ideal.absNorm a.val ≤ X := by
  rw [shortSet, Set.Finite.mem_toFinset]
  rfl

theorem shortSet_atTop : Tendsto (fun q : IntegralIdealNZ K => shortSet K (gapX K q.val))
    (modulusLimit K) atTop := by
  rw [tendsto_atTop]
  intro t
  let N := fun a : IntegralIdealNZ K => Ideal.absNorm a.val
  filter_upwards [(gapX_atTop K).eventually (eventually_ge_atTop (t.sup N))] with q hq
  intro a ha
  exact (mem_shortSet K _ a).mpr ((Finset.le_sup (f := N) ha).trans hq)

theorem short_remainder {f : IntegralIdealNZ K → ℝ} (hs : Summable f) :
    Tendsto (fun q : IntegralIdealNZ K => (∑' a, f a) - ∑ a ∈ shortSet K (gapX K q.val), f a)
      (modulusLimit K) (𝓝 0) := by
  have ht : Tendsto (fun s : Finset (IntegralIdealNZ K) => ∑ a ∈ s, f a) atTop (𝓝 (∑' a, f a)) := hs.hasSum
  simpa only [sub_self, Function.comp_def] using (tendsto_const_nhds (x := ∑' a, f a)).sub (ht.comp (shortSet_atTop K))

def shortCoprime (q : Ideal (𝓞 K)) (X : ℕ) : Finset (CoprimeIdealNZ K q) :=
  (shortSet K X).preimage (forgetCoprime K q) (forgetCoprime_inj K q).injOn

theorem mem_shortCoprime (q : Ideal (𝓞 K)) (X : ℕ) (a : CoprimeIdealNZ K q) :
    a ∈ shortCoprime K q X ↔ Ideal.absNorm a.val ≤ X := by
  rw [shortCoprime, Finset.mem_preimage, mem_shortSet]
  rfl

theorem short_coprime_remainder {f : IntegralIdealNZ K → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hs : Summable f) (q : Ideal (𝓞 K)) (X : ℕ) :
    (∑' a, f (forgetCoprime K q a)) - ∑ a ∈ shortCoprime K q X, f (forgetCoprime K q a) ≤
      (∑' a, f a) - ∑ a ∈ shortSet K X, f a := by
  let T : Set (CoprimeIdealNZ K q) := (↑(shortCoprime K q X))ᶜ
  let U : Set (IntegralIdealNZ K) := (↑(shortSet K X))ᶜ
  let e : T → U := fun a => ⟨forgetCoprime K q a.val, fun h =>
    a.property (Finset.mem_preimage.mpr h)⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (forgetCoprime_inj K q
    (congrArg (fun b : U => b.val) h))
  have ht : Summable (fun a => f (forgetCoprime K q a)) := hs.comp_injective (forgetCoprime_inj K q)
  rw [← ht.sum_add_tsum_compl (s := shortCoprime K q X), ← hs.sum_add_tsum_compl (s := shortSet K X),
    add_sub_cancel_left, add_sub_cancel_left]
  exact Summable.tsum_le_tsum_of_inj e he (fun a _ => hf a.val) (fun _ => le_rfl)
    (ht.subtype T) (hs.subtype U)

theorem tendsto_short_coprime_remainder {f : IntegralIdealNZ K → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hs : Summable f) :
    Tendsto (fun q : IntegralIdealNZ K => (∑' a, f (forgetCoprime K q.val a)) -
      ∑ a ∈ shortCoprime K q.val (gapX K q.val), f (forgetCoprime K q.val a))
      (modulusLimit K) (𝓝 0) := by
  refine squeeze_zero (fun q => sub_nonneg.mpr ?_)
    (fun q => short_coprime_remainder K hf hs q.val _) (short_remainder K hs)
  have ht : Summable (fun a => f (forgetCoprime K q.val a)) :=
    hs.comp_injective (forgetCoprime_inj K q.val)
  exact ht.sum_le_tsum _ (fun _ _ => hf _)

end RayClassHeckeMoment
