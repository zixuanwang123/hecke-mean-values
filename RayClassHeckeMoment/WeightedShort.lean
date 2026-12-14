import RayClassHeckeMoment.RealMomentI2

open NumberField
noncomputable section
namespace RayClassHeckeMoment

/-- 将有限集合上的权重沿单射延拓到有限群，再扣除主特征。 -/
theorem weighted_injective_parseval {G ι : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)]
    (s : Finset ι) (c : ι → G) (hc : Set.InjOn c s) (w : ι → ℂ) :
    ∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1,
      ‖∑ i ∈ s, w i * (χ (c i) : ℂ)‖ ^ 2 =
      (Nat.card G : ℝ) * (∑ i ∈ s, ‖w i‖ ^ 2) - ‖∑ i ∈ s, w i‖ ^ 2 := by
  classical
  let u : G → ℂ := fun C => ∑ i ∈ s, if c i = C then w i else 0
  have hu (i : ι) (hi : i ∈ s) : u (c i) = w i := by
    unfold u
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j hj hji
      exact if_neg (fun h => hji (hc hj hi h))
  have hout (C : G) (h : C ∉ s.image c) : u C = 0 := by
    exact Finset.sum_eq_zero (fun i hi => if_neg (fun e => h (Finset.mem_image.mpr ⟨i,hi,e⟩)))
  have transfer {M : Type} [AddCommMonoid M] (F : G → ℂ → M) (hF : ∀ C, F C 0 = 0) :
      ∑ C, F C (u C) = ∑ i ∈ s, F (c i) (w i) := by
    rw [← Finset.sum_subset (Finset.subset_univ (s.image c)) (f := fun C => F C (u C))
      (fun C _ h => by simp only [hout C h, hF]), Finset.sum_image hc]
    exact Finset.sum_congr rfl (fun i hi => by simp only [hu i hi])
  have e := SK_diagonalization_abstract (G := G) _ rfl _ rfl
    (fun χ => ∑ i ∈ s, w i * (χ (c i) : ℂ)) u
    (fun χ => (transfer (fun C x => x * (χ C : ℂ)) (fun _ => zero_mul _)).symm)
  rw [transfer (fun _ x => ‖x‖ ^ 2) (by simp), transfer (fun _ x => x) (by simp)] at e
  exact e

variable (K : Type*) [Field K] [NumberField K]

theorem coprimeClassProof (q : Ideal (𝓞 K)) (a : CoprimeIdealNZ K q) :
    IsCoprimeTo K q (unitToFrac a.val a.property.1) := by
  rw [unitToFrac_eq]
  exact isCoprimeTo_of_isCoprime q a.val a.property.1 a.property.2

def coprimeClass (q : Ideal (𝓞 K)) (a : CoprimeIdealNZ K q) : rayClassGroupStd K q :=
  rayClassOfIdealStd K q a.val a.property.1 (coprimeClassProof K q a)

theorem weighted_short_std [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (s : Finset (CoprimeIdealNZ K q))
    (hs : ∀ a ∈ s, Ideal.absNorm a.val ≤ gapX K q) (w : CoprimeIdealNZ K q → ℂ) :
    ∑ χ ∈ nonPrincipalCharsStd K q hq,
      ‖∑ a ∈ s, w a * pinnedWStd K q χ a.val‖ ^ 2 =
      (rayClassNumberStd K q : ℝ) * (∑ a ∈ s, ‖w a‖ ^ 2) - ‖∑ a ∈ s, w a‖ ^ 2 := by
  classical
  have hi : Set.InjOn (coprimeClass K q) s := by
    intro a ha b hb e
    have hX : 1 ≤ gapX K q := le_trans (Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp a.property.1)) (hs a ha)
    apply Subtype.ext
    refine short_ideal_unique K hfin hq hX (gapX_uniqueness K hq)
      ((mem_idealsUpTo K).mpr ⟨a.property.1, hs a ha⟩)
      ((mem_idealsUpTo K).mpr ⟨b.property.1, hs b hb⟩)
      (isCoprimeTo_of_isCoprime _ _ a.property.1 a.property.2)
      (isCoprimeTo_of_isCoprime _ _ b.property.1 b.property.2) ?_
    rw [classOfIdealStd_eq_some q _ _ (coprimeClassProof K q a),
      classOfIdealStd_eq_some q _ _ (coprimeClassProof K q b)]
    exact congrArg some e
  haveI : Finite (rayClassGroupStd K q) := finite_rayClassGroupStd_of_ne_bot K q hq
  haveI : Fintype (rayClassGroupStd K q) := Fintype.ofFinite _
  haveI : Fintype (rayClassGroupStd K q →* ℂˣ) := instFintypeRayCharStd K q
  have he : nonPrincipalCharsStd K q hq = @Finset.erase (rayClassGroupStd K q →* ℂˣ)
      (Classical.decEq _) (@Finset.univ _ (instFintypeRayCharStd K q)) 1 := by
    ext χ
    simp [mem_nonPrincipalCharsStd]
  have hmain := @weighted_injective_parseval (rayClassGroupStd K q) (CoprimeIdealNZ K q)
    (instCommGroupRayClassGroupStd K q) (Fintype.ofFinite _) (Classical.decEq _)
    (instFintypeRayCharStd K q) (Classical.decEq _) s (coprimeClass K q) hi w
  rw [he]
  have heq (χ : RayCharStd K q) (a : CoprimeIdealNZ K q) :
      pinnedWStd K q χ a.val = (χ (coprimeClass K q a) : ℂ) :=
    pinnedWStd_apply K q χ a.val a.property.1 (coprimeClassProof K q a)
  simp only [heq]
  exact hmain

end RayClassHeckeMoment
