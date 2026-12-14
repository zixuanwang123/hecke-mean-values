import RayClassHeckeMoment.InducedTailAux

open NumberField
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

private theorem sieveIdeal_inj (q d : Ideal (𝓞 K)) :
    Set.InjOn (sieveIdeal K) ↑(extraPrimes K q d).powerset := by
  have hsub {s t : Finset (Ideal (𝓞 K))} (hs : s ∈ (extraPrimes K q d).powerset)
      (ht : t ∈ (extraPrimes K q d).powerset) (he : sieveIdeal K s = sieveIdeal K t) : s ⊆ t := by
    intro p hp
    have h := sieve_prime K q d hs p hp
    have hd : p ∣ sieveIdeal K t := ((sieveIdeal_dvd_iff K q d hs _).mp (dvd_of_eq he)) p hp
    obtain ⟨r,hr,hd'⟩ := (h.dvd_finsetProd_iff (fun p => p) (S := t)).mp hd
    rwa [ideal_associated_eq K (h.associated_of_dvd (sieve_prime K q d ht r hr) hd')]
  exact fun _ hs _ ht he => Finset.Subset.antisymm (hsub hs ht he) (hsub ht hs he.symm)

theorem sieveIdeal_mass (q d : IntegralIdealNZ K) :
    ∑ s ∈ (extraPrimes K q.val d.val).powerset, 1 / (Ideal.absNorm (sieveIdeal K s) : ℝ) ≤
      Hq K (Ideal.absNorm q.val) := by
  have sub : ((extraPrimes K q.val d.val).powerset.image (sieveIdeal K)) ⊆
      idealsUpTo K (Ideal.absNorm q.val) := by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    have hd := (sieveIdeal_dvd_iff K q.val d.val hs q.val).mpr (fun p hp =>
      primeDivs_dvd K (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hs hp)).1)
    exact (mem_idealsUpTo K).mpr ⟨sieveIdeal_ne_zero K q.val d.val hs,
      Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp q.property))
        (Ideal.absNorm.map_dvd hd)⟩
  unfold Hq
  rw [← Finset.sum_image (f := fun a => 1 / (Ideal.absNorm a : ℝ)) (sieveIdeal_inj K q.val d.val)]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem sieveIdeal_gapX_le (q d : IntegralIdealNZ K) (hdq : d.val ∣ q.val)
    {s : Finset (Ideal (𝓞 K))} (hs : s ∈ (extraPrimes K q.val d.val).powerset) :
    gapX K d.val ≤ gapX K q.val / Ideal.absNorm (sieveIdeal K s) := by
  have hb := sieveIdeal_ne_zero K q.val d.val hs
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hb)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp q.property))
    (Ideal.absNorm.map_dvd (sieveIdeal_mul_dvd K q.val d.val hdq q.property hs))
  rw [map_mul, Nat.mul_comm] at hle
  refine (Nat.le_div_iff_mul_le hn).mpr (Nat.le_floor ?_)
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (gapX_le_real K d.val) (Nat.cast_nonneg _)).trans ?_
  unfold gapXreal
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (mul_nonneg (by norm_num) (gapB_pos K).le)

private theorem ft_translate {G : Type*} [CommGroup G] [Fintype G] (f : G → ℂ) (g : G)
    (w : ℂ) (ψ : G →* ℂˣ) : mixedFT (fun x => w * f (g⁻¹*x)) ψ =
      w * (ψ g : ℂ) * mixedFT f ψ := by
  unfold mixedFT
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul, Units.val_mul]
  ring

private theorem sieve_class (d : IntegralIdealNZ K) (a : Ideal (𝓞 K)) (ha : a ≠ 0)
    (hc : IsCoprime a d.val) : ∃ g : rayClassGroupStd K d.val,
      ∀ ψ : RayCharStd K d.val, pinnedWStd K d.val ψ a = (ψ g : ℂ) := by
  have hi : toFractionalIdealUnit K a ha ∈ Ifrac K d.val := by
    change IsCoprimeTo K d.val (unitToFrac a ha)
    rw [unitToFrac_eq]
    exact isCoprimeTo_of_isCoprime _ _ ha hc
  exact ⟨rayClassOfIdealStd K d.val a ha hi, fun ψ => pinnedWStd_apply K _ ψ a ha hi⟩

/-- 对所有非主特征使用同一组系数。容斥权重的绝对值之和用调和和控制。 -/
theorem induced_tail_fourier [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q d : IntegralIdealNZ K) [Fintype (rayClassGroupStd K d.val)],
      3 ≤ Ideal.absNorm q.val → d.val ∣ q.val → 8 * gapB K ≤ (Ideal.absNorm d.val : ℝ) →
      ∃ b : rayClassGroupStd K d.val → ℂ, (∀ ψ : RayCharStd K d.val, ψ ≠ 1 →
        LK K (inducedWeight K q.val d.val ψ) - Pchi K (inducedWeight K q.val d.val ψ) (gapX K q.val) = mixedFT b ψ) ∧
        ∀ x, ‖b x‖ ≤ C * Real.log (Ideal.absNorm q.val : ℝ) / (Ideal.absNorm d.val : ℝ) := by
  obtain ⟨A,hA,ht⟩ := ordinary_tail_fourier K hfin
  obtain ⟨B,hB,hH⟩ := exists_Hq_log_bound K
  refine ⟨2*A*B, by positivity, ?_⟩
  intro q d inst hQ hdq hD
  let S := (extraPrimes K q.val d.val).powerset
  let N := fun s : ↥S => Ideal.absNorm (sieveIdeal K s.val)
  let w := fun s : ↥S => (-1:ℂ)^s.val.card / (N s : ℂ)
  choose f hf hb using fun s : ↥S => ht d hD _ (sieveIdeal_gapX_le K q d hdq s.property)
  choose g hg using fun s : ↥S => sieve_class K d (sieveIdeal K s.val)
    (sieveIdeal_ne_zero K _ _ s.property) (sieveIdeal_coprime K _ _ d.property s.property)
  refine ⟨fun x => ∑ s : ↥S, w s * f s ((g s)⁻¹*x), ?_, ?_⟩
  · intro ψ hψ
    rw [LK_sub_Pchi_inducedWeight K hfin _ _ hdq q.property ψ hψ, ← Finset.sum_coe_sort]
    unfold mixedFT
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hg s ψ, hf s ψ hψ]
    refine Eq.trans ?_ (ft_translate (f s) (g s) (w s) ψ).symm
    exact congrArg (fun c : ℂ => c * mixedFT (f s) ψ)
      (mul_div_right_comm ((-1 : ℂ)^s.val.card) (ψ (g s) : ℂ) (N s : ℂ))
  · intro x
    have hl : 1 ≤ Real.log (Ideal.absNorm q.val : ℝ) := by
      have h3 : (3:ℝ) ≤ Ideal.absNorm q.val := by exact_mod_cast hQ
      exact le_trans (by linarith [Real.log_three_gt_d9] : (1:ℝ) ≤ Real.log 3)
        (Real.log_le_log (by norm_num) h3)
    have hm : (∑ s : ↥S, 1 / (N s : ℝ)) ≤ B * (2 * Real.log (Ideal.absNorm q.val : ℝ)) := by
      have hh := (sieveIdeal_mass K q d).trans (hH _ (by omega))
      rw [← Finset.sum_coe_sort] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (by linarith) hB.le)
    calc
      _ ≤ ∑ s : ↥S, 1 / (N s : ℝ) * (A / (Ideal.absNorm d.val : ℝ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [norm_mul]
        have hw : ‖w s‖ = 1 / (N s : ℝ) := by simp [w, norm_pow]
        rw [hw]
        exact mul_le_mul_of_nonneg_left (hb s _) (by positivity)
      _ ≤ B * (2 * Real.log (Ideal.absNorm q.val : ℝ)) * (A / (Ideal.absNorm d.val : ℝ)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring

end RayClassHeckeMoment
