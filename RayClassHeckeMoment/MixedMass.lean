import RayClassHeckeMoment.MixedShortAux

open NumberField
noncomputable section
namespace RayClassHeckeMoment
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

private theorem mass_dvd_subset (T : ℕ) {a b : Ideal (𝓞 K)} (ha : a ∈ idealsUpTo K T)
    (hb : b ∣ a) : b ∈ idealsUpTo K T := by
  obtain ⟨h0,hT⟩ := (mem_idealsUpTo K).mp ha
  exact (mem_idealsUpTo K).mpr ⟨fun h => h0 (zero_dvd_iff.mp (h ▸ hb)),
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h0))
      (Ideal.absNorm.map_dvd hb)).trans hT⟩

private theorem mass_multiples (T : ℕ) (b : Ideal (𝓞 K)) (hb : b ≠ 0) :
    (∑ a ∈ (idealsUpTo K T).filter (fun a => b ∣ a), 1 / (Ideal.absNorm a : ℝ)) ≤
      1 / (Ideal.absNorm b : ℝ) * Hq K T := by
  let S := (idealsUpTo K T).filter (fun c => b*c ∈ idealsUpTo K T)
  have h : S.image (fun c => b*c) = (idealsUpTo K T).filter (fun a => b ∣ a) := by
    ext a
    constructor
    · intro ha
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, dvd_mul_right _ _⟩
    · intro ha
      obtain ⟨ha,c,rfl⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr
        ⟨mass_dvd_subset K T ha (dvd_mul_left _ _),ha⟩, rfl⟩
  rw [← h, Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hb h), Hq, Finset.mul_sum]
  simp only [map_mul, Nat.cast_mul, one_div_mul_one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)

/-- 有序分解的乘积范数不超过 T 时，各因子的范数也不超过 T。 -/
theorem divisorK_harmonic_mass (r T : ℕ) :
    ∑ a ∈ idealsUpTo K T, divisorK K (r : ℝ) a / (Ideal.absNorm a : ℝ) ≤ (Hq K T)^r := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    by_cases h : (⊤ : Ideal (𝓞 K)) ∈ idealsUpTo K T
    · rw [Finset.sum_eq_single_of_mem _ h]
      · simp
      · exact fun a ha hn => by rw [divisorK_at_zero K ((mem_idealsUpTo K).mp ha).1 hn, zero_div]
    · rw [Finset.sum_eq_zero (fun a ha => by
        rw [divisorK_at_zero K ((mem_idealsUpTo K).mp ha).1 (fun e => h (e ▸ ha)), zero_div])]
      exact zero_le_one
  | succ r ih =>
    let S := idealsUpTo K T
    have e (a : Ideal (𝓞 K)) (ha : a ∈ S) : idealDivisors K a = S.filter (fun b => b ∣ a) := by
      ext b
      rw [mem_idealDivisors K ((mem_idealsUpTo K).mp ha).1, Finset.mem_filter]
      exact ⟨fun h => ⟨mass_dvd_subset K T ha h,h⟩,And.right⟩
    calc
      _ = ∑ a ∈ S, ∑ b ∈ S, if b ∣ a then divisorK K r b * (1 / (Ideal.absNorm a : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← divisorK_convolution K r a ((mem_idealsUpTo K).mp ha).1, e a ha,
          Finset.sum_div, ← Finset.sum_filter]
        simp only [mul_one_div]
      _ ≤ (∑ b ∈ S, divisorK K (r : ℝ) b / (Ideal.absNorm b : ℝ)) * Hq K T := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_le_sum fun b hb => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum, ← mul_one_div (divisorK K _ _), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mass_multiples K T b ((mem_idealsUpTo K).mp hb).1)
          (divisorK_nonneg K (Nat.cast_nonneg _) _)
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (by unfold Hq; positivity)

theorem mixedClassCoeff_mass (q d : IntegralIdealNZ K) [Fintype (rayClassGroupStd K d.val)]
    (hdq : d.val ∣ q.val) (r T : ℕ) :
    ∑ x, ‖mixedClassCoeff K q d hdq r T x‖ ≤ (Hq K T)^r := by
  let g := fun a : CoprimeIdealNZ K q.val => coprimeClass K d.val (toCoprimeD K q d hdq a)
  let f := fun a : Ideal (𝓞 K) => divisorK K r a / (Ideal.absNorm a : ℝ)
  have hf (a) : 0 ≤ f a := div_nonneg (divisorK_nonneg K (Nat.cast_nonneg _) _) (by positivity)
  calc
    _ ≤ ∑ x, ∑ a ∈ (shortCoprime K q.val T).filter (fun a => g a = x), f a.val := by
      refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (hf a.val)]
    _ = ∑ a ∈ shortCoprime K q.val T, f a.val :=
      Finset.sum_fiberwise_of_maps_to (g := g) (fun a _ => Finset.mem_univ _) _
    _ ≤ ∑ a ∈ idealsUpTo K T, f a := by
      rw [← Finset.sum_image Subtype.val_injective.injOn]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hf a)
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact (mem_idealsUpTo K).mpr ⟨b.property.1, (mem_shortCoprime K _ _ _).mp hb⟩
    _ ≤ _ := divisorK_harmonic_mass K r T

theorem mixedClassCoeff_mass_log : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (q d : IntegralIdealNZ K) [Fintype (rayClassGroupStd K d.val)]
      (hdq : d.val ∣ q.val) (r T Q : ℕ), 3 ≤ Q → T ≤ Q →
      ∑ x, ‖mixedClassCoeff K q d hdq r T x‖ ≤ (C * Real.log (Q : ℝ))^r := by
  obtain ⟨B,hB,H⟩ := exists_Hq_log_bound K
  refine ⟨2*B+1, by linarith, ?_⟩
  intro q d inst hdq r T Q hQ hT
  have hl : 1 ≤ Real.log (Q : ℝ) := le_trans (by linarith [Real.log_three_gt_d9] : (1:ℝ) ≤ Real.log 3)
    (Real.log_le_log (by norm_num) (by exact_mod_cast hQ))
  refine (mixedClassCoeff_mass K q d hdq r T).trans (pow_le_pow_left₀ (by unfold Hq; positivity) ?_ _)
  exact ((Hq_mono_log K hT).trans (H Q (by omega))).trans (by nlinarith)

end RayClassHeckeMoment
