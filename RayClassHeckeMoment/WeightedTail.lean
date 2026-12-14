import RayClassHeckeMoment.DivisorSummable

open NumberField Filter
noncomputable section
namespace RayClassHeckeMoment

variable (K : Type*) [Field K] [NumberField K]

/-- 论文第 853–856 行。对任意有限截断，复权级数的余项由实级数的余项控制。 -/
theorem weighted_tail_le (f : IntegralIdealNZ K → ℝ) (hf : ∀ a, 0 ≤ f a) (hs : Summable f)
    (s : Finset (IntegralIdealNZ K)) (w : IntegralIdealNZ K → ℂ) (hw : ∀ a, ‖w a‖ ≤ 1) :
    ‖(∑' a, (f a : ℂ) * w a) - ∑ a ∈ s, (f a : ℂ) * w a‖ ≤
      (∑' a, f a) - ∑ a ∈ s, f a := by
  let g (a : IntegralIdealNZ K) := (f a : ℂ) * w a
  have hbound (a) : ‖g a‖ ≤ f a := by
    unfold g
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf a)]
    exact mul_le_of_le_one_right (hf a) (hw a)
  have hg : Summable g := hs.of_norm_bounded hbound
  let T : Set (IntegralIdealNZ K) := (↑s)ᶜ
  have ht := (hg.subtype T).norm
  change ‖(∑' a, g a) - ∑ a ∈ s, g a‖ ≤ _
  rw [← hg.sum_add_tsum_compl (s := s), ← hs.sum_add_tsum_compl (s := s),
    add_sub_cancel_left, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (fun a => hbound a.val) (hs.subtype T))

/-- 截断集合只依赖 f 和 ε。 -/
theorem weighted_tail_uniform (f : IntegralIdealNZ K → ℝ) (hf : ∀ a, 0 ≤ f a) (hs : Summable f)
    (ε : ℝ) (he : 0 < ε) :
    ∃ t : Finset (IntegralIdealNZ K), ∀ s : Finset (IntegralIdealNZ K), t ⊆ s →
      ∀ w : IntegralIdealNZ K → ℂ, (∀ a, ‖w a‖ ≤ 1) →
        ‖(∑' a, (f a : ℂ) * w a) - ∑ a ∈ s, (f a : ℂ) * w a‖ < ε := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hs.hasSum ε he)
  refine ⟨t, fun s hts w hw => (weighted_tail_le K f hf hs s w hw).trans_lt ?_⟩
  have h := ht s hts
  rw [dist_comm, Real.dist_eq] at h
  exact (le_abs_self _).trans_lt h

/-- 任意包含全部小范数理想的有限集都可作截断集合。 -/
theorem weighted_tail_norm_uniform (f : IntegralIdealNZ K → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hs : Summable f) (ε : ℝ) (he : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ s : Finset (IntegralIdealNZ K),
      (∀ a : IntegralIdealNZ K, Ideal.absNorm a.val ≤ X → a ∈ s) →
      ∀ w : IntegralIdealNZ K → ℂ, (∀ a, ‖w a‖ ≤ 1) →
        ‖(∑' a, (f a : ℂ) * w a) - ∑ a ∈ s, (f a : ℂ) * w a‖ < ε := by
  obtain ⟨t, ht⟩ := weighted_tail_uniform K f hf hs ε he
  let N (a : IntegralIdealNZ K) := Ideal.absNorm a.val
  exact ⟨t.sup N, fun _ hX s hsub => ht s fun a ha =>
    hsub a ((Finset.le_sup (f := N) ha).trans hX)⟩

end RayClassHeckeMoment
