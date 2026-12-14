import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

open MeasureTheory Pointwise
open scoped BigOperators


/-!
# 圆盘格点计数：一般二维实内积空间版本

圆盘格点计数已经在 `ℂ` 上证明过。但理想格形在 Mathlib 里是
`mixedEmbedding.idealLattice K I : Submodule ℤ (mixedSpace K)`，
而 `mixedSpace K` 对虚二次域是二维实内积空间，不是 `ℂ`。

本文件把整条链推广到任意二维实内积空间 `E`。与 `ℂ` 版的唯一实质差别是
圆盘面积：用 `Measure.addHaar_ball` 代替 `Complex.volume_ball`。

## 与 Mathlib 的接口

- 球体积：`volume (ball 0 r) = ofReal (r ^ finrank) * volume (ball 0 1)`，`finrank = 2` 时是 `r²`
- 球有限测度：作为显式假设 `hvol1_top` 传入（在具体空间里由紧性给出）
-/


namespace RayClassHeckeMoment

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Nontrivial E]

variable [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
variable [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)]

variable {b : Module.Basis (Fin 2) ℝ E}

/-! ## 定义 -/

/-- 基本域。 -/
def fundDomG (b : Module.Basis (Fin 2) ℝ E) : Set E := ZSpan.fundamentalDomain b

/-- 格点集。 -/
def latticeSetG (b : Module.Basis (Fin 2) ℝ E) : Set E :=
  (Submodule.span ℤ (Set.range b) : Set E)

/-- 协体积。 -/
noncomputable def covolG (b : Module.Basis (Fin 2) ℝ E) : ℝ := volume.real (fundDomG b)

/-- 直径常数。 -/
noncomputable def diamConstG (b : Module.Basis (Fin 2) ℝ E) : ℝ := ∑ i, ‖b i‖

omit [ProperSpace E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem diamConstG_nonneg (b : Module.Basis (Fin 2) ℝ E) : 0 ≤ diamConstG b :=
  Finset.sum_nonneg fun i _ => norm_nonneg (b i)

omit [ProperSpace E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem covolG_nonneg (b : Module.Basis (Fin 2) ℝ E) : 0 ≤ covolG b := by
  rw [covolG]; positivity

/-! ## 基本域的范数界 -/

omit [ProperSpace E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem norm_le_diamConstG {x : E} (hx : x ∈ fundDomG b) : ‖x‖ ≤ diamConstG b := by
  have hfix : ZSpan.fract b x = x := (ZSpan.fract_eq_self (b := b) (x := x)).mpr hx
  rw [← hfix]
  exact ZSpan.norm_fract_le (b := b) x

/-! ## 格点在有界集内有限 -/

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem finite_lattice_inter_ballG (R : ℝ) :
    {l : E | l ∈ latticeSetG b ∧ ‖l‖ ≤ R}.Finite := by
  have hbdd : Bornology.IsBounded (Metric.closedBall (0 : E) R) := Metric.isBounded_closedBall
  have h := ZSpan.setFinite_inter (b := b) hbdd
  apply h.subset
  intro l hl
  simp only [Set.mem_inter_iff]
  exact ⟨Metric.mem_closedBall.mpr (by simpa using hl.2), hl.1⟩

/-! ## 平移的测度 -/

omit [ProperSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem volume_image_addG (l : E) :
    volume ((fun x : E => x + l) '' fundDomG b) = volume (fundDomG b) := by
  have h2 : (fun x : E => x + l) '' fundDomG b = (fun x : E => x - l) ⁻¹' fundDomG b := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hsub : x - l = y := by rw [← hyx]; abel
      rwa [hsub]
    · intro hx; exact ⟨x - l, hx, by abel⟩
  rw [h2]
  simp [sub_eq_add_neg]

omit [ProperSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem measurableSet_vadd_fundDomG (l : E) :
    MeasurableSet (l +ᵥ (fundDomG b : Set E)) := by
  have hF : MeasurableSet (fundDomG b) := ZSpan.fundamentalDomain_measurableSet b
  have heq : (l +ᵥ (fundDomG b : Set E)) = (fun x : E => x - l) ⁻¹' fundDomG b := by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, hyx⟩; rw [← hyx]; abel_nf; exact hy
    · intro hx; exact ⟨x - l, hx, by abel⟩
  rw [heq]
  exact hF.preimage (by fun_prop : Measurable fun x : E => x - l)

/-! ## 有限并的测度 -/

/-- 格点类型。 -/
abbrev LatticePtG (b : Module.Basis (Fin 2) ℝ E) := ↥(Submodule.span ℤ (Set.range b))

omit [ProperSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem volume_vadd_fundDomG (l : LatticePtG b) :
    volume ((l : E) +ᵥ (fundDomG b : Set E)) = volume (fundDomG b) := by
  have h : ((l : E) +ᵥ (fundDomG b : Set E)) = (fun x : E => x + (l : E)) '' fundDomG b := by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, hyx⟩; exact ⟨y, hy, by rw [add_comm]; exact hyx⟩
    · rintro ⟨y, hy, hyx⟩; exact ⟨y, hy, by rw [add_comm]; exact hyx⟩
  rw [h]
  exact volume_image_addG (l : E)

omit [ProperSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem measurableSet_vadd_fundDomG' (l : LatticePtG b) :
    MeasurableSet ((l : E) +ᵥ (fundDomG b : Set E)) :=
  measurableSet_vadd_fundDomG (l : E)

omit [ProperSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem volume_biUnion_vadd_fundDomG (T : Finset (LatticePtG b)) :
    volume (⋃ l ∈ T, ((l : E) +ᵥ (fundDomG b : Set E))) = T.card * volume (fundDomG b) := by
  have hdisj : (↑T : Set (LatticePtG b)).Pairwise
      (Function.onFun (AEDisjoint volume) (fun l => ((l : E) +ᵥ (fundDomG b : Set E)))) := by
    intro a _ c _ hac
    exact (ZSpan.isAddFundamentalDomain b volume).aedisjoint hac
  have hmeas : ∀ l ∈ T, NullMeasurableSet ((l : E) +ᵥ (fundDomG b : Set E)) volume :=
    fun l _ => (measurableSet_vadd_fundDomG' l).nullMeasurableSet
  rw [measure_biUnion_finset₀ hdisj hmeas]
  simp only [volume_vadd_fundDomG, Finset.sum_const]
  ring

/-! ## 计数函 -/

/-- 半径 `R` 内的格点。 -/
noncomputable def latticeBallG (R : ℝ) : Finset (LatticePtG b) :=
  let h := finite_lattice_inter_ballG (b := b) R
  h.toFinset.attach.map
    ⟨fun x => ⟨x.1, (h.mem_toFinset.mp x.2).1⟩,
      by
        intro a c hac
        simp only [Subtype.mk.injEq] at hac
        exact Subtype.ext hac⟩

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem mem_latticeBallG {R : ℝ} {l : LatticePtG b} :
    l ∈ latticeBallG (b := b) R ↔ ‖(l : E)‖ ≤ R := by
  constructor
  · intro hl
    simp only [latticeBallG, Finset.mem_map] at hl
    obtain ⟨x, _, hx⟩ := hl
    have h1 := (finite_lattice_inter_ballG (b := b) R).mem_toFinset.mp x.2
    rw [← hx]
    exact h1.2
  · intro hl
    simp only [latticeBallG, Finset.mem_map]
    refine ⟨⟨(l : E), (finite_lattice_inter_ballG (b := b) R).mem_toFinset.mpr ?_⟩,
      Finset.mem_attach _ _, ?_⟩
    · exact ⟨l.2, hl⟩
    · simp

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem latticeBallG_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    latticeBallG (b := b) R₁ ⊆ latticeBallG (b := b) R₂ := by
  intro l hl
  rw [mem_latticeBallG] at hl ⊢
  linarith

/-! ## 圆盘体积（一般空间） -/

omit [ProperSpace E] [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem volume_real_ballG (r : ℝ) (hr : 0 ≤ r) (hE : Module.finrank ℝ E = 2) :
    volume.real (Metric.ball (0 : E) r) = r ^ 2 * volume.real (Metric.ball (0 : E) 1) := by
  have h := Measure.addHaar_ball (volume : Measure E) (0 : E) hr
  rw [hE] at h
  rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    measureReal_def]

omit [ProperSpace E] [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
/-- 球的测度有限（由 `hvol1_top` 传递）。 -/
theorem ball_ne_topG (r : ℝ) (hr : 0 ≤ r) (hE : Module.finrank ℝ E = 2)
    (hvol1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤) :
    volume (Metric.ball (0 : E) r) ≠ ⊤ := by
  rw [Measure.addHaar_ball (volume : Measure E) (0 : E) hr, hE]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol1_top

/-! ## 上界 -/

theorem card_mul_covolG_le (R : ℝ) (hR : 0 ≤ R) (hE : Module.finrank ℝ E = 2)
    (hvol1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤) :
    ((latticeBallG (b := b) R).card : ℝ) * covolG b
      ≤ volume.real (Metric.ball (0 : E) 1) * (R + diamConstG b + 1) ^ 2 := by
  have hdnn : 0 ≤ diamConstG b := diamConstG_nonneg b
  have hsub : (⋃ l ∈ latticeBallG (b := b) R, ((l : E) +ᵥ (fundDomG b : Set E)))
      ⊆ Metric.ball (0 : E) (R + diamConstG b + 1) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_vadd_set] at hx
    obtain ⟨l, hl, y, hy, rfl⟩ := hx
    have hl' : ‖(l : E)‖ ≤ R := mem_latticeBallG.mp hl
    have hy' : ‖y‖ ≤ diamConstG b := norm_le_diamConstG hy
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖(l : E) +ᵥ y‖ = ‖(l : E) + y‖ := by rw [vadd_eq_add]
      _ ≤ ‖(l : E)‖ + ‖y‖ := norm_add_le _ _
      _ ≤ R + diamConstG b := by linarith
      _ < R + diamConstG b + 1 := by linarith
  have htop : volume (Metric.ball (0 : E) (R + diamConstG b + 1)) ≠ ⊤ :=
    ball_ne_topG _ (by linarith) hE hvol1_top
  have hreal : volume.real (⋃ l ∈ latticeBallG (b := b) R,
      ((l : E) +ᵥ (fundDomG b : Set E)))
      ≤ volume.real (Metric.ball (0 : E) (R + diamConstG b + 1)) :=
    MeasureTheory.measureReal_mono hsub htop
  have hunion : volume.real (⋃ l ∈ latticeBallG (b := b) R,
      ((l : E) +ᵥ (fundDomG b : Set E)))
      = ((latticeBallG (b := b) R).card : ℝ) * covolG b := by
    rw [measureReal_def, volume_biUnion_vadd_fundDomG, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    simp [covolG, measureReal_def]
  rw [hunion, volume_real_ballG _ (by positivity) hE] at hreal
  calc ((latticeBallG (b := b) R).card : ℝ) * covolG b
      ≤ (R + diamConstG b + 1) ^ 2 * volume.real (Metric.ball (0 : E) 1) := hreal
    _ = volume.real (Metric.ball (0 : E) 1) * (R + diamConstG b + 1) ^ 2 := by ring

/-! ## 几何分解 -/

omit [ProperSpace E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem exists_lattice_of_mem_ballG {R : ℝ} {x : E} (hx : x ∈ Metric.ball (0 : E) R) :
    ∃ l : LatticePtG b, ‖(l : E)‖ ≤ R + diamConstG b ∧
      ∃ y ∈ fundDomG b, y + (l : E) = x := by
  obtain ⟨v, hv, _⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (b := b) x
  have hv' : (v : E) +ᵥ x ∈ fundDomG b := hv
  refine ⟨-v, ?_, ⟨(v : E) +ᵥ x, hv', ?_⟩⟩
  · rw [Submodule.coe_neg, norm_neg]
    have h1 : ‖(v : E) +ᵥ x‖ ≤ diamConstG b := norm_le_diamConstG hv'
    have h2 : ‖(v : E)‖ ≤ ‖(v : E) +ᵥ x‖ + ‖x‖ := by
      have h := norm_sub_le ((v : E) +ᵥ x) x
      rw [vadd_eq_add, add_sub_cancel_right] at h
      exact h
    have hxle : ‖x‖ ≤ R := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact le_of_lt hx
    linarith
  · show ((v : E) +ᵥ x) + -(v : E) = x
    rw [vadd_eq_add]; abel

/-! ## 下界 -/

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem ball_subset_biUnionG (R : ℝ) :
    Metric.ball (0 : E) R ⊆
      ⋃ l ∈ latticeBallG (b := b) (R + diamConstG b), ((l : E) +ᵥ (fundDomG b : Set E)) := by
  intro x hx
  obtain ⟨l, hl, y, hy, hyl⟩ := exists_lattice_of_mem_ballG (b := b) hx
  refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨mem_latticeBallG.mpr hl, ?_⟩⟩
  refine Set.mem_vadd_set.mpr ⟨y, hy, ?_⟩
  rw [vadd_eq_add, add_comm, hyl]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Nontrivial E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure E)] in
theorem biUnion_subset_ballG (R : ℝ) :
    (⋃ l ∈ latticeBallG (b := b) R, ((l : E) +ᵥ (fundDomG b : Set E)))
      ⊆ Metric.ball (0 : E) (R + diamConstG b + 1) := by
  intro x hx
  simp only [Set.mem_iUnion, Set.mem_vadd_set] at hx
  obtain ⟨l, hl, y, hy, rfl⟩ := hx
  have hl' : ‖(l : E)‖ ≤ R := mem_latticeBallG.mp hl
  have hy' : ‖y‖ ≤ diamConstG b := norm_le_diamConstG hy
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖(l : E) +ᵥ y‖ = ‖(l : E) + y‖ := by rw [vadd_eq_add]
    _ ≤ ‖(l : E)‖ + ‖y‖ := norm_add_le _ _
    _ ≤ R + diamConstG b := by linarith
    _ < R + diamConstG b + 1 := by linarith

theorem volume_ball_le_card_mul_covolG (R : ℝ) (hR : 0 ≤ R) (hE : Module.finrank ℝ E = 2)
    (hvol1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤) :
    volume.real (Metric.ball (0 : E) R)
      ≤ ((latticeBallG (b := b) (R + diamConstG b)).card : ℝ) * covolG b := by
  have hdnn : 0 ≤ diamConstG b := diamConstG_nonneg b
  have htop : volume (Metric.ball (0 : E) (R + diamConstG b + diamConstG b + 1)) ≠ ⊤ :=
    ball_ne_topG _ (by linarith) hE hvol1_top
  have htopU : volume (⋃ l ∈ latticeBallG (b := b) (R + diamConstG b),
      ((l : E) +ᵥ (fundDomG b : Set E))) ≠ ⊤ :=
    ne_top_of_le_ne_top htop (measure_mono (biUnion_subset_ballG (b := b) (R + diamConstG b)))
  have hreal : volume.real (Metric.ball (0 : E) R)
      ≤ volume.real (⋃ l ∈ latticeBallG (b := b) (R + diamConstG b),
        ((l : E) +ᵥ (fundDomG b : Set E))) :=
    MeasureTheory.measureReal_mono (ball_subset_biUnionG (b := b) R) htopU
  have hunion : volume.real (⋃ l ∈ latticeBallG (b := b) (R + diamConstG b),
      ((l : E) +ᵥ (fundDomG b : Set E)))
      = ((latticeBallG (b := b) (R + diamConstG b)).card : ℝ) * covolG b := by
    rw [measureReal_def, volume_biUnion_vadd_fundDomG, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    simp [covolG, measureReal_def]
  rw [hunion] at hreal
  exact hreal

/-! ## 最终误差估计 -/

theorem disc_counting_general (R : ℝ) (hR : 0 ≤ R) (hE : Module.finrank ℝ E = 2)
    (hvol1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤)
    (hRd : diamConstG b ≤ R) :
    |((latticeBallG (b := b) R).card : ℝ) * covolG b
        - volume.real (Metric.ball (0 : E) 1) * R ^ 2|
      ≤ 12 * volume.real (Metric.ball (0 : E) 1) *
          (2 * R * (diamConstG b + 1) + (diamConstG b + 1) ^ 2) := by
  set d := diamConstG b with hd
  have hdnn : 0 ≤ d := by rw [hd]; exact diamConstG_nonneg b
  have hvol1 : 0 ≤ volume.real (Metric.ball (0 : E) 1) := by positivity
  have hR'd : 0 ≤ R - d := by linarith
  -- 下界：先在半径 R - d 处用下界
  have hlow : volume.real (Metric.ball (0 : E) 1) * (R - d) ^ 2
      ≤ ((latticeBallG (b := b) R).card : ℝ) * covolG b := by
    have h := volume_ball_le_card_mul_covolG (b := b) (R - d) hR'd hE hvol1_top
    rw [show R - d + diamConstG b = R from by rw [hd]; ring] at h
    rw [volume_real_ballG _ hR'd hE] at h
    have hcomm : (R - d) ^ 2 * volume.real (Metric.ball (0 : E) 1)
        = volume.real (Metric.ball (0 : E) 1) * (R - d) ^ 2 := mul_comm _ _
    linarith [h, hcomm]
  have hlow2 : volume.real (Metric.ball (0 : E) 1) * (R - d) ^ 2
      ≤ ((latticeBallG (b := b) R).card : ℝ) * covolG b := hlow
  -- 上界
  have hup := card_mul_covolG_le (b := b) R hR hE hvol1_top
  -- 合并
  rw [abs_sub_le_iff]
  constructor
  · have hexp1 : (R + d + 1) ^ 2 = R ^ 2 + (2 * R * (d + 1) + (d + 1) ^ 2) := by ring
    nlinarith [hup, hexp1, hR, hdnn, hvol1]
  · have hexp2 : R ^ 2 - (R - d) ^ 2 = 2 * R * d - d ^ 2 := by ring
    have key : volume.real (Metric.ball (0 : E) 1) * R ^ 2
        - ((latticeBallG (b := b) R).card : ℝ) * covolG b
        ≤ volume.real (Metric.ball (0 : E) 1) * (R ^ 2 - (R - d) ^ 2) := by
      nlinarith [hlow2, hvol1]
    rw [hexp2] at key
    have hmono2 : 2 * R * d - d ^ 2 ≤ 2 * R * (d + 1) + (d + 1) ^ 2 := by
      nlinarith [hR, hdnn]
    nlinarith [key, hmono2, hvol1, hR, hdnn]

end General

end RayClassHeckeMoment

/-
# `J_2` 的主项抵消与误差界（论文 §6 的代数核心）

## 论文的推理

`J_2(x)` 形如 `Σ_a w_a · (M_a(x) − M_a(X))`，其中 `M_a(t)` 是射线类 `[a]` 中范数 ≤ t 的整理想计数。

由引理 2.1（本工程的 `RayCountAsymptotic`），

```
M_a(t) = c_Q·t + E_a(t),    |E_a(t)| ≤ C(√(t/Q) + 1)
```

**关键观察：主项系数 `c_Q = λ_K φ_K/(h_𝔮 Q)` 对所有射线类相同。**
所以加权差里主项恰好抵消，只剩误差项。这是 §6 能让 `I_2 = O_K(log Q)` 的原因。

## 本文件

把这一层代数完全证出来，不依赖理想格形的具体实现。
-/

namespace RayClassHeckeMoment


/-- **主项抵消**：每一族减去同一个主项 `c·t` 后，加权和的主项消失。

```
Σ_a w_a·(M_a(x) − M_a(X) − c(x−X))
  = Σ_a w_a·((M_a(x) − c·x) − (M_a(X) − c·X))
```

纯代数恒等式，逐项 `ring`。 -/
theorem main_cancellation {ι : Type*} (s : Finset ι) (w : ι → ℝ) (M : ι → ℝ → ℝ)
    (c x X : ℝ) :
    ∑ a ∈ s, w a * (M a x - M a X - c * (x - X))
      = ∑ a ∈ s, w a * ((M a x - c * x) - (M a X - c * X)) := by
  refine Finset.sum_congr rfl ?_
  intro a _
  ring

/-- **加权误差界**：权重非负时，加权和的绝对值不超过权重和乘逐项上界。 -/
theorem weighted_error_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ) (E : ι → ℝ)
    (K : ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (hE : ∀ a ∈ s, |E a| ≤ K) :
    |∑ a ∈ s, w a * E a| ≤ K * ∑ a ∈ s, w a := by
  calc |∑ a ∈ s, w a * E a| ≤ ∑ a ∈ s, |w a * E a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ s, w a * |E a| := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [abs_mul, abs_of_nonneg (hw a ha)]
    _ ≤ ∑ a ∈ s, w a * K := by
        refine Finset.sum_le_sum ?_
        intro a ha
        exact mul_le_mul_of_nonneg_left (hE a ha) (hw a ha)
    _ = (∑ a ∈ s, w a) * K := (Finset.sum_mul ..).symm
    _ = K * ∑ a ∈ s, w a := by ring

/-- **`J_2` 的误差界**（论文 §6 的核心估计）。

若每族的计数都满足引理 2.1 的形状，且主项系数 `c` 与 `a` 无关，则

```
|Σ_a w_a·(M_a(x) − M_a(X)) − c(x−X)·Σ_a w_a|
  ≤ K·(√(x/Q) + √(X/Q) + 2)·Σ_a w_a
```

主项系数相同是这里的关键——不同族的主项互相抵消，只剩误差。 -/
theorem J2_bound_from_counting {ι : Type*} (s : Finset ι) (w : ι → ℝ) (M : ι → ℝ → ℝ)
    (c Q x X K : ℝ) (_hK : 0 ≤ K) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hM : ∀ a ∈ s, ∀ t : ℝ, 1 ≤ t → |M a t - c * t| ≤ K * (Real.sqrt (t / Q) + 1))
    (hx : 1 ≤ x) (hX : 1 ≤ X) :
    |∑ a ∈ s, w a * (M a x - M a X) - c * (x - X) * ∑ a ∈ s, w a|
      ≤ K * (Real.sqrt (x / Q) + Real.sqrt (X / Q) + 2) * ∑ a ∈ s, w a := by
  -- 把 `c(x−X)·Σw` 摊进求和，再用主项抵消
  have hcancel : ∑ a ∈ s, w a * (M a x - M a X) - c * (x - X) * ∑ a ∈ s, w a
      = ∑ a ∈ s, w a * ((M a x - c * x) - (M a X - c * X)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _
    ring
  rw [hcancel]
  -- 逐项界
  have hE : ∀ a ∈ s, |(M a x - c * x) - (M a X - c * X)|
      ≤ K * (Real.sqrt (x / Q) + Real.sqrt (X / Q) + 2) := by
    intro a ha
    have h1 := hM a ha x hx
    have h2 := hM a ha X hX
    have htri : |(M a x - c * x) - (M a X - c * X)|
        ≤ |M a x - c * x| + |M a X - c * X| := by
      rw [sub_eq_add_neg]
      calc |(M a x - c * x) + -(M a X - c * X)|
          ≤ |M a x - c * x| + |-(M a X - c * X)| := abs_add_le _ _
        _ = |M a x - c * x| + |M a X - c * X| := by rw [abs_neg]
    have heq : K * (Real.sqrt (x / Q) + 1) + K * (Real.sqrt (X / Q) + 1)
        = K * (Real.sqrt (x / Q) + Real.sqrt (X / Q) + 2) := by ring
    linarith [htri, h1, h2, heq]
  exact weighted_error_bound s w
    (fun a => (M a x - c * x) - (M a X - c * X))
    (K * (Real.sqrt (x / Q) + Real.sqrt (X / Q) + 2)) hw hE

end RayClassHeckeMoment

/-
# 引理 2.1 的两步计算（论文第 177–210 行）

论文取 `Λ = 𝔮𝔟⁻¹`，其协体积为

```
covol(Λ) = (√|D_K|/2)·(Q/N𝔟)
```

半径 `R = √(x/N𝔟)` 的圆盘面积除以协体积等于

```
πR²/covol(Λ) = (2π/√|D_K|)·(x/Q)
```

以及误差项中

```
R/λ₁(Λ) ≪ √(x/N𝔟)/√(Q/N𝔟) = √(x/Q)
```

本文件把这两个**纯代数计算**证出来。协体积公式本身作为前提代入。
-/

namespace RayClassHeckeMoment

/-- **圆盘面积除以协体积**（论文第 182–186 行）。

`πR²/covol(Λ) = (2π/√|D_K|)·(x/Q)`。 -/
theorem disc_area_div_covolume (D Q x Nb : ℝ)
    (hD : 0 < Real.sqrt D) (hQ : Q ≠ 0) (hNb : Nb ≠ 0) :
    Real.pi * (x / Nb) / (Real.sqrt D / 2 * (Q / Nb)) =
      2 * Real.pi * x / (Real.sqrt D * Q) := by
  field_simp

/-- **误差项的一致性**（论文第 205–210 行）。

`R/λ₁(Λ) = √(x/N𝔟)/(c·√(Q/N𝔟)) = √(x/Q)/c`。

`N𝔟` 在分子分母里约掉，误差只依赖 `x/Q`——**这就是「对 𝔟 和 𝔮 一致」的来源**。 -/
theorem ratio_R_lambda1 (x Q Nb c : ℝ) (hx : 0 ≤ x) (hQ : 0 < Q) (hNb : 0 < Nb) (hc : 0 < c) :
    Real.sqrt (x / Nb) / (c * Real.sqrt (Q / Nb)) = Real.sqrt (x / Q) / c := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hQNb : Real.sqrt (Q / Nb) ≠ 0 := by
    apply ne_of_gt
    exact Real.sqrt_pos.mpr (by positivity)
  have h1 : (0:ℝ) ≤ x / Q := by positivity
  have key : Real.sqrt (x / Nb) = Real.sqrt (x / Q) * Real.sqrt (Q / Nb) := by
    rw [← Real.sqrt_mul h1 (Q / Nb)]
    congr 1
    field_simp
  rw [key]
  field_simp

/-- 推论：若 `√(x/Q)/c ≤ C`，则 `R/λ₁(Λ) ≤ C`（误差与 `N𝔟` 无关）。 -/
theorem ratio_R_lambda1_le (x Q Nb c C : ℝ) (hx : 0 ≤ x) (hQ : 0 < Q) (hNb : 0 < Nb)
    (hc : 0 < c) (hbound : Real.sqrt (x / Q) / c ≤ C) :
    Real.sqrt (x / Nb) / (c * Real.sqrt (Q / Nb)) ≤ C := by
  rw [ratio_R_lambda1 x Q Nb c hx hQ hNb hc]
  exact hbound

end RayClassHeckeMoment
