import RayClassHeckeMoment.MixedError
import RayClassHeckeMoment.WeightedMean

open NumberField Real
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]

private theorem harmonic_coeff_bound (hfin : Module.finrank ℚ K = 2) (d : IntegralIdealNZ K) :
    |moduleEMainCoeff (K := K) d.val| ≤
      (|lambdaK K| * (NumberField.Units.torsionOrder K : ℝ)) / (Ideal.absNorm d.val : ℝ) := by
  have h := classNumberStd_pos K d
  have hd := zero_lt_one.trans_le (one_le_idealNorm K d)
  rw [moduleEMainCoeff, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (eulerPhi K d.val)),
    abs_of_nonneg (by positivity : 0 ≤ (rayClassNumberStd K d.val : ℝ) * (Ideal.absNorm d.val : ℝ)),
    div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ h).mpr ?_) hd.le
  rw [mul_assoc, mul_comm (NumberField.Units.torsionOrder K : ℝ)]
  exact mul_le_mul_of_nonneg_left (eulerPhi_le_rayClassNumberStd_mul K hfin d) (abs_nonneg _)

omit [IsTotallyComplex K] in
private theorem harmonic_interval_subset (d : IntegralIdealNZ K) (C : rayClassGroupStd K d.val)
    (X Y : ℕ) (hXY : X ≤ Y) (s : Finset (Ideal (𝓞 K)))
    (hs : ∀ a ∈ s, X < Ideal.absNorm a ∧ Ideal.absNorm a ≤ Y ∧ classOfIdealStd K d.val a = some C) :
    (∑ a ∈ s, 1 / (Ideal.absNorm a : ℝ)) ≤ uStd K d.val Y C - uStd K d.val X C := by
  classical
  let f (a : Ideal (𝓞 K)) := if classOfIdealStd K d.val a = some C then 1 / (Ideal.absNorm a : ℝ) else 0
  have hsub : idealsUpTo K X ⊆ idealsUpTo K Y := by
    intro a ha
    obtain ⟨h0,hx⟩ := (mem_idealsUpTo K).mp ha
    exact (mem_idealsUpTo K).mpr ⟨h0,hx.trans hXY⟩
  have hsub' : s ⊆ idealsUpTo K Y \ idealsUpTo K X := by
    intro a ha
    obtain ⟨hx,hy,_⟩ := hs a ha
    have h0 : a ≠ 0 := by
      intro he
      subst a
      simp at hx
    exact Finset.mem_sdiff.mpr ⟨(mem_idealsUpTo K).mpr ⟨h0,hy⟩,
      fun h => hx.not_ge ((mem_idealsUpTo K).mp h).2⟩
  change _ ≤ (∑ a ∈ idealsUpTo K Y, f a) - ∑ a ∈ idealsUpTo K X, f a
  rw [← Finset.sum_sdiff_eq_sub hsub]
  refine le_trans (le_of_eq (Finset.sum_congr (s₁ := s) (s₂ := s) rfl
    (g := f) (fun a ha => by simp [f, (hs a ha).2.2]))) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => by split <;> positivity)

/-- 论文第 593 行之后的逐类调和和上界，允许取区间内任意有限子集。 -/
theorem class_harmonic_bound (hfin : Module.finrank ℚ K = 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : IntegralIdealNZ K) (Q : ℝ),
      8 * gapB K ≤ (Ideal.absNorm d.val : ℝ) → 3 ≤ Q → (Ideal.absNorm d.val : ℝ) ≤ Q →
      ∀ (C : rayClassGroupStd K d.val) (s : Finset (Ideal (𝓞 K))),
      (∀ a ∈ s, gapX K d.val < Ideal.absNorm a ∧ (Ideal.absNorm a : ℝ) ≤ Q^2 ∧
        classOfIdealStd K d.val a = some C) →
      (∑ a ∈ s, 1 / (Ideal.absNorm a : ℝ)) ≤ A * Real.log Q / (Ideal.absNorm d.val : ℝ) := by
  obtain ⟨B,hB,hcount⟩ := classCountStd_bound_uniform K hfin
  let L := |lambdaK K| * (NumberField.Units.torsionOrder K : ℝ)
  have hL : 0 ≤ L := by unfold L; positivity
  let R := (B+L)*(256*gapB K)
  have hg := gapB_pos K
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨1 + R + 2*L,by positivity,?_⟩
  intro d Q hd hQ hDQ C s hs
  let D := (Ideal.absNorm d.val : ℝ)
  let X := gapX K d.val
  let Y := ⌊Q^2⌋₊
  let c := moduleEMainCoeff (K := K) d.val
  have hD : 1 ≤ D := one_le_idealNorm K d
  have hD0 := zero_lt_one.trans_le hD
  have hX : 1 ≤ X := gapX_pos K hd
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hX0 := zero_lt_one.trans_le hX'
  have hXD : (X : ℝ) ≤ D := gapX_le_norm K (by linarith [one_le_gapB K])
  have hXY : X ≤ Y := Nat.le_floor (hXD.trans (hDQ.trans (by nlinarith)))
  have hXY' : (X : ℝ) ≤ Y := by exact_mod_cast hXY
  have hQ' := mixed_log_gt_one hQ
  have hc : |c| ≤ L / D := harmonic_coeff_bound K hfin d
  have hlog : log ((Y:ℝ) / X) ≤ 2 * log Q := by
    have hxy := (one_le_div hX0).mpr hXY'
    have hle := (div_le_self (Nat.cast_nonneg Y) hX').trans (Nat.floor_le (sq_nonneg Q))
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (zero_lt_one.trans_le hxy) hle
  have hmain : c * log ((Y:ℝ) / X) ≤ 2*L * log Q / D := by
    have hn := log_nonneg ((one_le_div hX0).mpr hXY')
    exact (mul_le_mul ((le_abs_self c).trans hc) hlog hn (div_nonneg hL hD0.le)).trans_eq (by ring)
  have hrem : (B+|c|)*(256*gapB K/D) ≤ R*log Q/D := by
    have h1 := hc.trans (div_le_self hL hD)
    refine (mul_le_mul_of_nonneg_right (add_le_add_right h1 B) (by positivity : 0 ≤ 256*gapB K/D)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hR hQ'.le) hD0.le
  have h := uStd_abel_error_uniform K hfin d.val d.property hd B hB (hcount _ d.property) hXY C
  refine (harmonic_interval_subset K d C X Y hXY s (fun a ha =>
    ⟨(hs a ha).1, Nat.le_floor (hs a ha).2.1, (hs a ha).2.2⟩)).trans ?_
  have h' := sub_le_iff_le_add.mp ((le_abs_self _).trans h)
  refine h'.trans ((add_le_add hrem hmain).trans ?_)
  change R * log Q / D + 2 * L * log Q / D ≤ (1+R+2*L) * log Q / D
  rw [← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hD0.le

/-- 相同估计的非零理想子类型版本。 -/
theorem class_harmonic_bound_nz (hfin : Module.finrank ℚ K = 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : IntegralIdealNZ K) (Q : ℝ),
      8 * gapB K ≤ (Ideal.absNorm d.val : ℝ) → 3 ≤ Q → (Ideal.absNorm d.val : ℝ) ≤ Q →
      ∀ (C : rayClassGroupStd K d.val) (s : Finset (IntegralIdealNZ K)),
      (∀ a ∈ s, gapX K d.val < Ideal.absNorm a.val ∧ (Ideal.absNorm a.val : ℝ) ≤ Q^2 ∧
        classOfIdealStd K d.val a.val = some C) →
      (∑ a ∈ s, 1 / (Ideal.absNorm a.val : ℝ)) ≤ A * Real.log Q / (Ideal.absNorm d.val : ℝ) := by
  classical
  obtain ⟨A,hA,ha⟩ := class_harmonic_bound K hfin
  refine ⟨A,hA,fun d Q hd hQ hDQ C s hs => ?_⟩
  have H := ha d Q hd hQ hDQ C (s.image Subtype.val) (by
    intro a himg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp himg
    exact hs a ha)
  rw [Finset.sum_image Subtype.val_injective.injOn] at H
  exact H

end RayClassHeckeMoment
