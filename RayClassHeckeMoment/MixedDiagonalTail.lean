import RayClassHeckeMoment.MixedDiagonalAux

open NumberField
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

private theorem mixed_tail_bound_raw (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ u v : ℕ, u ≤ m → v ≤ m → ∀ q : IntegralIdealNZ K,
      3 ≤ Ideal.absNorm q.val → ∀ X : ℕ, 1 ≤ X → (X : ℝ) ≤ (Ideal.absNorm q.val : ℝ) →
      (∑' a, mixedTerm K u v a) - (∑ a ∈ shortSet K X, mixedTerm K u v a) ≤
        R * mixedError m ε (Ideal.absNorm q.val : ℝ) / X := by
  classical
  obtain ⟨A,B,s,hA,hB,hs,hterm⟩ := DiagTail.term_bound K m hm ε he
  obtain ⟨C,hC,hSq⟩ := DiagTail.square_tail K
  let f := fun a : IntegralIdealNZ K => 1 / (Ideal.absNorm a.val : ℝ)^s
  have hf : Summable f := summable_norm_rpow K _ hs
  have hf0 (a) : 0 ≤ f a := by unfold f; positivity
  let M := ∑' a, f a
  have hM : 0 ≤ M := tsum_nonneg hf0
  refine ⟨A*C+B*M, by positivity, ?_⟩
  intro u v hu hv q hq X hx hxq
  let Q := (Ideal.absNorm q.val : ℝ)
  let E := mixedError m ε Q
  have hQ : 3 ≤ Q := by unfold Q; exact_mod_cast hq
  have hE : 1 ≤ E := mixedError_ge_one hm he.le hQ
  have hE0 := zero_lt_one.trans_le hE
  have hX : (0:ℝ) < X := by exact_mod_cast hx
  change _ ≤ (A*C+B*M)*E / X
  rw [sub_le_iff_le_add]
  apply (mixedTerm_summable K u v).tsum_le_of_sum_le
  intro t
  let S := shortSet K X
  let U := t ∪ S
  have hSU : S ⊆ U := Finset.subset_union_right
  have htU : t ⊆ U := Finset.subset_union_left
  refine (Finset.sum_le_sum_of_subset_of_nonneg htU (fun a _ _ => mixedTerm_nonneg K u v a)).trans ?_
  rw [← sub_le_iff_le_add, ← Finset.sum_sdiff_eq_sub hSU]
  have ht (a : IntegralIdealNZ K) (ha : a ∈ U \ S) : X < Ideal.absNorm a.val :=
    lt_of_not_ge fun h => (Finset.mem_sdiff.mp ha).2 ((mem_shortSet K X a).mpr h)
  have hff : ∑ a ∈ U \ S, f a ≤ M := hf.sum_le_tsum _ (fun a _ => hf0 a)
  calc
    _ ≤ ∑ a ∈ U \ S, (A * E * (1 / (Ideal.absNorm a.val : ℝ)^2) + B/Q * f a) :=
      Finset.sum_le_sum fun a _ => hterm Q hQ a u v hu hv
    _ ≤ A*E*(C/X) + B/Q*M := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hSq X hx _ ht) (by positivity))
        (mul_le_mul_of_nonneg_left hff (div_nonneg hB.le (hX.le.trans hxq)))
    _ ≤ A*E*(C/X) + B/X*M*E := by
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB.le hX hxq) hM).trans
        (le_mul_of_one_le_right (by positivity) hE)
    _ = _ := by ring

/-- 论文第 555–568 行。截断长度为零时直接使用完整对角级数。 -/
theorem mixed_diagonal_tail [IsTotallyComplex K] (hfin : Module.finrank ℚ K = 2)
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ, u ≤ m → v ≤ m → ∀ q d : IntegralIdealNZ K,
      3 ≤ Ideal.absNorm q.val → d.val ∣ q.val →
      (rayClassNumberStd K d.val : ℝ) * |mixedDiagonal K u v q.val -
        ∑ a ∈ shortCoprime K q.val (gapX K d.val), mixedTerm K u v (forgetCoprime K q.val a)| ≤
        C * mixedError m ε (Ideal.absNorm q.val : ℝ) := by
  obtain ⟨R,hR,hraw⟩ := mixed_tail_bound_raw K m hm ε he
  let M := ∑' a : IntegralIdealNZ K, divisorK K m a.val ^ 2 / (Ideal.absNorm a.val : ℝ)^2
  have hM : 0 ≤ M := tsum_nonneg fun _ => by positivity
  let L := (classNumber K : ℝ) * (8 * gapB K)
  have hg := gapB_pos K
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨1 + L*M + 2*L*R, by positivity, ?_⟩
  intro u v hu hv q d hq hd
  let X := gapX K d.val
  let Q := (Ideal.absNorm q.val : ℝ)
  let E := mixedError m ε Q
  let H := (rayClassNumberStd K d.val : ℝ)
  have hQ : 3 ≤ Q := by unfold Q; exact_mod_cast hq
  have hE : 1 ≤ E := mixedError_ge_one hm he.le hQ
  have hE0 := zero_lt_one.trans_le hE
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  have hH : H ≤ L * (X + (1:ℝ)) := by
    have hx := gapX_real_lt_add_one K d.val
    unfold gapXreal at hx
    have heq := (div_lt_iff₀ (by positivity : (0:ℝ) < 8 * gapB K)).mp hx
    refine (rayClassNumberStd_le K hfin _ d.property).trans ?_
    unfold L X
    rw [mul_assoc, mul_comm (8 * gapB K)]
    exact mul_le_mul_of_nonneg_left heq.le (Nat.cast_nonneg _)
  let t := shortCoprime K q.val X
  let g := fun a => mixedTerm K u v (forgetCoprime K q.val a)
  have hg0 (a) : 0 ≤ g a := mixedTerm_nonneg K u v _
  have hgs : Summable g := (mixedTerm_summable K u v).comp_injective (forgetCoprime_inj K q.val)
  change H * |mixedDiagonal K u v q.val - ∑ a ∈ t, g a| ≤ (1+L*M+2*L*R)*E
  have ht : ∑ a ∈ t, g a ≤ mixedDiagonal K u v q.val := hgs.sum_le_tsum t (fun a _ => hg0 a)
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  by_cases hx : X = 0
  · have hH' : H ≤ L := by simpa [hx] using hH
    have htail : mixedDiagonal K u v q.val - ∑ a ∈ t, g a ≤ M :=
      (sub_le_self _ (Finset.sum_nonneg fun a _ => hg0 a)).trans (mixedDiagonal_le K hu hv _)
    refine (mul_le_mul hH' htail (sub_nonneg.mpr ht) hL).trans ?_
    exact (le_mul_of_one_le_right (mul_nonneg hL hM) hE).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hE0.le)
  · have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hx
    have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hX0 := zero_lt_one.trans_le hX'
    have hDQ : (Ideal.absNorm d.val : ℝ) ≤ Q := by
      unfold Q
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp q.property))
        (map_dvd Ideal.absNorm hd)
    have hXD : (X : ℝ) ≤ (Ideal.absNorm d.val : ℝ) := by
      have h := gapX_le_real K d.val
      unfold gapXreal at h
      exact h.trans (div_le_self (by positivity) (by linarith [one_le_gapB K]))
    have htail : mixedDiagonal K u v q.val - ∑ a ∈ t, g a ≤ R*E/X :=
      (short_coprime_remainder K (mixedTerm_nonneg K u v) (mixedTerm_summable K u v) q.val X).trans
        (hraw u v hu hv q hq X hX (hXD.trans hDQ))
    have hH' : H ≤ 2*L*X := hH.trans (by nlinarith)
    refine (mul_le_mul hH' htail (sub_nonneg.mpr ht) (by positivity)).trans ?_
    calc
      _ = 2*L*R*E := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hL hM]) hE0.le

end RayClassHeckeMoment
