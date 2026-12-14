import RayClassHeckeMoment.FinalGap

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment

/-- 论文第 61 行的局部系数，包括空积。 -/
def divisorLocal (z : ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, (z + (i : ℝ))) / (j.factorial : ℝ)

@[simp] theorem divisorLocal_zero (z : ℝ) : divisorLocal z 0 = 1 := by
  simp [divisorLocal]

theorem divisorLocal_nonneg {z : ℝ} (hz : 0 ≤ z) (j : ℕ) : 0 ≤ divisorLocal z j := by
  unfold divisorLocal
  exact div_nonneg (Finset.prod_nonneg fun i _ => by positivity) (by positivity)

theorem divisorLocal_mono {z w : ℝ} (hz : 0 ≤ z) (h : z ≤ w) (j : ℕ) :
    divisorLocal z j ≤ divisorLocal w j := by
  unfold divisorLocal
  exact div_le_div_of_nonneg_right (Finset.prod_le_prod (fun i _ => by positivity)
    (fun i _ => add_le_add_left h _)) (by positivity)

@[simp] theorem divisorLocal_one (j : ℕ) : divisorLocal 1 j = 1 := by
  have h : (∏ i ∈ Finset.range j, (1 + (i : ℝ))) = (j.factorial : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  unfold divisorLocal
  rw [h, div_self (by positivity)]

theorem divisorLocal_at_zero {j : ℕ} (hj : 0 < j) : divisorLocal 0 j = 0 := by
  unfold divisorLocal
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp), zero_div]

variable (K : Type*) [Field K] [NumberField K]

/-- 只在非零整理想上使用。 -/
def divisorK (z : ℝ) (a : Ideal (𝓞 K)) : ℝ :=
  ∏ p ∈ primeDivs K a, divisorLocal z (multIn K a p)

@[simp] theorem divisorK_one (a : Ideal (𝓞 K)) : divisorK K 1 a = 1 := by
  simp [divisorK]

theorem divisorK_nonneg {z : ℝ} (hz : 0 ≤ z) (a : Ideal (𝓞 K)) : 0 ≤ divisorK K z a :=
  Finset.prod_nonneg fun _ _ => divisorLocal_nonneg hz _

theorem divisorK_mono {z w : ℝ} (hz : 0 ≤ z) (h : z ≤ w) (a : Ideal (𝓞 K)) :
    divisorK K z a ≤ divisorK K w a :=
  Finset.prod_le_prod (fun _ _ => divisorLocal_nonneg hz _) (fun _ _ => divisorLocal_mono hz h _)

open UniqueFactorizationMonoid

@[simp] theorem divisorK_top (z : ℝ) : divisorK K z ⊤ = 1 := by
  rw [← Ideal.one_eq_top]
  simp only [divisorK, primeDivs, factors_one, Multiset.toFinset_zero, Finset.prod_empty]

theorem divisorK_at_zero {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (hu : a ≠ ⊤) :
    divisorK K 0 a = 0 := by
  obtain ⟨p, hp⟩ := exists_mem_factors (show a ≠ 0 from ha) (mt Ideal.isUnit_iff.mp hu)
  exact Finset.prod_eq_zero (show p ∈ primeDivs K a from Multiset.mem_toFinset.mpr hp)
    (divisorLocal_at_zero (Multiset.count_pos.mpr hp))

theorem idealFactors_mul {a b : Ideal (𝓞 K)} (ha : a ≠ 0) (hb : b ≠ 0) :
    factors (a * b) = factors a + factors b :=
  Multiset.rel_eq.mp ((factors_mul ha hb).mono fun _ _ _ _ h => ideal_associated_eq K h)

theorem idealFactors_prime_pow {p : Ideal (𝓞 K)} (hp : Prime p) (j : ℕ) :
    factors (p ^ j) = j • ({p} : Multiset _) := by
  obtain ⟨b, hb, he⟩ := factors_eq_singleton_of_irreducible hp.irreducible
  rw [← ideal_associated_eq K hb] at he
  rw [← he]
  exact Multiset.rel_eq.mp ((factors_pow j).mono fun _ _ _ _ h => ideal_associated_eq K h)

theorem divisorK_prime_pow (z : ℝ) {p : Ideal (𝓞 K)} (hp : Prime p) (j : ℕ) :
    divisorK K z (p ^ j) = divisorLocal z j := by
  by_cases hj : j = 0
  · subst j
    rw [pow_zero, Ideal.one_eq_top, divisorLocal_zero]
    exact divisorK_top K z
  simp only [divisorK, primeDivs, multIn, idealFactors_prime_pow K hp,
    Multiset.toFinset_nsmul _ _ hj, Multiset.count_nsmul]
  simp

theorem primeDivs_disjoint_of_coprime {a b : Ideal (𝓞 K)} (hab : IsCoprime a b) :
    Disjoint (primeDivs K a) (primeDivs K b) := by
  refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
  have hp : p ∈ factors a := Multiset.mem_toFinset.mp hpa
  exact (irreducible_of_factor p hp).not_isUnit
    (hab.isRelPrime (primeDivs_dvd K hpa) (primeDivs_dvd K hpb))

theorem divisorK_mul (z : ℝ) {a b : Ideal (𝓞 K)} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) : divisorK K z (a * b) = divisorK K z a * divisorK K z b := by
  have hd := primeDivs_disjoint_of_coprime K hab
  have hs : primeDivs K (a * b) = primeDivs K a ∪ primeDivs K b := by
    simp only [primeDivs, idealFactors_mul K ha hb, Multiset.toFinset_add]
  unfold divisorK
  rw [hs, Finset.prod_union hd]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have h : p ∉ factors b := fun h => Finset.disjoint_left.mp hd hp (Multiset.mem_toFinset.mpr h)
    simp only [multIn, idealFactors_mul K ha hb, Multiset.count_add, Multiset.count_eq_zero.mpr h, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have h : p ∉ factors a := fun h => Finset.disjoint_left.mp hd (Multiset.mem_toFinset.mpr h) hp
    simp only [multIn, idealFactors_mul K ha hb, Multiset.count_add, Multiset.count_eq_zero.mpr h, zero_add]

theorem divisorLocal_nat_succ (k j : ℕ) :
    divisorLocal (↑(k + 1 : ℕ)) j = ((j + k).choose k : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.ascFactorial_eq_factorial_mul_choose k j)
  rw [Nat.ascFactorial_eq_prod_range, Nat.add_comm k j, Nat.choose_symm_add] at h
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_mul] at h
  unfold divisorLocal
  rw [Nat.cast_add, h, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem divisorLocal_sum (k j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), divisorLocal (k : ℝ) i = divisorLocal (↑(k + 1 : ℕ)) j := by
  cases k with
  | zero =>
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
    · simp
    · intro i _ hi
      rw [Nat.cast_zero, divisorLocal_at_zero (Nat.pos_of_ne_zero hi)]
  | succ k =>
    simp only [divisorLocal_nat_succ, ← Nat.cast_sum,
      Nat.sum_range_add_choose, Nat.add_assoc]

theorem divisorK_nat_succ (k : ℕ) (a : Ideal (𝓞 K)) :
    divisorK K (↑(k + 1 : ℕ)) a =
      ∏ p ∈ primeDivs K a, ((multIn K a p + k).choose k : ℝ) := by
  simp only [divisorK, divisorLocal_nat_succ]

/-- 对角级数。收敛性另证。 -/
def diagonalK (z : ℝ) (q : Ideal (𝓞 K)) : ℝ :=
  ∑' a : {a : Ideal (𝓞 K) // a ≠ ⊥ ∧ IsCoprime a q},
    divisorK K z a.val ^ 2 / (Ideal.absNorm a.val : ℝ) ^ 2

def realMomentStd (α : ℝ) (q : {q : Ideal (𝓞 K) // q ≠ ⊥}) : ℝ :=
  (∑ χ ∈ nonPrincipalCharsStd K q.val q.property,
    ‖LK K (pinnedWStd K q.val χ)‖ ^ α) / (rayClassNumberStd K q.val : ℝ)

/-- 定理 1.3 的目标陈述，不是证明。 -/
def Theorem13StdStatement : Prop :=
  ∀ [IsTotallyComplex K], Module.finrank ℚ K = 2 → ∀ α : ℝ, 0 < α →
    Tendsto (fun q => realMomentStd K α q - diagonalK K (α / 2) q.val)
      (comap (fun q : {q : Ideal (𝓞 K) // q ≠ ⊥} => Ideal.absNorm q.val) atTop) (𝓝 0)

end RayClassHeckeMoment
