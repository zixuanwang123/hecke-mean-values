import RayClassHeckeMoment.DivisorBasic

open NumberField Filter
noncomputable section
namespace RayClassHeckeMoment

private theorem local_step (z : ℝ) (j : ℕ) :
    divisorLocal z (j+1) = divisorLocal z j * ((z+j) / ((j : ℝ)+1)) := by
  unfold divisorLocal
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    div_mul_div_comm, mul_comm (j.factorial : ℝ)]

/-- 从第 N 项起，若局部系数的递推因子不超过 b，初始有限段的界可延伸至全体。 -/
private theorem local_extend {z b C : ℝ} (hz : 0 ≤ z) (hb : 1 ≤ b) (N : ℕ)
    (hN : z ≤ b + (b-1)*N) (hC : ∀ j ≤ N, divisorLocal z j ≤ C) :
    ∀ j : ℕ, divisorLocal z j ≤ C * b ^ j := by
  intro j
  induction j with
  | zero => simpa only [pow_zero, mul_one] using hC 0 (Nat.zero_le _)
  | succ j ih =>
    by_cases hj : j < N
    · have hc := hC (j+1) hj
      exact hc.trans (le_mul_of_one_le_right ((divisorLocal_nonneg hz _).trans hc)
        (one_le_pow₀ hb))
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast le_of_not_gt hj
    have hr : (z+j) / ((j : ℝ)+1) ≤ b := by
      apply (div_le_iff₀ (by positivity : 0 < (j : ℝ)+1)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hj' (sub_nonneg.mpr hb)]
    rw [local_step, pow_succ, ← mul_assoc]
    exact mul_le_mul ih hr (by positivity) ((divisorLocal_nonneg hz _).trans ih)

private theorem local_uniform {z b : ℝ} (hz : 0 ≤ z) (hb : 1 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, divisorLocal z j ≤ C * b ^ j := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((z-b)/(b-1))
  have hn := (div_lt_iff₀ (sub_pos.mpr hb)).mp hN
  let C := ∑ j ∈ Finset.range (N+1), divisorLocal z j
  have hC : ∀ j ≤ N, divisorLocal z j ≤ C := fun j hj =>
    Finset.single_le_sum (f := divisorLocal z) (fun _ _ => divisorLocal_nonneg hz _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact ⟨C, by simpa using hC 0 (Nat.zero_le _), local_extend hz hb.le N (by nlinarith) hC⟩

/-- 论文第 380 行的粗增长界。只有范数有界的素理想需要额外的常数。 -/
theorem divisorK_bound (K : Type*) [Field K] [NumberField K] (z ε : ℝ)
    (hz : 0 ≤ z) (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ a : Ideal (𝓞 K), a ≠ 0 →
      divisorK K z a ≤ C * (Ideal.absNorm a : ℝ) ^ ε := by
  classical
  have hb : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) he
  obtain ⟨C, hc, hlocal⟩ := local_uniform hz hb
  obtain ⟨n, hn⟩ := exists_nat_gt (z ^ ε⁻¹)
  let S := (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) n).toFinset
  let c (p : Ideal (𝓞 K)) : ℝ := if p ∈ S then C else 1
  refine ⟨∏ _p ∈ S, C, Finset.prod_pos (fun _ _ => zero_lt_one.trans_le hc), ?_⟩
  intro a ha
  have hcoef : ∏ p ∈ primeDivs K a, c p ≤ ∏ _p ∈ S, C := by
    unfold c
    rw [← Finset.prod_filter]
    exact Finset.prod_le_prod_of_subset_of_one_le (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun _ _ => zero_le_one.trans hc) (fun _ _ _ => hc)
  have hnorm : (∏ p ∈ primeDivs K a, ((Ideal.absNorm p : ℝ) ^ multIn K a p) ^ ε) =
      (Ideal.absNorm a : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    have heq := congrArg (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ))
      (prod_primeDivs_pow_multIn a ha)
    simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] at heq
    exact congrArg (fun x : ℝ => x ^ ε) heq.symm
  calc
    divisorK K z a ≤ ∏ p ∈ primeDivs K a, c p * ((Ideal.absNorm p : ℝ) ^ multIn K a p) ^ ε := by
      refine Finset.prod_le_prod (fun _ _ => divisorLocal_nonneg hz _) ?_
      intro p hp
      have h2 : (2 : ℝ) ≤ Ideal.absNorm p := by exact_mod_cast primeDivs_absNorm_ge_two K hp
      have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) h2 he.le
      rw [← Real.rpow_natCast_mul (by positivity), mul_comm (↑(multIn K a p) : ℝ),
        Real.rpow_mul_natCast (by positivity)]
      unfold c
      split_ifs with hs
      · exact (hlocal _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hpow _) (zero_le_one.trans hc))
      · have hnp : n < Ideal.absNorm p := by simpa [S] using hs
        have hzp : z ≤ (Ideal.absNorm p : ℝ) ^ ε := by
          calc
            z = (z ^ ε⁻¹) ^ ε := (Real.rpow_inv_rpow hz he.ne').symm
            _ ≤ _ := Real.rpow_le_rpow (by positivity)
              (hn.le.trans (by exact_mod_cast hnp.le)) he.le
        exact local_extend hz (hb.le.trans hpow) 0 (by simpa using hzp)
          (fun j hj => by simp [Nat.eq_zero_of_le_zero hj]) _
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, hnorm]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)

end RayClassHeckeMoment