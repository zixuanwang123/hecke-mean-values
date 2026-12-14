import RayClassHeckeMoment.DivisorBounds

open NumberField Filter Real
noncomputable section
namespace RayClassHeckeMoment.Sharp

lemma local_pos {z : ℝ} (hz : 1 ≤ z) (j : ℕ) : 0 < divisorLocal z j := by
  have h := divisorLocal_mono zero_le_one hz j
  rw [divisorLocal_one] at h
  exact zero_lt_one.trans_le h

lemma local_log_le {z : ℝ} (hz : 1 ≤ z) (j : ℕ) : log (divisorLocal z j) ≤ j * log z := by
  have h : divisorLocal z j ≤ z ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : divisorLocal z (j+1) = divisorLocal z j * ((z+j) / ((j:ℝ)+1)) := by
        unfold divisorLocal
        rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
          div_mul_div_comm, mul_comm (j.factorial : ℝ)]
      have hrat : (z+j) / ((j:ℝ)+1) ≤ z := by
        apply (div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) j)]
      have hz' := zero_lt_one.trans_le hz
      rw [hstep, pow_succ]
      exact mul_le_mul ih hrat (by positivity) (by positivity)
  simpa only [log_pow] using log_le_log (local_pos hz j) h

lemma local_small {z x : ℝ} (hz : 1 ≤ z) (k j : ℕ) (hk : z ≤ k + (1:ℝ))
    (hjk : (j:ℝ) + k ≤ x ^ 2) : log (divisorLocal z j) ≤ (k:ℝ) * (2 * log x) := by
  have h : divisorLocal z j ≤ (x^2)^k := by
    refine (divisorLocal_mono (zero_le_one.trans hz) (show z ≤ (↑(k+1 : ℕ) : ℝ) by simpa using hk) j).trans ?_
    rw [divisorLocal_nat_succ]
    refine (Nat.cast_le.mpr (Nat.choose_le_pow (j+k) k)).trans ?_
    rw [Nat.cast_pow, Nat.cast_add]
    exact pow_le_pow_left₀ (by positivity) hjk _
  simpa only [log_pow, Nat.cast_ofNat] using log_le_log (local_pos hz j) h

variable (K : Type*) [Field K] [NumberField K]

lemma log_norm_sum (a : Ideal (𝓞 K)) (ha : a ≠ 0) :
    (∑ p ∈ primeDivs K a, (multIn K a p : ℝ) * log (Ideal.absNorm p : ℝ)) =
      log (Ideal.absNorm a : ℝ) := by
  have he := congrArg (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ))
    (prod_primeDivs_pow_multIn a ha)
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] at he
  rw [he, log_prod]
  · simp only [log_pow]
  · intro p hp
    have h2 : (2:ℝ) ≤ Ideal.absNorm p := by exact_mod_cast primeDivs_absNorm_ge_two K hp
    exact pow_ne_zero _ (by linarith)

lemma log_norm_nonneg {a p : Ideal (𝓞 K)} (hp : p ∈ primeDivs K a) :
    0 ≤ (multIn K a p : ℝ) * log (Ideal.absNorm p : ℝ) := by
  have h2 : (2:ℝ) ≤ Ideal.absNorm p := by exact_mod_cast primeDivs_absNorm_ge_two K hp
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith))

lemma mult_bound {a : Ideal (𝓞 K)} (ha : a ≠ 0) {p : Ideal (𝓞 K)} (hp : p ∈ primeDivs K a) :
    (multIn K a p : ℝ) * log 2 ≤ log (Ideal.absNorm a : ℝ) := by
  have h2 : (2:ℝ) ≤ Ideal.absNorm p := by exact_mod_cast primeDivs_absNorm_ge_two K hp
  rw [← log_norm_sum K a ha]
  exact (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) h2) (Nat.cast_nonneg _)).trans
    (Finset.single_le_sum (f := fun r => (multIn K a r : ℝ) * log (Ideal.absNorm r : ℝ))
      (fun _ h => log_norm_nonneg K h) hp)

lemma count_le (s : Finset (Ideal (𝓞 K))) (y : ℝ) (hy : 0 ≤ y)
    (hs : ∀ p ∈ s, (Ideal.absNorm p : ℝ) ≤ y) : s.card ≤ idealCount K y := by
  letI : Fintype {p : Ideal (𝓞 K) // (Ideal.absNorm p : ℝ) ≤ y} := (finite_setOf_absNorm_le_real K hy).fintype
  let f : ↥s → {p : Ideal (𝓞 K) // (Ideal.absNorm p : ℝ) ≤ y} := fun p => ⟨p.val, hs p.val p.property⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun p : {p : Ideal (𝓞 K) // (Ideal.absNorm p : ℝ) ≤ y} => p.val) h)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, idealCount] using
    Nat.card_le_card_of_injective f hi

/-- 把小素理想的贡献和大素理想的贡献分开。x 取 log Q，b 取 2。 -/
lemma split_bound {z b x r A : ℝ} {k : ℕ} (hz : 1 ≤ z) (hk : z ≤ (k:ℝ)+1)
    (hx : 1 < x) (hr : 0 < r) (hsize : b / log 2 + k ≤ x)
    (hcount : ∀ y : ℝ, 1 ≤ y → (idealCount K y : ℝ) ≤ A*y)
    (a : Ideal (𝓞 K)) (ha : a ≠ 0) (ha' : log (Ideal.absNorm a : ℝ) ≤ b*x) :
    log (divisorK K z a) ≤ A*x^r * (k * (2 * log x)) + (log z / (r * log x)) * (b*x) := by
  classical
  let s := primeDivs K a
  let small := fun p : Ideal (𝓞 K) => (Ideal.absNorm p : ℝ) ≤ x^r
  let f := fun p => log (divisorLocal z (multIn K a p))
  let g := fun p => (multIn K a p : ℝ) * log (Ideal.absNorm p : ℝ)
  have hlog := log_pos hx
  have hx' := zero_lt_one.trans hx
  have hn := log_nonneg hz
  have hy := one_le_rpow hx.le hr.le
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hsmall : ∑ p ∈ s with small p, f p ≤ A*x^r * (k * (2 * log x)) := by
    have hc : ((s.filter small).card : ℝ) ≤ A*x^r :=
      (Nat.cast_le.mpr (count_le K _ _ (zero_le_one.trans hy) (fun _ h => (Finset.mem_filter.mp h).2))).trans
        (hcount _ hy)
    calc
      _ ≤ ∑ _p ∈ s with small _p, (k:ℝ) * (2 * log x) := by
        refine Finset.sum_le_sum fun p hp => local_small hz k _ hk ?_
        have hm := (mult_bound K ha (Finset.mem_filter.mp hp).1).trans ha'
        have hm' : (multIn K a p : ℝ) ≤ b / log 2 * x := by
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀ h2).mpr hm
        nlinarith [mul_le_mul_of_nonneg_right hsize hx'.le,
          mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg (α := ℝ) k)]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hbig : ∑ p ∈ s with ¬ small p, f p ≤ (log z / (r * log x)) * (b*x) := by
    have hg : ∑ p ∈ s with ¬ small p, g p ≤ b*x := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ hp _ => log_norm_nonneg K hp)).trans ?_
      exact (log_norm_sum K a ha).le.trans ha'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ log z / (r * log x)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => (local_log_le hz _).trans ?_
    have hp' : x^r ≤ (Ideal.absNorm p : ℝ) := le_of_not_ge (Finset.mem_filter.mp hp).2
    have hl := log_le_log (zero_lt_one.trans_le hy) hp'
    rw [log_rpow hx'] at hl
    unfold g
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg (multIn K a p)) hn)]
  unfold divisorK
  rw [log_prod (fun p _ => (local_pos hz (multIn K a p)).ne')]
  change ∑ p ∈ s, f p ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s small f]
  exact add_le_add hsmall hbig

end RayClassHeckeMoment.Sharp
