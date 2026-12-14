import RayClassHeckeMoment.DivisorBounds

open NumberField Filter Topology
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

abbrev IntegralIdealNZ := {a : Ideal (𝓞 K) // a ≠ ⊥}

theorem one_le_idealNorm (a : IntegralIdealNZ K) : 1 ≤ (Ideal.absNorm a.val : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp a.property)

private theorem dyadic_summable {ι : Type*} (N : ι → ℕ) (hN : ∀ a, 0 < N a)
    (f : ι → ℝ) (hf : ∀ a, 0 ≤ f a) (g : ℕ → ℝ) (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n)
    (block : ∀ (n : ℕ) (t : Finset ι), (∀ a ∈ t, N a ≤ 2^(n+1)) →
      (∀ a ∈ t, 2^n ≤ N a) → ∑ a ∈ t, f a ≤ g n) : Summable f := by
  classical
  have aux (n : ℕ) (t : Finset ι) (hi : ∀ a ∈ t, N a ≤ 2^(n+1)) :
      ∑ a ∈ t, f a ≤ ∑ i ∈ Finset.range (n+1), g i := by
    induction n generalizing t with
    | zero =>
      rw [Finset.sum_range_one]
      exact block 0 t hi (fun a _ => by simpa using hN a)
    | succ n ih =>
      rw [← Finset.sum_filter_add_sum_filter_not t (fun a => N a ≤ 2^(n+1)) f,
        Finset.sum_range_succ]
      apply add_le_add
      · exact ih _ (fun _ ha => (Finset.mem_filter.mp ha).2)
      · exact block (n+1) _ (fun a ha => hi a (Finset.mem_filter.mp ha).1)
          (fun _ ha => le_of_not_ge (Finset.mem_filter.mp ha).2)
  refine summable_of_sum_le (c := ∑' i, g i) hf fun t => ?_
  let n := t.sup N
  refine le_trans (aux n t ?_) (hg.sum_le_tsum _ (fun i _ => hg0 i))
  intro a ha
  exact (Finset.le_sup (f := N) ha).trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))

set_option maxHeartbeats 800000 in
/-- 由理想计数的线性上界，按范数的二进区间求和。 -/
theorem summable_norm_rpow (s : ℝ) (hs : 1 < s) :
    Summable (fun a : IntegralIdealNZ K => 1 / (Ideal.absNorm a.val : ℝ) ^ s) := by
  classical
  obtain ⟨C,hC,H⟩ := exists_idealCount_bound K
  let f := fun a : IntegralIdealNZ K => 1 / (Ideal.absNorm a.val : ℝ) ^ s
  let r := (2 : ℝ) / (2 : ℝ) ^ s
  have hr : r < 1 := (div_lt_one (by positivity)).mpr (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) hs)
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hsum := (summable_geometric_of_lt_one hr0 hr).mul_left (2*C)
  have block (n : ℕ) (t : Finset (IntegralIdealNZ K))
      (hi : ∀ a ∈ t, Ideal.absNorm a.val ≤ 2^(n+1))
      (lo : ∀ a ∈ t, 2^n ≤ Ideal.absNorm a.val) :
      ∑ a ∈ t, f a ≤ 2*C*r^n := by
    have hc : t.card ≤ (idealsUpTo K (2^(n+1))).card := by
      apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro a ha
      exact (mem_idealsUpTo K).mpr ⟨a.property, hi a ha⟩
    have ht : (t.card : ℝ) ≤ C * (2:ℝ)^(n+1) := by
      have h := hc.trans (idealsUpTo_card_le_idealCount K _)
      have h' := H ((2^(n+1) : ℕ) : ℝ) (by exact_mod_cast Nat.one_le_pow (n+1) 2 (by decide))
      have hh := le_trans (Nat.cast_le.mpr h) h'
      push_cast at hh
      exact hh
    calc
      _ ≤ ∑ _a ∈ t, 1 / ((2:ℝ)^n)^s := by
        refine Finset.sum_le_sum fun a ha => one_div_le_one_div_of_le (by positivity) ?_
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast lo a ha) (by linarith)
      _ ≤ (C * (2:ℝ)^(n+1)) * (1 / ((2:ℝ)^n)^s) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by
        unfold r
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (n:ℝ) s,
          Real.rpow_mul_natCast (by norm_num), div_pow, pow_succ]
        ring
  exact dyadic_summable (fun a : IntegralIdealNZ K => Ideal.absNorm a.val)
    (fun a => Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp a.property))
    f (fun a => by unfold f; positivity) _ hsum (fun i => by positivity) block

theorem summable_diagonalK (z : ℝ) (hz : 0 ≤ z) :
    Summable (fun a : IntegralIdealNZ K => divisorK K z a.val ^ 2 / (Ideal.absNorm a.val : ℝ) ^ 2) := by
  obtain ⟨C, hC, h⟩ := divisorK_bound K z (1/4) hz (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_norm_rpow K (3/2) (by norm_num)).mul_left (C^2))
  intro a
  have hn := one_le_idealNorm K a
  have hp : 0 < (Ideal.absNorm a.val : ℝ) := zero_lt_one.trans_le hn
  refine le_trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (divisorK_nonneg K hz _) (h a.val a.property) 2) (sq_nonneg _)) ?_
  rw [mul_pow, mul_div_assoc, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast (Ideal.absNorm a.val : ℝ) 2,
    ← Real.rpow_sub hp, show (1:ℝ)/4 * (↑(2:ℕ)) - (↑(2:ℕ)) = -(3/2) by norm_num,
    Real.rpow_neg hp.le, one_div]

end RayClassHeckeMoment