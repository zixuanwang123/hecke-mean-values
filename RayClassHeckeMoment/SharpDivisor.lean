import RayClassHeckeMoment.SharpDivisorAux

open NumberField Filter Real
noncomputable section
namespace RayClassHeckeMoment
namespace Sharp

private lemma small_error {A r ε : ℝ} (k : ℕ) (hr : r < 1) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, A*x^r * (k * (2 * log x)) ≤ ε * x / log x := by
  have ht := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hr)).tendsto_div_nhds_zero).const_mul
    (A * k * 2)
  simp only [mul_zero, Real.rpow_two] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he), eventually_gt_atTop (1:ℝ)] with x h hx
  have h0 := zero_lt_one.trans hx
  have hlog := log_pos hx
  change A * k * 2 * (log x ^ 2 / x ^ (1-r)) < ε at h
  rw [Real.rpow_sub h0, Real.rpow_one, div_div_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ h0] at h
  rw [le_div_iff₀ hlog]
  exact (le_of_eq (by ring : A*x^r * (k * (2 * log x)) * log x =
    A * k * 2 * (log x ^ 2 * x^r))).trans h.le

variable (K : Type*) [Field K] [NumberField K]

/-- x 为对数尺度。b=1 给出原引理，b=2 给出混合矩证明需要的一致版本。 -/
lemma eventually_sharp {z b ε : ℝ} (hz : 1 ≤ z) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ a : Ideal (𝓞 K), a ≠ 0 → log (Ideal.absNorm a : ℝ) ≤ b*x →
      divisorK K z a ≤ exp ((b * log z + ε) * x / log x) := by
  obtain ⟨A, _, hA⟩ := exists_idealCount_bound K
  obtain ⟨k, hK⟩ := exists_nat_gt z
  have hk : z ≤ (k : ℝ) + 1 := by linarith
  let L := b * log z
  have hL : 0 ≤ L := mul_nonneg hb.le (log_nonneg hz)
  let r := (L + ε/4) / (L + ε/2)
  have hd : 0 < L + ε/2 := by positivity
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one hd).mpr (by linarith)
  have hratio : L / r ≤ L + ε/2 := by
    rw [div_le_iff₀ hr]
    unfold r
    rw [mul_div_cancel₀ _ hd.ne']
    linarith
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop (b / log 2 + k),
    small_error (A := A) k hr' (half_pos he)] with x hx hsize herr
  intro a ha hax
  have hx' := zero_lt_one.trans hx
  have hlog := log_pos hx
  have hdv : 0 < divisorK K z a := Finset.prod_pos fun _ _ => local_pos hz _
  apply (log_le_iff_le_exp hdv).mp
  refine (split_bound K hz hk hx hr hsize hA a ha hax).trans ?_
  calc
    _ ≤ ε / 2 * x / log x + (L + ε/2) * x / log x := by
      refine add_le_add herr ?_
      calc
        log z / (r * log x) * (b*x) = L / r * x / log x := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div L, div_div]
          unfold L
          ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hratio hx'.le) hlog.le
    _ = _ := by unfold L; ring

lemma sharp_uniform {z b ε : ℝ} (hz : 1 ≤ z) (hb : 0 < b) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x → ∀ a : Ideal (𝓞 K), a ≠ 0 →
      log (Ideal.absNorm a : ℝ) ≤ b*x →
      divisorK K z a ≤ C * exp ((b * log z + ε) * x / log x) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (eventually_sharp K hz hb he)
  obtain ⟨D,hD,h⟩ := divisorK_bound K z 1 (zero_le_one.trans hz) one_pos
  refine ⟨max 1 (D * exp (b*X)), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx a ha hax
  by_cases hxx : X ≤ x
  · exact (hX x hxx a ha hax).trans (le_mul_of_one_le_left (exp_pos _).le (le_max_left _ _))
  have hn : 0 < (Ideal.absNorm a : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ha)
  have hnorm := (log_le_iff_le_exp hn).mp (hax.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hxx) hb.le))
  have hd := h a ha
  rw [Real.rpow_one] at hd
  have hlog := log_pos hx
  have hz' := log_nonneg hz
  have hx' := zero_lt_one.trans hx
  refine hd.trans ((mul_le_mul_of_nonneg_left hnorm hD.le).trans ?_)
  exact (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))

end Sharp

variable (K : Type*) [Field K] [NumberField K]

/-- 论文式 eq:divisor-sharp，在非零理想上取 z ≥ 1。 -/
theorem divisorK_sharp (z ε : ℝ) (hz : 1 ≤ z) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Ideal (𝓞 K), a ≠ 0 → exp (exp 1) ≤ (Ideal.absNorm a : ℝ) →
      divisorK K z a ≤ C * exp ((log z + ε) * log (Ideal.absNorm a : ℝ) /
        log (log (Ideal.absNorm a : ℝ))) := by
  obtain ⟨C,hC,h⟩ := Sharp.sharp_uniform K hz (b := 1) one_pos he
  refine ⟨C,hC,fun a ha hN => ?_⟩
  have hl : 1 < log (Ideal.absNorm a : ℝ) := by
    have h := log_le_log (exp_pos _) hN
    rw [log_exp] at h
    exact (one_lt_exp_iff.mpr one_pos).trans_le h
  simpa only [one_mul] using h _ hl a ha (by rw [one_mul])

/-- 对所有范数不超过 Q² 的非零理想同时成立的实参数版本。 -/
theorem divisorK_sharp_sq_real (z ε : ℝ) (hz : 1 ≤ z) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 3 ≤ Q → ∀ a : Ideal (𝓞 K), a ≠ 0 →
      (Ideal.absNorm a : ℝ) ≤ Q^2 →
      divisorK K z a ≤ C * exp ((2 * log z + ε) * log Q / log (log Q)) := by
  obtain ⟨C,hC,h⟩ := Sharp.sharp_uniform K hz (b := 2) (by norm_num) he
  refine ⟨C,hC,fun Q hQ a ha hn => ?_⟩
  have hQ' : 0 < Q := by linarith
  have hl : 1 < log Q := (lt_log_iff_exp_lt hQ').mpr (by linarith [exp_one_lt_d9])
  have hpos : 0 < (Ideal.absNorm a : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ha)
  exact h _ hl a ha (by simpa only [log_pow, Nat.cast_ofNat] using log_le_log hpos hn)

/-- 混合矩使用的整数参数版本，包含 m=1。 -/
theorem divisorK_sharp_sq (m : ℕ) (ε : ℝ) (hm : 1 ≤ m) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 3 ≤ Q → ∀ a : Ideal (𝓞 K), a ≠ 0 →
      (Ideal.absNorm a : ℝ) ≤ Q^2 →
      divisorK K m a ≤ C * exp ((2 * log m + ε) * log Q / log (log Q)) :=
  divisorK_sharp_sq_real K m ε (by exact_mod_cast hm) he

end RayClassHeckeMoment
