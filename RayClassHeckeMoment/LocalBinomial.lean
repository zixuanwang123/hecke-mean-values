import RayClassHeckeMoment.DivisorBasic
import Mathlib.Analysis.Analytic.Binomial

namespace RayClassHeckeMoment

/-- 将升阶乘定义的局部系数写成广义二项式系数。 -/
theorem divisorLocal_eq_choose (z : ℝ) (j : ℕ) :
    (divisorLocal z j : ℂ) = Ring.choose ((z : ℂ) + j - 1) j := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (z : ℂ) j
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul, Ring.multichoose_eq] at h
  have hp (n : ℕ) : (ascPochhammer ℂ n).eval (z : ℂ) =
      ∏ i ∈ Finset.range n, ((z : ℂ) + i) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]
  rw [hp] at h
  simp only [divisorLocal, Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_add,
    Complex.ofReal_natCast]
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j) : (j.factorial : ℂ) ≠ 0), mul_comm]
  exact h.symm

/-- 论文第 839 行的单个 Euler 因子。 -/
theorem hasSum_divisorLocal (z : ℝ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun j : ℕ => (divisorLocal z j : ℂ) * x ^ j) ((1 - x) ^ (-(z : ℂ))) := by
  have hball : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact hx
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
    divisorLocal_eq_choose, Complex.cpow_neg, one_div] using
    (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (z : ℂ)).hasSum hball

theorem summable_divisorLocal (z : ℝ) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun j : ℕ => (divisorLocal z j : ℂ) * x ^ j) :=
  (hasSum_divisorLocal z hx).summable

theorem norm_tsum_divisorLocal (z : ℝ) {x : ℂ} (hx : ‖x‖ < 1) :
    ‖∑' j : ℕ, (divisorLocal z j : ℂ) * x ^ j‖ = ‖1 - x‖ ^ (-z) := by
  rw [(hasSum_divisorLocal z hx).tsum_eq, ← Complex.ofReal_neg, Complex.norm_cpow_real]

end RayClassHeckeMoment
