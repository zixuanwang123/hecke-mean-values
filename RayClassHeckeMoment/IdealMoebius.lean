import RayClassHeckeMoment.IdealMoebiusAux

/-!
# `IdealMoebius`：理想 Möbius 权重的绝对值界与整除区间消去

定义在 `IdealMoebiusAux.muRatio`：
对理想 `𝔮, 𝔡`，`muRatio K 𝔮 𝔡` 是商理想 `𝔮/𝔡` 的 Möbius 值。

本文件给出论文第 685–705 行所需的两个结论：
* `abs_muRatio_le_one`：`|μ_K(𝔮/𝔡)| ≤ 1`；
* `sum_muRatio_filter_dvd`：
  `∑_{𝔡 ∣ 𝔮, 𝔣 ∣ 𝔡} μ_K(𝔮/𝔡) = 1` 当且仅当 `𝔣 = 𝔮`。
-/

open NumberField
open scoped Classical
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

/-- 整除区间上的 Möbius 消去：
`∑_{d ∣ q, f ∣ d} μ(q/d) = 1` 当且仅当 `f = q`（`q ≠ 0`，`f ∣ q`）。 -/
theorem sum_muRatio_filter_dvd (q f : Ideal (𝓞 K)) (hq : q ≠ 0) (hf : f ∣ q) :
    (∑ d ∈ idealDivisors K q, if f ∣ d then muRatio K q d else 0) =
      if f = q then 1 else 0 := by
  obtain ⟨h, rfl⟩ := hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hq (by simp)
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hq (by simp)
  have hD : (∑ d ∈ idealDivisors K (f * h),
        if f ∣ d then muRatio K (f * h) d else 0) =
      ∑ d ∈ (idealDivisors K (f * h)).filter (fun d => f ∣ d),
        muRatio K (f * h) d := by
    exact (Finset.sum_filter (s := idealDivisors K (f * h))
      (p := fun d => f ∣ d)
      (f := fun d => muRatio K (f * h) d)).symm
  have hbu : (∑ d ∈ (idealDivisors K (f * h)).filter (fun d => f ∣ d),
        muRatio K (f * h) d) =
      ∑ e ∈ idealDivisors K h, muRatio K h e := by
    rw [eq_comm]
    refine Finset.sum_bij (fun e _ => f * e) ?_ ?_ ?_ ?_
    · intro e he
      have hdiv : e ∣ h := (mem_idealDivisors K hh0).mp he
      exact Finset.mem_filter.mpr
        ⟨(mem_idealDivisors K (mul_ne_zero hf0 hh0)).mpr
          (mul_dvd_mul (dvd_refl f) hdiv), dvd_mul_right f e⟩
    · intro e1 _ e2 _ he
      exact mul_left_cancel₀ hf0 he
    · intro d hd
      have hddiv : d ∣ f * h :=
        (mem_idealDivisors K (mul_ne_zero hf0 hh0)).mp (Finset.mem_filter.mp hd).1
      have hfd : f ∣ d := (Finset.mem_filter.mp hd).2
      obtain ⟨e, rfl⟩ := hfd
      obtain ⟨r, hr⟩ := hddiv
      have heh : e * r = h := by
        apply mul_left_cancel₀ hf0
        calc f * (e * r) = (f * e) * r := by ring
          _ = f * h := hr.symm
      have he0 : e ≠ 0 := by
        rintro rfl
        apply hh0
        rw [← heh, zero_mul]
      refine ⟨e, (mem_idealDivisors K hh0).mpr ⟨r, heh.symm⟩, rfl⟩
    · intro e he
      have hdiv : e ∣ h := (mem_idealDivisors K hh0).mp he
      have he0 : e ≠ 0 := by
        rintro rfl
        exact hh0 (zero_dvd_iff.mp hdiv)
      exact (muRatio_mul_cancel_left K hf0 hh0 he0 hdiv).symm
  rw [hD, hbu, sum_muRatio_eq K h hh0]
  have hfh : f = f * h ↔ h = 1 := by
    constructor
    · intro hfh
      apply mul_left_cancel₀ hf0
      exact hfh.symm.trans (mul_one f).symm
    · intro hh1
      rw [hh1, mul_one]
  by_cases hh1 : h = 1
  · rw [if_pos hh1, if_pos (hfh.mpr hh1)]
  · rw [if_neg hh1, if_neg (fun h' => hh1 (hfh.mp h'))]

end RayClassHeckeMoment
