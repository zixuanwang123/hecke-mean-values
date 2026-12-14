import RayClassHeckeMoment.DivisorConvolution
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius

/-!
# `IdealMoebiusAux`：理想 Möbius 权重 `muRatio`

对理想 `𝔮, 𝔡`，`muRatio K 𝔮 𝔡` 是商理想 `𝔮/𝔡` 的 Möbius 值。
`𝔡 ∤ 𝔮` 时约定为 `0`；`𝔡 ∣ 𝔮` 时取 `𝔮 = 𝔡 · r` 中商理想 `r` 的
`UniqueFactorizationMonoid.moebius`。商理想在 `𝔡 ≠ 0` 时唯一。
-/

open NumberField UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

/-- 理想 Möbius 权重：`μ_K(𝔮/𝔡)`。 -/
noncomputable def muRatio (q d : Ideal (𝓞 K)) : ℤ :=
  if h : d ∣ q then moebius (Classical.choose (dvd_def.mp h) : Ideal (𝓞 K)) else 0

/-- `UniqueFactorizationMonoid.moebius` 的绝对值不超过 `1`。 -/
theorem abs_moebius_le_one (a : Ideal (𝓞 K)) : |moebius a| ≤ 1 := by
  by_cases h : Squarefree a
  · rw [h.moebius_eq]
    simp
  · rw [moebius_of_not_squarefree h]
    simp

/-- 理想 Möbius 权重的绝对值不超过 `1`。 -/
theorem abs_muRatio_le_one (q d : Ideal (𝓞 K)) : |muRatio K q d| ≤ 1 := by
  unfold muRatio
  split_ifs with h
  · exact abs_moebius_le_one K (Classical.choose (dvd_def.mp h) : Ideal (𝓞 K))
  · simp

/-- 商理想唯一时，`muRatio` 等于商理想的 `moebius`。 -/
theorem muRatio_mul_right (q d r : Ideal (𝓞 K)) (hd : d ≠ 0) (hq : q = d * r) :
    muRatio K q d = moebius r := by
  have hdiv : d ∣ q := ⟨r, hq⟩
  unfold muRatio
  rw [dif_pos hdiv]
  have hspec : q = d * (Classical.choose (dvd_def.mp hdiv) : Ideal (𝓞 K)) :=
    Classical.choose_spec (dvd_def.mp hdiv)
  have hc : (Classical.choose (dvd_def.mp hdiv) : Ideal (𝓞 K)) = r := by
    apply mul_left_cancel₀ hd
    exact hspec.symm.trans hq
  rw [hc]

/-- `muRatio` 在自身上的值为 `1`。 -/
theorem muRatio_self {q : Ideal (𝓞 K)} (hq : q ≠ 0) : muRatio K q q = 1 := by
  have h : q = q * 1 := (mul_one q).symm
  rw [muRatio_mul_right K q q 1 hq h, moebius_one]

/-- 同乘一个非零理想不改变理想 Möbius 权重。 -/
theorem muRatio_mul_cancel_left {f h e : Ideal (𝓞 K)} (hf : f ≠ 0) (hh : h ≠ 0) (he : e ≠ 0)
    (hdiv : e ∣ h) :
    muRatio K (f * h) (f * e) = muRatio K h e := by
  obtain ⟨r, rfl⟩ := hdiv
  have hr : e * r ≠ 0 := by simpa using hh
  have hfe : f * e ≠ 0 := mul_ne_zero hf he
  have hq : f * (e * r) = (f * e) * r := by ring
  have hq' : e * r = e * r := rfl
  rw [muRatio_mul_right K (q := f * (e * r)) (d := f * e) (r := r) hfe hq,
    muRatio_mul_right K (q := e * r) (d := e) (r := r) he hq']

/-- 互素乘积上的 `muRatio` 可乘。 -/
theorem muRatio_mul_of_coprime {a b x y : Ideal (𝓞 K)} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsRelPrime a b) (hx : x ∣ a) (hy : y ∣ b) :
    muRatio K (a * b) (x * y) = muRatio K a x * muRatio K b y := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ha (zero_dvd_iff.mp hx)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hb (zero_dvd_iff.mp hy)
  let rx := (Classical.choose (dvd_def.mp hx) : Ideal (𝓞 K))
  let ry := (Classical.choose (dvd_def.mp hy) : Ideal (𝓞 K))
  have hxq : a = x * rx := Classical.choose_spec (dvd_def.mp hx)
  have hyq : b = y * ry := Classical.choose_spec (dvd_def.mp hy)
  have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have hprod : a * b = (x * y) * (rx * ry) := by
    rw [hxq, hyq]
    ring
  have hrxa : rx ∣ a := ⟨x, by rw [hxq, mul_comm]⟩
  have hryb : ry ∣ b := ⟨y, by rw [hyq, mul_comm]⟩
  have hr : IsRelPrime rx ry := (hab.of_dvd_left hrxa).of_dvd_right hryb
  rw [muRatio_mul_right K (a * b) (x * y) (rx * ry) hxy0 hprod,
    muRatio_mul_right K a x rx hx0 hxq,
    muRatio_mul_right K b y ry hy0 hyq,
    hr.moebius_mul]

/-- 素理想幂的 `moebius` 值。 -/
theorem moebius_prime_pow {p : Ideal (𝓞 K)} (hp : Prime p) (k : ℕ) :
    moebius (p ^ k) = if k = 0 then 1 else if k = 1 then -1 else 0 := by
  rcases k with _ | _ | k
  · rw [pow_zero, moebius_one]
    simp
  · simp [hp.irreducible.moebius_eq]
  · have hs : ¬ Squarefree (p ^ (k + 2)) := by
      intro h
      have hk := h.eq_zero_or_one_of_pow_of_not_isUnit hp.irreducible.not_isUnit
      omega
    rw [moebius_of_not_squarefree hs]
    simp

/-- 非零理想的乘积为 `1` 当且仅当两个因子都为 `1`。 -/
theorem ideal_mul_eq_one_iff {a b : Ideal (𝓞 K)} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have h1 : Ideal.absNorm (a * b) = 1 := by
      rw [h]
      exact Ideal.absNorm_eq_one_iff.mpr (Ideal.one_eq_top)
    rw [map_mul] at h1
    have ha1 : Ideal.absNorm a = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have hb1 : Ideal.absNorm b = 1 := Nat.eq_one_of_mul_eq_one_left h1
    have htopa : a = ⊤ := Ideal.absNorm_eq_one_iff.mp ha1
    have htopb : b = ⊤ := Ideal.absNorm_eq_one_iff.mp hb1
    exact ⟨by simpa [Ideal.one_eq_top] using htopa, by simpa [Ideal.one_eq_top] using htopb⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- 素幂局部和：`∑_{i=0}^{j} μ(p^{j-i})` 仅当 `j = 0` 时为 `1`。 -/
theorem sum_range_moebius_prime_pow (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1),
      (if j - i = 0 then (1 : ℤ) else if j - i = 1 then -1 else 0)) =
      if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k)]
    rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ]
    have hzero : (∑ i ∈ Finset.range k,
        (if k + 1 - i = 0 then (1 : ℤ) else if k + 1 - i = 1 then -1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i < k := Finset.mem_range.mp hi
      have h1 : k + 1 - i ≠ 0 := by omega
      have h2 : k + 1 - i ≠ 1 := by omega
      simp [h1, h2]
    rw [hzero]
    have hk : k + 1 - k = 1 := by omega
    simp [hk]

/-- 素理想幂的因子 Möbius 和。 -/
theorem sum_muRatio_prime_pow {p : Ideal (𝓞 K)} (hp : Prime p) (j : ℕ) :
    (∑ d ∈ idealDivisors K (p ^ j), muRatio K (p ^ j) d) =
      if j = 0 then 1 else 0 := by
  have hm := fun {b : Ideal (𝓞 K)} => mem_idealDivisors K (b := b) (pow_ne_zero j hp.ne_zero)
  rw [← sum_range_moebius_prime_pow j]
  rw [eq_comm]
  refine Finset.sum_bij (fun i _ => p ^ i)
    (fun i hi => hm.mpr (pow_dvd_pow p (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
    ?_ ?_ ?_
  · intro i _ l _ he
    have h1 : multIn K (p ^ i) p = i := by
      rw [multIn, idealFactors_prime_pow K hp i]
      simp
    have h2 : multIn K (p ^ l) p = l := by
      rw [multIn, idealFactors_prime_pow K hp l]
      simp
    have he' : p ^ i = p ^ l := by simpa using he
    have h := congrArg (fun a => multIn K a p) he'
    change multIn K (p ^ i) p = multIn K (p ^ l) p at h
    rw [h1, h2] at h
    exact h
  · intro b hb
    obtain ⟨i, hi, he⟩ := (dvd_prime_pow hp j).mp (hm.mp hb)
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), (ideal_associated_eq K he).symm⟩
  · intro i hi
    have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hpne : p ^ i ≠ 0 := pow_ne_zero i hp.ne_zero
    have hsum : i + (j - i) = j := by omega
    have hq : p ^ j = p ^ i * p ^ (j - i) := by
      rw [← pow_add, hsum]
    rw [muRatio_mul_right K (p ^ j) (p ^ i) (p ^ (j - i)) hpne hq,
      moebius_prime_pow K hp (j - i)]

/-- 互素乘积的因子 Möbius 和可乘。 -/
theorem sum_muRatio_mul {a b : Ideal (𝓞 K)} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsRelPrime a b) :
    (∑ c ∈ idealDivisors K (a * b), muRatio K (a * b) c) =
      (∑ x ∈ idealDivisors K a, muRatio K a x) *
        (∑ y ∈ idealDivisors K b, muRatio K b y) := by
  have hx : ∀ t ∈ idealDivisors K a ×ˢ idealDivisors K b, t.1 ∣ a ∧ t.2 ∣ b := by
    simp only [Finset.mem_product, mem_idealDivisors K ha, mem_idealDivisors K hb]
    exact fun _ ht => ht
  have hc : ∀ {x y : Ideal (𝓞 K)}, x ∣ a → y ∣ b → IsRelPrime x y :=
    fun dx dy => (h.of_dvd_left dx).of_dvd_right dy
  rw [eq_comm, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun t _ => t.1 * t.2) (fun t ht => (mem_idealDivisors K (mul_ne_zero ha hb)).mpr
    (mul_dvd_mul (hx t ht).1 (hx t ht).2)) ?_ ?_ ?_
  · intro t ht u hu he
    change t.1 * t.2 = u.1 * u.2 at he
    obtain ⟨tx, ty⟩ := hx t ht
    obtain ⟨ux, uy⟩ := hx u hu
    have dx := (hc tx uy).dvd_of_dvd_mul_right (he ▸ dvd_mul_right t.1 t.2 : t.1 ∣ u.1 * u.2)
    have du := (hc ux ty).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right u.1 u.2 : u.1 ∣ t.1 * t.2)
    have e := le_antisymm (Ideal.dvd_iff_le.mp du) (Ideal.dvd_iff_le.mp dx)
    exact Prod.ext e (mul_left_cancel₀ (show u.1 ≠ 0 from fun hz => ha (zero_dvd_iff.mp (hz ▸ ux)))
      (by rwa [e] at he))
  · intro c hc'
    obtain ⟨x, y, dx, dy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
      ((mem_idealDivisors K (mul_ne_zero ha hb)).mp hc')
    exact ⟨(x, y), Finset.mem_product.mpr
      ⟨(mem_idealDivisors K ha).mpr dx, (mem_idealDivisors K hb).mpr dy⟩, rfl⟩
  · intro t ht
    obtain ⟨dx, dy⟩ := hx t ht
    exact (muRatio_mul_of_coprime K ha hb h dx dy).symm

/-- 因子 Möbius 和：`∑_{d ∣ h} μ(h/d) = 1` 当且仅当 `h = 1`。 -/
theorem sum_muRatio_eq (h : Ideal (𝓞 K)) :
    h ≠ 0 → (∑ d ∈ idealDivisors K h, muRatio K h d) = if h = 1 then 1 else 0 := by
  induction h using induction_on_coprime with
  | h0 => exact fun hh => (hh rfl).elim
  | @h1 x hx =>
    intro hh
    have hx1 : x = 1 := by
      rw [Ideal.one_eq_top]
      exact Ideal.isUnit_iff.mp hx
    have hs : idealDivisors K x = {⊤} := by
      ext b
      rw [mem_idealDivisors K hh, Ideal.dvd_iff_le, Ideal.isUnit_iff.mp hx, top_le_iff,
        Finset.mem_singleton]
    rw [hs, Finset.sum_singleton, ← Ideal.one_eq_top, hx1]
    simp only [if_true]
    exact muRatio_self K (one_ne_zero : (1 : Ideal (𝓞 K)) ≠ 0)
  | @hpr p j hp =>
    intro hh
    rw [sum_muRatio_prime_pow K hp j]
    have hiff : p ^ j = 1 ↔ j = 0 := by
      constructor
      · intro h
        by_contra hj
        have hu : IsUnit p := IsUnit.of_pow_eq_one h hj
        exact hp.irreducible.not_isUnit hu
      · intro hj
        subst hj
        simp
    by_cases hj : j = 0
    · rw [if_pos hj, if_pos (hiff.mpr hj)]
    · rw [if_neg hj, if_neg (fun h => hj (hiff.mp h))]
  | @hcp a b hab ih1 ih2 =>
    intro hh
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hh
    rw [sum_muRatio_mul K ha hb hab, ih1 ha, ih2 hb]
    have hiff := ideal_mul_eq_one_iff K ha hb
    have hiff' : a * b = ⊤ ↔ a = ⊤ ∧ b = ⊤ := by
      simpa [Ideal.one_eq_top] using hiff
    by_cases ha1 : a = ⊤ <;> by_cases hb1 : b = ⊤ <;> simp [ha1, hb1, hiff']

end RayClassHeckeMoment
