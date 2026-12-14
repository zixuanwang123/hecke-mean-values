import RayClassHeckeMoment.RealMomentI2

open NumberField
open scoped ComplexConjugate
noncomputable section
namespace RayClassHeckeMoment
variable (K : Type*) [Field K] [NumberField K]

def mixedTerm (u v : ℕ) (a : IntegralIdealNZ K) : ℝ :=
  divisorK K u a.val * divisorK K v a.val / (Ideal.absNorm a.val : ℝ)^2

def mixedDiagonal (u v : ℕ) (q : Ideal (𝓞 K)) : ℝ :=
  ∑' a : CoprimeIdealNZ K q, mixedTerm K u v (forgetCoprime K q a)

theorem mixedTerm_nonneg (u v : ℕ) (a : IntegralIdealNZ K) : 0 ≤ mixedTerm K u v a :=
  div_nonneg (mul_nonneg (divisorK_nonneg K (Nat.cast_nonneg u) _)
    (divisorK_nonneg K (Nat.cast_nonneg v) _)) (sq_nonneg _)

theorem mixedTerm_le {u v m : ℕ} (hu : u ≤ m) (hv : v ≤ m) (a : IntegralIdealNZ K) :
    mixedTerm K u v a ≤ divisorK K m a.val ^ 2 / (Ideal.absNorm a.val : ℝ)^2 := by
  rw [sq (divisorK K _ _)]
  exact div_le_div_of_nonneg_right (mul_le_mul
    (divisorK_mono K (Nat.cast_nonneg _) (Nat.cast_le.mpr hu) _)
    (divisorK_mono K (Nat.cast_nonneg _) (Nat.cast_le.mpr hv) _)
    (divisorK_nonneg K (Nat.cast_nonneg _) _) (divisorK_nonneg K (Nat.cast_nonneg _) _)) (sq_nonneg _)

theorem mixedTerm_summable (u v : ℕ) : Summable (mixedTerm K u v) :=
  Summable.of_nonneg_of_le (mixedTerm_nonneg K u v)
    (mixedTerm_le K (le_max_left u v) (le_max_right u v))
    (summable_diagonalK K _ (Nat.cast_nonneg _))

theorem mixedDiagonal_nonneg (u v : ℕ) (q : Ideal (𝓞 K)) : 0 ≤ mixedDiagonal K u v q :=
  tsum_nonneg fun _ => mixedTerm_nonneg K u v _

theorem mixedDiagonal_le {u v m : ℕ} (hu : u ≤ m) (hv : v ≤ m) (q : Ideal (𝓞 K)) :
    mixedDiagonal K u v q ≤ ∑' a : IntegralIdealNZ K, divisorK K m a.val ^ 2 / (Ideal.absNorm a.val : ℝ)^2 := by
  exact Summable.tsum_le_tsum_of_inj (forgetCoprime K q) (forgetCoprime_inj K q)
    (fun _ _ => by positivity) (fun _ => mixedTerm_le K hu hv _)
    ((mixedTerm_summable K u v).comp_injective (forgetCoprime_inj K q))
    (summable_diagonalK K _ (Nat.cast_nonneg _))

@[simp] theorem mixedDiagonal_self (k : ℕ) (q : Ideal (𝓞 K)) :
    mixedDiagonal K k k q = diagonalK K k q := by
  simp only [mixedDiagonal, mixedTerm, forgetCoprime, diagonalK, sq]

theorem mixedDiagonal_symm (u v : ℕ) (q : Ideal (𝓞 K)) :
    mixedDiagonal K u v q = mixedDiagonal K v u q := by
  unfold mixedDiagonal mixedTerm
  exact tsum_congr fun _ => by rw [mul_comm]

@[simp] theorem mixedDiagonal_zero_right (u : ℕ) (q : Ideal (𝓞 K)) :
    mixedDiagonal K u 0 q = 1 := by
  let e : CoprimeIdealNZ K q := ⟨1, one_ne_zero, isCoprime_one_left⟩
  unfold mixedDiagonal
  rw [tsum_eq_single e]
  · simp [e, mixedTerm, forgetCoprime, Ideal.one_eq_top]
  · intro a ha
    have hn : a.val ≠ ⊤ := fun h => ha (Subtype.ext (h.trans Ideal.one_eq_top.symm))
    simp [mixedTerm, forgetCoprime, divisorK_at_zero K a.property.1 hn]

@[simp] theorem mixedDiagonal_zero_left (v : ℕ) (q : Ideal (𝓞 K)) :
    mixedDiagonal K 0 v q = 1 := by rw [mixedDiagonal_symm, mixedDiagonal_zero_right]

def mixedError (m : ℕ) (ε Q : ℝ) : ℝ :=
  Real.exp ((2 * Real.log (m : ℝ) + ε) * Real.log Q / Real.log (Real.log Q))

/-- 诱导至 q 后在整理想上求值，非互素处扩零。 -/
def inducedWeight (q d : Ideal (𝓞 K)) (ψ : RayCharStd K d) (a : Ideal (𝓞 K)) : ℂ := by
  classical
  exact if IsCoprime a q then pinnedWStd K d ψ a else 0

def mixedMoment (u v : ℕ) (q d : IntegralIdealNZ K) : ℂ :=
  ∑ ψ ∈ nonPrincipalCharsStd K d.val d.property,
    (LK K (inducedWeight K q.val d.val ψ))^u * (conj (LK K (inducedWeight K q.val d.val ψ)))^v

/-- 定理 1.2。常数先于 u、v、q、d 选取。 -/
def Theorem12StdStatement : Prop :=
  ∀ [IsTotallyComplex K], Module.finrank ℚ K = 2 → ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ, max u v = m → ∀ q d : IntegralIdealNZ K,
      3 ≤ Ideal.absNorm q.val → d.val ∣ q.val →
      ‖mixedMoment K u v q d - (rayClassNumberStd K d.val : ℂ) * (mixedDiagonal K u v q.val : ℂ)‖ ≤
        C * mixedError m ε (Ideal.absNorm q.val : ℝ)

end RayClassHeckeMoment
