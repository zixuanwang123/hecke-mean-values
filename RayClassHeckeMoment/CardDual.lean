import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# 有限交换群的加法特征与乘法特征

本文件处理有限交换群 `G` 上的两种“特征”：

* 乘法特征：群同态 `G →* ℂˣ`；
* 加法特征：`AddChar (Additive G) ℂ`，也就是把 `G` 看成加法群 `Additive G` 之后的加法特征。

注意 `AddChar A M` 的约定是**定义域取加法、取值取乘法**，所以 `AddChar (Additive G) ℂˣ` 与
`G →* ℂˣ` 是同一个东西；这里把取值降到 `ℂ` 上，得到的就是通常的复值特征。

主要内容：

1. 两种特征之间的互相转换（`monoidHomToAddChar`、`addCharToMonoidHom`）；
2. 有限群上加法特征处处不为零（`addChar_apply_ne_zero`）；
3. 两个方向互逆，因此 `G →* ℂˣ` 与 `AddChar (Additive G) ℂ` 等势
   （`monoidHomUnitsEquivAddChar`）；
4. 由等势得到计数结论 `Fintype.card (G →* ℂˣ) = Fintype.card G`。

这些结论都是泛型的，只用到有限交换群的结构，与具体的数域、射线类群无关。
-/

namespace RayClassHeckeMoment

universe u

/-- 把乘法特征 `G →* ℂˣ` 看成 `Additive G` 上的加法特征，取值落在 `ℂ`。

因为 `AddChar` 的定义域是加法群、取值是乘法群，`Additive G` 上的加法特征与 `G` 上的乘法特征
本来就是一回事；这里只做取值上的类型转换。 -/
noncomputable def monoidHomToAddChar {G : Type u} [CommGroup G] (χ : G →* ℂˣ) :
    AddChar (Additive G) ℂ where
  toFun a := (χ (Additive.toMul a) : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [map_mul]

/-- 有限交换群上的加法特征处处不为零。

理由：`ψ a` 是 `Fintype.card G` 次单位根。若 `ψ a = 0`，则它的某次幂同时等于 `1` 和 `0`，
矛盾。 -/
theorem addChar_apply_ne_zero {G : Type u} [CommGroup G] [Fintype G]
    (ψ : AddChar (Additive G) ℂ) (a : Additive G) : ψ a ≠ 0 := by
  have hpow : ψ a ^ Fintype.card (Additive G) = 1 := by
    have h := AddChar.map_nsmul_eq_pow ψ (Fintype.card (Additive G)) a
    rw [card_nsmul_eq_zero, AddChar.map_zero_eq_one] at h
    exact h.symm
  intro hzero
  rw [hzero, zero_pow Fintype.card_ne_zero] at hpow
  exact zero_ne_one hpow

/-- 把 `Additive G` 上的加法特征还原成 `G` 上的乘法特征。

取值不为零由 `addChar_apply_ne_zero` 保证，所以可以放进 `ℂˣ`。 -/
noncomputable def addCharToMonoidHom {G : Type u} [CommGroup G] [Fintype G]
    (ψ : AddChar (Additive G) ℂ) : G →* ℂˣ where
  toFun g := Units.mk0 (ψ (Additive.ofMul g)) (addChar_apply_ne_zero ψ _)
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simpa using AddChar.map_add_eq_mul' ψ (Additive.ofMul g) (Additive.ofMul h)

/-- `G` 的乘法特征与 `Additive G` 的加法特征一一对应。

两个方向分别由 `monoidHomToAddChar` 与 `addCharToMonoidHom` 给出，互逆性直接验证。 -/
noncomputable def monoidHomUnitsEquivAddChar {G : Type u} [CommGroup G] [Fintype G] :
    (G →* ℂˣ) ≃ AddChar (Additive G) ℂ where
  toFun := monoidHomToAddChar
  invFun := addCharToMonoidHom
  left_inv χ := by
    ext g
    simp [monoidHomToAddChar, addCharToMonoidHom]
  right_inv ψ := by
    ext a
    simp [monoidHomToAddChar, addCharToMonoidHom]

/-- 乘法特征的相等性可由取值的相等性判定。 -/
theorem char_ext {G : Type u} [CommGroup G] (χ₁ χ₂ : G →* ℂˣ)
    (h : ∀ g : G, (χ₁ g : ℂ) = (χ₂ g : ℂ)) : χ₁ = χ₂ :=
  MonoidHom.ext fun g => Units.ext (h g)

/-- 有限交换群的乘法特征个数等于群的阶。

证明：`G →* ℂˣ` 与 `AddChar (Additive G) ℂ` 等势，后者与 `Additive G` 等势，
而 `Additive G` 与 `G` 只差一个群结构换名。 -/
theorem card_monoidHom_units_eq {G : Type u} [CommGroup G] [Fintype G]
    [Fintype (G →* ℂˣ)] : Fintype.card (G →* ℂˣ) = Fintype.card G :=
  calc Fintype.card (G →* ℂˣ)
      = Fintype.card (AddChar (Additive G) ℂ) := Fintype.card_congr monoidHomUnitsEquivAddChar
    _ = Fintype.card (Additive G) := AddChar.card_eq
    _ = Fintype.card G := Fintype.card_congr Additive.toMul

end RayClassHeckeMoment
