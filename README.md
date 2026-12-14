# Mean values of Hecke L-functions at s = 1 over imaginary quadratic fields

This Lean 4 project formalizes three theorems and six corollaries from the [paper](paper.tex). The proofs use finite-order characters of ray class groups. The [root module](RayClassHeckeMoment.lean) imports all nine results in the `RayClassHeckeMoment` namespace.

## Use of generative AI

The author used DeepSeek V4.1 Flash and GPT-6.3 to generate all code for this project and takes full responsibility for the correctness of the formalization.

## Main theorems

Fix an imaginary quadratic field $K$. Let $\mathfrak q$ be a nonzero integral ideal, $Q=N\mathfrak q$ its absolute norm, and $h_{\mathfrak q}$ the order of its ray class group.

| Result | Lean declaration |
|---|---|
| Theorem 1.1. Mean square for all $Q\ge 2$, with an explicit secondary term and an $O_K(\log Q)$ remainder | [`theorem_1_1_full_range`](RayClassHeckeMoment/Theorem11Full.lean#L7-L10) |
| Theorem 1.2. Mixed mean values of Hecke L-functions attached to induced characters, uniformly over all $\mathfrak d\mid\mathfrak q$ | [`theorem_1_2_std`](RayClassHeckeMoment/Theorem12.lean#L46-L52) |
| Theorem 1.3. Mean values of $\lvert L_K(1,\chi)\rvert^\alpha$ for every fixed $\alpha>0$ | [`theorem_1_3_std`](RayClassHeckeMoment/Theorem13.lean#L42-L57) |

For example, Theorem 1.3 gives the following asymptotic formula for each fixed $\alpha>0$ as $Q\to\infty$.

$$
\frac{1}{h_{\mathfrak q}}\sum_{\chi\ne\chi_0}|L_K(1,\chi)|^\alpha
=\sum_{(\mathfrak a,\mathfrak q)=1}\frac{d_{\alpha/2,K}(\mathfrak a)^2}{(N\mathfrak a)^2}+o(1).
$$

The sum on the left runs over nonprincipal ray class characters modulo $\mathfrak q$. The sum on the right runs over nonzero integral ideals coprime to $\mathfrak q$. The [generalized divisor function](RayClassHeckeMoment/DivisorBasic.lean#L38-L40) supplies the coefficients.

## Corollaries

| Result | Lean declaration |
|---|---|
| Mean values of $\lvert L_K(1,\chi)\rvert^{2k}$ over nonprincipal characters | [`ordinary_even_std`](RayClassHeckeMoment/Theorem12.lean#L56-L60) |
| Mean values of $L_K(1,\chi)^k$ over nonprincipal characters | [`ordinary_pure_std`](RayClassHeckeMoment/Theorem12.lean#L62-L66) |
| Mean values of $\lvert L_K(1,\chi)\rvert^{2k}$ over primitive characters | [`primitive_even_std`](RayClassHeckeMoment/PrimitiveFinal.lean#L39-L48) |
| Mean values of $L_K(1,\chi)^k$ over primitive characters | [`primitive_pure_std`](RayClassHeckeMoment/PrimitiveFinal.lean#L51-L58) |
| Mean value of $\lvert L_K(1,\chi)\rvert^4$ with an explicit Euler product | [`ordinary_fourth_std`](RayClassHeckeMoment/Theorem12.lean#L68-L75) |
| Mean square for prime ideal moduli | [`prime_moment`](RayClassHeckeMoment/PrimeMoment.lean#L399) |

The proofs for primitive characters establish the [conductor criterion and uniqueness of the inducing primitive character](RayClassHeckeMoment/PrimitiveCharacter.lean#L22-L58). They then use [Möbius inversion on ideals](RayClassHeckeMoment/PrimitiveFinal.lean#L9-L27) to count primitive characters and derive mixed mean values of the associated L-functions.

## Build and verify

The project uses [Lean 4.30.0](lean-toolchain) and [Mathlib v4.30.0](lakefile.toml#L7-L10). Run the following command from the project root.

```sh
lake build RayClassHeckeMoment
```

To inspect the axioms used by the proofs, run `lake env lean --stdin` and supply the following Lean code.

```lean
import RayClassHeckeMoment
open RayClassHeckeMoment

#print axioms theorem_1_1_full_range
#print axioms theorem_1_2_std
#print axioms theorem_1_3_std
#print axioms ordinary_even_std
#print axioms ordinary_pure_std
#print axioms primitive_even_std
#print axioms primitive_pure_std
#print axioms ordinary_fourth_std
#print axioms prime_moment
```

Each declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
