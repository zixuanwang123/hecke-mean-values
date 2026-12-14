# 虚二次域上 Hecke L 函数在 s = 1 处的均值

本项目用 Lean 4 形式化了[论文](paper.tex)中的三个定理和六项推论. 证明研究的是射线类群上的有限阶特征. [根模块](RayClassHeckeMoment.lean)导入了全部九项结果, 相关声明均位于 `RayClassHeckeMoment` 命名空间中.

## 生成式 AI 使用声明

作者使用 DeepSeek V4.1 Flash 和 GPT-6.3 生成了本项目的全部代码, 并对形式化证明的正确性负全责.

## 主要定理

固定虚二次域 $K$. 设 $\mathfrak q$ 为非零整理想, $Q=N\mathfrak q$ 为其绝对范数, $h_{\mathfrak q}$ 为模 $\mathfrak q$ 的射线类群的阶.

| 结果 | Lean 声明 |
|---|---|
| 定理 1.1. 对所有 $Q\ge 2$ 成立的二次均值公式, 含显式次主项和 $O_K(\log Q)$ 余项 | [`theorem_1_1_full_range`](RayClassHeckeMoment/Theorem11Full.lean#L7-L10) |
| 定理 1.2. 诱导特征的混合整数均值, 估计对所有 $\mathfrak d\mid\mathfrak q$ 一致成立 | [`theorem_1_2_std`](RayClassHeckeMoment/Theorem12.lean#L46-L52) |
| 定理 1.3. 任意固定 $\alpha>0$ 时 $\lvert L_K(1,\chi)\rvert^\alpha$ 的均值 | [`theorem_1_3_std`](RayClassHeckeMoment/Theorem13.lean#L42-L57) |

以定理 1.3 为例, 对任意固定的 $\alpha>0$, 当 $Q\to\infty$ 时, 有

$$
\frac{1}{h_{\mathfrak q}}\sum_{\chi\ne\chi_0}|L_K(1,\chi)|^\alpha
=\sum_{(\mathfrak a,\mathfrak q)=1}\frac{d_{\alpha/2,K}(\mathfrak a)^2}{(N\mathfrak a)^2}+o(1).
$$

左侧对模 $\mathfrak q$ 的所有非主射线类特征求和. 右侧对与 $\mathfrak q$ 互素的所有非零整理想求和, 系数由[广义除数函数](RayClassHeckeMoment/DivisorBasic.lean#L38-L40)给出.

## 推论

| 结果 | Lean 声明 |
|---|---|
| $\lvert L_K(1,\chi)\rvert^{2k}$ 在非主特征上的均值 | [`ordinary_even_std`](RayClassHeckeMoment/Theorem12.lean#L56-L60) |
| $L_K(1,\chi)^k$ 在非主特征上的均值 | [`ordinary_pure_std`](RayClassHeckeMoment/Theorem12.lean#L62-L66) |
| $\lvert L_K(1,\chi)\rvert^{2k}$ 在原特征上的均值 | [`primitive_even_std`](RayClassHeckeMoment/PrimitiveFinal.lean#L39-L48) |
| $L_K(1,\chi)^k$ 在原特征上的均值 | [`primitive_pure_std`](RayClassHeckeMoment/PrimitiveFinal.lean#L51-L58) |
| 含显式欧拉乘积的四次均值公式 | [`ordinary_fourth_std`](RayClassHeckeMoment/Theorem12.lean#L68-L75) |
| 素理想模下的二次均值 | [`prime_moment`](RayClassHeckeMoment/PrimeMoment.lean#L399) |

原特征部分先证明了[导子判据和原特征唯一分解定理](RayClassHeckeMoment/PrimitiveCharacter.lean#L22-L58), 再用[理想上的 Möbius 反演](RayClassHeckeMoment/PrimitiveFinal.lean#L9-L27)计算原特征个数及其混合均值.

## 构建与验证

项目使用 [Lean 4.30.0](lean-toolchain) 和 [Mathlib v4.30.0](lakefile.toml#L7-L10). 在项目根目录运行以下命令.

```sh
lake build RayClassHeckeMoment
```

要查看各项证明依赖的公理, 请运行 `lake env lean --stdin`, 并输入以下 Lean 代码.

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

以上各项声明均只依赖 `propext`, `Classical.choice` 和 `Quot.sound`.
