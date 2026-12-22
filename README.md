# The Generalized Signed Catalan Equation over $\mathbb{Z}[\zeta_3]$ — Lean 4 Formalization & Exact Audit Suite

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.1-blue)](https://github.com/leanprover/lean4)
[![Dependencies](https://img.shields.io/badge/External_Dependencies-Zero-brightgreen)](#reproduction)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen)](#kernel-axiom-audit)
[![License: MIT](https://img.shields.io/badge/Code_License-MIT-green.svg)](LICENSE)
[![Manuscript: CC BY 4.0](https://img.shields.io/badge/Paper_License-CC_BY_4.0-lightgrey.svg)](paper/eisenstein_catalan_atg.pdf)

- **Author**: Xie Wenhan (Independent Researcher, `xiewenhan228@gmail.com`, ORCID: `0009-0003-1037-3361`)
- **Toolchain**: `leanprover/lean4:v4.37.1` (`Lake 5.0.0`, 100% self-contained in core `Init`, zero Mathlib or third-party dependencies)
- **Archive & DOI**: `https://github.com/xiewenhan228-create/eisenstein-catalan-lean4` (`DOI: 10.5281/zenodo.25498533`)
- **Preprint (`hexagon:2612.05561`)**: `https://hexagonmath.org/2612.05561` ([`paper/eisenstein_catalan_atg.pdf`](paper/eisenstein_catalan_atg.pdf), pure `pdfLaTeX` source in [`paper/main.tex`](paper/main.tex))

---

## Overview (English & 中文简介)

This repository contains the complete, dependency-free **`Lean 4` (`v4.37.1`) formalization** (`9,270+` lines of Lean source, zero `sorry`, zero custom `axiom` declarations) and independent **Python + C# exact integer verification suites** for the paper:

> **The Generalized Signed Catalan Equation over the Eisenstein Integers: Classification via Arithmetic Tensor Geometry and Lean 4 Formalization**

We classify all nonzero solutions $\alpha, \beta \in \mathbb{Z}[\zeta_3] \setminus \{0\}$ ($\zeta_3 = e^{2\pi i/3}$) to the generalized signed Catalan equation
$$\epsilon \alpha^m + \delta \beta^n = 1 \qquad (\epsilon, \delta \in \{+1, -1\})$$
for **all high exponents $m, n \ge 3$** (Theorem 1), together with complete degree-$2$ classifications for $\epsilon \alpha^2 + \delta \beta^3 = 1$, $\alpha^2 + \delta \beta^n = 1$ ($n \ge 3$), and $\alpha^{2k} - \beta^2 = 1$ ($k \ge 2$) (Theorem 2 & Corollary 1).

- **Ramified Fourth-Power Phenomenon**: Over $\mathbb{Q}$, $9 - 8 = 1$ appears only at $(2, 3)$ as $3^2 - 2^3 = 1$. Over $\mathbb{Z}[\zeta_3]$, the rational prime $3 = -(\zeta_3 - \zeta_3^2)^2 = -\rho^2$ ramifies, promoting $9 = \rho^4$ to a fourth power and producing the unique non-unit high-exponent solution family $(\pm(\zeta_3 - \zeta_3^2))^4 - (2\zeta_3^j)^3 = 9 - 8 = 1$ ($j \in \{0, 1, 2\}$) across all $m, n \ge 3$.
- **Transparent Hypothesis Isolation**: All infinite-family algebraic reductions (Lemma 1, Propositions 2–5, Theorem 2(1), Theorem 2(3), and the rational interval enclosures of Proposition 1) are proved **100% unconditionally** in the Lean 4 kernel. The analytic height truncation from the December 14, 2026 Cover-$X$ spectral height preprints (`[OAI-Height]`, `[OAI-Beal]`) is cleanly isolated as an explicit proposition-valued parameter `hATG : CoverXBoundSpec` rather than asserted as a global axiom.

**中文摘要**：本仓库提供《艾森斯坦整数环上的广义卡塔兰方程：基于算术张量几何的分类与 Lean 4 形式化证明》的全套零外部依赖 `Lean 4 (v4.37.1)` 形式化源码（`9,270+` 行，零 `sorry`、零自定义 `axiom`）、`Palomar` 注册规范接口（`Challenge.lean` / `Solution.lean` / `formalization.yaml`）、英文论文 `pdfLaTeX` 源码与编译版 PDF，以及 Python 与 C# 双语言精确大整数交叉核验套件。五大无穷指数族及有理区间压界均在纯内核中无条件证毕；上游 2026 年 12 月 14 日 ATG 覆盖 $X$ 谱高度不等式通过显式前提结构体 `CoverXBoundSpec` 严格隔离。

---

## Repository Structure & Lean 4 Module Map

| File / Directory | Lines | Mathematical & Verification Content |
|---|---:|---|
| `EisensteinCatalan/Basic.lean` | 916 | Ring $\mathcal{E} = \mathbb{Z}[\zeta_3]$, norm $a^2 - ab + b^2$, 6-unit classification, Euclidean division, Bézout GCD, primality of $\rho = 1 + 2\zeta_3$ and $2$, UFD coprime $k$-th power splitting in $\mathcal{E}$ and $\mathbb{N}$. |
| `EisensteinCatalan/UnitsAndATGBound.lean` | 310 | **Lemma 1** (`lemma1_unit_isolation`); **Proposition 1** zero-axiom rational Taylor/cubic enclosure (`QRat.prop1_rational_audit_verified`); Cover-$X$ interface `CoverXBoundSpec`. |
| `EisensteinCatalan/CubicDescent.lean` | 733 | **Proposition 2** (`prop2_no_signed_catalan_3_3`): unconditional Gauss cyclotomic infinite descent modulo $\rho^4 = 9$. |
| `EisensteinCatalan/PrimeExponents.lean` | 1,616 | **Proposition 4** (`prop4_same_odd_prime_diff_one`, `prop4_same_odd_prime_diff_two_odd`) & **Proposition 5** (`prop5_no_mixed_3_p`): chord-bisector conjugation, $2$-adic binomial valuations, and equilateral circumcenter uniqueness. |
| `EisensteinCatalan/EllipticIsogeny.lean` | 2,890 | **Proposition 3(1) & 3(2)** (`prop3_1_signed_2_3`, `prop3_1_signed_4_3`, `prop3_2_no_alpha2_plus_beta4_eq_one`): unconditional fraction-free $2$-isogeny and polynomial $3$-isogeny descents and monic quartic integrality. |
| `EisensteinCatalan/FiniteExhaustion.lean` | 2,260 | **Theorem 2(3)** (`theorem2_part3_even_minus_sq`); **Proposition 6** 6-line root-bracket rejection certificate (`notNatPowCert_sound`), `UInt64` residue bitmasks, and reduction of all 5 ATG finite boxes. |
| `EisensteinCatalan/MainTheorems.lean` | 416 | Pure-kernel assembly of **Theorem 1** (`theorem1_signed_eisenstein_catalan`), **Theorem 2**, and **Corollary 1** (`corollary1_classical_eisenstein_catalan`) without `native_decide`. |
| `EisensteinCatalan/VerifiedCertificates.lean` | 51 | Compiled `by native_decide` discharge of `FiniteATGSearchCert`, exporting `theorem1_from_ATG`, `theorem2_part2_from_ATG`, and `corollary1_from_ATG`. |
| `Challenge.lean` / `Solution.lean` / `formalization.yaml` | — | Self-contained zero-local-import statement surface (`< 300` lines), pure-kernel `Solution` proofs (`propext`, `Quot.sound`, `Classical.choice` only, isolating `CoverXBoundSpec` and `FiniteATGSearchSpec`), and `v0.4` metadata for the [Palomar Registry](https://palomar-registry.org). |
| `verification/` | — | Independent exact integer audit suites: `verify_eisenstein_catalan.py`, `redteam_symbolic_audit.py`, and `verify_cross_check.cs` (C#). |
| `paper/` | — | Pure `pdfLaTeX` manuscript `main.tex` and compiled `eisenstein_catalan_atg.pdf`. |

---

## One-Command Reproduction

Requires only [`elan` / `Lean 4 v4.37.1`](https://lean-lang.org/install/) (automatically selected via `lean-toolchain`; no internet download of Mathlib needed):

```bash
# 1. Compile all 9,270+ lines of Lean 4 proofs (zero sorry, zero warnings)
lake build

# 2. Run the standalone compiled native finite-box certificate executable
lake exe eisensteincatalan

# 3. Audit the exact kernel axiom footprint of every main theorem
lake env lean AuditAxioms.lean

# 4. Build Palomar Challenge/Solution verification targets
lake build Challenge Solution
```

To run the independent Python exact audits:

```bash
python verification/redteam_symbolic_audit.py
python verification/verify_eisenstein_catalan.py
```

---

## Kernel Axiom Audit (`#print axioms`)

- `EisensteinCatalan.QRat.prop1_rational_audit_verified`: **depends on zero axioms** (`does not depend on any axioms`).
- All pure-kernel theorems in `MainTheorems.lean` and Propositions 2–5: depend **solely** on Lean's three standard logical axioms `[propext, Classical.choice, Quot.sound]`.
- Specialized theorems `theorem1_from_ATG`, `theorem2_part2_from_ATG`, `corollary1_from_ATG` in `VerifiedCertificates.lean`: additionally invoke compiled `native_decide` evaluation to discharge the five finite lattice boxes (`FiniteATGSearchCert`).

---

## License & Citation

- **Lean 4 Code & Verification Scripts**: [MIT License](LICENSE).
- **Mathematical Manuscript (`paper/`)**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- See [`CITATION.cff`](CITATION.cff) for machine-readable citation metadata.
