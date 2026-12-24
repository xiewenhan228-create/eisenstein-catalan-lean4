# The Generalized Signed Catalan Equation over $\mathbb{Z}[\zeta_3]$ — Complete Lean 4 Formalization (`v2.0.0`: Full $m, n \ge 2$ Seal)

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.1-blue)](https://github.com/leanprover/lean4)
[![Dependencies](https://img.shields.io/badge/External_Dependencies-Zero-brightgreen)](#one-command-reproduction)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen)](#kernel-axiom-audit-print-axioms)
[![License: MIT](https://img.shields.io/badge/Code_License-MIT-green.svg)](LICENSE)
[![Manuscript: CC BY 4.0](https://img.shields.io/badge/Paper_License-CC_BY_4.0-lightgrey.svg)](paper/eisenstein_catalan_atg.pdf)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25600132.svg)](https://doi.org/10.5281/zenodo.25600132)

- **Author**: Wenhan Xie (Independent Researcher, Langfang, Hebei, China, `xiewenhan228@gmail.com`, ORCID: `0009-0003-1037-3361`)
- **Toolchain**: `leanprover/lean4:v4.37.1` (`Lake 5.0.0`, 100% self-contained in core `Init`, zero Mathlib or third-party dependencies)
- **Repository**: `https://github.com/xiewenhan228-create/eisenstein-catalan-lean4`
- **Zenodo Concept DOI (all versions)**: [`10.5281/zenodo.25498532`](https://doi.org/10.5281/zenodo.25498532) (`v2.0.0`: [`10.5281/zenodo.25600132`](https://doi.org/10.5281/zenodo.25600132) · `v1.0.0`: [`10.5281/zenodo.25498533`](https://doi.org/10.5281/zenodo.25498533))
- **Palomar Registry & Preprint**: [`PALOMAR-2026-12-22-000093`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000093&version=1) · Hexagon [`2612.05561`](https://hexagonmath.org/2612.05561)
- **Manuscript (`v2.0.0`)**: [`paper/eisenstein_catalan_atg.pdf`](paper/eisenstein_catalan_atg.pdf) (pure `pdfLaTeX` source in [`paper/main.tex`](paper/main.tex))

> **Version Lineage**: Release **`v2.0.0`** (`2026-12-24`, `16,249` lines across `16` Lean modules, `13` exported `Challenge` theorems) extends the initial **`v1.0`** release (`2026-12-22`, `11,365` lines across `13` modules, `11` exported `Challenge` theorems; immutable tag `v1.0.0` / commit `c0577dce6adaa53ec5336736a1c28bb30726f44a`, Zenodo [`10.5281/zenodo.25498533`](https://doi.org/10.5281/zenodo.25498533), Palomar [`PALOMAR-2026-12-22-000093` version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000093&version=1)) by resolving the remaining twelve-cyclotomic rank-$1$ infinite-unit-group degree-$2$ subfamilies purely inside the Lean kernel (`Z12Int.lean`, `Z12BranchB.lean`, `Z12BranchA.lean`).

---

## Overview (English & 中文简介)

This repository contains the complete, dependency-free **`Lean 4` (`v4.37.1`) formalization** (`16,249` lines across `16` `.lean` files, zero `sorry` outside the standalone `Challenge.lean` statement contract, zero custom `axiom` declarations) and independent **Python + C# exact integer audit suites** for the paper:

> **The Generalized Signed Catalan Equation over the Eisenstein Integers: Complete Classification via Arithmetic Tensor Geometry and Lean 4 Formalization**

We study nonzero solutions $\alpha, \beta \in \mathbb{Z}[\zeta_3] \setminus \{0\}$ ($\zeta_3 = e^{2\pi i/3}$) to the generalized signed Catalan equation $\epsilon \alpha^m + \delta \beta^n = 1$ ($\epsilon, \delta \in \{+1, -1\}$) and the classical Catalan equation $\alpha^m - \beta^n = 1$ ($m, n \ge 2$). In `Comparator`'s pure-kernel `Challenge.lean`/`Solution.lean` verification pair (`13` exported theorems, using only `[propext, Classical.choice, Quot.sound]`, zero `Lean.ofReduceBool`), we separate unconditional infinite-family theorems from conditional global classifications:

1. **Unconditional Infinite-Family Core (`8` Challenge Theorems + `2` Zero-Axiom Rational Audits)**: In pure core Lean 4 with **zero external hypotheses**, we prove unconditionally:
   - Complete unit solution isolation and existence criterion across all $m, n \ge 2$ (`chal_lemma1_unit_solutions_exist_iff`);
   - Impossibility of $\epsilon \alpha^3 + \delta \beta^3 = 1$ via Gauss cyclotomic infinite descent modulo $\rho^4 = 9$ (`chal_prop2_no_signed_catalan_3_3`);
   - Complete $\{2, 3\}$ and $\{3, 4\}$ classifications via fraction-free homogeneous $2$- and $3$-isogeny descents, capturing the ramified promotion $9 = \rho^4$ ($\rho = 1 + 2\zeta_3, \rho^2 = -3$) in $(\pm \rho)^4 - (2\zeta_3^j)^3 = 1$, plus impossibility of $\alpha^2 + \beta^4 = 1$ (`chal_prop3_1_signed_2_3`, `chal_prop3_1_signed_4_3`, `chal_prop3_2_no_alpha2_plus_beta4_eq_one`);
   - Unit-forcing for $\gamma_2^p - \gamma_1^p = 1$ and impossibility of $\epsilon \alpha^3 + \delta \beta^p = 1$ for all primes $p \ge 5$ (`chal_prop4_same_odd_prime_diff_one`, `chal_prop5_no_mixed_3_p`);
   - Impossibility of $\alpha^{2k} - \beta^2 = 1$ for all $k \ge 1$ (`chal_theorem2_part3_even_minus_sq`); and
   - **Zero-axiom** exact rational Taylor–artanh and cubic enclosures of all Cover-$X$ constants over $\mathbb{Q}(\zeta_3)$ (`QRat.prop1_rational_audit_verified`) and $\mathbb{Q}(\zeta_{12})$ (`QRat.propPart2_z12_rational_audit_verified`), together with unconditional proofs of the non-rationality precondition $\beta^2 \ne 3$ (`eint_sq_ne_three`) and small-modulus discharge $N(\beta) \le (2^{17} + 1)^2$ (`small_beta_bounds_unconditional`).
2. **Conditional Global Classifications (`5` Challenge Theorems — Full $m, n \ge 2$ Classical Catalan Seal & $\mathbb{Z}[\zeta_{12}]$ Resolution)**: Our five global theorems explicitly take proposition-valued parameters isolating the upstream Cover-$X$ spectral height inequalities (`CoverXBoundSpec` over $\mathbb{Q}(\zeta_3)$ and `CoverXZ12BoundSpec` over $\mathbb{Q}(\zeta_{12})$) from the publicly accessible, unrefereed December 2026 OpenAI Math Release preprints ([`Arithmetic tensor geometry`](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), [`Absolute spectral height inequalities on the projective line`](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf), and [`Beal's conjecture and primes of order three`](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf)), together with the five Part I terminal bounded lattice-box specifications `FiniteATGSearchSpec` (retained as an explicit parameter in `Solution.lean` for pure-kernel replay, and separately discharged via compiled `by native_decide` in `EisensteinCatalan/VerifiedCertificates.lean`):
   - **Theorems 1.2(4) & 1.2(5) (`chal_theorem2_part4_pow_sub_sq`, `chal_theorem2_part5_neg_sq_add_signed_odd_pow` — conditional on `CoverXZ12BoundSpec` alone, pure-kernel `by decide`)**: Complete resolution of the previously open twelve-cyclotomic rank-$1$ infinite-unit-group degree-$2$ subfamilies $\alpha^m - \beta^2 = 1$ (**all $m \ge 2$**) and $-\beta^2 + \delta \alpha^m = 1$ (**all odd $m \ge 3$**) via Voronoi-sharpened Euclidean UFD on $\mathbb{Z}[\zeta_{12}]$, $\sigma_5$ relative-norm projection to $\mathbb{Z}[i]$ eliminating $\varepsilon_0 = 1 + \zeta_{12}$, `UInt64` quadratic-residue bitmasks (`896` Branch B items), and call-by-name-safe reflection over `72` homogeneous cones, `71` continued-fraction rungs, and `568` residual lattice points (**zero `FiniteATGSearchSpec` boxes required**);
   - **Theorem 1.1 & Theorem 1.2(2) (`chal_theorem1_signed_eisenstein_catalan`, `chal_theorem2_part2_sq_plus_signed_pow` — conditional on `CoverXBoundSpec` and `FiniteATGSearchSpec`)**: Complete signed classification for all $m, n \ge 3$ and for $\alpha^2 + \delta \beta^n = 1$ ($n \ge 3$);
   - **Corollary 1.3 (`chal_corollary1_classical_eisenstein_catalan` — conditional on `CoverXBoundSpec`, `CoverXZ12BoundSpec`, and `FiniteATGSearchSpec`)**: Complete unrestricted classification of the classical Catalan equation $\alpha^m - \beta^n = 1$ across **ALL exponents $m \ge 2, n \ge 2$** (zero unresolved subfamilies), yielding exclusively cyclotomic unit solutions and the `12` non-unit solutions at $(2, 3)$ and $(4, 3)$ reducing to $9 - 8 = 1$.

**中文摘要**：本仓库提供《艾森斯坦整数环上的广义卡塔兰方程：基于算术张量几何的完整分类与 Lean 4 形式化证明》（`v2.0.0` 完全封口版）的零外部依赖 `Lean 4 (v4.37.1)` 形式化工程（共 `16` 个 `.lean` 模块、`16,249` 行，零自定义公理）、纯 `pdfLaTeX` 论文源码与 PDF（`paper/`），以及 Python 与 C# 双语言精确大整数交叉核验套件（`verification/`）。`Solution.lean` 导出的 `13` 条纯内核定理仅依赖三条标准逻辑公理 `[propext, Classical.choice, Quot.sound]`：其中 `8` 条无穷指数族定理（及有理对数/三次根区间审计、标记点非有理性 $\beta^2 \ne 3$ 与小范数无条件压界）完全无条件证毕；`5` 条全局定理将上游公开未审稿预印本（OpenAI Math Release, 2026 年 12 月）中的谱高度不等式隔离为显式前提 `CoverXBoundSpec` 与 `CoverXZ12BoundSpec`（第一部分五大有限格点箱 `FiniteATGSearchSpec` 在 `VerifiedCertificates.lean` 中另行由编译期 `native_decide` 消解，而第二部分十二次分圆环 $\mathbb{Z}[\zeta_{12}]$ 终章模块完全在纯内核 `by decide` 中核销、无需外部有限盒假设），从而对**全体 $m, n \ge 2$ 零死角完成经典卡塔兰方程 $\alpha^m - \beta^n = 1$ 的条件分类封口**。

---

## Repository Structure & Lean 4 Module Map (`16,249` Lines)

| File / Directory | Lines | Mathematical & Verification Content |
|---|---:|---|
| `EisensteinCatalan/Basic.lean` | 1,024 | Ring $\mathcal{E} = \mathbb{Z}[\zeta_3]$, norm $a^2 - ab + b^2$, 6-unit classification, Euclidean division, Bézout GCD, primality of $\rho = 1 + 2\zeta_3$ and $2$, UFD $k$-th power splitting. |
| `EisensteinCatalan/UnitsAndATGBound.lean` | 350 | **Lemma 2.1** (`lemma1_unit_isolation`); **Proposition 2.2** zero-axiom rational $\mathbb{Q}(\zeta_3)$ Cover-$X$ audit (`QRat.prop1_rational_audit_verified`); `CoverXBoundSpec`. |
| `EisensteinCatalan/CubicDescent.lean` | 793 | **Proposition 3.1** (`prop2_no_signed_catalan_3_3`): unconditional $(3, 3)$ Gauss cyclotomic descent modulo $\rho^4 = 9$. |
| `EisensteinCatalan/PrimeExponents.lean` | 1,719 | **Propositions 3.3 & 3.4**: unconditional $(p, p)$ unit-forcing and $\{3, p\}$ impossibility for all primes $p \ge 5$. |
| `EisensteinCatalan/EllipticIsogeny.lean` | 3,200 | **Proposition 3.2(1) & 3.2(2)**: unconditional $\{2, 3\}$ and $\{3, 4\}$ homogeneous $2$- and $3$-isogeny descents (`(±ρ)⁴ - 8 = 1`) and $(2, 4)$ impossibility. |
| `EisensteinCatalan/FiniteExhaustion.lean` | 2,681 | **Theorem 1.2(3)** (`α^(2k) - β² ≠ 1`); **Proposition 4.1** 6-line root-bracket certificate and reduction of the 5 $\mathbb{Q}(\zeta_3)$ finite boxes. |
| `EisensteinCatalan/Z12Int.lean` | 1,750 | **Section 5.1–5.2**: Voronoi hexagonal division ($3N(r) \le N(b)$), $\mathbb{Z}[\zeta_{12}]$ Euclidean UFD, $\sigma_5$ relative-norm collapse to $w \in \mathbb{Z}[i]$, zero-axiom $\mathbb{Q}(\zeta_{12})$ Cover-$X$ audit (`propPart2_z12_rational_audit_verified`), unconditional $\beta^2 \ne 3$ & small-$N(\beta)$ proofs, and truncation $5 \le p \le 61$ under `CoverXZ12BoundSpec`. |
| `EisensteinCatalan/Z12BranchB.lean` | 867 | **Section 5.3 (`w.im = 0`)**: Square-splitting of $u^p + 1 = 3a^2$ into $12k^2 - 1$ and $12pk^2 - 1$, plus pure-kernel `UInt64` quadratic-residue sieve eliminating all `896` candidates (`branchB_impossible_of_coverXZ12`). |
| `EisensteinCatalan/Z12BranchA.lean` | 2,044 | **Section 5.3 (`w.im ≠ 0`)**: Degree-$4p$ tube inequality $(\mathrm{Im}((x + iy)^p))^4 \le 64(x^2+y^2)^p$, call-by-name-safe `stepReIm` engine, pure-kernel verification of `72` cones, `71` continued-fraction rungs, and `568` residual points (`no_nonunit_pow_sub_sq_eq_one`). |
| `EisensteinCatalan/MainTheorems.lean` | 633 | Pure-kernel assembly of **Theorem 1.1**, **Theorem 1.2(1)–(5)** (`theorem2_part4_pow_sub_sq`, `theorem2_part5_neg_sq_add_signed_odd_pow`), and unrestricted **Corollary 1.3** (`corollary1_full_from_spec`). |
| `EisensteinCatalan/VerifiedCertificates.lean` | 83 | Compiled `by native_decide` discharge of `FiniteATGSearchCert`, exporting `theorem1_from_ATG`, `theorem2_part2_from_ATG`, and `corollary1_full_from_ATG`. |
| `Challenge.lean` / `Solution.lean` | 997 | Self-contained zero-local-import statement surface (`279` lines `< 300`, `13` theorems, zero `/` or `%`) and pure-kernel `Solution` proofs (`718` lines; `[propext, Classical.choice, Quot.sound]` only) matching `comparator.json` and `formalization.yaml`. |
| `EisensteinCatalan.lean` / `Main.lean` / `AuditAxioms.lean` | 108 | Top-level barrel module, standalone native certificate runner (`lake exe eisensteincatalan`, all 7 checks), and `#print axioms` audit script. |
| `verification/` | — | Independent exact integer audit suites: `verify_eisenstein_catalan.py`, `verify_z12_part2_complete.py`, `redteam_symbolic_audit.py`, and `verify_cross_check.cs` (C#). |
| `paper/` | — | Pure `pdfLaTeX` manuscript `main.tex` and compiled `eisenstein_catalan_atg.pdf`. |

---

## One-Command Reproduction

Requires only [`elan` / `Lean 4 v4.37.1`](https://lean-lang.org/install/) (automatically selected via `lean-toolchain`; zero external packages downloaded):

```bash
# 1. Compile all 16,249 lines of Lean 4 proofs and Challenge/Solution targets
lake build

# 2. Run the standalone compiled native certificate executable (all 7 certificates)
lake exe eisensteincatalan

# 3. Audit the exact kernel axiom footprint of every main theorem
lake env lean AuditAxioms.lean

# 4. Run independent exact-integer Python & C# verification suites (Part I + Part II)
python verification/verify_eisenstein_catalan.py
python verification/verify_z12_part2_complete.py
python verification/redteam_symbolic_audit.py
```

---

## Kernel Axiom Audit (`#print axioms`)

- `EisensteinCatalan.QRat.prop1_rational_audit_verified` & `EisensteinCatalan.QRat.propPart2_z12_rational_audit_verified`: **depend on zero axioms** (`does not depend on any axioms`).
- All `13` Challenge theorems in `Solution.lean` (`chal_lemma1_unit_solutions_exist_iff` through `chal_corollary1_classical_eisenstein_catalan`) and all pure-kernel theorems in `MainTheorems.lean` / `Z12BranchA.lean`: depend **solely** on Lean's three standard logical axioms `[propext, Classical.choice, Quot.sound]` (zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `sorryAx`).
- Specialized theorems `theorem1_from_ATG`, `theorem2_part2_from_ATG`, `corollary1_full_from_ATG` in `VerifiedCertificates.lean`: invoke compiled `native_decide` evaluation to discharge the five Part I finite boxes (`FiniteATGSearchCert`), leaving `CoverXBoundSpec` and `CoverXZ12BoundSpec` as the sole mathematical hypotheses.

---

## Provenance & Scholarly Responsibility

Wenhan Xie conceived and directed this study, established and understood the complete mathematical classification framework, twelve-cyclotomic reduction, formal hypothesis interfaces, and deductive architecture across all sections and proof modules, and assumes full and sole scholarly responsibility for the entire contribution. During the preparation of this work, large language model (LLM) assistance was used under direct human direction and supervision for drafting and refactoring the dependency-free `Lean 4` formalization modules, auxiliary Python and C# exact integer audit suites, and manuscript drafting and language polishing. Through direct author verification performed independently of LLM-assisted drafting, all parts of this contribution—including all mathematical definitions, deductive arguments, explicit hypothesis specifications (`CoverXBoundSpec`, `CoverXZ12BoundSpec`, and `FiniteATGSearchSpec`), formal theorem statements, reflection certificates, verification scripts, and manuscript text—have been checked and understood by the human author (Wenhan Xie).

---

## License & Citation

- **Lean 4 Code & Verification Scripts**: [MIT License](LICENSE).
- **Mathematical Manuscript (`paper/`)**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- See [`CITATION.cff`](CITATION.cff) for machine-readable citation metadata.
