module

/-
  EisensteinCatalan/VerifiedCertificates.lean
  Native-compiled finite ATG box verification (`FiniteATGSearchCert`) and
  direct specialization of Theorem 1, Theorem 2(2), and Corollary 1 to the
  single upstream `[OAI-Height]`/`[OAI-Beal]` Cover-X spectral height specification
  `hATG : CoverXBoundSpec`.
-/

public import EisensteinCatalan.MainTheorems
public meta import EisensteinCatalan.FiniteExhaustion

@[expose] public section

namespace EisensteinCatalan

open EInt

theorem checkBox_2_5_k1_verified : checkBox_2_5_k1 = true := by native_decide
theorem checkBox_4_4_pos_verified : checkBox_4_4_pos = true := by native_decide
theorem checkBox_4_4_neg_verified : checkBox_4_4_neg = true := by native_decide
theorem checkBox_4_p_verified : checkBox_4_p = true := by native_decide
theorem checkBox_q_p_lt_verified : checkBox_q_p_lt = true := by native_decide

theorem finiteATGSearchCert_verified : FiniteATGSearchCert := by
  unfold FiniteATGSearchCert checkAllFiniteATGBoxes
  rw [checkBox_2_5_k1_verified, checkBox_4_4_pos_verified, checkBox_4_4_neg_verified,
      checkBox_4_p_verified, checkBox_q_p_lt_verified]
  rfl

/-- **Theorem 1** specialized with the machine-verified finite ATG box certificate. -/
theorem theorem1_from_ATG (hATG : CoverXBoundSpec)
    {m n : Nat} {ε δ : Int} {α β : EInt}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 ↔
      (IsUnitCatalanSol m n ε δ α β ∨
       (m = 4 ∧ n = 3 ∧ ε = 1 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) ∨
       (m = 3 ∧ n = 4 ∧ δ = 1 ∧ (β = rho ∨ β = -rho) ∧
        (α = ofInt (-2 * ε) ∨ α = ofInt (-2 * ε) * omega ∨ α = ofInt (-2 * ε) * omega2))) :=
  theorem1_signed_eisenstein_catalan hATG finiteATGSearchCert_verified hm hn hε hδ hα hβ

/-- **Theorem 2(2)** specialized with the machine-verified finite ATG box certificate. -/
theorem theorem2_part2_from_ATG (hATG : CoverXBoundSpec)
    {n : Nat} {δ : Int} {α β : EInt}
    (hn : 3 ≤ n) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + ofInt δ * (β ^ n) = 1 ↔
      (n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) :=
  theorem2_part2_sq_plus_signed_pow hATG finiteATGSearchCert_verified hn hδ hα hβ

/-- **Corollary 1 (Restricted v1 interface)** specialized with the machine-verified finite ATG box certificate. -/
theorem corollary1_from_ATG (hATG : CoverXBoundSpec)
    {m n : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hscope : 3 ≤ n ∨ (2 ∣ m) ∨ (3 ∣ m))
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔
      (IsUnitCatalanSol m n 1 (-1) α β ∨
       (m = 2 ∧ n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2)) ∨
       (m = 4 ∧ n = 3 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2))) :=
  corollary1_classical_eisenstein_catalan hATG finiteATGSearchCert_verified hm hn hscope hα hβ

/-- **Corollary 1 (Full Unrestricted Classical Catalan Equation for ALL `m, n ≥ 2`)**
    specialized with the machine-verified finite ATG box certificate, leaving only
    the upstream Cover-X height bounds `CoverXBoundSpec` and `CoverXZ12BoundSpec`. -/
theorem corollary1_full_from_ATG (hATG : CoverXBoundSpec) (hATG12 : CoverXZ12BoundSpec)
    {m n : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔
      (IsUnitCatalanSol m n 1 (-1) α β ∨
       (m = 2 ∧ n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2)) ∨
       (m = 4 ∧ n = 3 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2))) :=
  corollary1_full_classical_eisenstein_catalan hATG hATG12 finiteATGSearchCert_verified hm hn hα hβ

end EisensteinCatalan
