/-
  Challenge.lean — Concise human-auditable target statements for Palomar / Comparator.
  Imports ONLY the core definitions (`EInt`, `IsUnitE`, `IsNatPrime`, `IsSign`,
  `QRat.prop1RationalAuditCheck`, and `CoverXBoundSpec`) from `Basic` and `UnitsAndATGBound`.
-/

import EisensteinCatalan.UnitsAndATGBound

namespace EisensteinCatalanChallenge

open EisensteinCatalan EisensteinCatalan.EInt EisensteinCatalan.IntUFD

/-- Zero-axiom rational Taylor/cubic interval audit for Proposition 1 (`M < 2^51` and `M < 2^56.2`). -/
theorem chal_prop1_rational_audit :
    EisensteinCatalan.QRat.prop1RationalAuditCheck = true := by
  sorry

/-- Proposition 2 (Unconditional): `ε α³ + δ β³ ≠ 1` in `Z[ζ₃] \ {0}`. -/
theorem chal_prop2_no_signed_catalan_3_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ (3 : Nat)) ≠ 1 := by
  sorry

/-- Theorem 2(1) / Proposition 3(1b) (Unconditional): classification of `ε α² + δ β³ = 1` in `Z[ζ₃] \ {0}`. -/
theorem chal_prop3_1_signed_2_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  sorry

/-- Proposition 3(1c) (Unconditional): classification of `ε α⁴ + δ β³ = 1` (`(±ρ)⁴ - 8 = 1`) in `Z[ζ₃] \ {0}`. -/
theorem chal_prop3_1_signed_4_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = rho ∨ α = -rho) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  sorry

/-- Proposition 3(2) (Unconditional): `α² + β⁴ ≠ 1` in `Z[ζ₃] \ {0}`. -/
theorem chal_prop3_2_no_alpha2_plus_beta4_eq_one {α β : EInt}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + β ^ (4 : Nat) ≠ 1 := by
  sorry

/-- Proposition 4(1) (Unconditional): for any prime `p ≥ 5`, `γ₂^p - γ₁^p = 1` in `Z[ζ₃] \ {0}` forces units. -/
theorem chal_prop4_same_odd_prime_diff_one {p : Nat} {γ1 γ2 : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0)
    (heq : γ2 ^ p - γ1 ^ p = 1) :
    IsUnitE γ1 ∧ IsUnitE γ2 := by
  sorry

/-- Proposition 5 (Unconditional): for any prime `p ≥ 5`, `ε α³ + δ β^p ≠ 1` in `Z[ζ₃] \ {0}`. -/
theorem chal_prop5_no_mixed_3_p {p : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 := by
  sorry

/-- Theorem 2(3) (Unconditional): for every `k ≥ 1`, `α^(2k) - β² ≠ 1` in `Z[ζ₃] \ {0}`. -/
theorem chal_theorem2_part3_even_minus_sq {k : Nat} {α β : EInt}
    (hk : 1 ≤ k) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 * k) - β ^ (2 : Nat) ≠ 1 := by
  sorry

/-- Theorem 1 (Conditional on `CoverXBoundSpec`): complete classification of `ε α^m + δ β^n = 1` for all `m, n ≥ 3`. -/
theorem chal_theorem1_from_ATG (hATG : CoverXBoundSpec)
    {m n : Nat} {ε δ : Int} {α β : EInt}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 ↔
      ((IsUnitE α ∧ IsUnitE β ∧
        ((ofInt ε * (α ^ m) = -omega ∧ ofInt δ * (β ^ n) = -omega2) ∨
         (ofInt ε * (α ^ m) = -omega2 ∧ ofInt δ * (β ^ n) = -omega))) ∨
       (m = 4 ∧ n = 3 ∧ ε = 1 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) ∨
       (m = 3 ∧ n = 4 ∧ δ = 1 ∧ (β = rho ∨ β = -rho) ∧
        (α = ofInt (-2 * ε) ∨ α = ofInt (-2 * ε) * omega ∨ α = ofInt (-2 * ε) * omega2))) := by
  sorry

/-- Theorem 2(2) (Conditional on `CoverXBoundSpec`): complete classification of `α² + δ β^n = 1` (`n ≥ 3`). -/
theorem chal_theorem2_part2_from_ATG (hATG : CoverXBoundSpec)
    {n : Nat} {δ : Int} {α β : EInt}
    (hn : 3 ≤ n) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + ofInt δ * (β ^ n) = 1 ↔
      (n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  sorry

/-- Corollary 1 (Conditional on `CoverXBoundSpec`): classical Catalan equation `α^m - β^n = 1` in `Z[ζ₃] \ {0}`. -/
theorem chal_corollary1_from_ATG (hATG : CoverXBoundSpec)
    {m n : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hscope : 3 ≤ n ∨ (2 ∣ m) ∨ (3 ∣ m))
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔
      ((IsUnitE α ∧ IsUnitE β ∧
        ((ofInt 1 * (α ^ m) = -omega ∧ ofInt (-1) * (β ^ n) = -omega2) ∨
         (ofInt 1 * (α ^ m) = -omega2 ∧ ofInt (-1) * (β ^ n) = -omega))) ∨
       (m = 2 ∧ n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2)) ∨
       (m = 4 ∧ n = 3 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2))) := by
  sorry

end EisensteinCatalanChallenge
