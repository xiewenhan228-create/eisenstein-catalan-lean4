/-
  Solution.lean — Complete `sorry`-free proofs matching `Challenge.lean` for Palomar / Comparator.
-/

import EisensteinCatalan

namespace EisensteinCatalanChallenge

open EisensteinCatalan EisensteinCatalan.EInt EisensteinCatalan.IntUFD

theorem chal_prop1_rational_audit :
    EisensteinCatalan.QRat.prop1RationalAuditCheck = true :=
  EisensteinCatalan.QRat.prop1_rational_audit_verified

theorem chal_prop2_no_signed_catalan_3_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ (3 : Nat)) ≠ 1 :=
  EisensteinCatalan.prop2_no_signed_catalan_3_3 hε hδ hα hβ

theorem chal_prop3_1_signed_2_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) :=
  EisensteinCatalan.prop3_1_signed_2_3 hε hδ hα hβ

theorem chal_prop3_1_signed_4_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = rho ∨ α = -rho) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) :=
  EisensteinCatalan.prop3_1_signed_4_3 hε hδ hα hβ

theorem chal_prop3_2_no_alpha2_plus_beta4_eq_one {α β : EInt}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + β ^ (4 : Nat) ≠ 1 :=
  EisensteinCatalan.prop3_2_no_alpha2_plus_beta4_eq_one hα hβ

theorem chal_prop4_same_odd_prime_diff_one {p : Nat} {γ1 γ2 : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0)
    (heq : γ2 ^ p - γ1 ^ p = 1) :
    IsUnitE γ1 ∧ IsUnitE γ2 :=
  EisensteinCatalan.prop4_same_odd_prime_diff_one hp h5 hγ1 hγ2 heq

theorem chal_prop5_no_mixed_3_p {p : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 :=
  EisensteinCatalan.prop5_no_mixed_3_p hp h5 hε hδ hα hβ

theorem chal_theorem2_part3_even_minus_sq {k : Nat} {α β : EInt}
    (hk : 1 ≤ k) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 * k) - β ^ (2 : Nat) ≠ 1 :=
  EisensteinCatalan.theorem2_part3_even_minus_sq hk hα hβ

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
        (α = ofInt (-2 * ε) ∨ α = ofInt (-2 * ε) * omega ∨ α = ofInt (-2 * ε) * omega2))) :=
  EisensteinCatalan.theorem1_from_ATG hATG hm hn hε hδ hα hβ

theorem chal_theorem2_part2_from_ATG (hATG : CoverXBoundSpec)
    {n : Nat} {δ : Int} {α β : EInt}
    (hn : 3 ≤ n) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + ofInt δ * (β ^ n) = 1 ↔
      (n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) :=
  EisensteinCatalan.theorem2_part2_from_ATG hATG hn hδ hα hβ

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
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2))) :=
  EisensteinCatalan.corollary1_from_ATG hATG hm hn hscope hα hβ

end EisensteinCatalanChallenge
