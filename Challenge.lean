module

@[expose] public section

/-!
# Generalized Signed Catalan Equation over the Eisenstein Integers `ℤ[ζ₃]`

Self-contained Challenge module (importing only core Lean 4 `Init`) stating:
1. **Eight unconditional infinite-family theorems** (`chal_lemma1_unit_solutions_exist_iff`
   through `chal_theorem2_part3_even_minus_sq`): unit isolation/existence, `(3, 3)` Gauss
   cyclotomic descent, `{2, 3}` and `{3, 4}` elliptic isogeny descents (including ramified
   `9 = ρ⁴`), `(2, 4)` impossibility, `(p, p)` and `{3, p}` (`p ≥ 5`), and `α^(2k) - β² ≠ 1`.
2. **Five global classification theorems** (`chal_theorem1_signed_eisenstein_catalan`,
   `chal_theorem2_part2_sq_plus_signed_pow`, `chal_theorem2_part4_pow_sub_sq`,
   `chal_theorem2_part5_neg_sq_add_signed_odd_pow`, and the unrestricted
   `chal_corollary1_classical_eisenstein_catalan` across **all** `m, n ≥ 2`),
   explicitly parameterized by `CoverXBoundSpec`, `CoverXZ12BoundSpec`, and `FiniteATGSearchSpec`.
-/

namespace EisensteinCatalanChallenge

/-- An Eisenstein integer `re + im * ω ∈ ℤ[ζ₃]`, where `ω = ζ₃ = e^(2πi/3)` satisfies `ω² + ω + 1 = 0`. -/
structure EInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace EInt

def ofInt (n : Int) : EInt := ⟨n, 0⟩

instance : OfNat EInt n := ⟨⟨Int.ofNat n, 0⟩⟩

/-- Primitive cube roots of unity `ω = ζ₃`, `ω² = -1 - ω`, and ramified prime `ρ = 1 + 2ω` (`ρ² = -3`). -/
def omega : EInt := ⟨0, 1⟩
def omega2 : EInt := ⟨-1, -1⟩
def rho : EInt := ⟨1, 2⟩

def add (x y : EInt) : EInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : EInt) : EInt := ⟨-x.re, -x.im⟩
def sub (x y : EInt) : EInt := ⟨x.re - y.re, x.im - y.im⟩

/-- Exact ring multiplication `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω` using `ω² = -1 - ω`. -/
def mul (x y : EInt) : EInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩

/-- Algebraic field norm `N_{ℚ(ζ₃)/ℚ}(a + bω) = a² - ab + b²`. -/
def norm (x : EInt) : Int := x.re * x.re - x.re * x.im + x.im * x.im

def epow (x : EInt) : Nat → EInt
  | 0 => 1
  | k + 1 => mul (epow x k) x

instance : Add EInt := ⟨add⟩
instance : Neg EInt := ⟨neg⟩
instance : Sub EInt := ⟨sub⟩
instance : Mul EInt := ⟨mul⟩
instance : Pow EInt Nat := ⟨epow⟩

def DvdE (a b : EInt) : Prop := ∃ c : EInt, b = a * c
infix:50 " ∣ₑ " => DvdE

def IsUnitE (u : EInt) : Prop := ∃ v : EInt, u * v = 1
def IsCoprimeE (a b : EInt) : Prop := ∃ u v : EInt, u * a + v * b = 1

/-- Ring-theoretic prime element `p ∈ ℤ[ζ₃]`: nonzero, non-unit, and `p ∣ ab ⇒ p ∣ a ∨ p ∣ b`. -/
def PrimeE (p : EInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitE p ∧ ∀ a b : EInt, (p ∣ₑ (a * b)) → (p ∣ₑ a) ∨ (p ∣ₑ b)

end EInt

open EInt

def IsNatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def IsSign (s : Int) : Prop := s = 1 ∨ s = -1

/-- Cyclotomic unit solutions `(α, β) ∈ (ℤ[ζ₃]^×)²` to `ε α^m + δ β^n = 1` (`(-ω) + (-ω²) = 1`). -/
def IsUnitCatalanSol (m n : Nat) (ε δ : Int) (α β : EInt) : Prop :=
  IsUnitE α ∧ IsUnitE β ∧
  ((ofInt ε * (α ^ m) = -omega ∧ ofInt δ * (β ^ n) = -omega2) ∨
   (ofInt ε * (α ^ m) = -omega2 ∧ ofInt δ * (β ^ n) = -omega))

/-- Nonzero pairwise coprime triple `(T₁, T₂, T₃)` in `ℤ[ζ₃]` summing to zero. -/
structure PrimitiveSumE (T1 T2 T3 : EInt) : Prop where
  nz1 : T1 ≠ 0
  nz2 : T2 ≠ 0
  nz3 : T3 ≠ 0
  cop12 : IsCoprimeE T1 T2
  cop23 : IsCoprimeE T2 T3
  cop13 : IsCoprimeE T1 T3
  sum_zero : T1 + T2 + T3 = 0

def Full4E (T : EInt) : Prop :=
  T ≠ 0 ∧ ∀ p : EInt, PrimeE p → (p ∣ₑ T) → ((p ^ (4 : Nat)) ∣ₑ T)

def Full4Away2Val3E (T : EInt) : Prop :=
  T ≠ 0 ∧
  ((ofInt 2 ∣ₑ T) → ((ofInt 8) ∣ₑ T)) ∧
  (∀ p : EInt, PrimeE p → ¬(p ∣ₑ ofInt 2) → (p ∣ₑ T) → ((p ^ (4 : Nat)) ∣ₑ T))

/-- Explicit hypothesis interface isolating the upstream Cover-X spectral height inequality
    over `ℚ(ζ₃)` (`N(T_i) < 2^102` for 4-full triples; `N(T_i)^5 < 2^562` when `v_2 = 3`). -/
structure CoverXBoundSpec : Prop where
  bound_full4 :
    ∀ T1 T2 T3 : EInt,
      PrimitiveSumE T1 T2 T3 →
      Full4E T1 → Full4E T2 → Full4E T3 →
      (T3 = 1 ∨ T3 = -1) →
      norm T1 < (2 : Int) ^ (102 : Nat) ∧ norm T2 < (2 : Int) ^ (102 : Nat)
  bound_val3_at_two :
    ∀ T1 T2 T3 : EInt,
      PrimitiveSumE T1 T2 T3 →
      Full4Away2Val3E T1 → Full4Away2Val3E T2 → Full4Away2Val3E T3 →
      (T3 = 1 ∨ T3 = -1) →
      (norm T1) ^ (5 : Nat) < (2 : Int) ^ (562 : Nat) ∧
      (norm T2) ^ (5 : Nat) < (2 : Int) ^ (562 : Nat)

/-- Explicit hypothesis interface isolating the upstream Cover-X spectral height inequality
    over `ℚ(ζ₁₂)` applied to `(β + i) - (β - i) = 2i` for `β² + 1 = α^p` (`p ≥ 5` prime). -/
structure CoverXZ12BoundSpec : Prop where
  bound_sq_add_one_eq_pow :
    ∀ (α β : EInt) (p : Nat),
      IsNatPrime p → 5 ≤ p →
      α ≠ 0 → ¬IsUnitE α →
      β ^ (2 : Nat) + 1 = α ^ p →
      (norm α) ^ (5 * p) < (2 : Int) ^ (1239 : Nat) ∧
      (norm α) ^ p < (2 : Int) ^ (248 : Nat) ∧
      norm β < (2 : Int) ^ (124 : Nat)

/-- Explicit mathematical specification of the five finite bounded lattice boxes of Proposition 4.1
    (discharged via `native_decide` in `VerifiedCertificates.lean`, isolated here for pure-kernel replay). -/
structure FiniteATGSearchSpec : Prop where
  box_2_5_k1 :
    ∀ (σ : Int) (τ γ2 : EInt),
      IsSign σ → 1 ≤ norm τ → norm τ ≤ 91506 → γ2 ≠ 0 →
      (ofInt σ + ofInt 8 * τ) ^ (5 : Nat) - ofInt σ ≠ ofInt 8 * (γ2 ^ (5 : Nat))
  box_4_4_pos :
    ∀ (u γ1 β : EInt) (e1 : Nat),
      IsUnitE u → e1 < 13 → 1 ≤ norm γ1 → norm γ1 ≤ 83 → β ≠ 0 →
      3 ≤ norm ((1 : EInt) + u * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))) →
      norm ((1 : EInt) + u * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))) ≤ 47841287 →
      ((1 : EInt) + u * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))) ^ (4 : Nat) + β ^ (4 : Nat) ≠ 1
  box_4_4_neg :
    ∀ (α β : EInt),
      3 ≤ norm α → norm α ≤ 47841287 → β ≠ 0 →
      (4 : Int) ∣ α.re → (4 : Int) ∣ (α.im - 1) → ¬((3 : Int) ∣ (α.re + α.im)) →
      α ^ (4 : Nat) + β ^ (4 : Nat) + 1 ≠ 0
  box_4_p :
    ∀ (p : Nat) (ε δ : Int) (α β : EInt),
      IsNatPrime p → 5 ≤ p → p ≤ 61 → IsSign ε → IsSign δ →
      α ≠ 0 → 3 ≤ norm β → (norm β) ^ p < (2 : Int) ^ (102 : Nat) →
      0 ≤ β.im → (β.im = 0 → 1 ≤ β.re) →
      ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ p) ≠ 1
  box_q_p_lt :
    ∀ (p q : Nat) (ε δ : Int) (α β : EInt),
      IsNatPrime p → IsNatPrime q → 5 ≤ p → p < q → q ≤ 61 →
      IsSign ε → IsSign δ →
      3 ≤ norm α → (norm α) ^ q < (2 : Int) ^ (102 : Nat) →
      0 ≤ α.im → (α.im = 0 → 1 ≤ α.re) → β ≠ 0 →
      ofInt ε * (α ^ q) + ofInt δ * (β ^ p) ≠ 1

/-- **Lemma 2.1 (Unconditional)**: Cyclotomic unit solutions to `ε α^m + δ β^n = 1` exist iff
    `3 ∤ m`, `3 ∤ n`, `(2 ∣ m → ε = -1)`, and `(2 ∣ n → δ = -1)`. -/
theorem chal_lemma1_unit_solutions_exist_iff {m n : Nat} {ε δ : Int}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ) :
    (∃ α β : EInt, IsUnitE α ∧ IsUnitE β ∧ ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) ↔
      (¬(3 ∣ m) ∧ ¬(3 ∣ n) ∧ ((2 ∣ m) → ε = -1) ∧ ((2 ∣ n) → δ = -1)) := by
  sorry

/-- **Proposition 3.1 (Unconditional)**: `ε α³ + δ β³ ≠ 1` in `ℤ[ζ₃] \ {0}`. -/
theorem chal_prop2_no_signed_catalan_3_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ (3 : Nat)) ≠ 1 := by
  sorry

/-- **Theorem 1.2(1) / Proposition 3.2(1) (Unconditional)**: `ε α² + δ β³ = 1` in `ℤ[ζ₃] \ {0}`. -/
theorem chal_prop3_1_signed_2_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  sorry

/-- **Proposition 3.2(1) (Unconditional)**: `ε α⁴ + δ β³ = 1` in `ℤ[ζ₃] \ {0}` (`(±ρ)⁴ - 8 = 1`). -/
theorem chal_prop3_1_signed_4_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = rho ∨ α = -rho) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  sorry

/-- **Proposition 3.2(2) (Unconditional)**: `α² + β⁴ ≠ 1` in `ℤ[ζ₃] \ {0}`. -/
theorem chal_prop3_2_no_alpha2_plus_beta4_eq_one {α β : EInt}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + β ^ (4 : Nat) ≠ 1 := by
  sorry

/-- **Proposition 3.3(1) (Unconditional)**: For prime `p ≥ 5`, `γ₂^p - γ₁^p = 1` forces units. -/
theorem chal_prop4_same_odd_prime_diff_one {p : Nat} {γ1 γ2 : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0)
    (heq : γ2 ^ p - γ1 ^ p = 1) :
    IsUnitE γ1 ∧ IsUnitE γ2 := by
  sorry

/-- **Proposition 3.4 (Unconditional)**: For prime `p ≥ 5`, `ε α³ + δ β^p ≠ 1` in `ℤ[ζ₃] \ {0}`. -/
theorem chal_prop5_no_mixed_3_p {p : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 := by
  sorry

/-- **Theorem 1.2(3) (Unconditional)**: For every `k ≥ 1`, `α^(2k) - β² ≠ 1` in `ℤ[ζ₃] \ {0}`. -/
theorem chal_theorem2_part3_even_minus_sq {k : Nat} {α β : EInt}
    (hk : 1 ≤ k) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 * k) - β ^ (2 : Nat) ≠ 1 := by
  sorry

/-- **Theorem 1.1 (Conditional on `CoverXBoundSpec` and `FiniteATGSearchSpec`)**: Complete
    classification of `ε α^m + δ β^n = 1` in `ℤ[ζ₃] \ {0}` for all `m, n ≥ 3`. -/
theorem chal_theorem1_signed_eisenstein_catalan
    (hATG : CoverXBoundSpec) (hBox : FiniteATGSearchSpec)
    {m n : Nat} {ε δ : Int} {α β : EInt}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 ↔
      (IsUnitCatalanSol m n ε δ α β ∨
       (m = 4 ∧ n = 3 ∧ ε = 1 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) ∨
       (m = 3 ∧ n = 4 ∧ δ = 1 ∧ (β = rho ∨ β = -rho) ∧
        (α = ofInt (-2 * ε) ∨ α = ofInt (-2 * ε) * omega ∨ α = ofInt (-2 * ε) * omega2))) := by
  sorry

/-- **Theorem 1.2(2) (Conditional on `CoverXBoundSpec` and `FiniteATGSearchSpec`)**: Complete
    classification of `α² + δ β^n = 1` (`n ≥ 3`, `δ ∈ {+1, -1}`) in `ℤ[ζ₃] \ {0}`. -/
theorem chal_theorem2_part2_sq_plus_signed_pow
    (hATG : CoverXBoundSpec) (hBox : FiniteATGSearchSpec)
    {n : Nat} {δ : Int} {α β : EInt}
    (hn : 3 ≤ n) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + ofInt δ * (β ^ n) = 1 ↔
      (n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  sorry

/-- **Theorem 1.2(4) (Conditional on `CoverXZ12BoundSpec` alone; pure-kernel)**: Complete
    `ℤ[ζ₁₂]` degree-2 classification of `α^m - β² = 1` in `ℤ[ζ₃] \ {0}` for **all** `m ≥ 2`. -/
theorem chal_theorem2_part4_pow_sub_sq
    (hATG12 : CoverXZ12BoundSpec)
    {m : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ (2 : Nat) = 1 ↔ IsUnitCatalanSol m 2 1 (-1) α β := by
  sorry

/-- **Theorem 1.2(5) (Conditional on `CoverXZ12BoundSpec` alone; pure-kernel)**: Complete
    signed classification of `-β² + δ α^m = 1` in `ℤ[ζ₃] \ {0}` for all odd `m ≥ 3`. -/
theorem chal_theorem2_part5_neg_sq_add_signed_odd_pow
    (hATG12 : CoverXZ12BoundSpec)
    {m : Nat} {δ : Int} {α β : EInt}
    (hm : 3 ≤ m) (hodd : ¬(2 ∣ m)) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt (-1) * (β ^ (2 : Nat)) + ofInt δ * (α ^ m) = 1 ↔
      IsUnitCatalanSol 2 m (-1) δ β α := by
  sorry

/-- **Corollary 1.3 (Full Unrestricted Classical Catalan Equation across ALL `m, n ≥ 2`)**:
    Complete classification of `α^m - β^n = 1` in `ℤ[ζ₃] \ {0}` for every `m ≥ 2` and `n ≥ 2`
    (with zero excluded subfamilies), under `CoverXBoundSpec`, `CoverXZ12BoundSpec`, and `FiniteATGSearchSpec`. -/
theorem chal_corollary1_classical_eisenstein_catalan
    (hATG : CoverXBoundSpec) (hATG12 : CoverXZ12BoundSpec) (hBox : FiniteATGSearchSpec)
    {m n : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔
      (IsUnitCatalanSol m n 1 (-1) α β ∨
       (m = 2 ∧ n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2)) ∨
       (m = 4 ∧ n = 3 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2))) := by
  sorry

end EisensteinCatalanChallenge
