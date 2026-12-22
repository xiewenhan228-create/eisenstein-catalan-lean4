module

@[expose] public section

/-!
# Generalized Signed Catalan Equation over the Eisenstein Integers `ℤ[ζ₃]`

Self-contained Challenge module (importing only core Lean 4 `Init`) stating the
principal theorems of:

> *The Generalized Signed Catalan Equation over the Eisenstein Integers:
> Classification via Arithmetic Tensor Geometry and Lean 4 Formalization*

1. **Eight unconditional infinite-family theorems** (`chal_lemma1_unit_solutions_exist_iff`
   through `chal_theorem2_part3_even_minus_sq`): unit isolation and existence, `(3, 3)`
   Gauss cyclotomic descent, `{2, 3}` and `{3, 4}` elliptic 2- and 3-isogeny descents
   (including the ramified promotion `9 = ρ⁴` yielding `(±ρ)⁴ - (2ω^j)³ = 1`), `(2, 4)`
   impossibility, equal odd prime exponents `(p, p)` (`p ≥ 5`), mixed exponents `{3, p}`
   (`p ≥ 5`), and even-power minus square `α^(2k) - β² ≠ 1`.
2. **Three global classification theorems** (`chal_theorem1_signed_eisenstein_catalan`,
   `chal_theorem2_part2_sq_plus_signed_pow`, `chal_corollary1_classical_eisenstein_catalan`),
   explicitly parameterized by `CoverXBoundSpec` and `FiniteATGSearchSpec`.
-/

namespace EisensteinCatalanChallenge

/-- An Eisenstein integer `re + im * ω ∈ ℤ[ζ₃]`, where `ω = ζ₃ = e^(2πi/3)` satisfies `ω² + ω + 1 = 0`. -/
structure EInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace EInt

/-- Canonical embedding `ℤ ↪ ℤ[ζ₃]`, sending `n ↦ n + 0·ω`. -/
def ofInt (n : Int) : EInt := ⟨n, 0⟩

instance : OfNat EInt n := ⟨⟨Int.ofNat n, 0⟩⟩

/-- Primitive cube root of unity `ω = ζ₃`. -/
def omega : EInt := ⟨0, 1⟩

/-- Conjugate primitive cube root of unity `ω² = ζ₃² = -1 - ω`. -/
def omega2 : EInt := ⟨-1, -1⟩

/-- The unique ramified prime `ρ = ω - ω² = 1 + 2ω = i√3` above `3`, satisfying `ρ² = -3` and `ρ⁴ = 9`. -/
def rho : EInt := ⟨1, 2⟩

def add (x y : EInt) : EInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : EInt) : EInt := ⟨-x.re, -x.im⟩
def sub (x y : EInt) : EInt := ⟨x.re - y.re, x.im - y.im⟩

/-- Exact ring multiplication `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω` using `ω² = -1 - ω`. -/
def mul (x y : EInt) : EInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩

/-- Algebraic field norm `N_{ℚ(ζ₃)/ℚ}(a + bω) = |a + bω|² = a² - ab + b²`. -/
def norm (x : EInt) : Int := x.re * x.re - x.re * x.im + x.im * x.im

/-- Natural-number exponentiation in `ℤ[ζ₃]`. -/
def epow (x : EInt) : Nat → EInt
  | 0 => 1
  | k + 1 => mul (epow x k) x

instance : Add EInt := ⟨add⟩
instance : Neg EInt := ⟨neg⟩
instance : Sub EInt := ⟨sub⟩
instance : Mul EInt := ⟨mul⟩
instance : Pow EInt Nat := ⟨epow⟩

/-- Ring divisibility `a ∣ b` in `ℤ[ζ₃]`. -/
def DvdE (a b : EInt) : Prop := ∃ c : EInt, b = a * c

infix:50 " ∣ₑ " => DvdE

/-- Multiplicative unit in `ℤ[ζ₃]^× = {±1, ±ω, ±ω²}`. -/
def IsUnitE (u : EInt) : Prop := ∃ v : EInt, u * v = 1

/-- Unit-ideal (Bézout) coprimality `(a, b) = (1)` in the Euclidean domain `ℤ[ζ₃]`. -/
def IsCoprimeE (a b : EInt) : Prop := ∃ u v : EInt, u * a + v * b = 1

/-- Ring-theoretic prime element `p ∈ ℤ[ζ₃]`: nonzero, non-unit, and `p ∣ ab ⇒ p ∣ a ∨ p ∣ b`. -/
def PrimeE (p : EInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitE p ∧ ∀ a b : EInt, (p ∣ₑ (a * b)) → (p ∣ₑ a) ∨ (p ∣ₑ b)

end EInt

open EInt

/-- Standard primality predicate on `ℕ`. -/
def IsNatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Sign indicator `s ∈ {+1, -1}`. -/
def IsSign (s : Int) : Prop := s = 1 ∨ s = -1

/-- Cyclotomic unit solutions `(α, β) ∈ (ℤ[ζ₃]^×)²` to `ε α^m + δ β^n = 1`, whose summands
    are necessarily `{ -ω, -ω² }` since `(-ω) + (-ω²) = 1`. -/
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

/-- A nonzero `T ∈ ℤ[ζ₃]` is `4`-full (`v_π(T) ≥ 4` for every prime `π ∣ T`). -/
def Full4E (T : EInt) : Prop :=
  T ≠ 0 ∧ ∀ p : EInt, PrimeE p → (p ∣ₑ T) → ((p ^ (4 : Nat)) ∣ₑ T)

/-- A nonzero `T ∈ ℤ[ζ₃]` is `4`-full away from the inert prime `2` and satisfies `v_2(T) ∈ {0} ∪ [3, ∞)`. -/
def Full4Away2Val3E (T : EInt) : Prop :=
  T ≠ 0 ∧
  ((ofInt 2 ∣ₑ T) → ((ofInt 8) ∣ₑ T)) ∧
  (∀ p : EInt, PrimeE p → ¬(p ∣ₑ ofInt 2) → (p ∣ₑ T) → ((p ^ (4 : Nat)) ∣ₑ T))

/-- Explicit hypothesis interface isolating the upstream Cover-X spectral height inequality
    (Proposition 2.2 of the accompanying paper): `max |T_i| < 2^51` (`N(T_i) < 2^102`) for
    primitive `4`-full triples with `T₃ = ±1`, and `max |T_i| < 2^56.2` (`N(T_i)^5 < 2^562`)
    when one term has `2`-adic valuation `3`. -/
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

/-- Explicit mathematical specification of the five finite bounded lattice boxes to which
    Proposition 4.1 reduces all remaining high-exponent non-unit branches under `CoverXBoundSpec`.
    In `EisensteinCatalan/VerifiedCertificates.lean`, this hypothesis is discharged computationally
    via `native_decide`; it is abstracted as an explicit parameter here so that `Solution.lean`
    is verified in pure logic without `Lean.ofReduceBool`. -/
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

/-- **Lemma 2.1 (Unconditional)**: For `m, n ≥ 2` and `ε, δ ∈ {+1, -1}`, cyclotomic unit
    solutions `(α, β) ∈ (ℤ[ζ₃]^×)²` to `ε α^m + δ β^n = 1` exist if and only if
    `3 ∤ m`, `3 ∤ n`, `(2 ∣ m → ε = -1)`, and `(2 ∣ n → δ = -1)`. -/
theorem chal_lemma1_unit_solutions_exist_iff {m n : Nat} {ε δ : Int}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ) :
    (∃ α β : EInt, IsUnitE α ∧ IsUnitE β ∧ ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) ↔
      (¬(3 ∣ m) ∧ ¬(3 ∣ n) ∧ ((2 ∣ m) → ε = -1) ∧ ((2 ∣ n) → δ = -1)) := by
  sorry

/-- **Proposition 3.1 (Unconditional)**: `ε α³ + δ β³ ≠ 1` for all nonzero `α, β ∈ ℤ[ζ₃] \ {0}`. -/
theorem chal_prop2_no_signed_catalan_3_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ (3 : Nat)) ≠ 1 := by
  sorry

/-- **Theorem 1.2(1) / Proposition 3.2(1) (Unconditional)**: Complete classification of
    `ε α² + δ β³ = 1` in `ℤ[ζ₃] \ {0}` (`(±3)² + δ(-2δω^j)³ = 9 - 8 = 1`). -/
theorem chal_prop3_1_signed_2_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  sorry

/-- **Proposition 3.2(1) (Unconditional)**: Complete classification of `ε α⁴ + δ β³ = 1`
    in `ℤ[ζ₃] \ {0}` (`(±ρ)⁴ + δ(-2δω^j)³ = 9 - 8 = 1`). -/
theorem chal_prop3_1_signed_4_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = rho ∨ α = -rho) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  sorry

/-- **Proposition 3.2(2) (Unconditional)**: `α² + β⁴ ≠ 1` for all nonzero `α, β ∈ ℤ[ζ₃] \ {0}`. -/
theorem chal_prop3_2_no_alpha2_plus_beta4_eq_one {α β : EInt}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + β ^ (4 : Nat) ≠ 1 := by
  sorry

/-- **Proposition 3.3(1) (Unconditional)**: For every prime `p ≥ 5`, any nonzero
    `γ₁, γ₂ ∈ ℤ[ζ₃] \ {0}` satisfying `γ₂^p - γ₁^p = 1` must both be units in `ℤ[ζ₃]^×`. -/
theorem chal_prop4_same_odd_prime_diff_one {p : Nat} {γ1 γ2 : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0)
    (heq : γ2 ^ p - γ1 ^ p = 1) :
    IsUnitE γ1 ∧ IsUnitE γ2 := by
  sorry

/-- **Proposition 3.4 (Unconditional)**: For every prime `p ≥ 5` and `ε, δ ∈ {+1, -1}`,
    `ε α³ + δ β^p ≠ 1` for all nonzero `α, β ∈ ℤ[ζ₃] \ {0}`. -/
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

/-- **Corollary 1.3 (Conditional on `CoverXBoundSpec` and `FiniteATGSearchSpec`)**: Classical
    Catalan equation `α^m - β^n = 1` in `ℤ[ζ₃] \ {0}` for all `m, n ≥ 2` satisfying
    `3 ≤ n ∨ 2 ∣ m ∨ 3 ∣ m` (excluding only the unresolved `ℤ[ζ₁₂]` subfamily `n = 2, gcd(m, 6) = 1`). -/
theorem chal_corollary1_classical_eisenstein_catalan
    (hATG : CoverXBoundSpec) (hBox : FiniteATGSearchSpec)
    {m n : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hscope : 3 ≤ n ∨ (2 ∣ m) ∨ (3 ∣ m))
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔
      (IsUnitCatalanSol m n 1 (-1) α β ∨
       (m = 2 ∧ n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2)) ∨
       (m = 4 ∧ n = 3 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2))) := by
  sorry

end EisensteinCatalanChallenge
