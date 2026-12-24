module

public import EisensteinCatalan.MainTheorems

@[expose] public section

/-!
# Solution Module for Palomar / Comparator

Supplies pure-kernel (`propext`, `Quot.sound`, `Classical.choice` only; zero `sorry`,
zero `Lean.ofReduceBool`) proofs of all 13 declarations in `Challenge.lean`.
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

private abbrev IE := EisensteinCatalan.EInt

private def toE (z : EInt) : IE := ⟨z.re, z.im⟩
private def ofE (z : IE) : EInt := ⟨z.re, z.im⟩

private theorem ofE_toE (z : EInt) : ofE (toE z) = z := by cases z; rfl
private theorem toE_ofE (z : IE) : toE (ofE z) = z := by cases z; rfl

private theorem toE_inj {x y : EInt} (h : toE x = toE y) : x = y := by
  cases x; cases y; cases h; rfl

private theorem toE_ne {x y : EInt} (h : x ≠ y) : toE x ≠ toE y :=
  fun heq => h (toE_inj heq)

private theorem ofE_inj {x y : IE} (h : ofE x = ofE y) : x = y := by
  cases x; cases y; cases h; rfl

private theorem toE_ofNat (n : Nat) : toE (OfNat.ofNat n) = OfNat.ofNat n := rfl
private theorem toE_zero : toE 0 = 0 := rfl
private theorem toE_one : toE 1 = 1 := rfl
private theorem toE_ofInt (n : Int) : toE (ofInt n) = EisensteinCatalan.EInt.ofInt n := rfl
private theorem toE_omega : toE omega = EisensteinCatalan.EInt.omega := rfl
private theorem toE_omega2 : toE omega2 = EisensteinCatalan.EInt.omega2 := rfl
private theorem toE_rho : toE rho = EisensteinCatalan.EInt.rho := rfl

private theorem toE_add (x y : EInt) : toE (x + y) = toE x + toE y := rfl
private theorem toE_neg (x : EInt) : toE (-x) = -(toE x) := rfl
private theorem toE_sub (x y : EInt) : toE (x - y) = toE x - toE y := rfl
private theorem toE_mul (x y : EInt) : toE (x * y) = toE x * toE y := rfl
private theorem toE_norm (x : EInt) : norm x = EisensteinCatalan.EInt.norm (toE x) := rfl

private theorem toE_pow (x : EInt) : ∀ k : Nat, toE (x ^ k) = (toE x) ^ k
  | 0 => rfl
  | k + 1 => by
    change toE (x ^ k * x) = (toE x) ^ k * toE x
    rw [toE_mul, toE_pow x k]

private theorem ofE_add (x y : IE) : ofE (x + y) = ofE x + ofE y := rfl
private theorem ofE_neg (x : IE) : ofE (-x) = -(ofE x) := rfl
private theorem ofE_mul (x y : IE) : ofE (x * y) = ofE x * ofE y := rfl
private theorem ofE_ofInt (n : Int) : ofE (EisensteinCatalan.EInt.ofInt n) = ofInt n := rfl
private theorem ofE_norm (x : IE) : norm (ofE x) = EisensteinCatalan.EInt.norm x := rfl

private theorem ofE_pow (x : IE) : ∀ k : Nat, ofE (x ^ k) = (ofE x) ^ k
  | 0 => rfl
  | k + 1 => by
    change ofE (x ^ k * x) = (ofE x) ^ k * ofE x
    rw [ofE_mul, ofE_pow x k]

private theorem toE_dvdE_iff (a b : EInt) :
    (a ∣ₑ b) ↔ EisensteinCatalan.EInt.DvdE (toE a) (toE b) := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨toE c, rfl⟩
  · rintro ⟨c, hc⟩; exact ⟨ofE c, toE_inj (by rw [toE_mul, toE_ofE]; exact hc)⟩

private theorem toE_isUnitE_iff (u : EInt) :
    IsUnitE u ↔ EisensteinCatalan.EInt.IsUnitE (toE u) := by
  constructor
  · rintro ⟨v, hv⟩; exact ⟨toE v, by rw [← toE_mul, hv]; rfl⟩
  · rintro ⟨v, hv⟩; exact ⟨ofE v, toE_inj (by rw [toE_mul, toE_ofE]; exact hv)⟩

private theorem toE_isCoprimeE_iff (a b : EInt) :
    IsCoprimeE a b ↔ EisensteinCatalan.EInt.IsCoprimeE (toE a) (toE b) := by
  constructor
  · rintro ⟨u, v, huv⟩
    exact ⟨toE u, toE v, by rw [← toE_mul, ← toE_mul, ← toE_add, huv]; rfl⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨ofE u, ofE v, toE_inj (by
      rw [toE_add, toE_mul, toE_mul, toE_ofE, toE_ofE]; exact huv)⟩

private theorem toE_primeE_iff (p : EInt) :
    PrimeE p ↔ EisensteinCatalan.EInt.PrimeE (toE p) := by
  constructor
  · rintro ⟨hp0, hpnu, hfac⟩
    refine ⟨toE_ne hp0, fun hu => hpnu ((toE_isUnitE_iff p).mpr hu), ?_⟩
    intro a b hab
    have hab' : p ∣ₑ (ofE a * ofE b) :=
      (toE_dvdE_iff p (ofE a * ofE b)).mpr (by rw [toE_mul, toE_ofE, toE_ofE]; exact hab)
    rcases hfac (ofE a) (ofE b) hab' with ha | hb
    · exact .inl (by have h := (toE_dvdE_iff p (ofE a)).mp ha; rwa [toE_ofE] at h)
    · exact .inr (by have h := (toE_dvdE_iff p (ofE b)).mp hb; rwa [toE_ofE] at h)
  · rintro ⟨hp0, hpnu, hfac⟩
    refine ⟨fun h0 => hp0 (by rw [h0]; rfl), fun hu => hpnu ((toE_isUnitE_iff p).mp hu), ?_⟩
    intro a b hab
    have hab' := (toE_dvdE_iff p (a * b)).mp hab
    rw [toE_mul] at hab'
    rcases hfac (toE a) (toE b) hab' with ha | hb
    · exact .inl ((toE_dvdE_iff p a).mpr ha)
    · exact .inr ((toE_dvdE_iff p b).mpr hb)

private theorem toE_unitCatalanSol_iff (m n : Nat) (ε δ : Int) (α β : EInt) :
    IsUnitCatalanSol m n ε δ α β ↔
      EisensteinCatalan.IsUnitCatalanSol m n ε δ (toE α) (toE β) := by
  unfold IsUnitCatalanSol EisensteinCatalan.IsUnitCatalanSol
  rw [toE_isUnitE_iff, toE_isUnitE_iff]
  constructor
  · rintro ⟨h1, h2, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · refine ⟨h1, h2, .inl ⟨?_, ?_⟩⟩
      · have := congrArg toE ha; rwa [toE_mul, toE_ofInt, toE_pow] at this
      · have := congrArg toE hb; rwa [toE_mul, toE_ofInt, toE_pow] at this
    · refine ⟨h1, h2, .inr ⟨?_, ?_⟩⟩
      · have := congrArg toE ha; rwa [toE_mul, toE_ofInt, toE_pow] at this
      · have := congrArg toE hb; rwa [toE_mul, toE_ofInt, toE_pow] at this
  · rintro ⟨h1, h2, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · refine ⟨h1, h2, .inl ⟨toE_inj (by rwa [toE_mul, toE_ofInt, toE_pow]),
                             toE_inj (by rwa [toE_mul, toE_ofInt, toE_pow])⟩⟩
    · refine ⟨h1, h2, .inr ⟨toE_inj (by rwa [toE_mul, toE_ofInt, toE_pow]),
                             toE_inj (by rwa [toE_mul, toE_ofInt, toE_pow])⟩⟩

private theorem ofE_full4E {T : IE} (h : EisensteinCatalan.Full4E T) : Full4E (ofE T) := by
  refine ⟨fun h0 => h.1 (ofE_inj h0), ?_⟩
  intro p hp hpd
  have hp' : EisensteinCatalan.EInt.PrimeE (toE p) := (toE_primeE_iff p).mp hp
  have hpd' : EisensteinCatalan.EInt.DvdE (toE p) T := by
    have := (toE_dvdE_iff p (ofE T)).mp hpd
    rwa [toE_ofE] at this
  have h4 := h.2 (toE p) hp' hpd'
  apply (toE_dvdE_iff (p ^ (4 : Nat)) (ofE T)).mpr
  rw [toE_pow, toE_ofE]
  exact h4

private theorem ofE_full4Away2Val3E {T : IE}
    (h : EisensteinCatalan.Full4Away2Val3E T) : Full4Away2Val3E (ofE T) := by
  refine ⟨fun h0 => h.1 (ofE_inj h0), ?_, ?_⟩
  · intro h2
    have h2' : EisensteinCatalan.EInt.DvdE (EisensteinCatalan.EInt.ofInt 2) T := by
      have := (toE_dvdE_iff (ofInt 2) (ofE T)).mp h2
      rwa [toE_ofE] at this
    have h8' := h.2.1 h2'
    apply (toE_dvdE_iff (ofInt 8) (ofE T)).mpr
    rwa [toE_ofE]
  · intro p hp hnot2 hpd
    have hp' : EisensteinCatalan.EInt.PrimeE (toE p) := (toE_primeE_iff p).mp hp
    have hnot2' : ¬EisensteinCatalan.EInt.DvdE (toE p) (EisensteinCatalan.EInt.ofInt 2) :=
      fun hd => hnot2 ((toE_dvdE_iff p (ofInt 2)).mpr hd)
    have hpd' : EisensteinCatalan.EInt.DvdE (toE p) T := by
      have := (toE_dvdE_iff p (ofE T)).mp hpd
      rwa [toE_ofE] at this
    have h4 := h.2.2 (toE p) hp' hnot2' hpd'
    apply (toE_dvdE_iff (p ^ (4 : Nat)) (ofE T)).mpr
    rw [toE_pow, toE_ofE]
    exact h4

private theorem bridge_coverX (h : CoverXBoundSpec) : EisensteinCatalan.CoverXBoundSpec := by
  refine ⟨?_, ?_⟩
  · intro T1 T2 T3 hprim hf1 hf2 hf3 hT3
    have hp' : PrimitiveSumE (ofE T1) (ofE T2) (ofE T3) :=
      ⟨fun h0 => hprim.nz1 (ofE_inj h0),
       fun h0 => hprim.nz2 (ofE_inj h0),
       fun h0 => hprim.nz3 (ofE_inj h0),
       (toE_isCoprimeE_iff (ofE T1) (ofE T2)).mpr (by rw [toE_ofE, toE_ofE]; exact hprim.cop12),
       (toE_isCoprimeE_iff (ofE T2) (ofE T3)).mpr (by rw [toE_ofE, toE_ofE]; exact hprim.cop23),
       (toE_isCoprimeE_iff (ofE T1) (ofE T3)).mpr (by rw [toE_ofE, toE_ofE]; exact hprim.cop13),
       toE_inj (by rw [toE_add, toE_add, toE_ofE, toE_ofE, toE_ofE]; exact hprim.sum_zero)⟩
    have hT3' : ofE T3 = 1 ∨ ofE T3 = -1 := by
      rcases hT3 with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    have hb := h.bound_full4 (ofE T1) (ofE T2) (ofE T3) hp'
      (ofE_full4E hf1) (ofE_full4E hf2) (ofE_full4E hf3) hT3'
    rwa [ofE_norm, ofE_norm] at hb
  · intro T1 T2 T3 hprim hf1 hf2 hf3 hT3
    have hp' : PrimitiveSumE (ofE T1) (ofE T2) (ofE T3) :=
      ⟨fun h0 => hprim.nz1 (ofE_inj h0),
       fun h0 => hprim.nz2 (ofE_inj h0),
       fun h0 => hprim.nz3 (ofE_inj h0),
       (toE_isCoprimeE_iff (ofE T1) (ofE T2)).mpr (by rw [toE_ofE, toE_ofE]; exact hprim.cop12),
       (toE_isCoprimeE_iff (ofE T2) (ofE T3)).mpr (by rw [toE_ofE, toE_ofE]; exact hprim.cop23),
       (toE_isCoprimeE_iff (ofE T1) (ofE T3)).mpr (by rw [toE_ofE, toE_ofE]; exact hprim.cop13),
       toE_inj (by rw [toE_add, toE_add, toE_ofE, toE_ofE, toE_ofE]; exact hprim.sum_zero)⟩
    have hT3' : ofE T3 = 1 ∨ ofE T3 = -1 := by
      rcases hT3 with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    have hb := h.bound_val3_at_two (ofE T1) (ofE T2) (ofE T3) hp'
      (ofE_full4Away2Val3E hf1) (ofE_full4Away2Val3E hf2) (ofE_full4Away2Val3E hf3) hT3'
    rwa [ofE_norm, ofE_norm] at hb

private theorem bridge_coverXZ12 (h : CoverXZ12BoundSpec) :
    EisensteinCatalan.CoverXZ12BoundSpec := by
  refine ⟨?_⟩
  intro α β p hp h5 hα0 hαu heq
  have hα0' : ofE α ≠ 0 := fun h0 => hα0 (ofE_inj h0)
  have hαu' : ¬IsUnitE (ofE α) := fun hu =>
    hαu (by have h' := (toE_isUnitE_iff (ofE α)).mp hu; rwa [toE_ofE] at h')
  have heq' : (ofE β) ^ (2 : Nat) + 1 = (ofE α) ^ p := by
    apply toE_inj
    rw [toE_add, toE_pow, toE_one, toE_pow, toE_ofE, toE_ofE]
    exact heq
  have hb := h.bound_sq_add_one_eq_pow (ofE α) (ofE β) p hp h5 hα0' hαu' heq'
  rwa [ofE_norm, ofE_norm] at hb

private theorem bridge_searchSpec (h : FiniteATGSearchSpec) :
    EisensteinCatalan.FiniteATGSearchSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ τ γ2 hσ h1 h2 hnz heq
    apply h.box_2_5_k1 σ (ofE τ) (ofE γ2) hσ
      (by rw [ofE_norm]; exact h1) (by rw [ofE_norm]; exact h2)
      (fun h0 => hnz (ofE_inj h0))
    apply toE_inj
    rw [toE_sub, toE_pow, toE_add, toE_ofInt, toE_mul, toE_ofInt, toE_ofE,
        toE_mul, toE_ofInt, toE_pow, toE_ofE]
    exact heq
  · intro u γ1 β e1 hu he1 h1 h2 hβ hna1 hna2 heq
    have hu' : IsUnitE (ofE u) := (toE_isUnitE_iff (ofE u)).mpr (by rwa [toE_ofE])
    have hexpr : toE ((1 : EInt) + ofE u * ((ofInt 2) ^ e1) * ((ofE γ1) ^ (4 : Nat))) =
        (1 : IE) + u * ((EisensteinCatalan.EInt.ofInt 2) ^ e1) * (γ1 ^ (4 : Nat)) := by
      rw [toE_add, toE_one, toE_mul, toE_mul, toE_ofE, toE_pow, toE_ofInt, toE_pow, toE_ofE]
    apply h.box_4_4_pos (ofE u) (ofE γ1) (ofE β) e1 hu' he1
      (by rw [ofE_norm]; exact h1) (by rw [ofE_norm]; exact h2)
      (fun h0 => hβ (ofE_inj h0))
      (by rw [toE_norm, hexpr]; exact hna1)
      (by rw [toE_norm, hexpr]; exact hna2)
    apply toE_inj
    rw [toE_add, toE_pow, hexpr, toE_pow, toE_ofE]
    exact heq
  · intro α β h1 h2 hβ hd1 hd2 hd3 heq
    apply h.box_4_4_neg (ofE α) (ofE β)
      (by rw [ofE_norm]; exact h1) (by rw [ofE_norm]; exact h2)
      (fun h0 => hβ (ofE_inj h0)) hd1 hd2 hd3
    apply toE_inj
    rw [toE_add, toE_add, toE_pow, toE_pow, toE_ofE, toE_ofE]
    exact heq
  · intro p ε δ α β hp h5 h61 hε hδ hα h1 h2 him him0 heq
    apply h.box_4_p p ε δ (ofE α) (ofE β) hp h5 h61 hε hδ
      (fun h0 => hα (ofE_inj h0))
      (by rw [ofE_norm]; exact h1) (by rw [ofE_norm]; exact h2) him him0
    apply toE_inj
    rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow, toE_ofE, toE_ofE]
    exact heq
  · intro p q ε δ α β hp hq h5 hpq h61 hε hδ h1 h2 him him0 hβ heq
    apply h.box_q_p_lt p q ε δ (ofE α) (ofE β) hp hq h5 hpq h61 hε hδ
      (by rw [ofE_norm]; exact h1) (by rw [ofE_norm]; exact h2) him him0
      (fun h0 => hβ (ofE_inj h0))
    apply toE_inj
    rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow, toE_ofE, toE_ofE]
    exact heq

theorem chal_lemma1_unit_solutions_exist_iff {m n : Nat} {ε δ : Int}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ) :
    (∃ α β : EInt, IsUnitE α ∧ IsUnitE β ∧ ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) ↔
      (¬(3 ∣ m) ∧ ¬(3 ∣ n) ∧ ((2 ∣ m) → ε = -1) ∧ ((2 ∣ n) → δ = -1)) := by
  have hmain := EisensteinCatalan.lemma1_unit_solutions_exist_iff hm hn hε hδ
  have hex : (∃ α β : EInt, IsUnitE α ∧ IsUnitE β ∧ ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) ↔
      (∃ α β : IE, EisensteinCatalan.EInt.IsUnitE α ∧ EisensteinCatalan.EInt.IsUnitE β ∧
        EisensteinCatalan.EInt.ofInt ε * (α ^ m) + EisensteinCatalan.EInt.ofInt δ * (β ^ n) = 1) := by
    constructor
    · rintro ⟨α, β, huα, huβ, heq⟩
      refine ⟨toE α, toE β, (toE_isUnitE_iff α).mp huα, (toE_isUnitE_iff β).mp huβ, ?_⟩
      have := congrArg toE heq
      rwa [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow] at this
    · rintro ⟨α, β, huα, huβ, heq⟩
      refine ⟨ofE α, ofE β,
        (toE_isUnitE_iff (ofE α)).mpr (by rwa [toE_ofE]),
        (toE_isUnitE_iff (ofE β)).mpr (by rwa [toE_ofE]), ?_⟩
      apply toE_inj
      rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow, toE_ofE, toE_ofE]
      exact heq
  rw [hex, hmain]
  constructor
  · rintro ⟨hm3, hn3, hm2, hn2⟩
    exact ⟨fun ⟨k, hk⟩ => hm3 (by omega), fun ⟨k, hk⟩ => hn3 (by omega),
           fun ⟨k, hk⟩ => hm2 (by omega), fun ⟨k, hk⟩ => hn2 (by omega)⟩
  · rintro ⟨hm3, hn3, hm2, hn2⟩
    exact ⟨fun h => hm3 ⟨m / 3, by omega⟩, fun h => hn3 ⟨n / 3, by omega⟩,
           fun h => hm2 ⟨m / 2, by omega⟩, fun h => hn2 ⟨n / 2, by omega⟩⟩

theorem chal_prop2_no_signed_catalan_3_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ (3 : Nat)) ≠ 1 := by
  intro heq
  have heq' := congrArg toE heq
  rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow] at heq'
  exact EisensteinCatalan.prop2_no_signed_catalan_3_3 hε hδ (toE_ne hα) (toE_ne hβ) heq'

theorem chal_prop3_1_signed_2_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  have hmain := EisensteinCatalan.prop3_1_signed_2_3 hε hδ (toE_ne hα) (toE_ne hβ)
  constructor
  · intro heq
    have heq' := congrArg toE heq
    rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow] at heq'
    rcases hmain.mp heq' with ⟨hε1, ha1 | ha2, hb1 | hb2 | hb3⟩
    · exact ⟨hε1, .inl (toE_inj ha1), .inl (toE_inj hb1)⟩
    · exact ⟨hε1, .inl (toE_inj ha1), .inr (.inl (toE_inj hb2))⟩
    · exact ⟨hε1, .inl (toE_inj ha1), .inr (.inr (toE_inj hb3))⟩
    · exact ⟨hε1, .inr (toE_inj ha2), .inl (toE_inj hb1)⟩
    · exact ⟨hε1, .inr (toE_inj ha2), .inr (.inl (toE_inj hb2))⟩
    · exact ⟨hε1, .inr (toE_inj ha2), .inr (.inr (toE_inj hb3))⟩
  · rintro ⟨hε1, ha, hb⟩
    apply toE_inj
    rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow]
    apply hmain.mpr
    refine ⟨hε1, ?_, ?_⟩
    · rcases ha with rfl | rfl; exact .inl rfl; exact .inr rfl
    · rcases hb with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

theorem chal_prop3_1_signed_4_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = rho ∨ α = -rho) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  have hmain := EisensteinCatalan.prop3_1_signed_4_3 hε hδ (toE_ne hα) (toE_ne hβ)
  constructor
  · intro heq
    have heq' := congrArg toE heq
    rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow] at heq'
    rcases hmain.mp heq' with ⟨hε1, ha1 | ha2, hb1 | hb2 | hb3⟩
    · exact ⟨hε1, .inl (toE_inj ha1), .inl (toE_inj hb1)⟩
    · exact ⟨hε1, .inl (toE_inj ha1), .inr (.inl (toE_inj hb2))⟩
    · exact ⟨hε1, .inl (toE_inj ha1), .inr (.inr (toE_inj hb3))⟩
    · exact ⟨hε1, .inr (toE_inj ha2), .inl (toE_inj hb1)⟩
    · exact ⟨hε1, .inr (toE_inj ha2), .inr (.inl (toE_inj hb2))⟩
    · exact ⟨hε1, .inr (toE_inj ha2), .inr (.inr (toE_inj hb3))⟩
  · rintro ⟨hε1, ha, hb⟩
    apply toE_inj
    rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow]
    apply hmain.mpr
    refine ⟨hε1, ?_, ?_⟩
    · rcases ha with rfl | rfl; exact .inl rfl; exact .inr rfl
    · rcases hb with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

theorem chal_prop3_2_no_alpha2_plus_beta4_eq_one {α β : EInt}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + β ^ (4 : Nat) ≠ 1 := by
  intro heq
  have heq' := congrArg toE heq
  rw [toE_add, toE_pow, toE_pow] at heq'
  exact EisensteinCatalan.prop3_2_no_alpha2_plus_beta4_eq_one (toE_ne hα) (toE_ne hβ) heq'

theorem chal_prop4_same_odd_prime_diff_one {p : Nat} {γ1 γ2 : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0)
    (heq : γ2 ^ p - γ1 ^ p = 1) :
    IsUnitE γ1 ∧ IsUnitE γ2 := by
  have heq' := congrArg toE heq
  rw [toE_sub, toE_pow, toE_pow] at heq'
  have ⟨h1, h2⟩ := EisensteinCatalan.prop4_same_odd_prime_diff_one hp h5
    (toE_ne hγ1) (toE_ne hγ2) heq'
  exact ⟨(toE_isUnitE_iff γ1).mpr h1, (toE_isUnitE_iff γ2).mpr h2⟩

theorem chal_prop5_no_mixed_3_p {p : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 := by
  intro heq
  have heq' := congrArg toE heq
  rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow] at heq'
  exact EisensteinCatalan.prop5_no_mixed_3_p hp h5 hε hδ (toE_ne hα) (toE_ne hβ) heq'

theorem chal_theorem2_part3_even_minus_sq {k : Nat} {α β : EInt}
    (hk : 1 ≤ k) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 * k) - β ^ (2 : Nat) ≠ 1 := by
  intro heq
  have heq' := congrArg toE heq
  rw [toE_sub, toE_pow, toE_pow] at heq'
  exact EisensteinCatalan.theorem2_part3_even_minus_sq hk (toE_ne hα) (toE_ne hβ) heq'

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
  have hmain := EisensteinCatalan.theorem1_from_spec
    (bridge_coverX hATG) (bridge_searchSpec hBox) hm hn hε hδ (toE_ne hα) (toE_ne hβ)
  constructor
  · intro heq
    have heq' := congrArg toE heq
    rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow] at heq'
    rcases hmain.mp heq' with hunit | ⟨hm4, hn3, hε1, ha, hb⟩ | ⟨hm3, hn4, hδ1, hb, ha⟩
    · exact .inl ((toE_unitCatalanSol_iff m n ε δ α β).mpr hunit)
    · refine .inr (.inl ⟨hm4, hn3, hε1, ?_, ?_⟩)
      · rcases ha with h | h; exact .inl (toE_inj h); exact .inr (toE_inj h)
      · rcases hb with h | h | h
        · exact .inl (toE_inj h)
        · exact .inr (.inl (toE_inj h))
        · exact .inr (.inr (toE_inj h))
    · refine .inr (.inr ⟨hm3, hn4, hδ1, ?_, ?_⟩)
      · rcases hb with h | h; exact .inl (toE_inj h); exact .inr (toE_inj h)
      · rcases ha with h | h | h
        · exact .inl (toE_inj h)
        · exact .inr (.inl (toE_inj h))
        · exact .inr (.inr (toE_inj h))
  · rintro (hunit | ⟨hm4, hn3, hε1, ha, hb⟩ | ⟨hm3, hn4, hδ1, hb, ha⟩)
    · apply toE_inj
      rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow]
      exact hmain.mpr (.inl ((toE_unitCatalanSol_iff m n ε δ α β).mp hunit))
    · apply toE_inj
      rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow]
      apply hmain.mpr; refine .inr (.inl ⟨hm4, hn3, hε1, ?_, ?_⟩)
      · rcases ha with rfl | rfl; exact .inl rfl; exact .inr rfl
      · rcases hb with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
    · apply toE_inj
      rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow]
      apply hmain.mpr; refine .inr (.inr ⟨hm3, hn4, hδ1, ?_, ?_⟩)
      · rcases hb with rfl | rfl; exact .inl rfl; exact .inr rfl
      · rcases ha with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)

theorem chal_theorem2_part2_sq_plus_signed_pow
    (hATG : CoverXBoundSpec) (hBox : FiniteATGSearchSpec)
    {n : Nat} {δ : Int} {α β : EInt}
    (hn : 3 ≤ n) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + ofInt δ * (β ^ n) = 1 ↔
      (n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  have hmain := EisensteinCatalan.theorem2_part2_from_spec
    (bridge_coverX hATG) (bridge_searchSpec hBox) hn hδ (toE_ne hα) (toE_ne hβ)
  constructor
  · intro heq
    have heq' := congrArg toE heq
    rw [toE_add, toE_pow, toE_mul, toE_ofInt, toE_pow] at heq'
    rcases hmain.mp heq' with ⟨hn3, ha1 | ha2, hb1 | hb2 | hb3⟩
    · exact ⟨hn3, .inl (toE_inj ha1), .inl (toE_inj hb1)⟩
    · exact ⟨hn3, .inl (toE_inj ha1), .inr (.inl (toE_inj hb2))⟩
    · exact ⟨hn3, .inl (toE_inj ha1), .inr (.inr (toE_inj hb3))⟩
    · exact ⟨hn3, .inr (toE_inj ha2), .inl (toE_inj hb1)⟩
    · exact ⟨hn3, .inr (toE_inj ha2), .inr (.inl (toE_inj hb2))⟩
    · exact ⟨hn3, .inr (toE_inj ha2), .inr (.inr (toE_inj hb3))⟩
  · rintro ⟨hn3, ha, hb⟩
    apply toE_inj
    rw [toE_add, toE_pow, toE_mul, toE_ofInt, toE_pow]
    apply hmain.mpr
    refine ⟨hn3, ?_, ?_⟩
    · rcases ha with rfl | rfl; exact .inl rfl; exact .inr rfl
    · rcases hb with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

theorem chal_theorem2_part4_pow_sub_sq
    (hATG12 : CoverXZ12BoundSpec)
    {m : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ (2 : Nat) = 1 ↔ IsUnitCatalanSol m 2 1 (-1) α β := by
  have hmain := EisensteinCatalan.theorem2_part4_pow_sub_sq
    (bridge_coverXZ12 hATG12) hm (toE_ne hα) (toE_ne hβ)
  constructor
  · intro heq
    have heq' := congrArg toE heq
    rw [toE_sub, toE_pow, toE_pow] at heq'
    exact (toE_unitCatalanSol_iff m 2 1 (-1) α β).mpr (hmain.mp heq')
  · intro hunit
    apply toE_inj
    rw [toE_sub, toE_pow, toE_pow]
    exact hmain.mpr ((toE_unitCatalanSol_iff m 2 1 (-1) α β).mp hunit)

theorem chal_theorem2_part5_neg_sq_add_signed_odd_pow
    (hATG12 : CoverXZ12BoundSpec)
    {m : Nat} {δ : Int} {α β : EInt}
    (hm : 3 ≤ m) (hodd : ¬(2 ∣ m)) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt (-1) * (β ^ (2 : Nat)) + ofInt δ * (α ^ m) = 1 ↔
      IsUnitCatalanSol 2 m (-1) δ β α := by
  have hm_odd : m % 2 = 1 := by
    by_contra hne
    exact hodd ⟨m / 2, by omega⟩
  have hmain := EisensteinCatalan.theorem2_part5_neg_sq_add_signed_odd_pow
    (bridge_coverXZ12 hATG12) hm hm_odd hδ (toE_ne hα) (toE_ne hβ)
  constructor
  · intro heq
    have heq' := congrArg toE heq
    rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow] at heq'
    exact (toE_unitCatalanSol_iff 2 m (-1) δ β α).mpr (hmain.mp heq')
  · intro hunit
    apply toE_inj
    rw [toE_add, toE_mul, toE_mul, toE_ofInt, toE_ofInt, toE_pow, toE_pow]
    exact hmain.mpr ((toE_unitCatalanSol_iff 2 m (-1) δ β α).mp hunit)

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
  have hmain := EisensteinCatalan.corollary1_full_from_spec
    (bridge_coverX hATG) (bridge_coverXZ12 hATG12) (bridge_searchSpec hBox)
    hm hn (toE_ne hα) (toE_ne hβ)
  constructor
  · intro heq
    have heq' := congrArg toE heq
    rw [toE_sub, toE_pow, toE_pow] at heq'
    rcases hmain.mp heq' with hunit | ⟨hm2, hn3, ha, hb⟩ | ⟨hm4, hn3, ha, hb⟩
    · exact .inl ((toE_unitCatalanSol_iff m n 1 (-1) α β).mpr hunit)
    · refine .inr (.inl ⟨hm2, hn3, ?_, ?_⟩)
      · rcases ha with h | h; exact .inl (toE_inj h); exact .inr (toE_inj h)
      · rcases hb with h | h | h
        · exact .inl (toE_inj h)
        · exact .inr (.inl (toE_inj h))
        · exact .inr (.inr (toE_inj h))
    · refine .inr (.inr ⟨hm4, hn3, ?_, ?_⟩)
      · rcases ha with h | h; exact .inl (toE_inj h); exact .inr (toE_inj h)
      · rcases hb with h | h | h
        · exact .inl (toE_inj h)
        · exact .inr (.inl (toE_inj h))
        · exact .inr (.inr (toE_inj h))
  · rintro (hunit | ⟨hm2, hn3, ha, hb⟩ | ⟨hm4, hn3, ha, hb⟩)
    · apply toE_inj
      rw [toE_sub, toE_pow, toE_pow]
      exact hmain.mpr (.inl ((toE_unitCatalanSol_iff m n 1 (-1) α β).mp hunit))
    · apply toE_inj
      rw [toE_sub, toE_pow, toE_pow]
      apply hmain.mpr; refine .inr (.inl ⟨hm2, hn3, ?_, ?_⟩)
      · rcases ha with rfl | rfl; exact .inl rfl; exact .inr rfl
      · rcases hb with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
    · apply toE_inj
      rw [toE_sub, toE_pow, toE_pow]
      apply hmain.mpr; refine .inr (.inr ⟨hm4, hn3, ?_, ?_⟩)
      · rcases ha with rfl | rfl; exact .inl rfl; exact .inr rfl
      · rcases hb with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)

end EisensteinCatalanChallenge
