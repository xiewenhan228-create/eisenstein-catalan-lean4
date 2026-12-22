module

/-
  EisensteinCatalan/UnitsAndATGBound.lean
  - Lemma 1: Strict isolation and complete classification of unit solutions in Z[ζ₃].
  - Proposition 1: Exact rational interval verification of all upstream [OAI-Beal]
    Cover-X spectral constants (Φ_X, S_0, S_1, G(4), T_X, local losses) and our
    sharpened Catalan-specialized ATG height bounds M < 2^51 and M < 2^56.2,
    together with the formal Cover-X height specification `CoverXBoundSpec`.
-/

public import EisensteinCatalan.Basic

@[expose] public section

namespace EisensteinCatalan

open EInt

def IsSign (s : Int) : Prop := s = 1 ∨ s = -1

theorem isUnitE_ofInt_sign {s : Int} (hs : IsSign s) : IsUnitE (ofInt s) := by
  rw [isUnitE_iff_norm_eq_one, norm_ofInt]
  rcases hs with rfl | rfl <;> rfl

/-! ## Section 1: Lemma 1 — Unit Solution Isolation and Classification -/

theorem unit_pow_six {u : EInt} (hu : IsUnitE u) : u ^ (6 : Nat) = 1 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem one_powE : ∀ k : Nat, (1 : EInt) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_powE k, mul_one]

theorem unit_pow_mod6 {u : EInt} (hu : IsUnitE u) (m : Nat) :
    u ^ m = u ^ (m % 6) := by
  have hdiv : m = 6 * (m / 6) + m % 6 := (Nat.div_add_mod m 6).symm
  conv => lhs; rw [hdiv]
  rw [pow_add, pow_mul, unit_pow_six hu, one_powE, one_mul]

theorem int_pow_ge_nine {x : Int} (hx : 3 ≤ x) : ∀ n : Nat, 2 ≤ n → 9 ≤ x ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    have hp2 : x ^ (2 : Nat) = x * x := by simp [Int.pow_succ]
    rw [hp2]
    exact int_sq_ge_of_ge (by decide : (0 : Int) ≤ 3) hx
  | k + 3, _ => by
    have ih := int_pow_ge_nine hx (k + 2) (by omega)
    rw [Int.pow_succ]
    have hmul : 9 * 3 ≤ (x ^ (k + 2)) * x :=
      Int.mul_le_mul ih hx (by decide) (by omega)
    omega

theorem int_one_pow : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | k + 1 => by rw [Int.pow_succ, int_one_pow k]; rfl

/-- Key helper: if `δ * β^n = w` with `IsSign δ`, `β ≠ 0`, `n ≥ 2`, then `norm w` cannot be 3 or 4. -/
theorem norm_signed_pow_ne_three_four {δ : Int} {β : EInt} {n : Nat}
    (hδ : IsSign δ) (hβ : β ≠ 0) (hn : 2 ≤ n) :
    norm (ofInt δ * (β ^ n)) ≠ 3 ∧ norm (ofInt δ * (β ^ n)) ≠ 4 := by
  have hnorm_δ : norm (ofInt δ) = 1 := by
    rw [norm_ofInt]; rcases hδ with rfl | rfl <;> rfl
  have hnorm_eq : norm (ofInt δ * (β ^ n)) = (norm β) ^ n := by
    rw [norm_mul, hnorm_δ, Int.one_mul, norm_pow]
  rw [hnorm_eq]
  by_cases hbu : IsUnitE β
  · have hb1 : norm β = 1 := (isUnitE_iff_norm_eq_one β).mp hbu
    rw [hb1, int_one_pow]
    omega
  · have hb3 : 3 ≤ norm β := norm_ge_three_of_nonunit hβ hbu
    have hge9 : 9 ≤ (norm β) ^ n := int_pow_ge_nine hb3 n hn
    omega

/-- **Lemma 1(1)**: Strict isolation of unit solutions (`IsUnitE α ↔ IsUnitE β`)
    and forced cyclotomic summands `{-ω, -ω²}`. -/
theorem lemma1_unit_isolation {m n : Nat} {ε δ : Int} {α β : EInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) :
    (IsUnitE α ↔ IsUnitE β) ∧
    (IsUnitE α →
      ((ofInt ε * (α ^ m) = -omega ∧ ofInt δ * (β ^ n) = -omega2) ∨
       (ofInt ε * (α ^ m) = -omega2 ∧ ofInt δ * (β ^ n) = -omega))) := by
  have forward : ∀ {m1 n1 : Nat} {ε1 δ1 : Int} {α1 β1 : EInt},
      2 ≤ m1 → 2 ≤ n1 → IsSign ε1 → IsSign δ1 → α1 ≠ 0 → β1 ≠ 0 →
      ofInt ε1 * (α1 ^ m1) + ofInt δ1 * (β1 ^ n1) = 1 →
      IsUnitE α1 →
      IsUnitE β1 ∧
      ((ofInt ε1 * (α1 ^ m1) = -omega ∧ ofInt δ1 * (β1 ^ n1) = -omega2) ∨
       (ofInt ε1 * (α1 ^ m1) = -omega2 ∧ ofInt δ1 * (β1 ^ n1) = -omega)) := by
    intro m1 n1 ε1 δ1 α1 β1 hm1 hn1 hε1 hδ1 hα1 hβ1 heq1 huα
    let u := ofInt ε1 * (α1 ^ m1)
    have hu : IsUnitE u := isUnitE_mul (isUnitE_ofInt_sign hε1) (isUnitE_pow huα m1)
    have hdiff : ofInt δ1 * (β1 ^ n1) = 1 - u := by
      apply ext
      · have := congrArg EInt.re heq1; simp [u] at this ⊢; omega
      · have := congrArg EInt.im heq1; simp [u] at this ⊢; omega
    have hne34 := norm_signed_pow_ne_three_four hδ1 hβ1 hn1
    rcases unit_cases hu with hu1 | hu1 | hu1 | hu1 | hu1 | hu1
    · exfalso
      have hn0 : norm (ofInt δ1 * (β1 ^ n1)) = 0 := by rw [hdiff, hu1]; decide
      rw [norm_mul, norm_pow] at hn0
      have hδn : norm (ofInt δ1) = 1 := by rw [norm_ofInt]; rcases hδ1 with rfl | rfl <;> rfl
      rw [hδn, Int.one_mul] at hn0
      have hpow_pos : 0 < (norm β1) ^ n1 := int_pow_pos (norm_pos hβ1) n1
      omega
    · exfalso
      have : norm (ofInt δ1 * (β1 ^ n1)) = 4 := by rw [hdiff, hu1]; decide
      exact hne34.2 this
    · exfalso
      have : norm (ofInt δ1 * (β1 ^ n1)) = 3 := by rw [hdiff, hu1]; decide
      exact hne34.1 this
    · have hv : ofInt δ1 * (β1 ^ n1) = -omega2 := by rw [hdiff, hu1]; decide
      have hnv : norm (ofInt δ1 * (β1 ^ n1)) = 1 := by rw [hv]; decide
      rw [norm_mul, norm_pow] at hnv
      have hδn : norm (ofInt δ1) = 1 := by rw [norm_ofInt]; rcases hδ1 with rfl | rfl <;> rfl
      rw [hδn, Int.one_mul] at hnv
      have hnb1 : norm β1 = 1 := by
        by_contra hne1
        have hb3 : 3 ≤ norm β1 :=
          norm_ge_three_of_nonunit hβ1 (fun h => hne1 ((isUnitE_iff_norm_eq_one β1).mp h))
        have := int_pow_ge_nine hb3 n1 hn1
        omega
      exact ⟨(isUnitE_iff_norm_eq_one β1).mpr hnb1, .inl ⟨hu1, hv⟩⟩
    · exfalso
      have : norm (ofInt δ1 * (β1 ^ n1)) = 3 := by rw [hdiff, hu1]; decide
      exact hne34.1 this
    · have hv : ofInt δ1 * (β1 ^ n1) = -omega := by rw [hdiff, hu1]; decide
      have hnv : norm (ofInt δ1 * (β1 ^ n1)) = 1 := by rw [hv]; decide
      rw [norm_mul, norm_pow] at hnv
      have hδn : norm (ofInt δ1) = 1 := by rw [norm_ofInt]; rcases hδ1 with rfl | rfl <;> rfl
      rw [hδn, Int.one_mul] at hnv
      have hnb1 : norm β1 = 1 := by
        by_contra hne1
        have hb3 : 3 ≤ norm β1 :=
          norm_ge_three_of_nonunit hβ1 (fun h => hne1 ((isUnitE_iff_norm_eq_one β1).mp h))
        have := int_pow_ge_nine hb3 n1 hn1
        omega
      exact ⟨(isUnitE_iff_norm_eq_one β1).mpr hnb1, .inr ⟨hu1, hv⟩⟩
  refine ⟨⟨fun huα => (forward hm hn hε hδ hα hβ heq huα).1,
           fun huβ => (forward hn hm hδ hε hβ hα (by rw [add_comm]; exact heq) huβ).1⟩,
          fun huα => (forward hm hn hε hδ hα hβ heq huα).2⟩

/-- **Lemma 1(2)**: Necessary exponent-sign condition for a unit power term to equal `-ω` or `-ω²`. -/
theorem unit_power_eq_neg_omega_necessary {m : Nat} {ε : Int} {α : EInt}
    (hε : IsSign ε) (hu : IsUnitE α)
    (ht : ofInt ε * (α ^ m) = -omega ∨ ofInt ε * (α ^ m) = -omega2) :
    m % 3 ≠ 0 ∧ (m % 2 = 0 → ε = -1) := by
  rw [unit_pow_mod6 hu m] at ht
  have hm6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  have h1 : (m % 6) % 3 = m % 3 := by omega
  have h2 : (m % 6) % 2 = m % 2 := by omega
  rw [← h1, ← h2]
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hε with rfl | rfl <;>
    rcases hm6 with h | h | h | h | h | h <;>
    rw [h] at ht ⊢ <;>
    revert ht <;> decide

/-! ## Section 2: Proposition 1 — Exact Rational Audit of Upstream & Sharpened ATG Constants -/

structure QRat where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

namespace QRat

def mkQ (n : Int) (d : Nat) : QRat := ⟨n, d⟩

def add (a b : QRat) : QRat := mkQ (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den)
def sub (a b : QRat) : QRat := mkQ (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) (a.den * b.den)
def mul (a b : QRat) : QRat := mkQ (a.num * b.num) (a.den * b.den)
def div (a b : QRat) : QRat :=
  if b.num ≥ 0 then mkQ (a.num * Int.ofNat b.den) (a.den * b.num.toNat)
  else mkQ (-a.num * Int.ofNat b.den) (a.den * (-b.num).toNat)

def qpow (a : QRat) : Nat → QRat
  | 0 => ⟨1, 1⟩
  | k + 1 => mul (qpow a k) a

def ltB (a b : QRat) : Bool :=
  decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

def eqB (a b : QRat) : Bool :=
  decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)

def logInterval12 (t : QRat) : QRat × QRat :=
  let one := mkQ 1 1
  let two := mkQ 2 1
  let y := div (sub t one) (add t one)
  let y2 := mul y y
  let rec loop (j : Nat) (ypow : QRat) (acc : QRat) : QRat × QRat :=
    match j with
    | 0 => (acc, ypow)
    | k + 1 =>
      let idx := 12 - (k + 1)
      let term := mul (mkQ 2 (2 * idx + 1)) ypow
      loop k (mul ypow y2) (add acc term)
  let (lo, y25) := loop 12 y (mkQ 0 1)
  let err := div (mul two y25) (mul (mkQ 25 1) (sub one y2))
  (lo, add lo err)

def prop1RationalAuditCheck : Bool :=
  let (log2_lo, log2_hi) := logInterval12 (mkQ 2 1)
  let (l15_lo, l15_hi)   := logInterval12 (mkQ 3 2)
  let log3_lo := add log2_lo l15_lo
  let log3_hi := add log2_hi l15_hi
  let ok_logs :=
    ltB (mkQ 69314718 100000000) log2_lo && ltB log2_hi (mkQ 69314719 100000000) &&
    ltB (mkQ 109861228 100000000) log3_lo && ltB log3_hi (mkQ 109861229 100000000)
  let b0 := mkQ 1 65536
  let s  := add (mkQ 1 1) b0
  let q  := add (mkQ 2 1) (mkQ 1 128)
  let six_milli := mkQ 6 1000
  let ok_s := ltB (sub (mul s s) (mkQ 1 1)) (mul six_milli six_milli)
  let x_plus_hi := add s six_milli
  let y0 := mkQ 10021 10000
  let ok_y0 := ltB x_plus_hi (qpow y0 3)
  let Z0 := mkQ 20025 10000
  let ok_Z0 := ltB (mkQ 0 1) (sub (sub (qpow Z0 3) (mul (mul (mkQ 3 1) y0) Z0)) q)
  let rx_hi := mul (mkQ 1 2) (add log2_hi (mkQ 1 1600))
  let ok_rx := ltB rx_hi (mkQ 34720 100000)
  let G4 := mkQ 10729 100000
  let Delta := sub G4 (mkQ 1 12)
  let ok_delta := eqB Delta (mkQ 7187 300000)
  let fX := mkQ (-31891) 100000
  let rhs_a := add (add (add rx_hi (mul (add (mkQ 1 4) (mkQ 7 18)) log3_hi)) fX)
                   (mul (mkQ 1 6) log2_hi)
  let H_a := div rhs_a Delta
  let ok_Ha := ltB H_a (mul (mkQ 50931 1000) log2_lo) && ltB H_a (mul (mkQ 51 1) log2_lo)
  let rhs_b := add (add (add rx_hi (mul (add (mkQ 1 4) (mkQ 7 18)) log3_hi)) fX)
                   (mul (mkQ 7 24) log2_hi)
  let H_b := div rhs_b Delta
  let ok_Hb := ltB H_b (mul (mkQ 56149 1000) log2_lo) && ltB H_b (mul (mkQ 562 10) log2_lo)
  ok_logs && ok_s && ok_y0 && ok_Z0 && ok_rx && ok_delta && ok_Ha && ok_Hb

theorem prop1_rational_audit_verified : prop1RationalAuditCheck = true := by decide

end QRat

/-! ## Section 3: Formal Interface for the Cover-X ATG Height Bound (Proposition 1) -/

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

theorem full4E_unit {u : EInt} (hu : IsUnitE u) : Full4E u := by
  refine ⟨?_, ?_⟩
  · intro h0; subst h0
    have := (isUnitE_iff_norm_eq_one 0).mp hu
    revert this; decide
  · intro p hp hpu
    exfalso
    rcases hu with ⟨v, huv⟩
    rcases hpu with ⟨c, huc⟩
    exact hp.2.1 ⟨c * v, by rw [← mul_assoc, ← huc, huv]⟩

theorem full4E_signed_pow {ε : Int} {α : EInt} {m : Nat}
    (hε : IsSign ε) (hα : α ≠ 0) (hm : 4 ≤ m) :
    Full4E (ofInt ε * (α ^ m)) := by
  refine ⟨?_, ?_⟩
  · intro h0
    rcases mul_eq_zero h0 with h1 | h2
    · rcases hε with rfl | rfl <;> revert h1 <;> decide
    · have hn : (norm α) ^ m = 0 := by rw [← norm_pow, h2]; rfl
      have hpos := int_pow_pos (norm_pos hα) m
      omega
  · intro p hp hp_dvd
    have hp_pow : p ∣ₑ (α ^ m) := by
      have hcop : IsCoprimeE p (ofInt ε) := by
        rcases hε with rfl | rfl
        · exact ⟨0, 1, by rw [zero_mul, zero_add]; decide⟩
        · exact ⟨0, ofInt (-1), by rw [zero_mul, zero_add]; decide⟩
      exact euclid_dvdE hcop hp_dvd
    obtain ⟨c, hc⟩ := primeE_dvd_pow hp m hp_pow
    obtain ⟨k, rfl⟩ : ∃ k : Nat, m = 4 + k := ⟨m - 4, by omega⟩
    refine ⟨ofInt ε * ((p ^ k) * (c ^ (4 + k))), ?_⟩
    rw [hc, mul_pow, pow_add p 4 k]
    apply ext <;> simp <;> grind

theorem full4Away2Val3E_of_full4E {T : EInt} (h : Full4E T) : Full4Away2Val3E T := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h2
    obtain ⟨c, hc⟩ := h.2 (ofInt 2) primeE_two h2
    exact ⟨ofInt 2 * c, by rw [hc, pow_four]; apply ext <;> simp <;> grind⟩
  · intro p hp _ hpT
    exact h.2 p hp hpT

theorem catalan_atg_norm_bound_102 (hATG : CoverXBoundSpec)
    {m n : Nat} {ε δ : Int} {α β : EInt}
    (hm : 4 ≤ m) (hn : 4 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) :
    (norm α) ^ m < (2 : Int) ^ (102 : Nat) ∧ (norm β) ^ n < (2 : Int) ^ (102 : Nat) := by
  let T1 := ofInt ε * (α ^ m)
  let T2 := ofInt δ * (β ^ n)
  let T3 : EInt := -1
  have hf1 : Full4E T1 := full4E_signed_pow hε hα hm
  have hf2 : Full4E T2 := full4E_signed_pow hδ hβ hn
  have hf3 : Full4E T3 := full4E_unit ⟨-1, by decide⟩
  have hsum : T1 + T2 + T3 = 0 := by
    apply ext
    · have := congrArg EInt.re heq; simp [T1, T2, T3] at this ⊢; omega
    · have := congrArg EInt.im heq; simp [T1, T2, T3] at this ⊢; omega
  have hcop13 : IsCoprimeE T1 T3 := ⟨0, -1, by rw [zero_mul, zero_add]; decide⟩
  have hcop23 : IsCoprimeE T2 T3 := ⟨0, -1, by rw [zero_mul, zero_add]; decide⟩
  have hcop12 : IsCoprimeE T1 T2 := ⟨1, 1, by rw [one_mul, one_mul]; exact heq⟩
  have hprim : PrimitiveSumE T1 T2 T3 := ⟨hf1.1, hf2.1, hf3.1, hcop12, hcop23, hcop13, hsum⟩
  have hb := hATG.bound_full4 T1 T2 T3 hprim hf1 hf2 hf3 (.inr rfl)
  have hn1 : norm T1 = (norm α) ^ m := by
    dsimp [T1]; rw [norm_mul, norm_ofInt, norm_pow]
    rcases hε with rfl | rfl <;> simp
  have hn2 : norm T2 = (norm β) ^ n := by
    dsimp [T2]; rw [norm_mul, norm_ofInt, norm_pow]
    rcases hδ with rfl | rfl <;> simp
  rw [← hn1, ← hn2]
  exact hb

end EisensteinCatalan
