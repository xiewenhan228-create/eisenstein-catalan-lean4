module

/-
  EisensteinCatalan/FiniteExhaustion.lean
  Proposition 6 & Theorem 2(3):
  - Section 1: Pure-kernel difference of squares (`X² - Y² ≠ 1` in `Z[ζ₃] \ {0}`),
    yielding Theorem 2(3) (`α^(2k) - β² ≠ 1`) and `(4, 4)` opposite-sign elimination.
  - Section 2: Universal untrusted-oracle `k`-th root bracket rejection (`notNatPowCert`)
    and `UInt64` 4th/5th-power modular bitmask pre-filters (`fastNotFourthPowNat`,
    `fastNotFifthPowNat`), with 100% kernel-proved soundness theorems.
  - Section 3: Universal lattice box bounds, shifted-unit norm inequalities, modular
    congruences on `E / mE`, and power-of-2 factorization in `Z[ζ₃]`.
  - Section 4: Proposition 6 Part I (`α² + δ β^p = 1` for odd primes `p ≥ 5`):
    odd branch killed unconditionally via Proposition 4(2); even branch `2 ∣ β`
    reduced algebraically under `CoverXBoundSpec` to `(p, k) = (5, 1)` (`checkBox_2_5_k1`,
    with `(7, 1)` and `(5, 2)` discharged directly `by decide`).
  - Section 5: Proposition 6 Part II (`ε α⁴ + δ β⁴ = 1`):
    same-positive-sign `α⁴ + β⁴ = 1` (`checkBox_4_4_pos`, 6,024 factorized points)
    and same-negative-sign `-α⁴ - β⁴ = 1` (`checkBox_4_4_neg`, mod-16 & mod-3 sieve).
  - Section 6: Proposition 6 Part III (`ε α⁴ + δ β^p = 1` and `ε α^q + δ β^p = 1`
    for odd primes `p, q ≥ 5`): reduced under `CoverXBoundSpec` (`p, q ≤ 61`) to
    `checkBox_4_p`, `checkBox_q_p_lt`, and Proposition 4(1) (`q = p`).
-/

public import EisensteinCatalan.EllipticIsogeny

@[expose] public section

namespace EisensteinCatalan

open EInt IntUFD

/-! ## Section 1: Pure-Kernel Difference of Squares (`X² - Y² ≠ 1`) -/

private theorem diff_sq_factor_E (X Y : EInt) :
    (X - Y) * (X + Y) = X ^ (2 : Nat) - Y ^ (2 : Nat) := by
  rw [pow_two, pow_two]; apply ext <;> simp <;> grind

private theorem sum_diff_eq_two_X (X Y : EInt) :
    (X + Y) + (X - Y) = ofInt 2 * X := by
  apply ext <;> simp <;> omega

private theorem diff_diff_eq_two_Y (X Y : EInt) :
    (X + Y) - (X - Y) = ofInt 2 * Y := by
  apply ext <;> simp <;> omega

/-- No two nonzero Eisenstein integers `X, Y ∈ Z[ζ₃] \ {0}` satisfy `X² - Y² = 1`. -/
theorem diff_of_squares_ne_one {X Y : EInt} (hX : X ≠ 0) (hY : Y ≠ 0) :
    X ^ (2 : Nat) - Y ^ (2 : Nat) ≠ 1 := by
  intro heq
  let u := X - Y
  let v := X + Y
  have huv : u * v = 1 := by
    change (X - Y) * (X + Y) = 1
    rw [diff_sq_factor_E, heq]
  have hu : IsUnitE u := ⟨v, huv⟩
  have hv : IsUnitE v := ⟨u, by rw [mul_comm]; exact huv⟩
  have h2X : ofInt 2 ∣ₑ (v + u) := ⟨X, sum_diff_eq_two_X X Y⟩
  have hv_add_ne : v + u ≠ 0 := by
    intro h0
    have h2X0 : ofInt 2 * X = 0 := by rw [← sum_diff_eq_two_X X Y]; exact h0
    rcases mul_eq_zero h2X0 with h20 | hX0
    · revert h20; decide
    · exact hX hX0
  have hv_sub_ne : v - u ≠ 0 := by
    intro h0
    have h2Y0 : ofInt 2 * Y = 0 := by rw [← diff_diff_eq_two_Y X Y]; exact h0
    rcases mul_eq_zero h2Y0 with h20 | hY0
    · revert h20; decide
    · exact hY hY0
  rw [two_dvd_iff] at h2X
  rcases unit_cases hu with hu_c | hu_c | hu_c | hu_c | hu_c | hu_c <;>
    rcases unit_cases hv with hv_c | hv_c | hv_c | hv_c | hv_c | hv_c <;>
    (rw [hu_c, hv_c] at h2X hv_add_ne hv_sub_ne;
     first
     | exact absurd h2X (by decide)
     | exact hv_add_ne (by decide)
     | exact hv_sub_ne (by decide))

/-- **Theorem 2(3)**: For every even exponent `2 * k` (`k ≥ 1`), `α^(2k) - β² ≠ 1` in `Z[ζ₃] \ {0}`. -/
theorem theorem2_part3_even_minus_sq {k : Nat} {α β : EInt}
    (_hk : 1 ≤ k) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 * k) - β ^ (2 : Nat) ≠ 1 := by
  have hpow : α ^ (2 * k) = (α ^ k) ^ (2 : Nat) := by
    rw [Nat.mul_comm 2 k, pow_mul α k 2]
  rw [hpow]
  have hαk_nz : α ^ k ≠ 0 := by
    intro h0
    have hn : (norm α) ^ k = 0 := by rw [← norm_pow, h0]; rfl
    have := int_pow_pos (norm_pos hα) k
    omega
  exact diff_of_squares_ne_one hαk_nz hβ

/-- Opposite-sign `(4, 4)` Catalan equations `α⁴ - β⁴ = 1` and `-α⁴ + β⁴ = 1` have no nonzero solutions. -/
theorem no_catalan_4_4_diff_signs {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hopp : ε = -δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ (4 : Nat)) ≠ 1 := by
  intro heq
  have h4a : α ^ (4 : Nat) = (α ^ (2 : Nat)) ^ (2 : Nat) := by
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this, pow_mul α 2 2]
  have h4b : β ^ (4 : Nat) = (β ^ (2 : Nat)) ^ (2 : Nat) := by
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this, pow_mul β 2 2]
  have ha2_nz : α ^ (2 : Nat) ≠ 0 := by
    intro h0; have : (norm α) ^ (2 : Nat) = 0 := by rw [← norm_pow, h0]; rfl
    have := int_pow_pos (norm_pos hα) 2; omega
  have hb2_nz : β ^ (2 : Nat) ≠ 0 := by
    intro h0; have : (norm β) ^ (2 : Nat) = 0 := by rw [← norm_pow, h0]; rfl
    have := int_pow_pos (norm_pos hβ) 2; omega
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
  · omega
  · have hdiff : (α ^ (2 : Nat)) ^ (2 : Nat) - (β ^ (2 : Nat)) ^ (2 : Nat) = 1 := by
      rw [← h4a, ← h4b]
      apply ext
      · have := congrArg EInt.re heq; simp at this ⊢; omega
      · have := congrArg EInt.im heq; simp at this ⊢; omega
    exact diff_of_squares_ne_one ha2_nz hb2_nz hdiff
  · have hdiff : (β ^ (2 : Nat)) ^ (2 : Nat) - (α ^ (2 : Nat)) ^ (2 : Nat) = 1 := by
      rw [← h4a, ← h4b]
      apply ext
      · have := congrArg EInt.re heq; simp at this ⊢; omega
      · have := congrArg EInt.im heq; simp at this ⊢; omega
    exact diff_of_squares_ne_one hb2_nz ha2_nz hdiff
  · omega

/-! ## Section 2: Fast Quantifiers, Root-Bracket Certificates & `UInt64` Modular Bitmasks -/

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

theorem allBelow_sound : ∀ {n : Nat} {f : Nat → Bool},
    allBelow n f = true → ∀ r : Nat, r < n → f r = true
  | 0, _, _, _, hr => by omega
  | n + 1, f, h, r, hr => by
    unfold allBelow at h
    cases hfn : f n with
    | false => rw [hfn] at h; simp at h
    | true =>
      rw [hfn] at h; simp at h
      by_cases heq : r = n
      · subst heq; exact hfn
      · exact allBelow_sound h r (by omega)

def forAllNatCount : Nat → Int → (Int → Bool) → Bool
  | 0, _, _ => true
  | n + 1, cur, f => if f cur then forAllNatCount n (cur + 1) f else false

theorem forAllNatCount_sound : ∀ (n : Nat) (cur : Int) (f : Int → Bool),
    forAllNatCount n cur f = true → ∀ x : Int, cur ≤ x → x < cur + (n : Int) → f x = true
  | 0, cur, _, _, x, hlo, hhi => by omega
  | n + 1, cur, f, h, x, hlo, hhi => by
    unfold forAllNatCount at h
    cases hfc : f cur with
    | false => rw [hfc] at h; simp at h
    | true =>
      rw [hfc] at h; simp at h
      by_cases heq : x = cur
      · subst heq; exact hfc
      · exact forAllNatCount_sound n (cur + 1) f h x (by omega) (by omega)

@[inline] def forAllInt (lo hi : Int) (f : Int → Bool) : Bool :=
  if hi < lo then true else forAllNatCount (hi - lo + 1).toNat lo f

theorem forAllInt_sound {lo hi : Int} {f : Int → Bool}
    (h : forAllInt lo hi f = true) {x : Int} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    f x = true := by
  unfold forAllInt at h
  have hnot : ¬(hi < lo) := by omega
  simp only [hnot, ↓reduceIte] at h
  exact forAllNatCount_sound (hi - lo + 1).toNat lo f h x hlo (by omega)

theorem list_all_mem {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, xs.all p = true → x ∈ xs → p x = true
  | [], _, _, hmem => nomatch hmem
  | y :: ys, x, hall, hmem => by
    cases hpy : p y with
    | false => simp [List.all, hpy] at hall
    | true =>
      have htail_all : ys.all p = true := by simpa [List.all, hpy] using hall
      cases hmem with
      | head => exact hpy
      | tail _ hmem' => exact list_all_mem htail_all hmem'

/-- Fast tail-recursive bit-length helper (untrusted oracle for `findRootFloor`). -/
def bitLenFuel : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n == 0 then acc
    else if n ≥ 65536 then bitLenFuel fuel (n >>> 16) (acc + 16)
    else if n ≥ 256 then bitLenFuel fuel (n >>> 8) (acc + 8)
    else if n ≥ 16 then bitLenFuel fuel (n >>> 4) (acc + 4)
    else bitLenFuel fuel (n >>> 1) (acc + 1)

@[inline] def bitLen (n : Nat) : Nat := bitLenFuel 32 n 0

def rootSearchAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _, _ => lo
  | fuel + 1, lo, hi, N, k =>
    if hi ≤ lo + 1 then
      if hi ^ k ≤ N then hi else lo
    else
      let mid := (lo + hi) / 2
      if mid ^ k ≤ N then rootSearchAux fuel mid hi N k
      else rootSearchAux fuel lo mid N k

/-- Untrusted integer `k`-th root floor finder (soundness verified by `notNatPowCert`). -/
def findRootFloor (N k : Nat) : Nat :=
  if N ≤ 1 || k == 0 then N
  else
    let b := bitLen N
    let q := b / k + 1
    let hi := 1 <<< q
    rootSearchAux (q + 4) 1 hi N k

/-- Universal `k`-th power rejection certificate: witnesses `r^k < N < (r + 1)^k`. -/
@[inline] def notNatPowCert (N k : Nat) : Bool :=
  let r := findRootFloor N k
  decide (r ^ k < N ∧ N < (r + 1) ^ k)

/-- **6-Line Kernel Soundness Theorem for `notNatPowCert`**:
    Never unfolds `findRootFloor`; holds unconditionally for all `N` and `k ≥ 1`. -/
theorem notNatPowCert_sound {N k : Nat} (_hk : 1 ≤ k) (hc : notNatPowCert N k = true) :
    ∀ x : Nat, x ^ k ≠ N := by
  unfold notNatPowCert at hc
  have hbounds : (findRootFloor N k) ^ k < N ∧ N < (findRootFloor N k + 1) ^ k :=
    of_decide_eq_true hc
  intro x hxk
  by_cases hle : x ≤ findRootFloor N k
  · have := Nat.pow_le_pow_left hle k; omega
  · have hge : findRootFloor N k + 1 ≤ x := by omega
    have := Nat.pow_le_pow_left hge k; omega

private theorem nat_pow_mod (x m : Nat) : ∀ k : Nat, (x ^ k) % m = ((x % m) ^ k) % m
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod (x ^ k) x m, nat_pow_mod x m k,
        Nat.mul_mod ((x % m) ^ k) (x % m) m, Nat.mod_mod x m]

/-- `UInt64` bitmask pre-filters for 4th powers modulo `64, 63, 13, 5, 17, 37`. -/
@[inline] def badMod64_4 (r : Nat) : Bool := ((0x2000200030003 : UInt64) >>> r.toUInt64) &&& 1 == 0
@[inline] def badMod63_4 (r : Nat) : Bool := ((0x402483012450293 : UInt64) >>> r.toUInt64) &&& 1 == 0
@[inline] def badMod13_4 (r : Nat) : Bool := ((0x20b : UInt64) >>> r.toUInt64) &&& 1 == 0
@[inline] def badMod5_4  (r : Nat) : Bool := ((0x3 : UInt64) >>> r.toUInt64) &&& 1 == 0
@[inline] def badMod17_4 (r : Nat) : Bool := ((0x12013 : UInt64) >>> r.toUInt64) &&& 1 == 0
@[inline] def badMod37_4 (r : Nat) : Bool := ((0x604011683 : UInt64) >>> r.toUInt64) &&& 1 == 0

private theorem badMod64_4_spec : allBelow 64 (fun r => !badMod64_4 ((r ^ 4) % 64)) = true := by decide
private theorem badMod63_4_spec : allBelow 63 (fun r => !badMod63_4 ((r ^ 4) % 63)) = true := by decide
private theorem badMod13_4_spec : allBelow 13 (fun r => !badMod13_4 ((r ^ 4) % 13)) = true := by decide
private theorem badMod5_4_spec  : allBelow 5  (fun r => !badMod5_4  ((r ^ 4) % 5))  = true := by decide
private theorem badMod17_4_spec : allBelow 17 (fun r => !badMod17_4 ((r ^ 4) % 17)) = true := by decide
private theorem badMod37_4_spec : allBelow 37 (fun r => !badMod37_4 ((r ^ 4) % 37)) = true := by decide

private theorem badMod_reject_sound {m k : Nat} {bad : Nat → Bool}
    (hm : 0 < m)
    (hspec : allBelow m (fun r => !bad ((r ^ k) % m)) = true)
    {N : Nat} (hbad : bad (N % m) = true) :
    ∀ x : Nat, x ^ k ≠ N := by
  intro x hxk
  have hlt : x % m < m := Nat.mod_lt x hm
  have hok := allBelow_sound hspec (x % m) hlt
  rw [← nat_pow_mod x m k, hxk, hbad] at hok
  simp at hok

@[inline] def fastNotFourthPowNat (N : Nat) : Bool :=
  badMod64_4 (N % 64) ||
  badMod63_4 (N % 63) ||
  badMod13_4 (N % 13) ||
  badMod5_4  (N % 5)  ||
  badMod17_4 (N % 17) ||
  badMod37_4 (N % 37) ||
  notNatPowCert N 4

theorem fastNotFourthPowNat_sound {N : Nat} (hc : fastNotFourthPowNat N = true) :
    ∀ x : Nat, x ^ 4 ≠ N := by
  unfold fastNotFourthPowNat at hc
  by_cases h1 : badMod64_4 (N % 64) = true
  · exact badMod_reject_sound (by decide) badMod64_4_spec h1
  · by_cases h2 : badMod63_4 (N % 63) = true
    · exact badMod_reject_sound (by decide) badMod63_4_spec h2
    · by_cases h3 : badMod13_4 (N % 13) = true
      · exact badMod_reject_sound (by decide) badMod13_4_spec h3
      · by_cases h4 : badMod5_4 (N % 5) = true
        · exact badMod_reject_sound (by decide) badMod5_4_spec h4
        · by_cases h5 : badMod17_4 (N % 17) = true
          · exact badMod_reject_sound (by decide) badMod17_4_spec h5
          · by_cases h6 : badMod37_4 (N % 37) = true
            · exact badMod_reject_sound (by decide) badMod37_4_spec h6
            · have hcert : notNatPowCert N 4 = true := by
                simp [h1, h2, h3, h4, h5, h6] at hc; exact hc
              exact notNatPowCert_sound (by decide) hcert

/-- `UInt64` bitmask pre-filters for 5th powers modulo `11, 31, 41`. -/
@[inline] def badMod11_5 (r : Nat) : Bool := ((0x403 : UInt64) >>> r.toUInt64) &&& 1 == 0
@[inline] def badMod31_5 (r : Nat) : Bool := ((0x46000063 : UInt64) >>> r.toUInt64) &&& 1 == 0
@[inline] def badMod41_5 (r : Nat) : Bool := ((0x1410800420b : UInt64) >>> r.toUInt64) &&& 1 == 0

private theorem badMod11_5_spec : allBelow 11 (fun r => !badMod11_5 ((r ^ 5) % 11)) = true := by decide
private theorem badMod31_5_spec : allBelow 31 (fun r => !badMod31_5 ((r ^ 5) % 31)) = true := by decide
private theorem badMod41_5_spec : allBelow 41 (fun r => !badMod41_5 ((r ^ 5) % 41)) = true := by decide

@[inline] def fastNotFifthPowNat (N : Nat) : Bool :=
  badMod11_5 (N % 11) ||
  badMod31_5 (N % 31) ||
  badMod41_5 (N % 41) ||
  notNatPowCert N 5

theorem fastNotFifthPowNat_sound {N : Nat} (hc : fastNotFifthPowNat N = true) :
    ∀ x : Nat, x ^ 5 ≠ N := by
  unfold fastNotFifthPowNat at hc
  by_cases h1 : badMod11_5 (N % 11) = true
  · exact badMod_reject_sound (by decide) badMod11_5_spec h1
  · by_cases h2 : badMod31_5 (N % 31) = true
    · exact badMod_reject_sound (by decide) badMod31_5_spec h2
    · by_cases h3 : badMod41_5 (N % 41) = true
      · exact badMod_reject_sound (by decide) badMod41_5_spec h3
      · have hcert : notNatPowCert N 5 = true := by
          simp [h1, h2, h3] at hc; exact hc
        exact notNatPowCert_sound (by decide) hcert

private theorem nat_cast_pow_fe (a : Nat) : ∀ m : Nat, (((a ^ m : Nat) : Int)) = (a : Int) ^ m
  | 0 => rfl
  | m + 1 => by
    rw [Nat.pow_succ, Int.pow_succ, ← nat_cast_pow_fe a m]
    rfl

/-- Bridge from `not_pow_nat` on `(norm w).toNat` to `w ≠ ofInt s * (γ ^ k)` in `EInt`. -/
theorem eint_ne_signed_pow_of_norm_reject {w : EInt} {k : Nat}
    (hrej : ∀ x : Nat, x ^ k ≠ (norm w).toNat) :
    ∀ (s : Int) (γ : EInt), IsSign s → w ≠ ofInt s * (γ ^ k) := by
  intro s γ hs heq
  have hn_s : norm (ofInt s) = 1 := by
    rw [norm_ofInt]; rcases hs with rfl | rfl <;> rfl
  have hn_eq : norm w = (norm γ) ^ k := by
    rw [heq, norm_mul, hn_s, Int.one_mul, norm_pow]
  have hγ_nn : 0 ≤ norm γ := norm_nonneg γ
  have hγ_cast : ((norm γ).toNat : Int) = norm γ := Int.toNat_of_nonneg hγ_nn
  have hw_nn : 0 ≤ norm w := norm_nonneg w
  have hw_cast : ((norm w).toNat : Int) = norm w := Int.toNat_of_nonneg hw_nn
  have hpow_cast : (((norm γ).toNat ^ k : Nat) : Int) = (norm γ) ^ k := by
    rw [nat_cast_pow_fe (norm γ).toNat k, hγ_cast]
  have hnat_eq : (norm γ).toNat ^ k = (norm w).toNat := by
    omega
  exact hrej (norm γ).toNat hnat_eq

/-! ### Fast Binary Exponentiation in `EInt` for Finite Box Evaluation -/

@[inline] def fastPow4E (x : EInt) : EInt :=
  let x2 := x * x
  x2 * x2

theorem fastPow4E_eq (x : EInt) : fastPow4E x = x ^ (4 : Nat) := by
  unfold fastPow4E; rw [pow_four]; apply ext <;> simp <;> grind

def fastPowEAux : Nat → EInt → EInt → Nat → EInt
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, k =>
    if k == 0 then acc
    else
      let acc' := if k % 2 == 1 then acc * base else acc
      fastPowEAux fuel acc' (base * base) (k / 2)

private theorem fastPowEAux_eq : ∀ (fuel : Nat) (acc base : EInt) (k : Nat),
    k < 2 ^ fuel → fastPowEAux fuel acc base k = acc * (base ^ k)
  | 0, acc, base, k, hk => by
    have hk0 : k = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst hk0
    unfold fastPowEAux
    rw [pow_zero, mul_one]
  | fuel + 1, acc, base, k, hk => by
    unfold fastPowEAux
    by_cases hk0 : k = 0
    · subst hk0; simp [mul_one]
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : k / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hk
        omega
      have ih := fastPowEAux_eq fuel (if k % 2 == 1 then acc * base else acc) (base * base) (k / 2) hhalf_lt
      rw [ih]
      have hsq_pow : (base * base) ^ (k / 2) = base ^ (2 * (k / 2)) := by
        rw [← pow_two, ← pow_mul base 2 (k / 2)]
      rw [hsq_pow]
      by_cases hodd : k % 2 = 1
      · have hb1 : (k % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [hb1]; simp only [↓reduceIte]
        have hk_decomp : k = 2 * (k / 2) + 1 := by omega
        conv => rhs; rw [hk_decomp]
        rw [pow_succ, mul_assoc, mul_comm base (base ^ (2 * (k / 2)))]
      · have hb0 : (k % 2 == 1) = false := beq_false_of_ne hodd
        rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hk_decomp : k = 2 * (k / 2) := by omega
        conv => rhs; rw [hk_decomp]

@[inline] def fastPowE (x : EInt) (k : Nat) : EInt := fastPowEAux 8 1 x k

theorem fastPowE_eq {x : EInt} {k : Nat} (hk : k < 256) : fastPowE x k = x ^ k := by
  unfold fastPowE
  rw [fastPowEAux_eq 8 1 x k (by simpa using hk), one_mul]

/-! ## Section 3: Lattice Box Bounds, Shifted-Unit Norm Bounds, Modular & `2`-Adic Helpers -/

private theorem four_mul_norm_re (z : EInt) :
    4 * norm z = (z.re - 2 * z.im) * (z.re - 2 * z.im) + 3 * (z.re * z.re) := by
  unfold norm; grind

/-- **Universal Lattice Box Theorem**:
    If `norm z ≤ M` and `4 * M < 3 * (bMax + 1)²`, then `|z.re| ≤ bMax` and `|z.im| ≤ bMax`. -/
theorem lattice_box_of_norm_le {z : EInt} {M : Int} {bMax : Nat}
    (hnorm : norm z ≤ M)
    (hb : 4 * M < 3 * (((bMax : Int) + 1) * ((bMax : Int) + 1))) :
    -(bMax : Int) ≤ z.re ∧ z.re ≤ (bMax : Int) ∧
    -(bMax : Int) ≤ z.im ∧ z.im ≤ (bMax : Int) := by
  have h1 := four_mul_norm z
  have h2 := four_mul_norm_re z
  have hsq1 := int_sq_nonneg (2 * z.re - z.im)
  have hsq2 := int_sq_nonneg (z.re - 2 * z.im)
  have him_lt : z.im * z.im < ((bMax : Int) + 1) * ((bMax : Int) + 1) := by omega
  have hre_lt : z.re * z.re < ((bMax : Int) + 1) * ((bMax : Int) + 1) := by omega
  have hre_hi : z.re ≤ (bMax : Int) := by
    by_contra hgt
    have := int_sq_ge_of_ge (by omega : 0 ≤ (bMax : Int) + 1) (by omega : (bMax : Int) + 1 ≤ z.re)
    omega
  have hre_lo : -(bMax : Int) ≤ z.re := by
    by_contra hlt
    have := int_sq_ge_of_le_neg (a := (bMax : Int) + 1) (by omega) (by omega : z.re ≤ -((bMax : Int) + 1))
    omega
  have him_hi : z.im ≤ (bMax : Int) := by
    by_contra hgt
    have := int_sq_ge_of_ge (by omega : 0 ≤ (bMax : Int) + 1) (by omega : (bMax : Int) + 1 ≤ z.im)
    omega
  have him_lo : -(bMax : Int) ≤ z.im := by
    by_contra hlt
    have := int_sq_ge_of_le_neg (a := (bMax : Int) + 1) (by omega) (by omega : z.im ≤ -((bMax : Int) + 1))
    omega
  exact ⟨hre_lo, hre_hi, him_lo, him_hi⟩

private theorem norm_one_add_diff_sq (w : EInt) :
    (norm w + 1 - norm (1 + w)) * (norm w + 1 - norm (1 + w)) =
    (2 * w.re - w.im) * (2 * w.re - w.im) := by
  unfold norm; simp; grind

/-- **Universal Square-Root-Free Shifted-Unit Norm Inequality**:
    For any unit `u ∈ E^×` and `z ∈ E`, `(N(z) + 1 - N(u + z))² ≤ 4 N(z)`. -/
theorem shifted_unit_norm_ineq {u z : EInt} (hu : IsUnitE u) :
    (norm z + 1 - norm (u + z)) * (norm z + 1 - norm (u + z)) ≤ 4 * norm z := by
  have hnu : norm u = 1 := (isUnitE_iff_norm_eq_one u).mp hu
  have hnc : norm (conj u) = 1 := by rw [norm_conj]; exact hnu
  let w := conj u * z
  have hnw : norm w = norm z := by dsimp [w]; rw [norm_mul, hnc, Int.one_mul]
  have hcu_u : conj u * u = 1 := by rw [conj_mul_self, hnu]; rfl
  have hn_uz : norm (u + z) = norm (1 + w) := by
    have hm : conj u * (u + z) = 1 + w := by
      dsimp [w]; rw [left_distrib, hcu_u]
    have hnm := congrArg norm hm
    rw [norm_mul, hnc, Int.one_mul] at hnm
    exact hnm
  rw [← hnw, hn_uz, norm_one_add_diff_sq w]
  have h4 := four_mul_norm w
  have hb2 := int_sq_nonneg w.im
  omega

private theorem sq_upper_of_shifted_ineq_poly (S d : Int) :
    ((2 * S + 2 + d) * (2 * S + 2 + d)) - (4 * (S * S + 2 * S + 1 + d)) =
    4 * S * d + d * d := by grind

/-- Consequence 1 of `shifted_unit_norm_ineq`:
    If `norm (u + z) ≤ S²` (`0 ≤ S`), then `norm z ≤ (S + 1)²`. -/
theorem norm_le_succ_sq_of_shifted_unit {u z : EInt} {S : Int}
    (hu : IsUnitE u) (hS : 0 ≤ S) (huz : norm (u + z) ≤ S * S) :
    norm z ≤ (S + 1) * (S + 1) := by
  have hineq := shifted_unit_norm_ineq (z := z) hu
  by_contra hgt
  let d := norm z - (S * S + 2 * S + 1)
  have hd1 : 1 ≤ d := by
    have : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by grind
    omega
  have hNz_eq : norm z = S * S + 2 * S + 1 + d := by dsimp [d]; omega
  have hdiff_ge : 2 * S + 2 + d ≤ norm z + 1 - norm (u + z) := by omega
  have hsq_ge : (2 * S + 2 + d) * (2 * S + 2 + d) ≤
      (norm z + 1 - norm (u + z)) * (norm z + 1 - norm (u + z)) :=
    int_sq_ge_of_ge (by omega) hdiff_ge
  have hpoly := sq_upper_of_shifted_ineq_poly S d
  have hSd_nn : 0 ≤ 4 * S * d := by
    have hmul : 0 ≤ (4 * S) * d := Int.mul_nonneg (by omega) (by omega)
    have hid : 4 * S * d = (4 * S) * d := by grind
    omega
  have hdd_pos : 1 ≤ d * d := int_sq_ge_of_ge (by decide) hd1
  have h4Nz : 4 * norm z = 4 * (S * S + 2 * S + 1 + d) := by omega
  omega

private theorem sq_lower_of_shifted_ineq_poly (M d : Int) :
    ((2 * M + 1 + d) * (2 * M + 1 + d)) - (4 * (M * M + d)) =
    4 * M + 1 + (4 * M - 2) * d + d * d := by grind

/-- Consequence 2 of `shifted_unit_norm_ineq`:
    If `M² ≤ norm z` (`1 ≤ M`), then `(M - 1)² ≤ norm (u + z)`. -/
theorem pred_sq_le_norm_of_shifted_unit {u z : EInt} {M : Int}
    (hu : IsUnitE u) (hM : 1 ≤ M) (hz : M * M ≤ norm z) :
    (M - 1) * (M - 1) ≤ norm (u + z) := by
  have hineq := shifted_unit_norm_ineq (z := z) hu
  by_contra hlt
  let d := norm z - M * M
  have hd0 : 0 ≤ d := by dsimp [d]; omega
  have hNz_eq : norm z = M * M + d := by dsimp [d]; omega
  have hm1_eq : (M - 1) * (M - 1) = M * M - 2 * M + 1 := by grind
  have hdiff_ge : 2 * M + 1 + d ≤ norm z + 1 - norm (u + z) := by omega
  have hsq_ge : (2 * M + 1 + d) * (2 * M + 1 + d) ≤
      (norm z + 1 - norm (u + z)) * (norm z + 1 - norm (u + z)) :=
    int_sq_ge_of_ge (by omega) hdiff_ge
  have hpoly := sq_lower_of_shifted_ineq_poly M d
  have hMd_nn : 0 ≤ (4 * M - 2) * d := Int.mul_nonneg (by omega) hd0
  have hdd_nn : 0 ≤ d * d := int_sq_nonneg d
  have h4Nz : 4 * norm z = 4 * (M * M + d) := by omega
  omega

/-! ### Generic Modular Congruence Helper `modE M z` -/

def modE (M : Int) (z : EInt) : EInt := ⟨z.re % M, z.im % M⟩

theorem ofInt_dvd_iff (M : Int) (z : EInt) :
    (ofInt M ∣ₑ z) ↔ (M ∣ z.re ∧ M ∣ z.im) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.re, by simp⟩, ⟨c.im, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    apply ext <;> simp [ha, hb]

theorem ofInt_dvd_iff_modE_zero {M : Int} (hM : M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 16) (z : EInt) :
    (ofInt M ∣ₑ z) ↔ modE M z = 0 := by
  rw [ofInt_dvd_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rcases hM with rfl | rfl | rfl | rfl <;> (unfold modE; apply ext <;> simp <;> omega)
  · intro h0
    have hr := congrArg EInt.re h0; have hi := congrArg EInt.im h0
    simp [modE] at hr hi
    rcases hM with rfl | rfl | rfl | rfl
    · exact ⟨⟨z.re / 2, by omega⟩, ⟨z.im / 2, by omega⟩⟩
    · exact ⟨⟨z.re / 3, by omega⟩, ⟨z.im / 3, by omega⟩⟩
    · exact ⟨⟨z.re / 4, by omega⟩, ⟨z.im / 4, by omega⟩⟩
    · exact ⟨⟨z.re / 16, by omega⟩, ⟨z.im / 16, by omega⟩⟩

theorem modE_congr_self {M : Int} (hM : M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 16) (z : EInt) :
    ofInt M ∣ₑ (z - modE M z) := by
  refine ⟨⟨z.re / M, z.im / M⟩, ?_⟩
  rcases hM with rfl | rfl | rfl | rfl <;> (apply ext <;> simp [modE] <;> omega)

theorem dvdE_sub_add {d x1 x2 y1 y2 : EInt}
    (hx : d ∣ₑ (x1 - x2)) (hy : d ∣ₑ (y1 - y2)) :
    d ∣ₑ ((x1 + y1) - (x2 + y2)) := by
  rcases hx with ⟨cx, hcx⟩
  rcases hy with ⟨cy, hcy⟩
  refine ⟨cx + cy, ?_⟩
  apply ext
  · have h1 := congrArg EInt.re hcx; have h2 := congrArg EInt.re hcy; simp at *; grind
  · have h1 := congrArg EInt.im hcx; have h2 := congrArg EInt.im hcy; simp at *; grind

theorem dvdE_sub_mul {d x1 x2 y1 y2 : EInt}
    (hx : d ∣ₑ (x1 - x2)) (hy : d ∣ₑ (y1 - y2)) :
    d ∣ₑ ((x1 * y1) - (x2 * y2)) := by
  rcases hx with ⟨cx, hcx⟩
  rcases hy with ⟨cy, hcy⟩
  refine ⟨cx * y1 + x2 * cy, ?_⟩
  have hid : (x1 * y1) - (x2 * y2) = (x1 - x2) * y1 + x2 * (y1 - y2) := by
    apply ext <;> simp <;> grind
  rw [hid, hcx, hcy]
  apply ext <;> simp <;> grind

theorem dvdE_sub_pow {d x1 x2 : EInt} (hx : d ∣ₑ (x1 - x2)) :
    ∀ k : Nat, d ∣ₑ (x1 ^ k - x2 ^ k)
  | 0 => ⟨0, by rw [pow_zero, pow_zero, sub_self, mul_zero]⟩
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact dvdE_sub_mul (dvdE_sub_pow hx k) hx

theorem modE_coords_nat {M : Nat} (hM : 0 < M) (z : EInt) :
    ∃ a b : Nat, a < M ∧ b < M ∧ modE (M : Int) z = ⟨(a : Int), (b : Int)⟩ := by
  have hMp : (0 : Int) < (M : Int) := by omega
  have hr0 : 0 ≤ z.re % (M : Int) := Int.emod_nonneg z.re (by omega)
  have hr1 : z.re % (M : Int) < (M : Int) := Int.emod_lt_of_pos z.re hMp
  have hi0 : 0 ≤ z.im % (M : Int) := Int.emod_nonneg z.im (by omega)
  have hi1 : z.im % (M : Int) < (M : Int) := Int.emod_lt_of_pos z.im hMp
  refine ⟨(z.re % (M : Int)).toNat, (z.im % (M : Int)).toNat, by omega, by omega, ?_⟩
  unfold modE
  apply ext <;> simp <;> omega

/-! ### Exact Power-of-2 Factorization in `Z[ζ₃]` -/

theorem extract_two_pow {z : EInt} (hz : z ≠ 0) :
    ∃ (k : Nat) (c : EInt), z = ((ofInt 2) ^ k) * c ∧ ¬(ofInt 2 ∣ₑ c) := by
  have wf : ∀ n : Nat, ∀ w : EInt, (norm w).toNat = n → w ≠ 0 →
      ∃ (k : Nat) (c : EInt), w = ((ofInt 2) ^ k) * c ∧ ¬(ofInt 2 ∣ₑ c) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hwn hw0
      by_cases h2 : ofInt 2 ∣ₑ w
      · rcases h2 with ⟨w1, hw1⟩
        have hw1_0 : w1 ≠ 0 := fun h0 => hw0 (by rw [hw1, h0, mul_zero])
        have hnw : norm w = 4 * norm w1 := by
          rw [hw1, norm_mul]; have : norm (ofInt 2) = 4 := rfl; rw [this]
        have hnw1_pos : 1 ≤ norm w1 := norm_pos hw1_0
        have hlt : (norm w1).toNat < n := by rw [← hwn]; omega
        obtain ⟨k, c, hkc, hnd⟩ := ih (norm w1).toNat hlt w1 rfl hw1_0
        refine ⟨k + 1, c, ?_, hnd⟩
        rw [hw1, hkc, pow_succ]
        apply ext <;> simp <;> grind
      · exact ⟨0, w, by rw [pow_zero, one_mul], h2⟩
  exact wf (norm z).toNat z rfl hz

theorem not_two_dvd_mul {a b : EInt} (ha : ¬(ofInt 2 ∣ₑ a)) (hb : ¬(ofInt 2 ∣ₑ b)) :
    ¬(ofInt 2 ∣ₑ (a * b)) := by
  intro hd
  rcases primeE_two.2.2 a b hd with h | h
  · exact ha h
  · exact hb h

theorem not_two_dvd_pow {a : EInt} (ha : ¬(ofInt 2 ∣ₑ a)) :
    ∀ k : Nat, ¬(ofInt 2 ∣ₑ (a ^ k))
  | 0 => fun h => by
    rcases h with ⟨c, hc⟩
    exact primeE_two.2.1 ⟨c, by simpa using hc.symm⟩
  | k + 1 => by
    rw [pow_succ]
    exact not_two_dvd_mul (not_two_dvd_pow ha k) ha

theorem two_pow_valuation_unique : ∀ (e1 e2 : Nat) {c1 c2 : EInt},
    ¬(ofInt 2 ∣ₑ c1) → ¬(ofInt 2 ∣ₑ c2) →
    ((ofInt 2) ^ e1) * c1 = ((ofInt 2) ^ e2) * c2 →
    e1 = e2 ∧ c1 = c2
  | 0, 0, _, _, _, _, heq => by rw [pow_zero, one_mul, one_mul] at heq; exact ⟨rfl, heq⟩
  | 0, e2 + 1, c1, c2, hc1, _, heq => by
    exfalso
    rw [pow_zero, one_mul, pow_succ] at heq
    exact hc1 ⟨((ofInt 2) ^ e2) * c2, by rw [heq]; apply ext <;> simp <;> grind⟩
  | e1 + 1, 0, c1, c2, _, hc2, heq => by
    exfalso
    rw [pow_zero, one_mul, pow_succ] at heq
    exact hc2 ⟨((ofInt 2) ^ e1) * c1, by rw [← heq]; apply ext <;> simp <;> grind⟩
  | e1 + 1, e2 + 1, c1, c2, hc1, hc2, heq => by
    have hrew : ofInt 2 * (((ofInt 2) ^ e1) * c1) = ofInt 2 * (((ofInt 2) ^ e2) * c2) := by
      rw [pow_succ, pow_succ] at heq
      have h1 : ((ofInt 2) ^ e1) * ofInt 2 * c1 = ofInt 2 * (((ofInt 2) ^ e1) * c1) := by
        apply ext <;> simp <;> grind
      have h2 : ((ofInt 2) ^ e2) * ofInt 2 * c2 = ofInt 2 * (((ofInt 2) ^ e2) * c2) := by
        apply ext <;> simp <;> grind
      rw [← h1, ← h2]; exact heq
    have hcancel := mul_left_cancel (by decide : ofInt 2 ≠ 0) hrew
    have ⟨he, hc⟩ := two_pow_valuation_unique e1 e2 hc1 hc2 hcancel
    exact ⟨by omega, hc⟩

theorem isCoprimeE_two_of_not_dvd {x : EInt} (hx : ¬(ofInt 2 ∣ₑ x)) :
    IsCoprimeE (ofInt 2) x := by
  rw [isCoprimeE_iff_no_common_nonunit]
  intro d hd2 hdx
  by_cases hdu : IsUnitE d
  · exact hdu
  · exfalso
    have hd0 : d ≠ 0 := fun h0 => by
      rcases hd2 with ⟨c, hc⟩; rw [h0, zero_mul] at hc; revert hc; decide
    obtain ⟨q, hq, cd, rfl⟩ := exists_primeE_dvd hd0 hdu
    rcases hd2 with ⟨c2, hc2⟩
    rw [mul_assoc] at hc2
    have hn4 : 4 = norm q * norm (cd * c2) := by
      have := congrArg norm hc2; rw [norm_mul] at this; exact this
    have hnq3 : 3 ≤ norm q := norm_ge_three_of_nonunit hq.1 hq.2.1
    have hcc_nz : cd * c2 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hc2; revert hc2; decide
    have hnc_pos : 1 ≤ norm (cd * c2) := norm_pos hcc_nz
    have hnc1 : norm (cd * c2) = 1 := by
      by_cases h2 : 2 ≤ norm (cd * c2)
      · have := Int.mul_le_mul hnq3 h2 (by decide) (by omega); omega
      · omega
    rcases (isUnitE_iff_norm_eq_one _).mpr hnc1 with ⟨winv, hwinv⟩
    have h2_dvd_q : ofInt 2 ∣ₑ q := ⟨winv, by rw [hc2, mul_assoc, hwinv, mul_one]⟩
    exact hx (dvdE_trans h2_dvd_q (dvdE_trans ⟨cd, rfl⟩ hdx))

/-! ## Section 4: Proposition 6 Part I — `α² + δ β^p = 1` (`p ≥ 5` Odd Prime) -/

/-- Geometric sum `∑_{j=0}^{n-1} x^(n - 1 - j) * y^j` satisfying `(x - y) * geomSumE x y n = x^n - y^n`. -/
def geomSumE (x y : EInt) : Nat → EInt
  | 0 => 0
  | n + 1 => (geomSumE x y n) * y + (x ^ n)

private theorem mul_geomSumE (x y : EInt) :
    ∀ n : Nat, (x - y) * geomSumE x y n = x ^ n - y ^ n
  | 0 => by simp [geomSumE, mul_zero, sub_self]
  | n + 1 => by
    unfold geomSumE
    rw [left_distrib, ← mul_assoc (x - y) (geomSumE x y n) y, mul_geomSumE x y n,
        pow_succ, pow_succ]
    apply ext <;> simp <;> grind

private theorem geomSumE_congr_self {x y : EInt} (h2 : ofInt 2 ∣ₑ (x - y)) :
    ∀ n : Nat, ofInt 2 ∣ₑ (geomSumE x y n - ofInt (n : Int) * (y ^ (n - 1)))
  | 0 => ⟨0, by unfold geomSumE; apply ext <;> simp⟩
  | 1 => ⟨0, by
    have hg1 : geomSumE x y 1 = 1 := by
      unfold geomSumE; unfold geomSumE
      rw [zero_mul, zero_add, pow_zero]
    have hsub : (1 : Nat) - 1 = 0 := rfl
    rw [hg1, hsub, pow_zero]
    apply ext <;> simp⟩
  | n + 2 => by
    have ih := geomSumE_congr_self h2 (n + 1)
    have hmul_y : ofInt 2 ∣ₑ ((geomSumE x y (n + 1)) * y - (ofInt ((n + 1 : Nat) : Int) * (y ^ n)) * y) :=
      dvdE_sub_mul ih ⟨0, by rw [sub_self, mul_zero]⟩
    have hpow : ofInt 2 ∣ₑ (x ^ (n + 1) - y ^ (n + 1)) := dvdE_sub_pow h2 (n + 1)
    have hsum := dvdE_sub_add hmul_y hpow
    have hrhs : (ofInt ((n + 1 : Nat) : Int) * (y ^ n)) * y + y ^ (n + 1) =
        ofInt ((n + 2 : Nat) : Int) * (y ^ (n + 1)) := by
      rw [mul_assoc, ← pow_succ y n]
      have hcast : ((n + 2 : Nat) : Int) = ((n + 1 : Nat) : Int) + 1 := by omega
      rw [hcast, ofInt_add, right_distrib]
      have h1 : ofInt 1 * (y ^ (n + 1)) = y ^ (n + 1) := one_mul _
      rw [h1]
    unfold geomSumE
    have hsub : (n + 2) - 1 = n + 1 := by omega
    rw [hsub, ← hrhs]
    exact hsum

private theorem mod2_cube_unit_spec :
    allBelow 2 (fun a => allBelow 2 (fun b =>
      decide ((a == 0 && b == 0) || (modE 2 ((⟨(a : Int), (b : Int)⟩ : EInt) ^ (3 : Nat) - 1) == 0)))) = true := by
  decide

private theorem mod2_r12_eq_one_spec :
    allBelow 2 (fun a => allBelow 2 (fun b =>
      decide ((a == 0 && b == 0) ||
        ((!(modE 2 ((⟨(a : Int), (b : Int)⟩ : EInt) ^ (1 : Nat) - 1) == 0) &&
          !(modE 2 ((⟨(a : Int), (b : Int)⟩ : EInt) ^ (2 : Nat) - 1) == 0)) ||
         (a == 1 && b == 0))))) = true := by
  decide

/-- If `¬(2 ∣ₑ γ1)`, `p` is odd with `p % 3 ≠ 0`, `σ ∈ {±1}`, and `2 ∣ₑ (γ1^p - ofInt σ)`,
    then `2 ∣ₑ (γ1 - ofInt σ)`. -/
private theorem two_dvd_sub_sign_of_pow_dvd {γ1 : EInt} {p : Nat} {σ : Int}
    (hodd2 : ¬(ofInt 2 ∣ₑ γ1)) (hp_odd : p % 2 = 1) (hp_not3 : p % 3 ≠ 0)
    (hσ : IsSign σ) (hdvd : ofInt 2 ∣ₑ (γ1 ^ p - ofInt σ)) :
    ofInt 2 ∣ₑ (γ1 - ofInt σ) := by
  obtain ⟨a, b, ha2, hb2, hmod⟩ := modE_coords_nat (M := 2) (by decide) γ1
  let zb : EInt := ⟨(a : Int), (b : Int)⟩
  have hγ_zb : ofInt 2 ∣ₑ (γ1 - zb) := by
    rw [show zb = modE 2 γ1 from hmod.symm]; exact modE_congr_self (.inl rfl) γ1
  have hnot00 : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    have hz0 : zb = 0 := rfl
    rw [hz0] at hγ_zb
    have : γ1 - 0 = γ1 := by apply ext <;> simp
    rw [this] at hγ_zb
    exact hodd2 hγ_zb
  have hcube_zb : ofInt 2 ∣ₑ (zb ^ (3 : Nat) - 1) := by
    have hok := allBelow_sound (allBelow_sound mod2_cube_unit_spec a ha2) b hb2
    have hdisj := of_decide_eq_true hok
    simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdisj
    rcases hdisj with h00 | h3
    · exact absurd h00 hnot00
    · exact (ofInt_dvd_iff_modE_zero (.inl rfl) _).mpr h3
  have hcube_γ1 : ofInt 2 ∣ₑ (γ1 ^ (3 : Nat) - 1) := by
    have h1 := dvdE_sub_pow hγ_zb 3
    have hsum := dvdE_sub_add h1 hcube_zb
    have hcancel : (γ1 ^ (3 : Nat) - zb ^ (3 : Nat)) + (zb ^ (3 : Nat) - 1) - (0 + 0) =
        γ1 ^ (3 : Nat) - 1 := by
      apply ext <;> simp <;> omega
    -- Direct witness:
    rcases h1 with ⟨c1, hc1⟩
    rcases hcube_zb with ⟨c2, hc2⟩
    refine ⟨c1 + c2, ?_⟩
    apply ext
    · have r1 := congrArg EInt.re hc1; have r2 := congrArg EInt.re hc2; simp at *; omega
    · have i1 := congrArg EInt.im hc1; have i2 := congrArg EInt.im hc2; simp at *; omega
  -- Write p = 3 * (p / 3) + (p % 3) where p % 3 ∈ {1, 2}:
  have hp_div : p = 3 * (p / 3) + (p % 3) := (Nat.div_add_mod p 3).symm
  have hγ_3q : ofInt 2 ∣ₑ ((γ1 ^ (3 * (p / 3))) - 1) := by
    rw [pow_mul γ1 3 (p / 3), ← one_powE (p / 3)]
    exact dvdE_sub_pow hcube_γ1 (p / 3)
  have hγp_rem : ofInt 2 ∣ₑ (γ1 ^ p - zb ^ (p % 3)) := by
    have hp_rw : γ1 ^ p = (γ1 ^ (3 * (p / 3))) * (γ1 ^ (p % 3)) := by
      conv => lhs; rw [hp_div]
      exact pow_add γ1 (3 * (p / 3)) (p % 3)
    rw [hp_rw]
    have hmul := dvdE_sub_mul hγ_3q (dvdE_sub_pow hγ_zb (p % 3))
    rw [one_mul] at hmul
    exact hmul
  have hσ_1 : ofInt 2 ∣ₑ (ofInt σ - 1) := by
    rcases hσ with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨ofInt (-1), by decide⟩
  have hzb_1 : ofInt 2 ∣ₑ (zb ^ (p % 3) - 1) := by
    rcases hdvd with ⟨cd, hcd⟩
    rcases hγp_rem with ⟨cr, hcr⟩
    rcases hσ_1 with ⟨cs, hcs⟩
    refine ⟨cd - cr + cs, ?_⟩
    apply ext
    · have r1 := congrArg EInt.re hcd; have r2 := congrArg EInt.re hcr; have r3 := congrArg EInt.re hcs
      simp at *; grind
    · have i1 := congrArg EInt.im hcd; have i2 := congrArg EInt.im hcr; have i3 := congrArg EInt.im hcs
      simp at *; grind
  have hr12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hab10 : a = 1 ∧ b = 0 := by
    have hok := allBelow_sound (allBelow_sound mod2_r12_eq_one_spec a ha2) b hb2
    have hdisj := of_decide_eq_true hok
    simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdisj
    have hzb_mod0 : modE 2 (zb ^ (p % 3) - 1) = 0 :=
      (ofInt_dvd_iff_modE_zero (.inl rfl) _).mp hzb_1
    rcases hdisj with h00 | ⟨hn1, hn2⟩ | h10
    · exact absurd h00 hnot00
    · exfalso
      rcases hr12 with hr1 | hr2
      · rw [hr1] at hzb_mod0; exact hn1 hzb_mod0
      · rw [hr2] at hzb_mod0; exact hn2 hzb_mod0
    · exact h10
  rcases hab10 with ⟨rfl, rfl⟩
  have hzb_eq1 : zb = 1 := rfl
  rw [hzb_eq1] at hγ_zb
  rcases hγ_zb with ⟨c1, hc1⟩
  rcases hσ_1 with ⟨c2, hc2⟩
  refine ⟨c1 - c2, ?_⟩
  apply ext
  · have r1 := congrArg EInt.re hc1; have r2 := congrArg EInt.re hc2; simp at *; grind
  · have i1 := congrArg EInt.im hc1; have i2 := congrArg EInt.im hc2; simp at *; grind

/-- Tiny-box decision checks for `(p, k) = (7, 1)` (`e = 5`) and `(p, k) = (5, 2)` (`e = 8`),
    both bounded by `1 ≤ norm τ ≤ 24` (`|a|, |b| ≤ 5`) and discharged directly `by decide`! -/
def checkTiny_2_p (p : Nat) (scale : Int) : Bool :=
  ([1, -1] : List Int).all fun σ =>
    forAllInt (-5) 5 fun b =>
      forAllInt (-5) 5 fun a =>
        let nt := a * a - a * b + b * b
        if nt < 1 || nt > 24 then true
        else
          let g1 : EInt := ⟨σ + scale * a, scale * b⟩
          let gp := fastPowE g1 p
          let q : EInt := ⟨(gp.re - σ) / scale, gp.im / scale⟩
          notNatPowCert (norm q).toNat p

private theorem checkTiny_2_7_k1_verified : checkTiny_2_p 7 32 = true := by decide
private theorem checkTiny_2_5_k2_verified : checkTiny_2_p 5 256 = true := by decide

/-- Finite ATG box certificate for `(2, 5)` even branch `k = 1` (`e = 3`, `1 ≤ norm τ ≤ 91,506`, `|a|, |b| ≤ 349`). -/
def checkBox_2_5_k1 : Bool :=
  ([1, -1] : List Int).all fun σ =>
    forAllInt (-349) 349 fun b =>
      forAllInt (-349) 349 fun a =>
        let nt := a * a - a * b + b * b
        if nt < 1 || nt > 91506 then true
        else
          let g1 : EInt := ⟨σ + 8 * a, 8 * b⟩
          let gp := fastPowE g1 5
          let q : EInt := ⟨(gp.re - σ) / 8, gp.im / 8⟩
          fastNotFifthPowNat (norm q).toNat

private theorem dvdE_pow_of_dvdE {d x : EInt} {p : Nat} (hp : 1 ≤ p) (hd : d ∣ₑ x) :
    d ∣ₑ (x ^ p) := by
  rcases hd with ⟨c, rfl⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = 1 + r := ⟨p - 1, by omega⟩
  rw [pow_add, pow_one, mul_pow]
  exact ⟨c * ((d ^ r) * (c ^ r)), by apply ext <;> simp <;> grind⟩

private theorem zero_pow_eint_pos {p : Nat} (hp : 1 ≤ p) : (0 : EInt) ^ p = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, p = 1 + r := ⟨p - 1, by omega⟩
  rw [pow_add, pow_one, zero_mul]

private theorem int_pow_mul_nat (x : Int) (a : Nat) :
    ∀ b : Nat, (x ^ a) ^ b = x ^ (a * b)
  | 0 => by simp
  | b + 1 => by rw [Int.pow_succ, int_pow_mul_nat x a b, ← int_pow_add, Nat.mul_succ]

private theorem four_pow_eq_two_pow_sq :
    ∀ e : Nat, (4 : Int) ^ e = ((2 : Int) ^ e) * ((2 : Int) ^ e)
  | 0 => rfl
  | m + 1 => by rw [Int.pow_succ, Int.pow_succ, four_pow_eq_two_pow_sq m]; grind

private theorem neg_mul_reorder4 (A q4 cq4 γ : EInt) :
    -(A * ((q4 * cq4) * γ)) = q4 * (-(A * cq4 * γ)) := by
  apply ext <;> simp <;> grind

private theorem two_pow_562_split :
    (2 : Int) ^ (562 : Nat) =
    ((2 : Int) ^ (140 : Nat)) * ((2 : Int) ^ (140 : Nat)) *
    ((2 : Int) ^ (140 : Nat)) * ((2 : Int) ^ (140 : Nat)) * ((2 : Int) ^ (2 : Nat)) := by
  rw [← int_pow_add, ← int_pow_add, ← int_pow_add, ← int_pow_add]

private theorem neg1_eint_odd_pow : ∀ j : Nat, (-1 : EInt) ^ (2 * j + 1) = -1
  | 0 => by decide
  | j + 1 => by
    have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    rw [this, pow_add, neg1_eint_odd_pow j]
    decide

private theorem neg_isSign {s : Int} (hs : IsSign s) : IsSign (-s) := by
  rcases hs with rfl | rfl
  · exact .inr rfl
  · exact .inl rfl

private theorem sign_odd_pow_int {σ : Int} (hσ : IsSign σ) {p : Nat} (hp_odd : p % 2 = 1) :
    (ofInt σ) ^ p = ofInt σ := by
  rcases hσ with rfl | rfl
  · exact one_powE p
  · obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
    have hm1 : ofInt (-1) = -1 := rfl
    rw [hm1]
    exact neg1_eint_odd_pow m

private theorem sign_even_pow_int {σ : Int} (hσ : IsSign σ) {n : Nat} (hn_even : n % 2 = 0) :
    (ofInt σ) ^ n = 1 := by
  rcases hσ with rfl | rfl
  · exact one_powE n
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [pow_mul]
    have hsq : (ofInt (-1)) ^ (2 : Nat) = 1 := by decide
    rw [hsq, one_powE]

private theorem pow2_exp_growth_p11 : ∀ p : Nat, 11 ≤ p → 102 < 2 * p * (p - 3)
  | p, hp => by
    have h1 : 22 ≤ 2 * p := by omega
    have h2 : 8 ≤ p - 3 := by omega
    have := Nat.mul_le_mul h1 h2
    omega

private theorem pow2_minus_one_ge_half : ∀ e : Nat, 2 ≤ e →
    (2 : Int) ^ (e - 1) ≤ (2 : Int) ^ e - 1
  | 0, h => by omega
  | 1, h => by omega
  | m + 2, _ => by
    have hsub : (m + 2) - 1 = m + 1 := by omega
    rw [hsub, Int.pow_succ 2 (m + 1)]
    have hpos : (1 : Int) ≤ (2 : Int) ^ (m + 1) := by
      have := int_pow_pos (by decide : (0 : Int) < 2) (m + 1)
      omega
    omega

/-- Explicit mathematical specification of the five finite bounded lattice boxes
    to which Proposition 6 reduces all surviving high-exponent non-unit branches
    under `CoverXBoundSpec`. Discharged computationally in `VerifiedCertificates.lean`
    via `finiteATGSearchSpec_of_cert`. -/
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

theorem box_2_5_k1_of_cert (hBox25 : checkBox_2_5_k1 = true) :
    ∀ (σ : Int) (τ γ2 : EInt),
      IsSign σ → 1 ≤ norm τ → norm τ ≤ 91506 → γ2 ≠ 0 →
      (ofInt σ + ofInt 8 * τ) ^ (5 : Nat) - ofInt σ ≠ ofInt 8 * (γ2 ^ (5 : Nat)) := by
  intro σ τ γ2 hσ hnt_ge1 hnt_le _hγ2_nz heq
  let γ1 : EInt := ofInt σ + ofInt 8 * τ
  have hbox := lattice_box_of_norm_le hnt_le (bMax := 349) (by decide)
  have hσ_mem : σ ∈ ([1, -1] : List Int) := by
    rcases hσ with rfl | rfl <;> simp
  have h1 := list_all_mem hBox25 hσ_mem
  have h_im := forAllInt_sound h1 hbox.2.2.1 hbox.2.2.2
  have h_re := forAllInt_sound h_im hbox.1 hbox.2.1
  dsimp only at h_re
  have hnt_eq : τ.re * τ.re - τ.re * τ.im + τ.im * τ.im = norm τ := rfl
  have hcond_false : (decide (norm τ < 1) || decide (norm τ > 91506)) = false := by
    cases hlt1 : decide (norm τ < 1) with
    | true => exfalso; have := of_decide_eq_true hlt1; omega
    | false =>
      cases hgt : decide (norm τ > 91506) with
      | true => exfalso; have := of_decide_eq_true hgt; omega
      | false => rfl
  rw [hnt_eq, hcond_false] at h_re
  simp only [Bool.false_eq_true, ↓reduceIte] at h_re
  have hg1_eq : (⟨σ + 8 * τ.re, 8 * τ.im⟩ : EInt) = γ1 := by
    dsimp [γ1]; apply ext <;> simp
  rw [fastPowE_eq (by decide : 5 < 256), hg1_eq] at h_re
  have h8_γ2 : ofInt 8 * (γ2 ^ (5 : Nat)) = γ1 ^ (5 : Nat) - ofInt σ := heq.symm
  have hq_eq : (⟨((γ1 ^ (5 : Nat)).re - σ) / 8, (γ1 ^ (5 : Nat)).im / 8⟩ : EInt) = γ2 ^ (5 : Nat) := by
    have hre := congrArg EInt.re h8_γ2; have him := congrArg EInt.im h8_γ2
    simp at hre him
    apply ext <;> simp [← hre, ← him] <;> omega
  rw [hq_eq] at h_re
  exact eint_ne_signed_pow_of_norm_reject (fastNotFifthPowNat_sound h_re)
    1 γ2 (.inl rfl) (one_mul _).symm

/-- **Proposition 6 Part I (`α² + δ β^p = 1`, `p ≥ 5` Odd Prime)** from `box_2_5_k1`: -/
theorem prop6_no_nonunit_sq_plus_odd_prime_spec (hATG : CoverXBoundSpec)
    (hBox25_spec : ∀ (σ : Int) (τ γ2 : EInt),
      IsSign σ → 1 ≤ norm τ → norm τ ≤ 91506 → γ2 ≠ 0 →
      (ofInt σ + ofInt 8 * τ) ^ (5 : Nat) - ofInt σ ≠ ofInt 8 * (γ2 ^ (5 : Nat)))
    {p : Nat} {δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (huα : ¬IsUnitE α)
    (heq : α ^ (2 : Nat) + ofInt δ * (β ^ p) = 1) : False := by
  have ⟨hp_odd, hp_not3⟩ := prime_ge_five_odd_and_not3 hp h5
  have huβ : ¬IsUnitE β := fun hb =>
    huα ((lemma1_unit_isolation (by decide : 2 ≤ 2) (by omega : 2 ≤ p) (.inl rfl) hδ
      hα hβ (by rw [show ofInt 1 = (1 : EInt) from rfl, one_mul]; exact heq)).1.mpr hb)
  let η := ofInt (-δ) * β
  have hη_nz : η ≠ 0 := by
    change ofInt (-δ) * β ≠ 0; intro h0
    rcases mul_eq_zero h0 with h1 | h2
    · rcases hδ with rfl | rfl <;> revert h1 <;> decide
    · exact hβ h2
  have hη_pow : (α - 1) * (α + 1) = η ^ p := by
    have hdiff : (α - 1) * (α + 1) = α ^ (2 : Nat) - 1 := diff_sq_factor_E α 1
    have hnegδ : IsSign (-δ) := neg_isSign hδ
    have hηp : η ^ p = ofInt (-δ) * (β ^ p) := by
      change (ofInt (-δ) * β) ^ p = ofInt (-δ) * (β ^ p)
      rw [mul_pow, sign_odd_pow_int hnegδ hp_odd]
    rw [hdiff, hηp]
    apply ext
    · have := congrArg EInt.re heq; simp at this ⊢; grind
    · have := congrArg EInt.im heq; simp at this ⊢; grind
  have hαm1_nz : α - 1 ≠ 0 := by
    intro h0
    have hprod0 : η ^ p = 0 := by rw [← hη_pow, h0, zero_mul]
    have : (norm η) ^ p = 0 := by rw [← norm_pow, hprod0]; rfl
    have := int_pow_pos (norm_pos hη_nz) p; omega
  have hαp1_nz : α + 1 ≠ 0 := by
    intro h0
    have hprod0 : η ^ p = 0 := by rw [← hη_pow, h0, mul_zero]
    have : (norm η) ^ p = 0 := by rw [← norm_pow, hprod0]; rfl
    have := int_pow_pos (norm_pos hη_nz) p; omega
  by_cases h2η : ofInt 2 ∣ₑ η
  · -- Even Branch: 2 ∣ₑ η (1 ≤ k)
    obtain ⟨k, η0, hη_fac, hη0_odd⟩ := extract_two_pow hη_nz
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hz : k = 0 := by omega
      subst hz; rw [pow_zero, one_mul] at hη_fac; rw [hη_fac] at h2η; exact hη0_odd h2η
    have hkp_ge5 : 5 ≤ k * p := by
      have : 1 * 5 ≤ k * p := Nat.mul_le_mul hk1 h5
      omega
    have hprod_2kp : (α - 1) * (α + 1) = ((ofInt 2) ^ (k * p)) * (η0 ^ p) := by
      rw [hη_pow, hη_fac, mul_pow, ← pow_mul]
    have h2_prod : ofInt 2 ∣ₑ ((α - 1) * (α + 1)) := by
      obtain ⟨r, hr⟩ : ∃ r, k * p = 1 + r := ⟨k * p - 1, by omega⟩
      rw [hprod_2kp, hr, pow_add, pow_one, mul_assoc]
      exact ⟨((ofInt 2) ^ r) * (η0 ^ p), rfl⟩
    have h2_αm1 : ofInt 2 ∣ₑ (α - 1) := by
      rcases primeE_two.2.2 (α - 1) (α + 1) h2_prod with h | h
      · exact h
      · rcases h with ⟨c, hc⟩
        refine ⟨c - 1, ?_⟩
        apply ext
        · have := congrArg EInt.re hc; simp at this ⊢; omega
        · have := congrArg EInt.im hc; simp at this ⊢; omega
    rcases h2_αm1 with ⟨Bm, hBm⟩
    let Bp := Bm + 1
    have hBp : α + 1 = ofInt 2 * Bp := by
      change α + 1 = ofInt 2 * (Bm + 1)
      apply ext
      · have := congrArg EInt.re hBm; simp at this ⊢; omega
      · have := congrArg EInt.im hBm; simp at this ⊢; omega
    let e := k * p - 2
    have he3 : 3 ≤ e := by dsimp [e]; omega
    have hBmBp_prod : Bm * Bp = ((ofInt 2) ^ e) * (η0 ^ p) := by
      have h4_eq : ((ofInt 2) ^ (2 : Nat)) * (Bm * Bp) = ((ofInt 2) ^ (2 : Nat)) * (((ofInt 2) ^ e) * (η0 ^ p)) := by
        have hl : ((ofInt 2) ^ (2 : Nat)) * (Bm * Bp) = (ofInt 2 * Bm) * (ofInt 2 * Bp) := by
          rw [pow_two]; apply ext <;> simp <;> grind
        have hr : ((ofInt 2) ^ (2 : Nat)) * (((ofInt 2) ^ e) * (η0 ^ p)) = ((ofInt 2) ^ (k * p)) * (η0 ^ p) := by
          rw [← mul_assoc, ← pow_add]
          have : 2 + e = k * p := by dsimp [e]; omega
          rw [this]
        rw [hl, ← hBm, ← hBp, hprod_2kp, hr]
      exact mul_left_cancel (by decide : (ofInt 2) ^ (2 : Nat) ≠ 0) h4_eq
    have hBm_nz : Bm ≠ 0 := fun h0 => hαm1_nz (by rw [hBm, h0, mul_zero])
    have hBp_nz : Bp ≠ 0 := fun h0 => hαp1_nz (by rw [hBp, h0, mul_zero])
    -- Unified reduction to `γ1^p - (ofInt 2)^e * γ2^p = ofInt σ` with `¬(2 ∣ₑ γ1)` and `γ2 ≠ 0`:
    have hsplit : ∃ (σ : Int) (γ1 γ2 : EInt),
        IsSign σ ∧ ¬(ofInt 2 ∣ₑ γ1) ∧ ¬(ofInt 2 ∣ₑ γ2) ∧ γ1 ≠ 0 ∧ γ2 ≠ 0 ∧
        γ1 ^ p - ((ofInt 2) ^ e) * (γ2 ^ p) = ofInt σ := by
      have h2_BmBp : ofInt 2 ∣ₑ (Bm * Bp) := by
        obtain ⟨r, hr⟩ : ∃ r, e = 1 + r := ⟨e - 1, by omega⟩
        rw [hBmBp_prod, hr, pow_add, pow_one, mul_assoc]
        exact ⟨((ofInt 2) ^ r) * (η0 ^ p), rfl⟩
      rcases primeE_two.2.2 Bm Bp h2_BmBp with h2Bm | h2Bp
      · -- 2 ∣ₑ Bm, so ¬(2 ∣ₑ Bp) and Bp - Bm = +1:
        have hBp_odd : ¬(ofInt 2 ∣ₑ Bp) := by
          intro h2Bp
          rcases h2Bm with ⟨cm, hcm⟩
          rcases h2Bp with ⟨cp, hcp⟩
          have h1 : Bp - Bm = 1 := by dsimp [Bp]; apply ext <;> simp <;> omega
          have hre := congrArg EInt.re h1
          have rm := congrArg EInt.re hcm; have rp := congrArg EInt.re hcp
          simp at *; omega
        obtain ⟨em, Bm0, hBm_fac, hBm0_odd⟩ := extract_two_pow hBm_nz
        have hval : ((ofInt 2) ^ em) * (Bm0 * Bp) = ((ofInt 2) ^ e) * (η0 ^ p) := by
          rw [← mul_assoc, ← hBm_fac, hBmBp_prod]
        have ⟨hem_eq, hodd_prod⟩ := two_pow_valuation_unique em e
          (not_two_dvd_mul hBm0_odd hBp_odd) (not_two_dvd_pow hη0_odd p) hval
        subst hem_eq
        have hcop_Bp_Bm0 : IsCoprimeE Bp Bm0 := by
          refine ⟨1, -((ofInt 2) ^ e), ?_⟩
          have : 1 * Bp + (-((ofInt 2) ^ e)) * Bm0 = Bp - Bm := by
            rw [hBm_fac]; apply ext <;> simp <;> grind
          rw [this]; dsimp [Bp]; apply ext <;> simp <;> omega
        have hprod1 : Bp * Bm0 = (1 : EInt) * (η0 ^ p) := by
          rw [mul_comm, hodd_prod, one_mul]
        obtain ⟨u1, a1, u2, b1, hu1, hu2, hBp_pow, hBm0_pow⟩ :=
          coprimeE_mul_eq_unit_mul_pow (by omega : 1 ≤ p) hcop_Bp_Bm0 ⟨1, one_mul 1⟩ hprod1
        obtain ⟨v1, _, rfl⟩ := unit_is_pth_power hu1 hp_odd hp_not3
        obtain ⟨v2, _, rfl⟩ := unit_is_pth_power hu2 hp_odd hp_not3
        rw [← mul_pow] at hBp_pow hBm0_pow
        let γ1 := v1 * a1
        let γ2 := v2 * b1
        have hγ1_odd : ¬(ofInt 2 ∣ₑ γ1) := fun h =>
          hBp_odd (by rw [hBp_pow]; exact dvdE_pow_of_dvdE (by omega) h)
        have hγ2_odd : ¬(ofInt 2 ∣ₑ γ2) := fun h =>
          hBm0_odd (by rw [hBm0_pow]; exact dvdE_pow_of_dvdE (by omega) h)
        have hγ1_nz : γ1 ≠ 0 := fun h0 => hγ1_odd ⟨0, by rw [h0, mul_zero]⟩
        have hγ2_nz : γ2 ≠ 0 := fun h0 => hγ2_odd ⟨0, by rw [h0, mul_zero]⟩
        refine ⟨1, γ1, γ2, .inl rfl, hγ1_odd, hγ2_odd, hγ1_nz, hγ2_nz, ?_⟩
        change γ1 ^ p - ((ofInt 2) ^ e) * (γ2 ^ p) = 1
        rw [← hBp_pow, ← hBm0_pow, ← hBm_fac]
        dsimp [Bp]; apply ext <;> simp <;> omega
      · -- 2 ∣ₑ Bp, so ¬(2 ∣ₑ Bm) and Bm - Bp = -1:
        have hBm_odd : ¬(ofInt 2 ∣ₑ Bm) := by
          intro h2Bm
          rcases h2Bm with ⟨cm, hcm⟩
          rcases h2Bp with ⟨cp, hcp⟩
          have h1 : Bp - Bm = 1 := by dsimp [Bp]; apply ext <;> simp <;> omega
          have hre := congrArg EInt.re h1
          have rm := congrArg EInt.re hcm; have rp := congrArg EInt.re hcp
          simp at *; omega
        obtain ⟨ep_val, Bp0, hBp_fac, hBp0_odd⟩ := extract_two_pow hBp_nz
        have hval : ((ofInt 2) ^ ep_val) * (Bm * Bp0) = ((ofInt 2) ^ e) * (η0 ^ p) := by
          have : ((ofInt 2) ^ ep_val) * (Bm * Bp0) = Bm * (((ofInt 2) ^ ep_val) * Bp0) := by
            apply ext <;> simp <;> grind
          rw [this, ← hBp_fac, hBmBp_prod]
        have ⟨hep_eq, hodd_prod⟩ := two_pow_valuation_unique ep_val e
          (not_two_dvd_mul hBm_odd hBp0_odd) (not_two_dvd_pow hη0_odd p) hval
        subst hep_eq
        have hcop_Bm_Bp0 : IsCoprimeE Bm Bp0 := by
          refine ⟨-1, ((ofInt 2) ^ e), ?_⟩
          have : (-1 : EInt) * Bm + ((ofInt 2) ^ e) * Bp0 = Bp - Bm := by
            rw [hBp_fac]; apply ext <;> simp <;> grind
          rw [this]; dsimp [Bp]; apply ext <;> simp <;> omega
        have hprod1 : Bm * Bp0 = (1 : EInt) * (η0 ^ p) := by
          rw [hodd_prod, one_mul]
        obtain ⟨u1, a1, u2, b1, hu1, hu2, hBm_pow, hBp0_pow⟩ :=
          coprimeE_mul_eq_unit_mul_pow (by omega : 1 ≤ p) hcop_Bm_Bp0 ⟨1, one_mul 1⟩ hprod1
        obtain ⟨v1, _, rfl⟩ := unit_is_pth_power hu1 hp_odd hp_not3
        obtain ⟨v2, _, rfl⟩ := unit_is_pth_power hu2 hp_odd hp_not3
        rw [← mul_pow] at hBm_pow hBp0_pow
        let γ1 := v1 * a1
        let γ2 := v2 * b1
        have hγ1_odd : ¬(ofInt 2 ∣ₑ γ1) := fun h =>
          hBm_odd (by rw [hBm_pow]; exact dvdE_pow_of_dvdE (by omega) h)
        have hγ2_odd : ¬(ofInt 2 ∣ₑ γ2) := fun h =>
          hBp0_odd (by rw [hBp0_pow]; exact dvdE_pow_of_dvdE (by omega) h)
        have hγ1_nz : γ1 ≠ 0 := fun h0 => hγ1_odd ⟨0, by rw [h0, mul_zero]⟩
        have hγ2_nz : γ2 ≠ 0 := fun h0 => hγ2_odd ⟨0, by rw [h0, mul_zero]⟩
        refine ⟨-1, γ1, γ2, .inr rfl, hγ1_odd, hγ2_odd, hγ1_nz, hγ2_nz, ?_⟩
        change γ1 ^ p - ((ofInt 2) ^ e) * (γ2 ^ p) = ofInt (-1)
        rw [← hBm_pow, ← hBp0_pow, ← hBp_fac]
        dsimp [Bp]; apply ext <;> simp <;> omega
    rcases hsplit with ⟨σ, γ1, γ2, hσ, hγ1_odd, hγ2_odd, hγ1_nz, hγ2_nz, hγ_eq⟩
    -- Deduce (ofInt 2)^e ∣ₑ (γ1 - ofInt σ), i.e., γ1 = ofInt σ + (ofInt 2)^e * τ (τ ≠ 0):
    have h2e_dvd_pow : ((ofInt 2) ^ e) ∣ₑ (γ1 ^ p - ofInt σ) := ⟨γ2 ^ p, by
      apply ext
      · have := congrArg EInt.re hγ_eq; simp at this ⊢; omega
      · have := congrArg EInt.im hγ_eq; simp at this ⊢; omega⟩
    have h2_dvd_pow : ofInt 2 ∣ₑ (γ1 ^ p - ofInt σ) := by
      obtain ⟨r, hr⟩ : ∃ r, e = 1 + r := ⟨e - 1, by omega⟩
      rcases h2e_dvd_pow with ⟨c, hc⟩
      rw [hr, pow_add, pow_one, mul_assoc] at hc
      exact ⟨((ofInt 2) ^ r) * c, hc⟩
    have h2_dvd_sub : ofInt 2 ∣ₑ (γ1 - ofInt σ) :=
      two_dvd_sub_sign_of_pow_dvd hγ1_odd hp_odd hp_not3 hσ h2_dvd_pow
    have hgeom_eq : (γ1 - ofInt σ) * geomSumE γ1 (ofInt σ) p = γ1 ^ p - ofInt σ := by
      rw [mul_geomSumE γ1 (ofInt σ) p, sign_odd_pow_int hσ hp_odd]
    have hgeom_odd : ¬(ofInt 2 ∣ₑ geomSumE γ1 (ofInt σ) p) := by
      intro h2g
      have hcongr := geomSumE_congr_self h2_dvd_sub p
      have hσ_even : (ofInt σ) ^ (p - 1) = 1 := sign_even_pow_int hσ (by omega)
      rw [hσ_even, mul_one] at hcongr
      rcases h2g with ⟨cg, hcg⟩
      rcases hcongr with ⟨cc, hcc⟩
      have hp_even : (2 : Int) ∣ (p : Int) := ⟨cg.re - cc.re, by
        have r1 := congrArg EInt.re hcg; have r2 := congrArg EInt.re hcc
        simp at *; omega⟩
      rcases hp_even with ⟨qp, hqp⟩
      omega
    have hcop_2e_geom : IsCoprimeE ((ofInt 2) ^ e) (geomSumE γ1 (ofInt σ) p) :=
      isCoprimeE_pow_left (isCoprimeE_two_of_not_dvd hgeom_odd) e
    have h2e_dvd_sub : ((ofInt 2) ^ e) ∣ₑ (γ1 - ofInt σ) := by
      rw [← hgeom_eq] at h2e_dvd_pow
      rw [mul_comm] at h2e_dvd_pow
      exact euclid_dvdE hcop_2e_geom h2e_dvd_pow
    rcases h2e_dvd_sub with ⟨τ, hτ_sub⟩
    have hγ1_τ : γ1 = ofInt σ + ((ofInt 2) ^ e) * τ := by
      apply ext
      · have := congrArg EInt.re hτ_sub; simp at this ⊢; omega
      · have := congrArg EInt.im hτ_sub; simp at this ⊢; omega
    have hτ_nz : τ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hγ1_τ
      rw [hγ1_τ, sign_odd_pow_int hσ hp_odd] at hγ_eq
      have hprod0 : ((ofInt 2) ^ e) * (γ2 ^ p) = 0 := by
        apply ext
        · have := congrArg EInt.re hγ_eq; simp at this ⊢; omega
        · have := congrArg EInt.im hγ_eq; simp at this ⊢; omega
      have hn0 : norm (((ofInt 2) ^ e) * (γ2 ^ p)) = 0 := by rw [hprod0]; rfl
      rw [norm_mul, norm_pow, norm_pow] at hn0
      have h4pos := int_pow_pos (by decide : (0 : Int) < norm (ofInt 2)) e
      have hgpos := int_pow_pos (norm_pos hγ2_nz) p
      have := Int.mul_pos h4pos hgpos
      omega
    -- Prepare primitive triple T1' + T2' + T3' = 0 for Cover-X ATG bound:
    let T1' := γ1 ^ p
    let T2' := -(((ofInt 2) ^ e) * (γ2 ^ p))
    let T3' := -(ofInt σ)
    have hf1' : Full4E T1' := by
      have : T1' = ofInt 1 * (γ1 ^ p) := (one_mul _).symm
      rw [this]; exact full4E_signed_pow (.inl rfl) hγ1_nz (by omega)
    have hf3' : Full4E T3' := full4E_unit (by
      have hnegσ : IsSign (-σ) := neg_isSign hσ
      change IsUnitE (-(ofInt σ))
      rw [← ofInt_neg]
      exact isUnitE_ofInt_sign hnegσ)
    have hT2'_nz : T2' ≠ 0 := by
      intro h0
      have hn0 : norm T2' = 0 := by rw [h0]; rfl
      dsimp [T2'] at hn0
      rw [norm_neg, norm_mul, norm_pow, norm_pow] at hn0
      have h4pos := int_pow_pos (by decide : (0 : Int) < norm (ofInt 2)) e
      have hgpos := int_pow_pos (norm_pos hγ2_nz) p
      have := Int.mul_pos h4pos hgpos
      omega
    have hsum' : T1' + T2' + T3' = 0 := by
      dsimp [T1', T2', T3']
      apply ext
      · have := congrArg EInt.re hγ_eq; simp at this ⊢; omega
      · have := congrArg EInt.im hγ_eq; simp at this ⊢; omega
    have hcop12' : IsCoprimeE T1' T2' := ⟨ofInt σ, ofInt σ, by
      have : ofInt σ * T1' + ofInt σ * T2' = ofInt σ * (γ1 ^ p - ((ofInt 2) ^ e) * (γ2 ^ p)) := by
        dsimp [T1', T2']; apply ext <;> simp <;> grind
      rw [this, hγ_eq, ← ofInt_mul]
      rcases hσ with rfl | rfl <;> rfl⟩
    have hcop13' : IsCoprimeE T1' T3' := ⟨0, -(ofInt σ), by
      rw [zero_mul, zero_add]; dsimp [T3']; rcases hσ with rfl | rfl <;> decide⟩
    have hcop23' : IsCoprimeE T2' T3' := ⟨0, -(ofInt σ), by
      rw [zero_mul, zero_add]; dsimp [T3']; rcases hσ with rfl | rfl <;> decide⟩
    have hprim' : PrimitiveSumE T1' T2' T3' :=
      ⟨hf1'.1, hT2'_nz, hf3'.1, hcop12', hcop23', hcop13', hsum'⟩
    have hT3'_pm1 : T3' = 1 ∨ T3' = -1 := by
      dsimp [T3']; rcases hσ with rfl | rfl
      · exact .inr rfl
      · exact .inl (by decide)
    -- Norm of z = (ofInt 2)^e * τ is (2^e)^2 * norm τ ≥ (2^e)^2:
    let z := ((ofInt 2) ^ e) * τ
    have hNz_eq : norm z = (((2 : Int) ^ e) * ((2 : Int) ^ e)) * norm τ := by
      change norm (((ofInt 2) ^ e) * τ) = (((2 : Int) ^ e) * ((2 : Int) ^ e)) * norm τ
      rw [norm_mul, norm_pow]
      have hn2 : norm (ofInt 2) = 4 := rfl
      rw [hn2, four_pow_eq_two_pow_sq e]
    have hNz_ge : ((2 : Int) ^ e) * ((2 : Int) ^ e) ≤ norm z := by
      rw [hNz_eq]
      have hnt1 : 1 ≤ norm τ := norm_pos hτ_nz
      have hsq_nn : 0 ≤ ((2 : Int) ^ e) * ((2 : Int) ^ e) := int_sq_nonneg ((2 : Int) ^ e)
      have := Int.mul_le_mul_of_nonneg_left hnt1 hsq_nn
      omega
    have hu_σ : IsUnitE (ofInt σ) := isUnitE_ofInt_sign hσ
    have h2e_ge1 : 1 ≤ (2 : Int) ^ e := by
      have := int_pow_pos (by decide : (0 : Int) < 2) e; omega
    have hNg_ge : ((2 : Int) ^ e - 1) * ((2 : Int) ^ e - 1) ≤ norm γ1 := by
      rw [hγ1_τ]; exact pred_sq_le_norm_of_shifted_unit hu_σ h2e_ge1 hNz_ge
    -- Split on e = 3 (`p = 5, k = 1`) vs e ≥ 4 (`Full4E T2'`):
    by_cases he4 : 4 ≤ e
    · have hf2' : Full4E T2' := by
        refine ⟨hT2'_nz, ?_⟩
        intro q hq hqT2
        have hq_pos : q ∣ₑ (((ofInt 2) ^ e) * (γ2 ^ p)) := by
          rcases hqT2 with ⟨c, hc⟩
          exact ⟨-c, by
            dsimp [T2'] at hc
            apply ext
            · have := congrArg EInt.re hc; simp at this ⊢; grind
            · have := congrArg EInt.im hc; simp at this ⊢; grind⟩
        rcases hq.2.2 _ _ hq_pos with hq2e | hqgp
        · have hq2 : q ∣ₑ ofInt 2 := primeE_dvd_pow hq e hq2e
          obtain ⟨r, hr⟩ : ∃ r, e = 4 + r := ⟨e - 4, by omega⟩
          rcases hq2 with ⟨cq, hcq⟩
          refine ⟨-((cq ^ (4 : Nat)) * ((ofInt 2) ^ r) * (γ2 ^ p)), ?_⟩
          dsimp [T2']; rw [hr, pow_add, hcq, mul_pow]
          apply ext <;> simp <;> grind
        · have hqg : q ∣ₑ γ2 := primeE_dvd_pow hq p hqgp
          obtain ⟨r, hr⟩ : ∃ r, p = 4 + r := ⟨p - 4, by omega⟩
          rcases hqg with ⟨cq, hcq⟩
          refine ⟨-(((ofInt 2) ^ e) * (cq ^ (4 : Nat)) * (γ2 ^ r)), ?_⟩
          dsimp [T2']; rw [hr, pow_add γ2 4 r, hcq, mul_pow]
          apply ext <;> simp <;> grind
      have hb_atg := (hATG.bound_full4 T1' T2' T3' hprim' hf1' hf2' hf3' hT3'_pm1).1
      dsimp [T1'] at hb_atg
      rw [norm_pow] at hb_atg
      -- Now (norm γ1)^p < 2^102!
      have he2 : 2 ≤ e := by omega
      have hhalf := pow2_minus_one_ge_half e he2
      have hNg_pow2 : ((2 : Int) ^ (2 * (e - 1))) ≤ norm γ1 := by
        have hsq := int_sq_ge_of_ge (by
          have := int_pow_pos (by decide : (0 : Int) < 2) (e - 1); omega) hhalf
        have hmul2 : ((2 : Int) ^ (e - 1)) * ((2 : Int) ^ (e - 1)) = (2 : Int) ^ (2 * (e - 1)) := by
          have : 2 * (e - 1) = (e - 1) + (e - 1) := by omega
          rw [this, int_pow_add]
        rw [hmul2] at hsq
        omega
      have hNgp_pow2 : (2 : Int) ^ (2 * (e - 1) * p) ≤ (norm γ1) ^ p := by
        have h1 := int_pow_ge_of_ge (by
          have := int_pow_pos (by decide : (0 : Int) < 2) (2 * (e - 1)); omega) hNg_pow2 p
        rwa [int_pow_mul_nat 2 (2 * (e - 1)) p] at h1
      by_cases hp11 : 11 ≤ p
      · -- p ≥ 11: e ≥ p - 2, 2*(e - 1)*p ≥ 2*(p - 3)*p > 102!
        have he_ge : p - 2 ≤ e := by
          dsimp [e]
          have : 1 * p ≤ k * p := Nat.mul_le_mul_right p hk1
          omega
        have hexp_gt : 102 < 2 * (e - 1) * p := by
          have h1 := pow2_exp_growth_p11 p hp11
          have h2 : p - 3 ≤ e - 1 := by omega
          have h3 : 2 * (p - 3) * p ≤ 2 * (e - 1) * p :=
            Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 h2)
          have hcomm : 2 * p * (p - 3) = 2 * (p - 3) * p := by grind
          omega
        have h2_le : (2 : Int) ^ (102 : Nat) ≤ (2 : Int) ^ (2 * (e - 1) * p) := by
          obtain ⟨d, hd⟩ : ∃ d, 2 * (e - 1) * p = 102 + d := ⟨2 * (e - 1) * p - 102, by omega⟩
          rw [hd, int_pow_add]
          have hpos1 := int_pow_pos (by decide : (0 : Int) < 2) 102
          have hpos2 := int_pow_pos (by decide : (0 : Int) < 2) d
          have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (2 : Int) ^ d) (by omega : 0 ≤ (2 : Int) ^ (102 : Nat))
          omega
        omega
      · -- 5 ≤ p < 11 and IsNatPrime p ⇒ p = 5 or p = 7!
        have hp57 : p = 5 ∨ p = 7 := by
          have hcand : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
          rcases hcand with rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inl rfl
          · omega
          · exact .inr rfl
          · omega
          · omega
          · omega
        rcases hp57 with rfl | rfl
        · -- p = 5 (since 4 ≤ e = 5*k - 2, we have k ≥ 2):
          by_cases hk3 : 3 ≤ k
          · have hexp_ge : 102 ≤ 2 * (e - 1) * 5 := by dsimp [e]; omega
            obtain ⟨d, hd⟩ : ∃ d, 2 * (e - 1) * 5 = 102 + d := ⟨2 * (e - 1) * 5 - 102, by omega⟩
            rw [hd, int_pow_add] at hNgp_pow2
            have hpos1 := int_pow_pos (by decide : (0 : Int) < 2) 102
            have hpos2 := int_pow_pos (by decide : (0 : Int) < 2) d
            have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (2 : Int) ^ d) (by omega : 0 ≤ (2 : Int) ^ (102 : Nat))
            omega
          · -- p = 5, k = 2 (e = 8):
            have hk2 : k = 2 := by dsimp [e] at he4; omega
            have he8 : e = 8 := by dsimp [e]; omega
            have hNg_le : norm γ1 ≤ 1177 * 1177 := by
              by_contra hgt
              have hge : (1383605 : Int) ≤ norm γ1 := by
                have : 1177 * 1177 = (1385329 : Int) := rfl
                omega
              have hpow := int_pow_ge_of_ge (by decide) hge 5
              have hbig : (2 : Int) ^ (102 : Nat) ≤ (1383605 : Int) ^ (5 : Nat) := by decide
              omega
            have hNz_le : norm z ≤ 1178 * 1178 := by
              rw [hγ1_τ] at hNg_le
              exact norm_le_succ_sq_of_shifted_unit hu_σ (by decide) hNg_le
            rw [hNz_eq, he8] at hNz_le
            have hnt_le : norm τ ≤ 24 := by
              have : ((2 : Int) ^ (8 : Nat)) * ((2 : Int) ^ (8 : Nat)) = 65536 := by decide
              rw [this] at hNz_le; omega
            have hbox := lattice_box_of_norm_le hnt_le (bMax := 5) (by decide)
            have hnt_ge1 : 1 ≤ norm τ := norm_pos hτ_nz
            -- Apply checkTiny_2_5_k2_verified!
            have hσ_mem : σ ∈ ([1, -1] : List Int) := by
              rcases hσ with rfl | rfl <;> simp
            have h1 := list_all_mem checkTiny_2_5_k2_verified hσ_mem
            have h_im := forAllInt_sound h1 hbox.2.2.1 hbox.2.2.2
            have h_re := forAllInt_sound h_im hbox.1 hbox.2.1
            dsimp only at h_re
            have hnt_eq : τ.re * τ.re - τ.re * τ.im + τ.im * τ.im = norm τ := rfl
            have hcond_false : (decide (norm τ < 1) || decide (norm τ > 24)) = false := by
              cases hlt1 : decide (norm τ < 1) with
              | true => exfalso; have := of_decide_eq_true hlt1; omega
              | false =>
                cases hgt24 : decide (norm τ > 24) with
                | true => exfalso; have := of_decide_eq_true hgt24; omega
                | false => rfl
            rw [hnt_eq, hcond_false] at h_re
            simp only [Bool.false_eq_true, ↓reduceIte] at h_re
            have hg1_eq : (⟨σ + 256 * τ.re, 256 * τ.im⟩ : EInt) = γ1 := by
              rw [hγ1_τ, he8]
              have h28 : (ofInt 2) ^ (8 : Nat) = ofInt 256 := by decide
              rw [h28]; apply ext <;> simp
            rw [fastPowE_eq (by decide : 5 < 256), hg1_eq] at h_re
            have h256_γ2 : ofInt 256 * (γ2 ^ (5 : Nat)) = γ1 ^ (5 : Nat) - ofInt σ := by
              have h28 : (ofInt 2) ^ e = ofInt 256 := by rw [he8]; decide
              rw [← h28]
              apply ext
              · have := congrArg EInt.re hγ_eq; simp at this ⊢; omega
              · have := congrArg EInt.im hγ_eq; simp at this ⊢; omega
            have hq_eq : (⟨((γ1 ^ (5 : Nat)).re - σ) / 256, (γ1 ^ (5 : Nat)).im / 256⟩ : EInt) = γ2 ^ (5 : Nat) := by
              have hre := congrArg EInt.re h256_γ2; have him := congrArg EInt.im h256_γ2
              simp at hre him
              apply ext <;> simp [← hre, ← him] <;> omega
            rw [hq_eq] at h_re
            exact eint_ne_signed_pow_of_norm_reject (notNatPowCert_sound (by decide) h_re)
              1 γ2 (.inl rfl) (one_mul _).symm
        · -- p = 7:
          by_cases hk2 : 2 ≤ k
          · have hexp_ge : 102 ≤ 2 * (e - 1) * 7 := by dsimp [e]; omega
            obtain ⟨d, hd⟩ : ∃ d, 2 * (e - 1) * 7 = 102 + d := ⟨2 * (e - 1) * 7 - 102, by omega⟩
            rw [hd, int_pow_add] at hNgp_pow2
            have hpos1 := int_pow_pos (by decide : (0 : Int) < 2) 102
            have hpos2 := int_pow_pos (by decide : (0 : Int) < 2) d
            have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (2 : Int) ^ d) (by omega : 0 ≤ (2 : Int) ^ (102 : Nat))
            omega
          · -- p = 7, k = 1 (e = 5):
            have he5 : e = 5 := by dsimp [e]; omega
            have hNg_le : norm γ1 ≤ 157 * 157 := by
              by_contra hgt
              have hge : (24347 : Int) ≤ norm γ1 := by
                have : 157 * 157 = (24649 : Int) := rfl
                omega
              have hpow := int_pow_ge_of_ge (by decide) hge 7
              have hbig : (2 : Int) ^ (102 : Nat) ≤ (24347 : Int) ^ (7 : Nat) := by decide
              omega
            have hNz_le : norm z ≤ 158 * 158 := by
              rw [hγ1_τ] at hNg_le
              exact norm_le_succ_sq_of_shifted_unit hu_σ (by decide) hNg_le
            rw [hNz_eq, he5] at hNz_le
            have hnt_le : norm τ ≤ 24 := by
              have : ((2 : Int) ^ (5 : Nat)) * ((2 : Int) ^ (5 : Nat)) = 1024 := by decide
              rw [this] at hNz_le; omega
            have hbox := lattice_box_of_norm_le hnt_le (bMax := 5) (by decide)
            have hnt_ge1 : 1 ≤ norm τ := norm_pos hτ_nz
            have hσ_mem : σ ∈ ([1, -1] : List Int) := by
              rcases hσ with rfl | rfl <;> simp
            have h1 := list_all_mem checkTiny_2_7_k1_verified hσ_mem
            have h_im := forAllInt_sound h1 hbox.2.2.1 hbox.2.2.2
            have h_re := forAllInt_sound h_im hbox.1 hbox.2.1
            dsimp only at h_re
            have hnt_eq : τ.re * τ.re - τ.re * τ.im + τ.im * τ.im = norm τ := rfl
            have hcond_false : (decide (norm τ < 1) || decide (norm τ > 24)) = false := by
              cases hlt1 : decide (norm τ < 1) with
              | true => exfalso; have := of_decide_eq_true hlt1; omega
              | false =>
                cases hgt24 : decide (norm τ > 24) with
                | true => exfalso; have := of_decide_eq_true hgt24; omega
                | false => rfl
            rw [hnt_eq, hcond_false] at h_re
            simp only [Bool.false_eq_true, ↓reduceIte] at h_re
            have hg1_eq : (⟨σ + 32 * τ.re, 32 * τ.im⟩ : EInt) = γ1 := by
              rw [hγ1_τ, he5]
              have h25 : (ofInt 2) ^ (5 : Nat) = ofInt 32 := by decide
              rw [h25]; apply ext <;> simp
            rw [fastPowE_eq (by decide : 7 < 256), hg1_eq] at h_re
            have h32_γ2 : ofInt 32 * (γ2 ^ (7 : Nat)) = γ1 ^ (7 : Nat) - ofInt σ := by
              have h25 : (ofInt 2) ^ e = ofInt 32 := by rw [he5]; decide
              rw [← h25]
              apply ext
              · have := congrArg EInt.re hγ_eq; simp at this ⊢; omega
              · have := congrArg EInt.im hγ_eq; simp at this ⊢; omega
            have hq_eq : (⟨((γ1 ^ (7 : Nat)).re - σ) / 32, (γ1 ^ (7 : Nat)).im / 32⟩ : EInt) = γ2 ^ (7 : Nat) := by
              have hre := congrArg EInt.re h32_γ2; have him := congrArg EInt.im h32_γ2
              simp at hre him
              apply ext <;> simp [← hre, ← him] <;> omega
            rw [hq_eq] at h_re
            exact eint_ne_signed_pow_of_norm_reject (notNatPowCert_sound (by decide) h_re)
              1 γ2 (.inl rfl) (one_mul _).symm
    · -- e = 3 (`p = 5, k = 1`): Apply Cover-X `bound_val3_at_two` + `checkBox_2_5_k1`!
      have he3_eq : e = 3 := by omega
      have hp5_eq : p = 5 := by
        by_cases hp6 : 6 ≤ p
        · have hkp6 : 6 ≤ k * p := by
            have := Nat.mul_le_mul hk1 hp6; omega
          have he_def : e = k * p - 2 := rfl
          omega
        · omega
      subst hp5_eq
      have hf2'_val3 : Full4Away2Val3E T2' := by
        refine ⟨hT2'_nz, ?_, ?_⟩
        · intro _
          refine ⟨-(γ2 ^ (5 : Nat)), ?_⟩
          change -(((ofInt 2) ^ e) * (γ2 ^ (5 : Nat))) = ofInt 8 * (-(γ2 ^ (5 : Nat)))
          rw [he3_eq]
          have h23 : (ofInt 2) ^ (3 : Nat) = ofInt 8 := by decide
          rw [h23]; apply ext <;> simp <;> grind
        · intro q hq hq_not2 hqT2
          have hq_pos : q ∣ₑ (((ofInt 2) ^ e) * (γ2 ^ (5 : Nat))) := by
            rcases hqT2 with ⟨c, hc⟩
            exact ⟨-c, by
              have hT2'_def : T2' = -(((ofInt 2) ^ e) * (γ2 ^ (5 : Nat))) := rfl
              rw [hT2'_def] at hc
              apply ext
              · have := congrArg EInt.re hc; simp at this ⊢; grind
              · have := congrArg EInt.im hc; simp at this ⊢; grind⟩
          rcases hq.2.2 _ _ hq_pos with hq2e | hqgp
          · exfalso; exact hq_not2 (primeE_dvd_pow hq e hq2e)
          · obtain ⟨cq, hcq⟩ := primeE_dvd_pow hq 5 hqgp
            refine ⟨-(((ofInt 2) ^ e) * (cq ^ (4 : Nat)) * γ2), ?_⟩
            change -(((ofInt 2) ^ e) * (γ2 ^ (5 : Nat))) =
                (q ^ (4 : Nat)) * (-(((ofInt 2) ^ e) * (cq ^ (4 : Nat)) * γ2))
            have h54 : γ2 ^ (5 : Nat) = ((q ^ (4 : Nat)) * (cq ^ (4 : Nat))) * γ2 := by
              rw [pow_succ γ2 4, ← mul_pow q cq 4, ← hcq]
            rw [h54]
            exact neg_mul_reorder4 ((ofInt 2) ^ e) (q ^ (4 : Nat)) (cq ^ (4 : Nat)) γ2
      have hb_562 := (hATG.bound_val3_at_two T1' T2' T3' hprim'
        (full4Away2Val3E_of_full4E hf1') hf2'_val3 (full4Away2Val3E_of_full4E hf3') hT3'_pm1).1
      have hT1'_def : T1' = γ1 ^ (5 : Nat) := rfl
      rw [hT1'_def, norm_pow] at hb_562
      -- ((norm γ1)^5)^5 < 2^562 ⇒ norm γ1 ≤ 5,849,978 ≤ 2419^2!
      have hNg_le : norm γ1 ≤ 2419 * 2419 := by
        by_contra hgt
        have hge : (5851562 : Int) ≤ norm γ1 := by
          have : 2419 * 2419 = (5851561 : Int) := rfl
          omega
        have hpow1 := int_pow_ge_of_ge (by decide) hge 5
        have hpow2 := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 5851562 ^ (5 : Nat)) hpow1 5
        have hbig : ((2 : Int) ^ (140 : Nat)) * ((2 : Int) ^ (140 : Nat)) *
            ((2 : Int) ^ (140 : Nat)) * ((2 : Int) ^ (140 : Nat)) * ((2 : Int) ^ (2 : Nat)) ≤
            ((5851562 : Int) ^ (5 : Nat)) ^ (5 : Nat) := by decide
        rw [← two_pow_562_split] at hbig
        omega
      have hNz_le : norm z ≤ 2420 * 2420 := by
        rw [hγ1_τ] at hNg_le
        exact norm_le_succ_sq_of_shifted_unit hu_σ (by decide) hNg_le
      rw [hNz_eq, he3_eq] at hNz_le
      have hnt_le : norm τ ≤ 91506 := by
        have : ((2 : Int) ^ (3 : Nat)) * ((2 : Int) ^ (3 : Nat)) = 64 := by decide
        rw [this] at hNz_le; omega
      have hnt_ge1 : 1 ≤ norm τ := norm_pos hτ_nz
      have hg1_8 : γ1 = ofInt σ + ofInt 8 * τ := by
        rw [hγ1_τ, he3_eq]
        have h23 : (ofInt 2) ^ (3 : Nat) = ofInt 8 := by decide
        rw [h23]
      have h8_eq : (ofInt σ + ofInt 8 * τ) ^ (5 : Nat) - ofInt σ = ofInt 8 * (γ2 ^ (5 : Nat)) := by
        rw [← hg1_8]
        have h23 : (ofInt 2) ^ e = ofInt 8 := by rw [he3_eq]; decide
        rw [← h23]
        apply ext
        · have := congrArg EInt.re hγ_eq; simp at this ⊢; omega
        · have := congrArg EInt.im hγ_eq; simp at this ⊢; omega
      exact hBox25_spec σ τ γ2 hσ hnt_ge1 hnt_le hγ2_nz h8_eq
  · -- Odd Branch: ¬(2 ∣ₑ η) — 100% Unconditional via Proposition 4(2)!
    have hηp_odd : ¬(ofInt 2 ∣ₑ (η ^ p)) := not_two_dvd_pow h2η p
    have hαp1_odd : ¬(ofInt 2 ∣ₑ (α + 1)) := fun h2 =>
      hηp_odd (by rw [← hη_pow]; rcases h2 with ⟨c, hc⟩
                  exact ⟨(α - 1) * c, by rw [hc]; apply ext <;> simp <;> grind⟩)
    have hcop_α : IsCoprimeE (α - 1) (α + 1) := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d hd1 hd2
      have hd_two : d ∣ₑ ofInt 2 := by
        rcases hd1 with ⟨c1, hc1⟩
        rcases hd2 with ⟨c2, hc2⟩
        refine ⟨c2 - c1, ?_⟩
        apply ext
        · have r1 := congrArg EInt.re hc1; have r2 := congrArg EInt.re hc2; simp at *; grind
        · have i1 := congrArg EInt.im hc1; have i2 := congrArg EInt.im hc2; simp at *; grind
      by_cases hdu : IsUnitE d
      · exact hdu
      · exfalso
        have hcop2 : IsCoprimeE (ofInt 2) (α + 1) := isCoprimeE_two_of_not_dvd hαp1_odd
        exact hdu ((isCoprimeE_iff_no_common_nonunit _ _).mp hcop2 d hd_two hd2)
    have hprod1 : (α - 1) * (α + 1) = (1 : EInt) * (η ^ p) := by rw [one_mul, hη_pow]
    obtain ⟨u1, a1, u2, b1, hu1, hu2, hm_pow, hp_pow⟩ :=
      coprimeE_mul_eq_unit_mul_pow (by omega : 1 ≤ p) hcop_α ⟨1, one_mul 1⟩ hprod1
    obtain ⟨v1, _, rfl⟩ := unit_is_pth_power hu1 hp_odd hp_not3
    obtain ⟨v2, _, rfl⟩ := unit_is_pth_power hu2 hp_odd hp_not3
    rw [← mul_pow] at hm_pow hp_pow
    let γ1 := v1 * a1
    let γ2 := v2 * b1
    have hγ2_odd : ¬(ofInt 2 ∣ₑ γ2) := fun h =>
      hαp1_odd (by rw [hp_pow]; exact dvdE_pow_of_dvdE (by omega) h)
    have hγ1_nz : γ1 ≠ 0 := fun h0 => hαm1_nz (by
      change v1 * a1 = 0 at h0
      rw [hm_pow, h0, zero_pow_eint_pos (by omega)])
    have hγ2_nz : γ2 ≠ 0 := fun h0 => hγ2_odd ⟨0, by rw [h0, mul_zero]⟩
    have hdiff2 : γ2 ^ p - γ1 ^ p = ofInt 2 := by
      change (v2 * b1) ^ p - (v1 * a1) ^ p = ofInt 2
      rw [← hm_pow, ← hp_pow]
      apply ext <;> simp <;> omega
    obtain ⟨hγ2_1, _⟩ := prop4_same_odd_prime_diff_two_odd hp h5 hγ1_nz hγ2_nz hγ2_odd hdiff2
    have hαp1_1 : α + 1 = 1 := by
      rw [hp_pow]; change γ2 ^ p = 1; rw [hγ2_1, one_powE]
    have hα0 : α = 0 := by
      apply ext
      · have := congrArg EInt.re hαp1_1; simp at this ⊢; omega
      · have := congrArg EInt.im hαp1_1; simp at this ⊢; omega
    exact hα hα0

/-- **Proposition 6 Part I** specialized to `checkBox_2_5_k1 = true`. -/
theorem prop6_no_nonunit_sq_plus_odd_prime (hATG : CoverXBoundSpec)
    (hBox25 : checkBox_2_5_k1 = true)
    {p : Nat} {δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (huα : ¬IsUnitE α)
    (heq : α ^ (2 : Nat) + ofInt δ * (β ^ p) = 1) : False :=
  prop6_no_nonunit_sq_plus_odd_prime_spec hATG (box_2_5_k1_of_cert hBox25) hp h5 hδ hα hβ huα heq

/-! ## Section 5: Proposition 6 Part II — `(4, 4)` Same-Sign Branches -/

def allUnitsList : List EInt := [1, -1, omega, -omega, omega2, -omega2]

private theorem mem_allUnitsList_of_isUnitE {u : EInt} (hu : IsUnitE u) :
    u ∈ allUnitsList := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [allUnitsList]

private theorem quartic_sub_one_factor (α : EInt) :
    (α - 1) * (α ^ (3 : Nat) + α ^ (2 : Nat) + α + 1) = α ^ (4 : Nat) - 1 := by
  rw [pow_four, pow_three, pow_two]; apply ext <;> simp <;> grind

private theorem quartic_bezout_four (α : EInt) :
    (α ^ (3 : Nat) + α ^ (2 : Nat) + α + 1) -
      (α ^ (2 : Nat) + ofInt 2 * α + ofInt 3) * (α - 1) =
    (ofInt 2) * (ofInt 2) := by
  rw [pow_three, pow_two]; apply ext <;> simp <;> grind

/-- Finite ATG box certificate for `(4, 4)+` (`α⁴ + β⁴ = 1`, `6,024` factorized candidates). -/
def checkBox_4_4_pos : Bool :=
  allUnitsList.all fun u =>
    allBelow 13 fun e1 =>
      let scale : Int := (2 : Int) ^ e1
      forAllInt (-10) 10 fun b =>
        forAllInt (-10) 10 fun a =>
          let ng := a * a - a * b + b * b
          if ng < 1 || ng > 83 then true
          else
            let g1 : EInt := ⟨a, b⟩
            let ug4 := u * fastPow4E g1
            let α : EInt := ⟨1 + scale * ug4.re, scale * ug4.im⟩
            let na := norm α
            if na < 3 || na > 47841287 then true
            else
              let w : EInt := 1 - fastPow4E α
              fastNotFourthPowNat (norm w).toNat

theorem box_4_4_pos_of_cert (hBoxPos : checkBox_4_4_pos = true) :
    ∀ (u1 γ1 β : EInt) (e1 : Nat),
      IsUnitE u1 → e1 < 13 → 1 ≤ norm γ1 → norm γ1 ≤ 83 → β ≠ 0 →
      3 ≤ norm ((1 : EInt) + u1 * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))) →
      norm ((1 : EInt) + u1 * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))) ≤ 47841287 →
      ((1 : EInt) + u1 * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))) ^ (4 : Nat) + β ^ (4 : Nat) ≠ 1 := by
  intro u1 γ1 β e1 hu1 he1_lt13 hng_ge1 hng_le83 _hβ hna_ge3 hna_le heq
  let α : EInt := (1 : EInt) + u1 * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))
  have hbox := lattice_box_of_norm_le hng_le83 (bMax := 10) (by decide)
  have h_u := list_all_mem hBoxPos (mem_allUnitsList_of_isUnitE hu1)
  have h_e1 := allBelow_sound h_u e1 he1_lt13
  have h_im := forAllInt_sound h_e1 hbox.2.2.1 hbox.2.2.2
  have h_re := forAllInt_sound h_im hbox.1 hbox.2.1
  dsimp only at h_re
  have hng_eq : γ1.re * γ1.re - γ1.re * γ1.im + γ1.im * γ1.im = norm γ1 := rfl
  have hcond1 : (decide (norm γ1 < 1) || decide (norm γ1 > 83)) = false := by
    cases h1 : decide (norm γ1 < 1) with
    | true => exfalso; have := of_decide_eq_true h1; omega
    | false =>
      cases h2 : decide (norm γ1 > 83) with
      | true => exfalso; have := of_decide_eq_true h2; omega
      | false => rfl
  rw [hng_eq, hcond1] at h_re
  simp only [Bool.false_eq_true, ↓reduceIte] at h_re
  have hg1_eta : (⟨γ1.re, γ1.im⟩ : EInt) = γ1 := by apply ext <;> rfl
  rw [hg1_eta, fastPow4E_eq] at h_re
  have hα_coord : (⟨1 + ((2 : Int) ^ e1) * (u1 * (γ1 ^ (4 : Nat))).re,
                    ((2 : Int) ^ e1) * (u1 * (γ1 ^ (4 : Nat))).im⟩ : EInt) = α := by
    change _ = (1 : EInt) + u1 * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))
    rw [← ofInt_pow 2 e1]
    apply ext <;> simp <;> grind
  rw [hα_coord] at h_re
  have hna_ge3' : 3 ≤ norm α := hna_ge3
  have hna_le' : norm α ≤ 47841287 := hna_le
  have hcond2 : (decide (norm α < 3) || decide (norm α > 47841287)) = false := by
    cases h1 : decide (norm α < 3) with
    | true => exfalso; have := of_decide_eq_true h1; omega
    | false =>
      cases h2 : decide (norm α > 47841287) with
      | true => exfalso; have := of_decide_eq_true h2; omega
      | false => rfl
  rw [hcond2, fastPow4E_eq] at h_re
  simp only [Bool.false_eq_true, ↓reduceIte] at h_re
  have hw_eq : 1 - α ^ (4 : Nat) = ofInt 1 * (β ^ (4 : Nat)) := by
    rw [show ofInt 1 = (1 : EInt) from rfl, one_mul]
    apply ext
    · have := congrArg EInt.re heq; simp [α] at this ⊢; omega
    · have := congrArg EInt.im heq; simp [α] at this ⊢; omega
  exact eint_ne_signed_pow_of_norm_reject (fastNotFourthPowNat_sound h_re)
    1 β (.inl rfl) hw_eq

/-- No non-unit solutions to `α⁴ + β⁴ = 1` under `CoverXBoundSpec` and `box_4_4_pos`. -/
theorem prop6_no_nonunit_4_4_pos_spec (hATG : CoverXBoundSpec)
    (hBoxPos_spec : ∀ (u γ1 β : EInt) (e1 : Nat),
      IsUnitE u → e1 < 13 → 1 ≤ norm γ1 → norm γ1 ≤ 83 → β ≠ 0 →
      3 ≤ norm ((1 : EInt) + u * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))) →
      norm ((1 : EInt) + u * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))) ≤ 47841287 →
      ((1 : EInt) + u * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))) ^ (4 : Nat) + β ^ (4 : Nat) ≠ 1)
    {α β : EInt} (hα : α ≠ 0) (hβ : β ≠ 0)
    (huα : ¬IsUnitE α) (heq : α ^ (4 : Nat) + β ^ (4 : Nat) = 1) : False := by
  have heq_signed : ofInt 1 * (α ^ (4 : Nat)) + ofInt 1 * (β ^ (4 : Nat)) = 1 := by
    rw [show ofInt 1 = (1 : EInt) from rfl, one_mul, one_mul]; exact heq
  have hna_102 := (catalan_atg_norm_bound_102 hATG (by decide) (by decide)
    (.inl rfl) (.inl rfl) hα hβ heq_signed).1
  have hna_ge3 : 3 ≤ norm α := norm_ge_three_of_nonunit hα huα
  have hna_le : norm α ≤ 47841287 := by
    by_contra hgt
    have hge : (47841288 : Int) ≤ norm α := by omega
    have hpow := int_pow_ge_of_ge (by decide) hge 4
    have hbig : (2 : Int) ^ (102 : Nat) ≤ (47841288 : Int) ^ (4 : Nat) := by decide
    omega
  -- Factor (α - 1) * (α³ + α² + α + 1) = -β⁴:
  let Q := α ^ (3 : Nat) + α ^ (2 : Nat) + α + 1
  have hprod_neg : (α - 1) * Q = -(β ^ (4 : Nat)) := by
    change (α - 1) * (α ^ (3 : Nat) + α ^ (2 : Nat) + α + 1) = -(β ^ (4 : Nat))
    rw [quartic_sub_one_factor]
    apply ext
    · have := congrArg EInt.re heq; simp at this ⊢; omega
    · have := congrArg EInt.im heq; simp at this ⊢; omega
  have hβ4_nz : -(β ^ (4 : Nat)) ≠ 0 := by
    intro h0
    have hn0 : norm (-(β ^ (4 : Nat))) = 0 := by rw [h0]; rfl
    rw [norm_neg, norm_pow] at hn0
    have := int_pow_pos (norm_pos hβ) 4; omega
  have hαm1_nz : α - 1 ≠ 0 := fun h0 => hβ4_nz (by rw [← hprod_neg, h0, zero_mul])
  have hQ_nz : Q ≠ 0 := fun h0 => hβ4_nz (by rw [← hprod_neg, h0, mul_zero])
  obtain ⟨e1, c1, hc1_eq, hc1_odd⟩ := extract_two_pow hαm1_nz
  obtain ⟨e2, c2, hc2_eq, hc2_odd⟩ := extract_two_pow hQ_nz
  obtain ⟨k, β0, hβ_eq, hβ0_odd⟩ := extract_two_pow hβ
  have hval_eq : ((ofInt 2) ^ (e1 + e2)) * (c1 * c2) =
      ((ofInt 2) ^ (4 * k)) * ((-1 : EInt) * (β0 ^ (4 : Nat))) := by
    have hl : ((ofInt 2) ^ (e1 + e2)) * (c1 * c2) = (((ofInt 2) ^ e1) * c1) * (((ofInt 2) ^ e2) * c2) := by
      rw [pow_add]; apply ext <;> simp <;> grind
    have hr : ((ofInt 2) ^ (4 * k)) * ((-1 : EInt) * (β0 ^ (4 : Nat))) = -((((ofInt 2) ^ k) * β0) ^ (4 : Nat)) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm k 4]
      apply ext <;> simp <;> grind
    rw [hl, ← hc1_eq, ← hc2_eq, hprod_neg, hβ_eq, hr]
  have hm1_β0_odd : ¬(ofInt 2 ∣ₑ ((-1 : EInt) * (β0 ^ (4 : Nat)))) :=
    not_two_dvd_mul (fun h => by
      rcases h with ⟨c, hc⟩
      exact primeE_two.2.1 ⟨-c, by
        apply ext
        · have := congrArg EInt.re hc; simp at this ⊢; omega
        · have := congrArg EInt.im hc; simp at this ⊢; omega⟩)
      (not_two_dvd_pow hβ0_odd 4)
  have ⟨_, hodd_prod⟩ := two_pow_valuation_unique (e1 + e2) (4 * k)
    (not_two_dvd_mul hc1_odd hc2_odd) hm1_β0_odd hval_eq
  have hcop_c12 : IsCoprimeE c1 c2 := by
    rw [isCoprimeE_iff_no_common_nonunit]
    intro d hd1 hd2
    by_cases hdu : IsUnitE d
    · exact hdu
    · exfalso
      have hd_αm1 : d ∣ₑ (α - 1) := by
        rw [hc1_eq]; rcases hd1 with ⟨w, rfl⟩
        exact ⟨((ofInt 2) ^ e1) * w, by apply ext <;> simp <;> grind⟩
      have hd_Q : d ∣ₑ Q := by
        rw [hc2_eq]; rcases hd2 with ⟨w, rfl⟩
        exact ⟨((ofInt 2) ^ e2) * w, by apply ext <;> simp <;> grind⟩
      have hd_4 : d ∣ₑ ((ofInt 2) * (ofInt 2)) := by
        rw [← quartic_bezout_four α]
        rcases hd_αm1 with ⟨w1, hw1⟩
        rcases hd_Q with ⟨w2, hw2⟩
        have hw2' : α ^ (3 : Nat) + α ^ (2 : Nat) + α + 1 = d * w2 := hw2
        refine ⟨w2 - (α ^ (2 : Nat) + ofInt 2 * α + ofInt 3) * w1, ?_⟩
        rw [hw2', hw1]; apply ext <;> simp <;> grind
      have hcop2 : IsCoprimeE (ofInt 2) c1 := isCoprimeE_two_of_not_dvd hc1_odd
      have hcop4 : IsCoprimeE ((ofInt 2) * (ofInt 2)) c1 := by
        have := isCoprimeE_pow_left hcop2 2
        rwa [pow_two] at this
      exact hdu ((isCoprimeE_iff_no_common_nonunit _ _).mp hcop4 d hd_4 hd1)
  obtain ⟨u1, γ1, _, _, hu1, _, hc1_pow, _⟩ :=
    coprimeE_mul_eq_unit_mul_pow (by decide : 1 ≤ 4) hcop_c12 ⟨-1, by decide⟩ hodd_prod
  have hγ1_nz : γ1 ≠ 0 := fun h0 => hc1_odd ⟨0, by
    rw [hc1_pow, h0, pow_four, zero_mul, zero_mul, zero_mul, mul_zero, mul_zero]⟩
  let z := u1 * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))
  have hz_eq : α - 1 = z := by
    dsimp [z]; rw [hc1_eq, hc1_pow]; apply ext <;> simp <;> grind
  have hα_z : α = 1 + z := by
    apply ext
    · have := congrArg EInt.re hz_eq; simp at this ⊢; omega
    · have := congrArg EInt.im hz_eq; simp at this ⊢; omega
  have hna_sq : norm (1 + z) ≤ 6917 * 6917 := by
    rw [← hα_z]
    have : 6917 * 6917 = (47844889 : Int) := rfl
    omega
  have hNz_le : norm z ≤ 6918 * 6918 :=
    norm_le_succ_sq_of_shifted_unit ⟨1, by decide⟩ (by decide) hna_sq
  have hNz_val : norm z = ((4 : Int) ^ e1) * ((norm γ1) ^ (4 : Nat)) := by
    change norm (u1 * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat))) = ((4 : Int) ^ e1) * ((norm γ1) ^ (4 : Nat))
    rw [norm_mul, norm_mul, (isUnitE_iff_norm_eq_one u1).mp hu1, Int.one_mul, norm_pow, norm_pow]
    rfl
  have hng_ge1 : 1 ≤ norm γ1 := norm_pos hγ1_nz
  have hng4_ge1 : 1 ≤ (norm γ1) ^ (4 : Nat) := int_pow_ge_one hng_ge1 4
  have h4e1_ge1 : 1 ≤ (4 : Int) ^ e1 := int_pow_ge_one (by decide) e1
  have he1_lt13 : e1 < 13 := by
    by_contra hge
    obtain ⟨d, hd⟩ : ∃ d, e1 = 13 + d := ⟨e1 - 13, by omega⟩
    have h4e1_ge : (4 : Int) ^ (13 : Nat) ≤ (4 : Int) ^ e1 := by
      rw [hd, int_pow_add]
      have hd1 : 1 ≤ (4 : Int) ^ d := int_pow_ge_one (by decide) d
      have := Int.mul_le_mul_of_nonneg_left hd1 (by decide : 0 ≤ (4 : Int) ^ (13 : Nat))
      omega
    have hprod_ge := Int.mul_le_mul h4e1_ge hng4_ge1 (by decide) (by omega)
    have h4_13 : (4 : Int) ^ (13 : Nat) = 67108864 := by decide
    have h6918 : (6918 : Int) * 6918 = 47858724 := rfl
    omega
  have hng_le83 : norm γ1 ≤ 83 := by
    by_contra hgt
    have hge84 : (84 : Int) ≤ norm γ1 := by omega
    have hpow84 := int_pow_ge_of_ge (by decide) hge84 4
    have hprod_ge := Int.mul_le_mul h4e1_ge1 hpow84 (by decide) (by omega)
    have h84_4 : (84 : Int) ^ (4 : Nat) = 49787136 := by decide
    have h6918 : (6918 : Int) * 6918 = 47858724 := rfl
    omega
  have hα_def : α = (1 : EInt) + u1 * ((ofInt 2) ^ e1) * (γ1 ^ (4 : Nat)) := hα_z
  rw [hα_def] at hna_ge3 hna_le heq
  exact hBoxPos_spec u1 γ1 β e1 hu1 he1_lt13 hng_ge1 hng_le83 hβ hna_ge3 hna_le heq

theorem prop6_no_nonunit_4_4_pos (hATG : CoverXBoundSpec)
    (hBoxPos : checkBox_4_4_pos = true)
    {α β : EInt} (hα : α ≠ 0) (hβ : β ≠ 0)
    (huα : ¬IsUnitE α) (heq : α ^ (4 : Nat) + β ^ (4 : Nat) = 1) : False :=
  prop6_no_nonunit_4_4_pos_spec hATG (box_4_4_pos_of_cert hBoxPos) hα hβ huα heq

/-! ### Same-Negative-Sign `(4, 4)-` (`α⁴ + β⁴ + 1 = 0`) -/

private theorem mod4_pow4_classes_spec :
    allBelow 4 (fun a => allBelow 4 (fun b =>
      let r := modE 4 ((⟨(a : Int), (b : Int)⟩ : EInt) ^ (4 : Nat))
      if a % 2 == 0 && b % 2 == 0 then decide (r = ⟨0, 0⟩)
      else if a % 2 == 1 && b % 2 == 0 then decide (r = ⟨1, 0⟩)
      else if a % 2 == 0 && b % 2 == 1 then decide (r = ⟨0, 1⟩)
      else decide (r = ⟨3, 3⟩))) = true := by decide

private theorem mod4_sum_neg1_spec :
    allBelow 4 (fun a => allBelow 4 (fun b =>
      allBelow 4 (fun c => allBelow 4 (fun d =>
        decide (!(modE 4 ((⟨(a : Int), (b : Int)⟩ : EInt) ^ (4 : Nat) +
                          (⟨(c : Int), (d : Int)⟩ : EInt) ^ (4 : Nat) + 1) == 0) ||
                ((a % 2 == 0 && b % 2 == 1 && c % 2 == 1 && d % 2 == 1) ||
                 (c % 2 == 0 && d % 2 == 1 && a % 2 == 1 && b % 2 == 1))))))) = true := by
  decide

private theorem mod16_11_spec :
    allBelow 16 (fun c => allBelow 16 (fun d =>
      let m := modE 16 ((⟨(c : Int), (d : Int)⟩ : EInt) ^ (4 : Nat))
      decide (!(c % 2 == 1 && d % 2 == 1) ||
              (m == ⟨15, 15⟩ || m == ⟨7, 7⟩)))) = true := by
  decide

private theorem mod16_01_spec :
    allBelow 16 (fun a => allBelow 16 (fun b =>
      let m := modE 16 ((⟨(a : Int), (b : Int)⟩ : EInt) ^ (4 : Nat))
      decide (!(a % 2 == 0 && b % 2 == 1 && (m == ⟨0, 1⟩ || m == ⟨8, 9⟩)) ||
              (a % 4 == 0 && (b % 4 == 1 || b % 4 == 3))))) = true := by
  decide

private theorem mod3_not_rho_pow4_plus_one_spec :
    allBelow 3 (fun c => allBelow 3 (fun d =>
      let w := (⟨(c : Int), (d : Int)⟩ : EInt) ^ (4 : Nat) + 1
      decide ((w.re + w.im) % 3 ≠ 0))) = true := by
  decide

/-- Modular congruence sieve for `α⁴ + β⁴ + 1 = 0`:
    after possibly swapping `(α, β)` and replacing `α` by `-α`, we obtain `α', β'` with
    `α'⁴ + β'⁴ + 1 = 0`, `norm α' = norm α ∨ norm α' = norm β`, `¬IsUnitE α'`, `β' ≠ 0`,
    and `α'.re % 4 = 0 ∧ α'.im % 4 = 1 ∧ (α'.re + α'.im) % 3 ≠ 0`. -/
theorem mod16_mod3_sieve_4_4_neg {α β : EInt}
    (hβ : β ≠ 0) (huα : ¬IsUnitE α) (huβ : ¬IsUnitE β)
    (hsum : α ^ (4 : Nat) + β ^ (4 : Nat) + 1 = 0) :
    ∃ α' β' : EInt,
      (norm α' = norm α ∨ norm α' = norm β) ∧
      ¬IsUnitE α' ∧ β' ≠ 0 ∧
      α' ^ (4 : Nat) + β' ^ (4 : Nat) + 1 = 0 ∧
      α'.re % 4 = 0 ∧ α'.im % 4 = 1 ∧ (α'.re + α'.im) % 3 ≠ 0 := by
  -- Step 1: Mod-4 reduction shows WLOG `(α0.re % 2 = 0 ∧ α0.im % 2 = 1)` and `(β0.re % 2 = 1 ∧ β0.im % 2 = 1)`:
  have hstep1 : ∃ α0 β0 : EInt,
      (norm α0 = norm α ∨ norm α0 = norm β) ∧
      ¬IsUnitE α0 ∧ β0 ≠ 0 ∧
      α0 ^ (4 : Nat) + β0 ^ (4 : Nat) + 1 = 0 ∧
      α0.re % 2 = 0 ∧ α0.im % 2 = 1 ∧ β0.re % 2 = 1 ∧ β0.im % 2 = 1 := by
    have hα_nz : α ≠ 0 := fun h0 => by
      subst h0
      have : (0 : EInt) ^ (4 : Nat) = 0 := rfl
      rw [this, zero_add] at hsum
      obtain ⟨c3, d3, hc3, hd3, hm3⟩ := modE_coords_nat (M := 3) (by decide) β
      have hd_3 : ofInt 3 ∣ₑ (β ^ (4 : Nat) - (⟨(c3 : Int), (d3 : Int)⟩ : EInt) ^ (4 : Nat)) := by
        rw [show (⟨(c3 : Int), (d3 : Int)⟩ : EInt) = modE 3 β from hm3.symm]
        exact dvdE_sub_pow (modE_congr_self (.inr (.inl rfl)) β) 4
      rcases hd_3 with ⟨q3, hq3⟩
      have hre := congrArg EInt.re hq3; have him := congrArg EInt.im hq3
      have hsre := congrArg EInt.re hsum; have hsim := congrArg EInt.im hsum
      have hok3 := of_decide_eq_true (allBelow_sound (allBelow_sound mod3_not_rho_pow4_plus_one_spec c3 hc3) d3 hd3)
      simp at *; omega
    obtain ⟨a4, b4, ha4, hb4, hm_a4⟩ := modE_coords_nat (M := 4) (by decide) α
    obtain ⟨c4, d4, hc4, hd4, hm_b4⟩ := modE_coords_nat (M := 4) (by decide) β
    let za4 : EInt := ⟨(a4 : Int), (b4 : Int)⟩
    let zb4 : EInt := ⟨(c4 : Int), (d4 : Int)⟩
    have hd_a4 : ofInt 4 ∣ₑ (α ^ (4 : Nat) - za4 ^ (4 : Nat)) := by
      rw [show za4 = modE 4 α from hm_a4.symm]; exact dvdE_sub_pow (modE_congr_self (.inr (.inr (.inl rfl))) α) 4
    have hd_b4 : ofInt 4 ∣ₑ (β ^ (4 : Nat) - zb4 ^ (4 : Nat)) := by
      rw [show zb4 = modE 4 β from hm_b4.symm]; exact dvdE_sub_pow (modE_congr_self (.inr (.inr (.inl rfl))) β) 4
    have hd_sum4 : modE 4 (za4 ^ (4 : Nat) + zb4 ^ (4 : Nat) + 1) = 0 := by
      rw [← ofInt_dvd_iff_modE_zero (.inr (.inr (.inl rfl)))]
      rcases hd_a4 with ⟨qa, hqa⟩
      rcases hd_b4 with ⟨qb, hqb⟩
      refine ⟨-(qa + qb), ?_⟩
      apply ext
      · have r1 := congrArg EInt.re hqa; have r2 := congrArg EInt.re hqb; have r3 := congrArg EInt.re hsum
        simp at *; omega
      · have i1 := congrArg EInt.im hqa; have i2 := congrArg EInt.im hqb; have i3 := congrArg EInt.im hsum
        simp at *; omega
    have hok4 := of_decide_eq_true
      (allBelow_sound (allBelow_sound (allBelow_sound (allBelow_sound mod4_sum_neg1_spec a4 ha4) b4 hb4) c4 hc4) d4 hd4)
    have hcases4 : (a4 % 2 = 0 ∧ b4 % 2 = 1 ∧ c4 % 2 = 1 ∧ d4 % 2 = 1) ∨
                   (c4 % 2 = 0 ∧ d4 % 2 = 1 ∧ a4 % 2 = 1 ∧ b4 % 2 = 1) := by
      simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok4
      rcases hok4 with hnot | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · exact absurd hd_sum4 hnot
      · exact .inl ⟨h1, h2, h3, h4⟩
      · exact .inr ⟨h1, h2, h3, h4⟩
    have ha_mod2 : α.re % 2 = ((a4 % 2 : Nat) : Int) := by
      have := congrArg EInt.re hm_a4; simp [modE] at this; omega
    have hb_mod2 : α.im % 2 = ((b4 % 2 : Nat) : Int) := by
      have := congrArg EInt.im hm_a4; simp [modE] at this; omega
    have hc_mod2 : β.re % 2 = ((c4 % 2 : Nat) : Int) := by
      have := congrArg EInt.re hm_b4; simp [modE] at this; omega
    have hd_mod2 : β.im % 2 = ((d4 % 2 : Nat) : Int) := by
      have := congrArg EInt.im hm_b4; simp [modE] at this; omega
    rcases hcases4 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · refine ⟨α, β, .inl rfl, huα, hβ, hsum, ?_, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨β, α, .inr rfl, huβ, hα_nz, by rw [add_comm (β ^ (4 : Nat)) (α ^ (4 : Nat))]; exact hsum,
              ?_, ?_, ?_, ?_⟩ <;> omega
  rcases hstep1 with ⟨α0, β0, hnorm0, huα0, hβ0, hsum0, ha2, hb2, hc2, hd2⟩
  -- Step 2: Mod-16 pins `modE 16 (α0^4) ∈ {⟨0, 1⟩, ⟨8, 9⟩}`, hence `α0.re % 4 = 0 ∧ α0.im % 4 ∈ {1, 3}`:
  obtain ⟨c16, d16, hc16, hd16, hm_b16⟩ := modE_coords_nat (M := 16) (by decide) β0
  obtain ⟨a16, b16, ha16, hb16, hm_a16⟩ := modE_coords_nat (M := 16) (by decide) α0
  have hc16_2 : c16 % 2 = 1 := by
    have := congrArg EInt.re hm_b16; simp [modE] at this; omega
  have hd16_2 : d16 % 2 = 1 := by
    have := congrArg EInt.im hm_b16; simp [modE] at this; omega
  have ha16_2 : a16 % 2 = 0 := by
    have := congrArg EInt.re hm_a16; simp [modE] at this; omega
  have hb16_2 : b16 % 2 = 1 := by
    have := congrArg EInt.im hm_a16; simp [modE] at this; omega
  let zb16 : EInt := ⟨(c16 : Int), (d16 : Int)⟩
  let za16 : EInt := ⟨(a16 : Int), (b16 : Int)⟩
  have hd_b16 : ofInt 16 ∣ₑ (β0 ^ (4 : Nat) - zb16 ^ (4 : Nat)) := by
    rw [show zb16 = modE 16 β0 from hm_b16.symm]
    exact dvdE_sub_pow (modE_congr_self (.inr (.inr (.inr rfl))) β0) 4
  have hd_a16 : ofInt 16 ∣ₑ (α0 ^ (4 : Nat) - za16 ^ (4 : Nat)) := by
    rw [show za16 = modE 16 α0 from hm_a16.symm]
    exact dvdE_sub_pow (modE_congr_self (.inr (.inr (.inr rfl))) α0) 4
  have hzb16_cases : modE 16 (zb16 ^ (4 : Nat)) = ⟨15, 15⟩ ∨ modE 16 (zb16 ^ (4 : Nat)) = ⟨7, 7⟩ := by
    have hok := of_decide_eq_true (allBelow_sound (allBelow_sound mod16_11_spec c16 hc16) d16 hd16)
    have hb_cd : (c16 % 2 == 1 && d16 % 2 == 1) = true := by
      simp [hc16_2, hd16_2]
    rw [hb_cd] at hok
    simpa [Bool.or_eq_true, beq_iff_eq] using hok
  have hza16_cases : modE 16 (za16 ^ (4 : Nat)) = ⟨0, 1⟩ ∨ modE 16 (za16 ^ (4 : Nat)) = ⟨8, 9⟩ := by
    rcases hd_a16 with ⟨qa, hqa⟩
    rcases hd_b16 with ⟨qb, hqb⟩
    have ra := congrArg EInt.re hqa; have ia := congrArg EInt.im hqa
    have rb := congrArg EInt.re hqb; have ib := congrArg EInt.im hqb
    have rs := congrArg EInt.re hsum0; have is := congrArg EInt.im hsum0
    simp at ra ia rb ib rs is
    rcases hzb16_cases with hb15 | hb7
    · left
      have rzb := congrArg EInt.re hb15; have izb := congrArg EInt.im hb15
      simp [modE] at rzb izb
      unfold modE; apply ext <;> simp <;> omega
    · right
      have rzb := congrArg EInt.re hb7; have izb := congrArg EInt.im hb7
      simp [modE] at rzb izb
      unfold modE; apply ext <;> simp <;> omega
  have hab_mod4 : a16 % 4 = 0 ∧ (b16 % 4 = 1 ∨ b16 % 4 = 3) := by
    have hok := of_decide_eq_true (allBelow_sound (allBelow_sound mod16_01_spec a16 ha16) b16 hb16)
    have hb_za : (modE 16 (za16 ^ (4 : Nat)) == ⟨0, 1⟩ || modE 16 (za16 ^ (4 : Nat)) == ⟨8, 9⟩) = true := by
      rcases hza16_cases with h01 | h89
      · rw [h01]; decide
      · rw [h89]; decide
    have hb_lhs : (a16 % 2 == 0 && b16 % 2 == 1 &&
        (modE 16 (za16 ^ (4 : Nat)) == ⟨0, 1⟩ || modE 16 (za16 ^ (4 : Nat)) == ⟨8, 9⟩)) = true := by
      change (a16 % 2 == 0 && b16 % 2 == 1 &&
        (modE 16 (za16 ^ (4 : Nat)) == ⟨0, 1⟩ || modE 16 (za16 ^ (4 : Nat)) == ⟨8, 9⟩)) = true
      rw [hb_za]; simp [ha16_2, hb16_2]
    change (!(a16 % 2 == 0 && b16 % 2 == 1 &&
        (modE 16 (za16 ^ (4 : Nat)) == ⟨0, 1⟩ || modE 16 (za16 ^ (4 : Nat)) == ⟨8, 9⟩)) ||
        (a16 % 4 == 0 && (b16 % 4 == 1 || b16 % 4 == 3))) = true at hok
    rw [hb_lhs] at hok
    simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hok
  have hα0_re4 : α0.re % 4 = 0 := by
    have := congrArg EInt.re hm_a16; simp [modE] at this; omega
  have hα0_im4 : α0.im % 4 = 1 ∨ α0.im % 4 = 3 := by
    have := congrArg EInt.im hm_a16; simp [modE] at this; omega
  -- Choose α' = α0 if α0.im % 4 = 1 else -α0:
  let α' : EInt := if α0.im % 4 = 1 then α0 else -α0
  have hα'_props : norm α' = norm α0 ∧ ¬IsUnitE α' ∧ α' ^ (4 : Nat) = α0 ^ (4 : Nat) ∧
      α'.re % 4 = 0 ∧ α'.im % 4 = 1 := by
    rcases hα0_im4 with him1 | him3
    · have hα'_eq : α' = α0 := by dsimp [α']; simp only [him1, ↓reduceIte]
      rw [hα'_eq]
      exact ⟨rfl, huα0, rfl, hα0_re4, him1⟩
    · have hc : ¬(α0.im % 4 = 1) := by omega
      have hα'_eq : α' = -α0 := by dsimp [α']; simp only [hc, ↓reduceIte]
      rw [hα'_eq]
      have hnu_neg : ¬IsUnitE (-α0) := fun hu =>
        huα0 ((isUnitE_iff_norm_eq_one α0).mpr (by rw [← norm_neg]; exact (isUnitE_iff_norm_eq_one (-α0)).mp hu))
      have hpow4_neg : (-α0) ^ (4 : Nat) = α0 ^ (4 : Nat) := by
        rw [pow_four, pow_four]; apply ext <;> simp <;> grind
      refine ⟨norm_neg α0, hnu_neg, hpow4_neg, ?_, ?_⟩
      · simp; omega
      · simp; omega
  -- Step 3: Mod-3 check ensures `(α'.re + α'.im) % 3 ≠ 0`:
  have hnot_mod3 : (α'.re + α'.im) % 3 ≠ 0 := by
    intro h30
    have hrho_α' : rho ∣ₑ α' := (rho_dvd_iff α').mpr h30
    rcases hrho_α' with ⟨c_r, hc_r⟩
    have h3_dvd_α'4 : ofInt 3 ∣ₑ (α' ^ (4 : Nat)) := by
      rw [hc_r, mul_pow]
      have hrho4 : rho ^ (4 : Nat) = ofInt 3 * ofInt 3 := by decide
      rw [hrho4, mul_assoc]
      exact ⟨ofInt 3 * (c_r ^ (4 : Nat)), rfl⟩
    obtain ⟨c3, d3, hc3, hd3, hm_b3⟩ := modE_coords_nat (M := 3) (by decide) β0
    have hd_b3 : ofInt 3 ∣ₑ (β0 ^ (4 : Nat) - (⟨(c3 : Int), (d3 : Int)⟩ : EInt) ^ (4 : Nat)) := by
      rw [show (⟨(c3 : Int), (d3 : Int)⟩ : EInt) = modE 3 β0 from hm_b3.symm]
      exact dvdE_sub_pow (modE_congr_self (.inr (.inl rfl)) β0) 4
    rcases h3_dvd_α'4 with ⟨qa3, hqa3⟩
    rcases hd_b3 with ⟨qb3, hqb3⟩
    have hsum' : α' ^ (4 : Nat) + β0 ^ (4 : Nat) + 1 = 0 := by
      rw [hα'_props.2.2.1]; exact hsum0
    have hok3 := of_decide_eq_true (allBelow_sound (allBelow_sound mod3_not_rho_pow4_plus_one_spec c3 hc3) d3 hd3)
    have ra := congrArg EInt.re hqa3; have ia := congrArg EInt.im hqa3
    have rb := congrArg EInt.re hqb3; have ib := congrArg EInt.im hqb3
    have rs := congrArg EInt.re hsum'; have is := congrArg EInt.im hsum'
    simp at *; omega
  refine ⟨α', β0, ?_, hα'_props.2.1, hβ0, by rw [hα'_props.2.2.1]; exact hsum0,
          hα'_props.2.2.2.1, hα'_props.2.2.2.2, hnot_mod3⟩
  rw [hα'_props.1]; exact hnorm0

/-- Finite ATG box certificate for `(4, 4)-` (`α⁴ + β⁴ + 1 = 0`, `7,231,170` non-unit points).
    Iterates `k_b ∈ [-1997..1996]` (`b = 4*k_b + 1 ∈ [-7987..7985]`) and
    `k_a ∈ [-1997..1997]` (`a = 4*k_a ∈ [-7988..7988]`), covering `|a|, |b| ≤ 7986`. -/
def checkBox_4_4_neg : Bool :=
  forAllInt (-1997) 1996 fun kb =>
    let b := 4 * kb + 1
    forAllInt (-1997) 1997 fun ka =>
      let a := 4 * ka
      if (a + b) % 3 == 0 then true
      else
        let na := a * a - a * b + b * b
        if na < 3 || na > 47841287 then true
        else
          let α : EInt := ⟨a, b⟩
          let w : EInt := -1 - fastPow4E α
          fastNotFourthPowNat (norm w).toNat

theorem box_4_4_neg_of_cert (hBoxNeg : checkBox_4_4_neg = true) :
    ∀ (α' β' : EInt),
      3 ≤ norm α' → norm α' ≤ 47841287 → β' ≠ 0 →
      (4 : Int) ∣ α'.re → (4 : Int) ∣ (α'.im - 1) → ¬((3 : Int) ∣ (α'.re + α'.im)) →
      α' ^ (4 : Nat) + β' ^ (4 : Nat) + 1 ≠ 0 := by
  intro α' β' hna'_ge3 hna'_le _hβ' ⟨ka0, hka0⟩ ⟨kb0, hkb0⟩ hnot3_dvd hsum'
  have hre4 : α'.re % 4 = 0 := by omega
  have him4 : α'.im % 4 = 1 := by omega
  have hnot3 : (α'.re + α'.im) % 3 ≠ 0 := fun h0 =>
    hnot3_dvd ⟨(α'.re + α'.im) / 3, by omega⟩
  have hbox := lattice_box_of_norm_le hna'_le (bMax := 7986) (by decide)
  let ka := α'.re / 4
  let kb := (α'.im - 1) / 4
  have ha_eq : α'.re = 4 * ka := by dsimp [ka]; omega
  have hb_eq : α'.im = 4 * kb + 1 := by dsimp [kb]; omega
  have hka_bounds : -1997 ≤ ka ∧ ka ≤ 1997 := by omega
  have hkb_bounds : -1997 ≤ kb ∧ kb ≤ 1996 := by omega
  have h1 := forAllInt_sound hBoxNeg hkb_bounds.1 hkb_bounds.2
  have h2 := forAllInt_sound h1 hka_bounds.1 hka_bounds.2
  dsimp only at h2
  rw [← ha_eq, ← hb_eq] at h2
  have hmod3_false : ((α'.re + α'.im) % 3 == 0) = false := beq_false_of_ne hnot3
  rw [hmod3_false] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hna_eq : α'.re * α'.re - α'.re * α'.im + α'.im * α'.im = norm α' := rfl
  have hcond_false : (decide (norm α' < 3) || decide (norm α' > 47841287)) = false := by
    cases c1 : decide (norm α' < 3) with
    | true => exfalso; have := of_decide_eq_true c1; omega
    | false =>
      cases c2 : decide (norm α' > 47841287) with
      | true => exfalso; have := of_decide_eq_true c2; omega
      | false => rfl
  rw [hna_eq, hcond_false] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hα'_eta : (⟨α'.re, α'.im⟩ : EInt) = α' := by apply ext <;> rfl
  rw [hα'_eta, fastPow4E_eq] at h2
  have hw_eq : -1 - α' ^ (4 : Nat) = ofInt 1 * (β' ^ (4 : Nat)) := by
    rw [show ofInt 1 = (1 : EInt) from rfl, one_mul]
    apply ext
    · have := congrArg EInt.re hsum'; simp at this ⊢; omega
    · have := congrArg EInt.im hsum'; simp at this ⊢; omega
  exact eint_ne_signed_pow_of_norm_reject (fastNotFourthPowNat_sound h2)
    1 β' (.inl rfl) hw_eq

/-- No non-unit solutions to `-α⁴ - β⁴ = 1` (`α⁴ + β⁴ + 1 = 0`) under `CoverXBoundSpec` and `box_4_4_neg`. -/
theorem prop6_no_nonunit_4_4_neg_spec (hATG : CoverXBoundSpec)
    (hBoxNeg_spec : ∀ (α β : EInt),
      3 ≤ norm α → norm α ≤ 47841287 → β ≠ 0 →
      (4 : Int) ∣ α.re → (4 : Int) ∣ (α.im - 1) → ¬((3 : Int) ∣ (α.re + α.im)) →
      α ^ (4 : Nat) + β ^ (4 : Nat) + 1 ≠ 0)
    {α β : EInt} (hα : α ≠ 0) (hβ : β ≠ 0)
    (huα : ¬IsUnitE α)
    (heq : ofInt (-1) * (α ^ (4 : Nat)) + ofInt (-1) * (β ^ (4 : Nat)) = 1) : False := by
  have huβ : ¬IsUnitE β := fun hb =>
    huα ((lemma1_unit_isolation (by decide) (by decide) (.inr rfl) (.inr rfl) hα hβ heq).1.mpr hb)
  have hb_atg := catalan_atg_norm_bound_102 hATG (by decide) (by decide)
    (.inr rfl) (.inr rfl) hα hβ heq
  have hsum : α ^ (4 : Nat) + β ^ (4 : Nat) + 1 = 0 := by
    apply ext
    · have := congrArg EInt.re heq; simp at this ⊢; omega
    · have := congrArg EInt.im heq; simp at this ⊢; omega
  obtain ⟨α', β', hnorm_or, huα', hβ', hsum', hre4, him4, hnot3⟩ :=
    mod16_mod3_sieve_4_4_neg hβ huα huβ hsum
  have hα'_nz : α' ≠ 0 := fun h0 => by
    subst h0
    have : (0 : EInt).im % 4 = 0 := rfl
    omega
  have hna'_102 : (norm α') ^ (4 : Nat) < (2 : Int) ^ (102 : Nat) := by
    rcases hnorm_or with h1 | h2
    · rw [h1]; exact hb_atg.1
    · rw [h2]; exact hb_atg.2
  have hna'_ge3 : 3 ≤ norm α' := norm_ge_three_of_nonunit hα'_nz huα'
  have hna'_le : norm α' ≤ 47841287 := by
    by_contra hgt
    have hge : (47841288 : Int) ≤ norm α' := by omega
    have hpow := int_pow_ge_of_ge (by decide) hge 4
    have hbig : (2 : Int) ^ (102 : Nat) ≤ (47841288 : Int) ^ (4 : Nat) := by decide
    omega
  exact hBoxNeg_spec α' β' hna'_ge3 hna'_le hβ'
    ⟨α'.re / 4, by omega⟩ ⟨(α'.im - 1) / 4, by omega⟩
    (fun ⟨c, hc⟩ => by omega) hsum'

theorem prop6_no_nonunit_4_4_neg (hATG : CoverXBoundSpec)
    (hBoxNeg : checkBox_4_4_neg = true)
    {α β : EInt} (hα : α ≠ 0) (hβ : β ≠ 0)
    (huα : ¬IsUnitE α)
    (heq : ofInt (-1) * (α ^ (4 : Nat)) + ofInt (-1) * (β ^ (4 : Nat)) = 1) : False :=
  prop6_no_nonunit_4_4_neg_spec hATG (box_4_4_neg_of_cert hBoxNeg) hα hβ huα heq

theorem prop6_no_nonunit_4_4_spec (hATG : CoverXBoundSpec)
    (hSpec : FiniteATGSearchSpec)
    {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (huα : ¬IsUnitE α)
    (heq : ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ (4 : Nat)) = 1) : False := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
  · have hpos : α ^ (4 : Nat) + β ^ (4 : Nat) = 1 := by
      rw [show ofInt 1 = (1 : EInt) from rfl, one_mul, one_mul] at heq
      exact heq
    exact prop6_no_nonunit_4_4_pos_spec hATG hSpec.box_4_4_pos hα hβ huα hpos
  · exact no_catalan_4_4_diff_signs (.inl rfl) (.inr rfl) rfl hα hβ heq
  · exact no_catalan_4_4_diff_signs (.inr rfl) (.inl rfl) rfl hα hβ heq
  · exact prop6_no_nonunit_4_4_neg_spec hATG hSpec.box_4_4_neg hα hβ huα heq

/-- Unified `(4, 4)` non-unit impossibility across all 4 sign combinations `(ε, δ) ∈ {±1}²`. -/
theorem prop6_no_nonunit_4_4 (hATG : CoverXBoundSpec)
    (hBoxPos : checkBox_4_4_pos = true) (hBoxNeg : checkBox_4_4_neg = true)
    {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (huα : ¬IsUnitE α)
    (heq : ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ (4 : Nat)) = 1) : False := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
  · have hpos : α ^ (4 : Nat) + β ^ (4 : Nat) = 1 := by
      rw [show ofInt 1 = (1 : EInt) from rfl, one_mul, one_mul] at heq
      exact heq
    exact prop6_no_nonunit_4_4_pos hATG hBoxPos hα hβ huα hpos
  · exact no_catalan_4_4_diff_signs (.inl rfl) (.inr rfl) rfl hα hβ heq
  · exact no_catalan_4_4_diff_signs (.inr rfl) (.inl rfl) rfl hα hβ heq
  · exact prop6_no_nonunit_4_4_neg hATG hBoxNeg hα hβ huα heq

/-! ## Section 6: Proposition 6 Part III — Higher Minimal Pairs `(4, p)` and `(q, p)` (`5 ≤ p, q ≤ 61`) -/

def primes5To61 : List Nat :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

/-- Exact `(p, maxN, bMax)` table for `(norm z)^p < 2^102` across all odd primes `5 ≤ p ≤ 61`. -/
def primeBoxTable : List (Nat × Int × Nat) :=
  [(5, 1383604, 1358), (7, 24346, 180), (11, 618, 28), (13, 230, 17),
   (17, 63, 9), (19, 41, 7), (23, 21, 5), (29, 11, 3), (31, 9, 3),
   (37, 6, 2), (41, 5, 2), (43, 5, 2), (47, 4, 2), (53, 3, 2),
   (59, 3, 2), (61, 3, 2)]

private theorem primes_up_to_64_sieve :
    allBelow 65 (fun p =>
      decide (p < 5 ∨ p % 2 = 0 ∨ p % 3 = 0 ∨ p % 5 = 0 ∨ p % 7 = 0 ∨ p ∈ primes5To61)) = true := by
  decide

private theorem primeBoxTable_bounds_spec :
    primeBoxTable.all (fun row =>
      let (p, maxN, bMax) := row
      decide (p < 256 ∧ 0 ≤ maxN ∧
              (2 : Int) ^ (102 : Nat) ≤ (maxN + 1) ^ p ∧
              4 * maxN < 3 * (((bMax : Int) + 1) * ((bMax : Int) + 1)))) = true := by
  decide

private theorem primes5To61_in_table_spec :
    primes5To61.all (fun p =>
      primeBoxTable.any (fun row => row.1 == p)) = true := by
  decide

theorem odd_prime_in_primes5To61_of_pow_lt_102 {p : Nat} {N : Int}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hN3 : 3 ≤ N)
    (hlt : N ^ p < (2 : Int) ^ (102 : Nat)) :
    p ∈ primes5To61 := by
  have hp_le64 : p < 65 := by
    by_contra hge65
    obtain ⟨d, hd⟩ : ∃ d, p = 65 + d := ⟨p - 65, by omega⟩
    have h3p : (3 : Int) ^ p ≤ N ^ p := int_pow_ge_of_ge (by decide) hN3 p
    have h3_65 : (3 : Int) ^ (65 : Nat) ≤ (3 : Int) ^ p := by
      rw [hd, int_pow_add]
      have hd1 : 1 ≤ (3 : Int) ^ d := int_pow_ge_one (by decide) d
      have := Int.mul_le_mul_of_nonneg_left hd1 (by decide : 0 ≤ (3 : Int) ^ (65 : Nat))
      omega
    have hbig : (2 : Int) ^ (102 : Nat) ≤ (3 : Int) ^ (65 : Nat) := by decide
    omega
  have hsieve := of_decide_eq_true (allBelow_sound primes_up_to_64_sieve p hp_le64)
  rcases hsieve with hlt5 | h2 | h3 | h5d | h7d | hmem
  · omega
  · exfalso; rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
  · exfalso; rcases hp.2 3 ⟨p / 3, by omega⟩ with h | h <;> omega
  · rcases hp.2 5 ⟨p / 5, by omega⟩ with h | h
    · omega
    · subst h; decide
  · rcases hp.2 7 ⟨p / 7, by omega⟩ with h | h
    · omega
    · subst h; decide
  · exact hmem

private theorem list_any_exists {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.any p = true → ∃ x : α, x ∈ xs ∧ p x = true
  | [], h => by simp [List.any] at h
  | y :: ys, h => by
    cases hpy : p y with
    | true => exact ⟨y, .head _, hpy⟩
    | false =>
      have htail : ys.any p = true := by simpa [List.any, hpy] using h
      obtain ⟨x, hx, hpx⟩ := list_any_exists htail
      exact ⟨x, .tail _ hx, hpx⟩

theorem lookup_primeBoxTable {p : Nat} {N : Int}
    (hmem : p ∈ primes5To61) (hpow : N ^ p < (2 : Int) ^ (102 : Nat)) :
    ∃ (maxN : Int) (bMax : Nat),
      (p, maxN, bMax) ∈ primeBoxTable ∧ p < 256 ∧ N ≤ maxN ∧
      4 * maxN < 3 * (((bMax : Int) + 1) * ((bMax : Int) + 1)) := by
  have hany := list_all_mem primes5To61_in_table_spec hmem
  obtain ⟨⟨p0, maxN, bMax⟩, hrow_mem, hp_eq⟩ := list_any_exists hany
  have hp0 : p0 = p := beq_iff_eq.mp hp_eq
  rw [hp0] at hrow_mem
  have hspec := of_decide_eq_true (list_all_mem (x := (p, maxN, bMax)) primeBoxTable_bounds_spec hrow_mem)
  have hN_le : N ≤ maxN := by
    by_contra hgt
    have hge : maxN + 1 ≤ N := by omega
    have hpow_ge := int_pow_ge_of_ge (by omega : 0 ≤ maxN + 1) hge p
    omega
  exact ⟨maxN, bMax, hrow_mem, hspec.1, hN_le, hspec.2.2.2⟩

/-- Half-lattice normalization for odd exponents `p`:
    replaces `z ≠ 0` by `z' ∈ {z, -z}` with `0 ≤ z'.im` and (`z'.im = 0 → 1 ≤ z'.re`),
    preserving `norm z'` and flipping `z' ^ p ∈ {z ^ p, -(z ^ p)}`. -/
theorem half_lattice_odd_pow {z : EInt} {p : Nat} (hz : z ≠ 0) (hp_odd : p % 2 = 1) :
    ∃ z' : EInt,
      norm z' = norm z ∧
      0 ≤ z'.im ∧ (z'.im = 0 → 1 ≤ z'.re) ∧
      (z' ^ p = z ^ p ∨ z' ^ p = -(z ^ p)) := by
  have hneg_odd : (-z) ^ p = -(z ^ p) := by
    have hm1 : -z = ofInt (-1) * z := by apply ext <;> simp
    rw [hm1, mul_pow, sign_odd_pow_int (.inr rfl) hp_odd]
    apply ext <;> simp
  by_cases hpos : 0 < z.im ∨ (z.im = 0 ∧ 1 ≤ z.re)
  · refine ⟨z, rfl, ?_, ?_, .inl rfl⟩
    · rcases hpos with h1 | ⟨h2, _⟩ <;> omega
    · intro him0; rcases hpos with h1 | ⟨_, h2⟩ <;> omega
  · refine ⟨-z, norm_neg z, ?_, ?_, .inr hneg_odd⟩
    · by_cases him0 : z.im = 0
      · simp [him0]
      · have : z.im < 0 := by omega
        simp; omega
    · intro him0
      have hz_im0 : z.im = 0 := by simp at him0; omega
      have hz_re_ne0 : z.re ≠ 0 := fun hr0 => hz (by apply ext <;> simp [hr0, hz_im0])
      have : z.re ≤ -1 := by omega
      simp; omega

/-- Finite ATG box certificate for `(4, p)` (`p ∈ primes5To61`, `2,555,622` half-lattice points). -/
def checkBox_4_p : Bool :=
  primeBoxTable.all fun row =>
    let (p, maxN, bMax) := row
    let bMaxI : Int := (bMax : Int)
    forAllInt 0 bMaxI fun b =>
      let aLo : Int := if b == 0 then 1 else -bMaxI
      forAllInt aLo bMaxI fun a =>
        let nb := a * a - a * b + b * b
        if nb < 3 || nb > maxN then true
        else
          let bp := fastPowE ⟨a, b⟩ p
          let wPlus : EInt := 1 + bp
          let wMinus : EInt := 1 - bp
          fastNotFourthPowNat (norm wPlus).toNat &&
          fastNotFourthPowNat (norm wMinus).toNat

private theorem primes5To61_le61_spec :
    primes5To61.all (fun p => decide (p ≤ 61)) = true := by decide

private theorem prime_in_primes5To61_of_le61 {p : Nat}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hle : p ≤ 61) : p ∈ primes5To61 := by
  have hsieve := of_decide_eq_true (allBelow_sound primes_up_to_64_sieve p (by omega))
  rcases hsieve with hlt5 | h2 | h3 | h5d | h7d | hmem
  · omega
  · exfalso; rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
  · exfalso; rcases hp.2 3 ⟨p / 3, by omega⟩ with h | h <;> omega
  · rcases hp.2 5 ⟨p / 5, by omega⟩ with h | h
    · omega
    · subst h; decide
  · rcases hp.2 7 ⟨p / 7, by omega⟩ with h | h
    · omega
    · subst h; decide
  · exact hmem

theorem box_4_p_of_cert (hBox4p : checkBox_4_p = true) :
    ∀ (p : Nat) (ε δ : Int) (α β' : EInt),
      IsNatPrime p → 5 ≤ p → p ≤ 61 → IsSign ε → IsSign δ →
      α ≠ 0 → 3 ≤ norm β' → (norm β') ^ p < (2 : Int) ^ (102 : Nat) →
      0 ≤ β'.im → (β'.im = 0 → 1 ≤ β'.re) →
      ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β' ^ p) ≠ 1 := by
  intro p ε δ α β' hp h5 hle61 hε hδ _hα hnb'_ge3 hnb_102 him_nn him0_re heq
  have hp_mem : p ∈ primes5To61 := prime_in_primes5To61_of_le61 hp h5 hle61
  obtain ⟨maxN, bMax, hrow_mem, hp_lt256, hnb'_le, hb_bound⟩ := lookup_primeBoxTable hp_mem hnb_102
  have hbox := lattice_box_of_norm_le hnb'_le hb_bound
  have h1 := list_all_mem (x := (p, maxN, bMax)) hBox4p hrow_mem
  have h_im := forAllInt_sound h1 him_nn hbox.2.2.2
  have haLo_le : (if (β'.im == 0) = true then (1 : Int) else -(bMax : Int)) ≤ β'.re := by
    by_cases him0 : β'.im = 0
    · have hb0 : (β'.im == 0) = true := beq_iff_eq.mpr him0
      rw [hb0]; simp only [↓reduceIte]
      exact him0_re him0
    · have hb0 : (β'.im == 0) = false := beq_false_of_ne him0
      rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hbox.1
  have h_re := forAllInt_sound h_im haLo_le hbox.2.1
  dsimp only at h_re
  have hnb'_def : β'.re * β'.re - β'.re * β'.im + β'.im * β'.im = norm β' := rfl
  have hcond_false : (decide (norm β' < 3) || decide (norm β' > maxN)) = false := by
    cases c1 : decide (norm β' < 3) with
    | true => exfalso; have := of_decide_eq_true c1; omega
    | false =>
      cases c2 : decide (norm β' > maxN) with
      | true => exfalso; have := of_decide_eq_true c2; omega
      | false => rfl
  rw [hnb'_def, hcond_false] at h_re
  simp only [Bool.false_eq_true, ↓reduceIte] at h_re
  have hβ'_eta : (⟨β'.re, β'.im⟩ : EInt) = β' := by apply ext <;> rfl
  rw [hβ'_eta, fastPowE_eq hp_lt256] at h_re
  have hboth : fastNotFourthPowNat (norm (1 + β' ^ p)).toNat = true ∧
               fastNotFourthPowNat (norm (1 - β' ^ p)).toNat = true := by
    simpa [Bool.and_eq_true] using h_re
  have hw_cases : ofInt ε * (α ^ (4 : Nat)) = 1 + β' ^ p ∨
                  ofInt ε * (α ^ (4 : Nat)) = 1 - β' ^ p := by
    rcases hδ with rfl | rfl
    · right
      apply ext
      · have r1 := congrArg EInt.re heq; simp at *; omega
      · have i1 := congrArg EInt.im heq; simp at *; omega
    · left
      apply ext
      · have r1 := congrArg EInt.re heq; simp at *; omega
      · have i1 := congrArg EInt.im heq; simp at *; omega
  rcases hw_cases with hw_p | hw_m
  · exact eint_ne_signed_pow_of_norm_reject (fastNotFourthPowNat_sound hboth.1) ε α hε hw_p.symm
  · exact eint_ne_signed_pow_of_norm_reject (fastNotFourthPowNat_sound hboth.2) ε α hε hw_m.symm

/-- No non-unit solutions to `ε α⁴ + δ β^p = 1` (`p ≥ 5` odd prime) under `CoverXBoundSpec` and `box_4_p`. -/
theorem prop6_no_nonunit_4_p_spec (hATG : CoverXBoundSpec)
    (hBox4p_spec : ∀ (p : Nat) (ε δ : Int) (α β : EInt),
      IsNatPrime p → 5 ≤ p → p ≤ 61 → IsSign ε → IsSign δ →
      α ≠ 0 → 3 ≤ norm β → (norm β) ^ p < (2 : Int) ^ (102 : Nat) →
      0 ≤ β.im → (β.im = 0 → 1 ≤ β.re) →
      ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ p) ≠ 1)
    {p : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (huα : ¬IsUnitE α)
    (heq : ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ p) = 1) : False := by
  have ⟨hp_odd, _⟩ := prime_ge_five_odd_and_not3 hp h5
  have huβ : ¬IsUnitE β := fun hb =>
    huα ((lemma1_unit_isolation (by decide) (by omega) hε hδ hα hβ heq).1.mpr hb)
  have hnb_ge3 : 3 ≤ norm β := norm_ge_three_of_nonunit hβ huβ
  have hnb_102 := (catalan_atg_norm_bound_102 hATG (by decide) (by omega) hε hδ hα hβ heq).2
  have hp_mem : p ∈ primes5To61 := odd_prime_in_primes5To61_of_pow_lt_102 hp h5 hnb_ge3 hnb_102
  have hp_le61 : p ≤ 61 := of_decide_eq_true (list_all_mem (x := p) primes5To61_le61_spec hp_mem)
  obtain ⟨β', hnb'_eq, him_nn, him0_re, hpow_pm⟩ := half_lattice_odd_pow hβ hp_odd
  have hnb'_ge3 : 3 ≤ norm β' := by rw [hnb'_eq]; exact hnb_ge3
  have hnb'_102 : (norm β') ^ p < (2 : Int) ^ (102 : Nat) := by rw [hnb'_eq]; exact hnb_102
  rcases hpow_pm with hp_pos | hp_neg
  · have heq' : ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β' ^ p) = 1 := by
      rw [hp_pos]; exact heq
    exact hBox4p_spec p ε δ α β' hp h5 hp_le61 hε hδ hα hnb'_ge3 hnb'_102 him_nn him0_re heq'
  · have heq' : ofInt ε * (α ^ (4 : Nat)) + ofInt (-δ) * (β' ^ p) = 1 := by
      rw [hp_neg]
      apply ext
      · have := congrArg EInt.re heq; simp at this ⊢; grind
      · have := congrArg EInt.im heq; simp at this ⊢; grind
    exact hBox4p_spec p ε (-δ) α β' hp h5 hp_le61 hε (neg_isSign hδ) hα hnb'_ge3 hnb'_102 him_nn him0_re heq'

theorem prop6_no_nonunit_4_p (hATG : CoverXBoundSpec)
    (hBox4p : checkBox_4_p = true)
    {p : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (huα : ¬IsUnitE α)
    (heq : ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ p) = 1) : False :=
  prop6_no_nonunit_4_p_spec hATG (box_4_p_of_cert hBox4p) hp h5 hε hδ hα hβ huα heq

/-- Finite ATG box certificate for `(q, p)` with `5 ≤ p < q ≤ 61` (`45,984` half-lattice points for `7 ≤ q ≤ 61`). -/
def checkBox_q_p_lt : Bool :=
  primeBoxTable.all fun row =>
    let (q, maxN, bMax) := row
    if q < 7 then true
    else
      let bMaxI : Int := (bMax : Int)
      forAllInt 0 bMaxI fun b =>
        let aLo : Int := if b == 0 then 1 else -bMaxI
        forAllInt aLo bMaxI fun a =>
          let na := a * a - a * b + b * b
          if na < 3 || na > maxN then true
          else
            let aq := fastPowE ⟨a, b⟩ q
            let nPlus := (norm (1 + aq)).toNat
            let nMinus := (norm (1 - aq)).toNat
            primes5To61.all fun p =>
              if p ≥ q then true
              else notNatPowCert nPlus p && notNatPowCert nMinus p

theorem box_q_p_lt_of_cert (hBoxQP : checkBox_q_p_lt = true) :
    ∀ (p q : Nat) (ε δ : Int) (α' β : EInt),
      IsNatPrime p → IsNatPrime q → 5 ≤ p → p < q → q ≤ 61 →
      IsSign ε → IsSign δ →
      3 ≤ norm α' → (norm α') ^ q < (2 : Int) ^ (102 : Nat) →
      0 ≤ α'.im → (α'.im = 0 → 1 ≤ α'.re) → β ≠ 0 →
      ofInt ε * (α' ^ q) + ofInt δ * (β ^ p) ≠ 1 := by
  intro p q ε δ α' β hp hq h5p hpq hq61 hε hδ hna'_ge3 hb_atg_q him_nn him0_re _hβ heq
  have h5q : 5 ≤ q := by omega
  have hq_mem : q ∈ primes5To61 := prime_in_primes5To61_of_le61 hq h5q hq61
  have hp_mem : p ∈ primes5To61 := prime_in_primes5To61_of_le61 hp h5p (by omega)
  have hq_ge7 : 7 ≤ q := by
    have : q ≠ 5 := by omega
    have : q ≠ 6 := fun h6 => by subst h6; rcases hq.2 2 ⟨3, rfl⟩ with h | h <;> omega
    omega
  obtain ⟨maxNa, bMax, hrow_mem, hq_lt256, hna'_le, hb_bound⟩ := lookup_primeBoxTable hq_mem hb_atg_q
  have hbox := lattice_box_of_norm_le hna'_le hb_bound
  have h1 := list_all_mem (x := (q, maxNa, bMax)) hBoxQP hrow_mem
  have hnq7 : ¬(q < 7) := by omega
  simp only [hnq7, ↓reduceIte] at h1
  have h_im := forAllInt_sound h1 him_nn hbox.2.2.2
  have haLo_le : (if (α'.im == 0) = true then (1 : Int) else -(bMax : Int)) ≤ α'.re := by
    by_cases him0 : α'.im = 0
    · have hb0 : (α'.im == 0) = true := beq_iff_eq.mpr him0
      rw [hb0]; simp only [↓reduceIte]
      exact him0_re him0
    · have hb0 : (α'.im == 0) = false := beq_false_of_ne him0
      rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hbox.1
  have h_re := forAllInt_sound h_im haLo_le hbox.2.1
  have hna'_def : α'.re * α'.re - α'.re * α'.im + α'.im * α'.im = norm α' := rfl
  have hcond_false : (decide (norm α' < 3) || decide (norm α' > maxNa)) = false := by
    cases c1 : decide (norm α' < 3) with
    | true => exfalso; have := of_decide_eq_true c1; omega
    | false =>
      cases c2 : decide (norm α' > maxNa) with
      | true => exfalso; have := of_decide_eq_true c2; omega
      | false => rfl
  rw [hna'_def, hcond_false] at h_re
  simp only [Bool.false_eq_true, ↓reduceIte] at h_re
  have hα'_eta : (⟨α'.re, α'.im⟩ : EInt) = α' := by apply ext <;> rfl
  rw [hα'_eta, fastPowE_eq hq_lt256] at h_re
  have hp_check := list_all_mem h_re hp_mem
  have hnpge : ¬(p ≥ q) := by omega
  simp only [hnpge, ↓reduceIte] at hp_check
  have hboth : notNatPowCert (norm (1 + α' ^ q)).toNat p = true ∧
               notNatPowCert (norm (1 - α' ^ q)).toNat p = true := by
    simpa [Bool.and_eq_true] using hp_check
  have hw_cases : ofInt δ * (β ^ p) = 1 + α' ^ q ∨
                  ofInt δ * (β ^ p) = 1 - α' ^ q := by
    rcases hε with rfl | rfl
    · right
      apply ext
      · have r1 := congrArg EInt.re heq; simp at *; omega
      · have i1 := congrArg EInt.im heq; simp at *; omega
    · left
      apply ext
      · have r1 := congrArg EInt.re heq; simp at *; omega
      · have i1 := congrArg EInt.im heq; simp at *; omega
  rcases hw_cases with hw_p | hw_m
  · exact eint_ne_signed_pow_of_norm_reject (notNatPowCert_sound (by omega) hboth.1) δ β hδ hw_p.symm
  · exact eint_ne_signed_pow_of_norm_reject (notNatPowCert_sound (by omega) hboth.2) δ β hδ hw_m.symm

private theorem prop6_no_nonunit_q_p_lt_spec (hATG : CoverXBoundSpec)
    (hBoxQP_spec : ∀ (p q : Nat) (ε δ : Int) (α β : EInt),
      IsNatPrime p → IsNatPrime q → 5 ≤ p → p < q → q ≤ 61 →
      IsSign ε → IsSign δ →
      3 ≤ norm α → (norm α) ^ q < (2 : Int) ^ (102 : Nat) →
      0 ≤ α.im → (α.im = 0 → 1 ≤ α.re) → β ≠ 0 →
      ofInt ε * (α ^ q) + ofInt δ * (β ^ p) ≠ 1)
    {p q : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (hq : IsNatPrime q) (h5p : 5 ≤ p) (hpq : p < q)
    (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (huα : ¬IsUnitE α)
    (heq : ofInt ε * (α ^ q) + ofInt δ * (β ^ p) = 1) : False := by
  have h5q : 5 ≤ q := by omega
  have ⟨hq_odd, _⟩ := prime_ge_five_odd_and_not3 hq h5q
  have hna_ge3 : 3 ≤ norm α := norm_ge_three_of_nonunit hα huα
  have hb_atg := catalan_atg_norm_bound_102 hATG (by omega) (by omega) hε hδ hα hβ heq
  have hq_mem : q ∈ primes5To61 := odd_prime_in_primes5To61_of_pow_lt_102 hq h5q hna_ge3 hb_atg.1
  have hq_le61 : q ≤ 61 := of_decide_eq_true (list_all_mem (x := q) primes5To61_le61_spec hq_mem)
  obtain ⟨α', hna'_eq, him_nn, him0_re, hpow_pm⟩ := half_lattice_odd_pow hα hq_odd
  have hna'_ge3 : 3 ≤ norm α' := by rw [hna'_eq]; exact hna_ge3
  have hna'_102 : (norm α') ^ q < (2 : Int) ^ (102 : Nat) := by rw [hna'_eq]; exact hb_atg.1
  rcases hpow_pm with hp_pos | hp_neg
  · have heq' : ofInt ε * (α' ^ q) + ofInt δ * (β ^ p) = 1 := by
      rw [hp_pos]; exact heq
    exact hBoxQP_spec p q ε δ α' β hp hq h5p hpq hq_le61 hε hδ hna'_ge3 hna'_102 him_nn him0_re hβ heq'
  · have heq' : ofInt (-ε) * (α' ^ q) + ofInt δ * (β ^ p) = 1 := by
      rw [hp_neg]
      apply ext
      · have := congrArg EInt.re heq; simp at this ⊢; grind
      · have := congrArg EInt.im heq; simp at this ⊢; grind
    exact hBoxQP_spec p q (-ε) δ α' β hp hq h5p hpq hq_le61 (neg_isSign hε) hδ hna'_ge3 hna'_102 him_nn him0_re hβ heq'

private theorem prop6_no_nonunit_q_p_lt (hATG : CoverXBoundSpec)
    (hBoxQP : checkBox_q_p_lt = true)
    {p q : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (hq : IsNatPrime q) (h5p : 5 ≤ p) (hpq : p < q)
    (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (huα : ¬IsUnitE α)
    (heq : ofInt ε * (α ^ q) + ofInt δ * (β ^ p) = 1) : False :=
  prop6_no_nonunit_q_p_lt_spec hATG (box_q_p_lt_of_cert hBoxQP) hp hq h5p hpq hε hδ hα hβ huα heq

/-- Unified `(q, p)` (`p, q ≥ 5` odd primes, equal or distinct) non-unit impossibility:
    uses Proposition 4(1) unconditionally when `q = p`, and `checkBox_q_p_lt` when `q ≠ p`. -/
theorem prop6_no_nonunit_q_p (hATG : CoverXBoundSpec)
    (hBoxQP : checkBox_q_p_lt = true)
    {p q : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (hq : IsNatPrime q) (h5p : 5 ≤ p) (h5q : 5 ≤ q)
    (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (huα : ¬IsUnitE α)
    (heq : ofInt ε * (α ^ q) + ofInt δ * (β ^ p) = 1) : False := by
  by_cases hpq_eq : q = p
  · -- q = p: 100% Unconditional via Proposition 4(1)!
    subst hpq_eq
    have ⟨hq_odd, _⟩ := prime_ge_five_odd_and_not3 hq h5q
    let γ2 := ofInt ε * α
    let γ1 := ofInt (-δ) * β
    have hnegδ : IsSign (-δ) := neg_isSign hδ
    have hγ2_nz : γ2 ≠ 0 := by
      change ofInt ε * α ≠ 0; intro h0
      rcases mul_eq_zero h0 with h1 | h2
      · rcases hε with rfl | rfl <;> revert h1 <;> decide
      · exact hα h2
    have hγ1_nz : γ1 ≠ 0 := by
      change ofInt (-δ) * β ≠ 0; intro h0
      rcases mul_eq_zero h0 with h1 | h2
      · rcases hδ with rfl | rfl <;> revert h1 <;> decide
      · exact hβ h2
    have hdiff1 : γ2 ^ q - γ1 ^ q = 1 := by
      dsimp [γ2, γ1]
      rw [mul_pow, mul_pow, sign_odd_pow_int hε hq_odd, sign_odd_pow_int hnegδ hq_odd]
      apply ext
      · have := congrArg EInt.re heq; simp at this ⊢; grind
      · have := congrArg EInt.im heq; simp at this ⊢; grind
    have ⟨_, hu2⟩ := prop4_same_odd_prime_diff_one hq h5q hγ1_nz hγ2_nz hdiff1
    have hn2 : norm γ2 = 1 := (isUnitE_iff_norm_eq_one γ2).mp hu2
    dsimp [γ2] at hn2
    rw [norm_mul, (isUnitE_iff_norm_eq_one (ofInt ε)).mp (isUnitE_ofInt_sign hε), Int.one_mul] at hn2
    exact huα ((isUnitE_iff_norm_eq_one α).mpr hn2)
  · by_cases hlt : p < q
    · exact prop6_no_nonunit_q_p_lt hATG hBoxQP hp hq h5p hlt hε hδ hα hβ huα heq
    · have hgt : q < p := by omega
      have huβ : ¬IsUnitE β := fun hb =>
        huα ((lemma1_unit_isolation (by omega) (by omega) hε hδ hα hβ heq).1.mpr hb)
      have heq_swap : ofInt δ * (β ^ p) + ofInt ε * (α ^ q) = 1 := by
        rw [add_comm]; exact heq
      exact prop6_no_nonunit_q_p_lt hATG hBoxQP hq hp h5q hgt hδ hε hβ hα huβ heq_swap

/-! ## Section 7: Combined Finite ATG Box Certificate Bundle -/

def checkAllFiniteATGBoxes : Bool :=
  checkBox_2_5_k1 &&
  checkBox_4_4_pos &&
  checkBox_4_4_neg &&
  checkBox_4_p &&
  checkBox_q_p_lt

def FiniteATGSearchCert : Prop := checkAllFiniteATGBoxes = true

theorem unpack_finiteATGSearchCert (h : FiniteATGSearchCert) :
    checkBox_2_5_k1 = true ∧
    checkBox_4_4_pos = true ∧
    checkBox_4_4_neg = true ∧
    checkBox_4_p = true ∧
    checkBox_q_p_lt = true := by
  unfold FiniteATGSearchCert checkAllFiniteATGBoxes at h
  have h' : (((checkBox_2_5_k1 = true ∧ checkBox_4_4_pos = true) ∧ checkBox_4_4_neg = true) ∧
      checkBox_4_p = true) ∧ checkBox_q_p_lt = true := by
    simpa [Bool.and_eq_true] using h
  rcases h' with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

theorem prop6_no_nonunit_q_p_spec (hATG : CoverXBoundSpec)
    (hSpec : FiniteATGSearchSpec)
    {p q : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (hq : IsNatPrime q) (h5p : 5 ≤ p) (h5q : 5 ≤ q)
    (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (huα : ¬IsUnitE α)
    (heq : ofInt ε * (α ^ q) + ofInt δ * (β ^ p) = 1) : False := by
  by_cases hpq_eq : q = p
  · subst hpq_eq
    have ⟨hq_odd, _⟩ := prime_ge_five_odd_and_not3 hq h5q
    let γ2 := ofInt ε * α
    let γ1 := ofInt (-δ) * β
    have hnegδ : IsSign (-δ) := neg_isSign hδ
    have hγ2_nz : γ2 ≠ 0 := by
      change ofInt ε * α ≠ 0; intro h0
      rcases mul_eq_zero h0 with h1 | h2
      · rcases hε with rfl | rfl <;> revert h1 <;> decide
      · exact hα h2
    have hγ1_nz : γ1 ≠ 0 := by
      change ofInt (-δ) * β ≠ 0; intro h0
      rcases mul_eq_zero h0 with h1 | h2
      · rcases hδ with rfl | rfl <;> revert h1 <;> decide
      · exact hβ h2
    have hdiff1 : γ2 ^ q - γ1 ^ q = 1 := by
      dsimp [γ2, γ1]
      rw [mul_pow, mul_pow, sign_odd_pow_int hε hq_odd, sign_odd_pow_int hnegδ hq_odd]
      apply ext
      · have := congrArg EInt.re heq; simp at this ⊢; grind
      · have := congrArg EInt.im heq; simp at this ⊢; grind
    have ⟨_, hu2⟩ := prop4_same_odd_prime_diff_one hq h5q hγ1_nz hγ2_nz hdiff1
    have hn2 : norm γ2 = 1 := (isUnitE_iff_norm_eq_one γ2).mp hu2
    dsimp [γ2] at hn2
    rw [norm_mul, (isUnitE_iff_norm_eq_one (ofInt ε)).mp (isUnitE_ofInt_sign hε), Int.one_mul] at hn2
    exact huα ((isUnitE_iff_norm_eq_one α).mpr hn2)
  · by_cases hlt : p < q
    · exact prop6_no_nonunit_q_p_lt_spec hATG hSpec.box_q_p_lt hp hq h5p hlt hε hδ hα hβ huα heq
    · have hgt : q < p := by omega
      have huβ : ¬IsUnitE β := fun hb =>
        huα ((lemma1_unit_isolation (by omega) (by omega) hε hδ hα hβ heq).1.mpr hb)
      have heq_swap : ofInt δ * (β ^ p) + ofInt ε * (α ^ q) = 1 := by
        rw [add_comm]; exact heq
      exact prop6_no_nonunit_q_p_lt_spec hATG hSpec.box_q_p_lt hq hp h5q hgt hδ hε hβ hα huβ heq_swap

theorem finiteATGSearchSpec_of_cert (h : FiniteATGSearchCert) : FiniteATGSearchSpec := by
  have ⟨h1, h2, h3, h4, h5⟩ := unpack_finiteATGSearchCert h
  exact ⟨box_2_5_k1_of_cert h1, box_4_4_pos_of_cert h2, box_4_4_neg_of_cert h3,
         box_4_p_of_cert h4, box_q_p_lt_of_cert h5⟩

end EisensteinCatalan
