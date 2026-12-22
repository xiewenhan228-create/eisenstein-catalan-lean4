module

/-
  EisensteinCatalan/EllipticIsogeny.lean
  Proposition 3 (100% Unconditional, Zero Custom Axioms, Zero Sorry):
  - Complete elementary infinite descent in `Nat` and `Z[ζ₃]` for:
    (a) Twisted quartic `r⁴ + 36 s⁴ = m²` (`r, s ≥ 1` has no solutions);
    (b) Euler's curves `E_σ(ℚ): V² = U³ + σ Z⁶` (`Z ≥ 1`, `σ ∈ {+1, -1}`) via
        the 2-isogeny quartic pair `A⁴ - 3σ A²B² + 3B⁴ = C²` ↔ `s⁴ + 6σ s²r² - 3r⁴ = M²`;
    (c) Twisted curves `E_σ^(-3)(ℚ): -3 W² = U³ + σ Z⁶` via explicit polynomial 3-isogeny;
    (d) Proposition 3(1): Complete classification of `Y² = X³ + σ` in `Z[ζ₃]`,
        and hence of `ε α² + δ β³ = 1` and `ε α⁴ + δ β³ = 1` in `Z[ζ₃] \ {0}`;
    (e) Proposition 3(2): Complete proof that `α² + β⁴ = 1` has NO nonzero
        solutions in `Z[ζ₃] \ {0}`.
-/

public import EisensteinCatalan.PrimeExponents

@[expose] public section

set_option linter.unusedSimpArgs false

namespace EisensteinCatalan

open EInt IntUFD

/-! ## Section 1: Elementary Modular & Divisibility Helpers in `Nat` and `Int` -/

private theorem nat_cast_add (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := rfl
private theorem nat_cast_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := rfl

private theorem nat_cast_pow (a : Nat) : ∀ k : Nat, ((a ^ k : Nat) : Int) = (a : Int) ^ k
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, nat_cast_mul, Int.pow_succ, nat_cast_pow a k]

private theorem int_natAbs_sq (x : Int) : (x.natAbs : Int) * (x.natAbs : Int) = x * x := by
  by_cases hx : 0 ≤ x
  · rw [Int.ofNat_natAbs_of_nonneg hx]
  · have h := Int.ofNat_natAbs_of_nonpos (by omega : x ≤ 0)
    rw [h]; grind

private theorem int_nz_sq_ge_one {x : Int} (hx : x ≠ 0) : 1 ≤ x * x := by
  by_cases hp : 1 ≤ x
  · exact int_sq_ge_of_ge (by decide) hp
  · exact int_sq_ge_of_le_neg (a := 1) (by decide) (by omega)

private theorem int_dvd_iff_natAbs {p : Nat} {x : Int} :
    ((p : Int) ∣ x) ↔ (p ∣ x.natAbs) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    have habs := congrArg Int.natAbs hq
    rw [Int.natAbs_mul] at habs
    have hp_abs : ((p : Int)).natAbs = p := rfl
    rw [hp_abs] at habs
    exact habs
  · rintro ⟨k, hk⟩
    by_cases hx : 0 ≤ x
    · refine ⟨(k : Int), ?_⟩
      have h1 : (x.natAbs : Int) = x := Int.ofNat_natAbs_of_nonneg hx
      rw [← h1, hk, nat_cast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have h1 : (x.natAbs : Int) = -x := Int.ofNat_natAbs_of_nonpos (by omega)
      have h2 : ((p * k : Nat) : Int) = -x := by rw [← hk]; exact h1
      rw [nat_cast_mul] at h2
      grind

private theorem dvd_mul_left_nat (a b : Nat) : a ∣ a * b := ⟨b, rfl⟩
private theorem dvd_mul_right_nat (a b : Nat) : b ∣ a * b := ⟨a, Nat.mul_comm a b⟩

private theorem nat_dvd_of_dvd_add_left {p a b : Nat} (hpa : p ∣ a) (hpab : p ∣ a + b) :
    p ∣ b := by
  rcases hpa with ⟨ka, rfl⟩
  rcases hpab with ⟨kb, hkb⟩
  by_cases hp0 : p = 0
  · subst hp0; simp at hkb; subst hkb; exact ⟨0, rfl⟩
  · have hle : ka ≤ kb := by
      by_contra hgt
      have hlt : kb < ka := by omega
      have hm : p * kb < p * ka := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      omega
    refine ⟨kb - ka, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

private theorem nat_dvd_of_dvd_add_right {p a b : Nat} (hpb : p ∣ b) (hpab : p ∣ a + b) :
    p ∣ a :=
  nat_dvd_of_dvd_add_left hpb (by rw [Nat.add_comm]; exact hpab)

private theorem pos_of_mul_pos_left {a b : Nat} (h : 1 ≤ a * b) : 1 ≤ a := by
  by_cases ha : a = 0
  · rw [ha, Nat.zero_mul] at h; omega
  · omega

private theorem pos_of_mul_pos_right {a b : Nat} (h : 1 ≤ a * b) : 1 ≤ b := by
  by_cases hb : b = 0
  · rw [hb, Nat.mul_zero] at h; omega
  · omega

private theorem pos_of_pow_pos {a k : Nat} (hk : 1 ≤ k) (h : 1 ≤ a ^ k) : 1 ≤ a := by
  by_cases ha : a = 0
  · rw [ha, Nat.zero_pow (by omega)] at h; omega
  · omega

private theorem pos_of_dvd_pos {d n : Nat} (hn : 1 ≤ n) (hd : d ∣ n) : 1 ≤ d := by
  rcases hd with ⟨k, rfl⟩
  exact pos_of_mul_pos_left hn

private theorem nat_mod_zero_of_dvd {m n : Nat} (h : m ∣ n) : n % m = 0 := by
  rcases h with ⟨k, rfl⟩
  exact Nat.mul_mod_right m k

private theorem nat_eq_of_pow_eq {a b k : Nat} (hk : 1 ≤ k) (heq : a ^ k = b ^ k) : a = b := by
  by_contra hne
  by_cases hlt : a < b
  · have h1 : a + 1 ≤ b := by omega
    have h2 : (a + 1) ^ k ≤ b ^ k := Nat.pow_le_pow_left h1 k
    have h3 : a ^ k < (a + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  · have h1 : b + 1 ≤ a := by omega
    have h2 : (b + 1) ^ k ≤ a ^ k := Nat.pow_le_pow_left h1 k
    have h3 : b ^ k < (b + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    omega

private theorem nat_sq_mod3 (n : Nat) : (n * n) % 3 = 0 ∨ (n * n) % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hm := Nat.mul_mod n n 3
  rcases h with h1 | h1 | h1 <;> rw [h1] at hm <;> omega

private theorem nat_pow4_mod3 (n : Nat) : (n ^ 4) % 3 = 0 ∨ (n ^ 4) % 3 = 1 := by
  have h4 : n ^ 4 = (n * n) * (n * n) := by simp [Nat.pow_succ]; grind
  rw [h4]
  exact nat_sq_mod3 (n * n)

private theorem nat_sq_mod8 (n : Nat) :
    (n * n) % 8 = 0 ∨ (n * n) % 8 = 1 ∨ (n * n) % 8 = 4 := by
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
           n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  have hm := Nat.mul_mod n n 8
  rcases h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] at hm <;> omega

private theorem nat_odd_sq_mod8 {n : Nat} (h : n % 2 = 1) : (n * n) % 8 = 1 := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  have hm := Nat.mul_mod n n 8
  rcases h8 with h1 | h1 | h1 | h1 <;> rw [h1] at hm <;> omega

private theorem nat_odd_pow4_mod8 {n : Nat} (h : n % 2 = 1) : (n ^ 4) % 8 = 1 := by
  have h4 : n ^ 4 = (n * n) * (n * n) := by simp [Nat.pow_succ]; grind
  rw [h4]
  have hs := nat_odd_sq_mod8 h
  have hm := Nat.mul_mod (n * n) (n * n) 8
  rw [hs] at hm; omega

private theorem nat_even_pow4_mod8 {n : Nat} (h : n % 2 = 0) : (n ^ 4) % 8 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  have h4 : (2 * k) ^ 4 = 8 * (2 * (k ^ 4)) := by simp [Nat.pow_succ]; grind
  rw [h4]; omega

private theorem int_sq_mod8_ne_five (m : Int) : (m * m) % 8 ≠ 5 := by
  have h0 : 0 ≤ m % 8 ∧ m % 8 < 8 :=
    ⟨Int.emod_nonneg m (by decide), Int.emod_lt_of_pos m (by decide)⟩
  have hm := Int.mul_emod m m 8
  have hc : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
            m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
  rcases hc with h | h | h | h | h | h | h | h <;> rw [h] at hm <;> omega

private theorem int_sq_mod3_zero {m : Int} (h : (m * m) % 3 = 0) : m % 3 = 0 := by
  have h0 : 0 ≤ m % 3 ∧ m % 3 < 3 :=
    ⟨Int.emod_nonneg m (by decide), Int.emod_lt_of_pos m (by decide)⟩
  have hm := Int.mul_emod m m 3
  have hc : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hc with h1 | h1 | h1 <;> rw [h1] at hm <;> omega

private theorem nat_prime_two : IsNatPrime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hpos : 1 ≤ d := pos_of_dvd_pos (by decide) hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

private theorem nat_prime_three : IsNatPrime 3 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hpos : 1 ≤ d := pos_of_dvd_pos (by decide) hd
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  by_cases hd2 : d = 2
  · rw [hd2] at hd; rcases hd with ⟨k, hk⟩; omega
  · omega

private theorem nat_prime_dvd_sq {p w : Nat} (hp : IsNatPrime p) (h : p ∣ w * w) : p ∣ w := by
  rcases nat_prime_dvd_mul hp h with hw | hw <;> exact hw

private theorem dvd_three_of_sq_mod3_zero {a : Nat} (h : (a * a) % 3 = 0) : 3 ∣ a :=
  nat_prime_dvd_sq (w := a) nat_prime_three ⟨(a * a) / 3, by omega⟩

private theorem prime_eq_two_of_dvd_four {p : Nat} (hp : IsNatPrime p) (h : p ∣ 4) : p = 2 := by
  have h22 : (4 : Nat) = 2 * 2 := rfl
  rw [h22] at h
  have hp2 : p ∣ 2 := nat_prime_dvd_sq hp h
  rcases nat_prime_two.2 p hp2 with h1 | h2
  · have := hp.1; omega
  · exact h2

private theorem prime_eq_three_of_dvd_nine {p : Nat} (hp : IsNatPrime p) (h : p ∣ 9) : p = 3 := by
  have h33 : (9 : Nat) = 3 * 3 := rfl
  rw [h33] at h
  have hp3 : p ∣ 3 := nat_prime_dvd_sq hp h
  rcases nat_prime_three.2 p hp3 with h1 | h3
  · have := hp.1; omega
  · exact h3

private theorem nat_prime_dvd_pow {p a : Nat} (hp : IsNatPrime p) :
    ∀ k : Nat, p ∣ a ^ k → p ∣ a
  | 0, h => by
    exfalso
    rw [Nat.pow_zero] at h
    have hle := Nat.le_of_dvd (by decide) h
    have := hp.1; omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases nat_prime_dvd_mul hp h with hk | ha
    · exact nat_prime_dvd_pow hp k hk
    · exact ha

private theorem int_prime_dvd_sq {p : Nat} {y : Int}
    (hp : IsNatPrime p) (h : (p : Int) ∣ y * y) : (p : Int) ∣ y := by
  rw [int_dvd_iff_natAbs] at h ⊢
  rw [Int.natAbs_mul] at h
  exact nat_prime_dvd_sq hp h

private theorem int_prime_dvd_cube {p : Nat} {y : Int}
    (hp : IsNatPrime p) (h : (p : Int) ∣ y * y * y) : (p : Int) ∣ y := by
  rw [int_dvd_iff_natAbs] at h ⊢
  rw [Int.natAbs_mul, Int.natAbs_mul] at h
  have h3 : y.natAbs * y.natAbs * y.natAbs = y.natAbs ^ 3 := by simp [Nat.pow_succ]
  rw [h3] at h
  exact nat_prime_dvd_pow hp 3 h

private theorem nat_coprime_of_no_common_prime {a b : Nat}
    (h : ∀ p : Nat, IsNatPrime p → p ∣ a → p ∣ b → False) : Nat.Coprime a b := by
  unfold Nat.Coprime
  by_contra hne
  have hg_pos : 0 < Nat.gcd a b := by
    by_cases h0 : Nat.gcd a b = 0
    · have ha0 : a = 0 := by
        have := Nat.gcd_dvd_left a b; rw [h0] at this; rcases this with ⟨k, hk⟩; omega
      have hb0 : b = 0 := by
        have := Nat.gcd_dvd_right a b; rw [h0] at this; rcases this with ⟨k, hk⟩; omega
      exfalso
      exact h 2 nat_prime_two ⟨0, by omega⟩ ⟨0, by omega⟩
    · omega
  have hg2 : 2 ≤ Nat.gcd a b := by omega
  obtain ⟨p, hp, hpg⟩ := exists_nat_prime_dvd hg2
  exact h p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_left a b))
               (Nat.dvd_trans hpg (Nat.gcd_dvd_right a b))

private theorem nat_not_common_prime {a b p : Nat}
    (hcop : Nat.Coprime a b) (hp : IsNatPrime p) (ha : p ∣ a) (hb : p ∣ b) : False := by
  have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
  rw [hcop] at hg
  have := Nat.le_of_dvd (by decide) hg
  have := hp.1
  omega

/-- Bézout identity in `Int` from `Nat.Coprime`. -/
private theorem int_bezout_of_nat_coprime :
    ∀ b a : Nat, Nat.Coprime a b → ∃ u v : Int, u * (a : Int) + v * (b : Int) = 1 := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hcop
    by_cases hb0 : b = 0
    · rw [hb0] at hcop ⊢
      have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
      rw [ha1]
      exact ⟨1, 0, rfl⟩
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      have hcop' : Nat.Coprime b (a % b) := by
        unfold Nat.Coprime at hcop ⊢
        rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm b a]
        exact hcop
      obtain ⟨u1, v1, huv⟩ := ih (a % b) hlt b hcop'
      let q : Int := ((a / b : Nat) : Int)
      have hdiv : (a : Int) = (b : Int) * q + ((a % b : Nat) : Int) := by
        have hnat : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
        have hcast := congrArg (fun n : Nat => (n : Int)) hnat
        rw [nat_cast_add, nat_cast_mul] at hcast
        exact hcast
      refine ⟨v1, u1 - v1 * q, ?_⟩
      have hrem : (a : Int) - (b : Int) * q = ((a % b : Nat) : Int) := by omega
      have hrew : v1 * (a : Int) + (u1 - v1 * q) * (b : Int) =
          u1 * (b : Int) + v1 * ((a : Int) - (b : Int) * q) := by grind
      rw [hrew, hrem, huv]

private theorem nat_sq_dvd_of_pow4_dvd_sq :
    ∀ g m : Nat, 1 ≤ g → (g ^ 4) ∣ (m * m) → (g * g) ∣ m := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro m hg1 hdvd
    by_cases hg_eq1 : g = 1
    · rw [hg_eq1]; exact ⟨m, by omega⟩
    · obtain ⟨p, hp, g', rfl⟩ := exists_nat_prime_dvd (by omega : 2 ≤ g)
      have hp_pos : 2 ≤ p := hp.1
      have hg'_pos : 1 ≤ g' := pos_of_mul_pos_right hg1
      have hpp_pos : 0 < p * p := Nat.mul_pos (by omega) (by omega)
      have hp_dvd_mm : p ∣ m * m := by
        have hp_g4 : p ∣ (p * g') ^ 4 := ⟨g' * ((p * g') ^ 3), by simp [Nat.pow_succ]; grind⟩
        exact Nat.dvd_trans hp_g4 hdvd
      obtain ⟨m1, rfl⟩ := nat_prime_dvd_sq hp hp_dvd_mm
      rcases hdvd with ⟨k, hk⟩
      have hk1 : m1 * m1 = (p * p) * (g' ^ 4) * k := by
        apply Nat.eq_of_mul_eq_mul_left hpp_pos
        have hl : (p * p) * (m1 * m1) = (p * m1) * (p * m1) := by grind
        have hr : (p * p) * ((p * p) * (g' ^ 4) * k) = ((p * g') ^ 4) * k := by
          simp [Nat.pow_succ]; grind
        rw [hl, hr, hk]
      have hp_m1m1 : p ∣ m1 * m1 := ⟨p * (g' ^ 4) * k, by rw [hk1]; grind⟩
      obtain ⟨m2, rfl⟩ := nat_prime_dvd_sq hp hp_m1m1
      have hk2 : m2 * m2 = (g' ^ 4) * k := by
        apply Nat.eq_of_mul_eq_mul_left hpp_pos
        have hl : (p * p) * (m2 * m2) = (p * m2) * (p * m2) := by grind
        rw [hl, hk1]; grind
      have hg'_lt : g' < p * g' := by
        have : 1 * g' < p * g' := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      obtain ⟨q, hq⟩ := ih g' hg'_lt m2 hg'_pos ⟨k, hk2⟩
      refine ⟨q, ?_⟩
      rw [hq]; grind

/-! ## Section 2: Unconditional Infinite Descent for `r⁴ + 36 s⁴ = m²` (Proposition 3(2) Core) -/

private theorem no_diff_fourth_eq_3sq {a b w : Nat}
    (hw : w % 2 = 1) (hab : (a + b) % 2 = 1) :
    a ^ 4 ≠ b ^ 4 + 3 * (w * w) := by
  intro heq
  have hw8 : (w * w) % 8 = 1 := nat_odd_sq_mod8 hw
  by_cases ha : a % 2 = 1
  · have hb : b % 2 = 0 := by omega
    have ha8 := nat_odd_pow4_mod8 ha
    have hb8 := nat_even_pow4_mod8 hb
    omega
  · have ha0 : a % 2 = 0 := by omega
    have hb : b % 2 = 1 := by omega
    have ha8 := nat_even_pow4_mod8 ha0
    have hb8 := nat_odd_pow4_mod8 hb
    omega

private theorem no_9x4_plus_4y4_sq {x y m : Nat}
    (_hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hcop : Nat.Coprime x y)
    (hx_odd : x % 2 = 1) (hy_not3 : y % 3 ≠ 0) :
    9 * (x ^ 4) + 4 * (y ^ 4) ≠ m * m := by
  intro heq
  have hx4_8 := nat_odd_pow4_mod8 hx_odd
  have hy_even : y % 2 = 0 := by
    by_contra hy_odd
    have hy1_mod : y % 2 = 1 := by omega
    have hy4_8 := nat_odd_pow4_mod8 hy1_mod
    have hm8 := nat_sq_mod8 m
    have hlhs8 : (9 * (x ^ 4) + 4 * (y ^ 4)) % 8 = 5 := by omega
    rw [heq] at hlhs8
    rcases hm8 with h | h | h <;> omega
  obtain ⟨y1, rfl⟩ : ∃ y1, y = 2 * y1 := ⟨y / 2, by omega⟩
  have hy1_pos : 1 ≤ y1 := by omega
  have h64 : 9 * (x ^ 4) + 64 * (y1 ^ 4) = m * m := by
    have : 4 * ((2 * y1) ^ 4) = 64 * (y1 ^ 4) := by simp [Nat.pow_succ]; grind
    rw [← this]; exact heq
  have hm_odd : m % 2 = 1 := by
    by_contra hm_ev
    have hm0 : m % 2 = 0 := by omega
    have : (m * m) % 2 = 0 := by rw [Nat.mul_mod, hm0]
    omega
  have hm_gt : 3 * (x * x) < m := by
    by_contra hle
    have hle' : m ≤ 3 * (x * x) := by omega
    have hsq_le : m * m ≤ (3 * (x * x)) * (3 * (x * x)) := Nat.mul_le_mul hle' hle'
    have h9 : (3 * (x * x)) * (3 * (x * x)) = 9 * (x ^ 4) := by simp [Nat.pow_succ]; grind
    have hy1_4 : 1 ≤ y1 ^ 4 := Nat.pow_pos hy1_pos
    omega
  have hx2_odd : (x * x) % 2 = 1 := by
    have hm2 := Nat.mul_mod x x 2; rw [hx_odd] at hm2; omega
  obtain ⟨u, h2u⟩ : ∃ u : Nat, 2 * u = m + 3 * (x * x) :=
    ⟨(m + 3 * (x * x)) / 2, by omega⟩
  obtain ⟨v, h2v⟩ : ∃ v : Nat, 2 * v = m - 3 * (x * x) :=
    ⟨(m - 3 * (x * x)) / 2, by omega⟩
  have huv_add : v + 3 * (x * x) = u := by omega
  have huv_prod : u * v = (2 * y1) ^ 4 := by
    have h4uv : 4 * (u * v) = (2 * u) * (2 * v) := by grind
    have hsub : (m + 3 * (x * x)) * (m - 3 * (x * x)) + 9 * (x ^ 4) = m * m := by
      have h9 : (3 * (x * x)) * (3 * (x * x)) = 9 * (x ^ 4) := by simp [Nat.pow_succ]; grind
      obtain ⟨d, hd⟩ : ∃ d, m = 3 * (x * x) + d := ⟨m - 3 * (x * x), by omega⟩
      rw [hd]
      have hcancel : 3 * (x * x) + d - 3 * (x * x) = d := by omega
      rw [hcancel, ← h9]; grind
    have h16 : 64 * (y1 ^ 4) = 4 * ((2 * y1) ^ 4) := by simp [Nat.pow_succ]; grind
    rw [h2u, h2v] at h4uv
    omega
  have hcop_uv : Nat.Coprime u v := by
    apply nat_coprime_of_no_common_prime
    intro p hp hpu hpv
    have hp_prod : p ∣ (2 * y1) ^ 4 := by rw [← huv_prod]; exact Nat.dvd_mul_right_of_dvd hpu v
    have hp_2y1 : p ∣ 2 * y1 := nat_prime_dvd_pow hp 4 hp_prod
    have hp_3x2 : p ∣ 3 * (x * x) :=
      nat_dvd_of_dvd_add_left hpv (by rw [huv_add]; exact hpu)
    rcases nat_prime_dvd_mul hp hp_3x2 with hp3 | hpx2
    · rcases nat_prime_three.2 p hp3 with h1 | hp_eq3
      · have := hp.1; omega
      · rw [hp_eq3] at hp_2y1
        exact hy_not3 (nat_mod_zero_of_dvd hp_2y1)
    · have hpx : p ∣ x := nat_prime_dvd_sq hp hpx2
      exact nat_not_common_prime hcop hp hpx hp_2y1
  obtain ⟨a, b, rfl, rfl⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcop_uv huv_prod
  have hab_odd : (a + b) % 2 = 1 := by
    by_contra hev
    have ha4_2 : (a ^ 4) % 2 = a % 2 := by
      by_cases h1 : a % 2 = 1
      · have := nat_odd_pow4_mod8 h1; omega
      · have := nat_even_pow4_mod8 (by omega : a % 2 = 0); omega
    have hb4_2 : (b ^ 4) % 2 = b % 2 := by
      by_cases h1 : b % 2 = 1
      · have := nat_odd_pow4_mod8 h1; omega
      · have := nat_even_pow4_mod8 (by omega : b % 2 = 0); omega
    omega
  exact no_diff_fourth_eq_3sq hx_odd hab_odd huv_add.symm

/-- If `gcd(u, v) = 1` and `u * v = 9 * w`, then either `9 ∣ u ∧ v % 3 ≠ 0` or `9 ∣ v ∧ u % 3 ≠ 0`. -/
private theorem coprime_mul_eq_nine_mul {u v w : Nat}
    (hcop : Nat.Coprime u v) (heq : u * v = 9 * w) :
    (9 ∣ u ∧ v % 3 ≠ 0) ∨ (9 ∣ v ∧ u % 3 ≠ 0) := by
  have h3_uv : 3 ∣ u * v := ⟨3 * w, by omega⟩
  rcases nat_prime_dvd_mul nat_prime_three h3_uv with h3u | h3v
  · left
    have hv3 : v % 3 ≠ 0 := fun hv0 =>
      nat_not_common_prime hcop nat_prime_three h3u ⟨v / 3, by omega⟩
    have hcop9v : Nat.Coprime 9 v := by
      apply nat_coprime_of_no_common_prime
      intro p hp hp9 hpv
      have hp3 := prime_eq_three_of_dvd_nine hp hp9
      rw [hp3] at hpv
      exact hv3 (nat_mod_zero_of_dvd hpv)
    exact ⟨nat_coprime_dvd_of_dvd_mul hcop9v (by rw [Nat.mul_comm v u, heq]; exact ⟨w, rfl⟩), hv3⟩
  · right
    have hu3 : u % 3 ≠ 0 := fun hu0 =>
      nat_not_common_prime hcop nat_prime_three ⟨u / 3, by omega⟩ h3v
    have hcop9u : Nat.Coprime 9 u := by
      apply nat_coprime_of_no_common_prime
      intro p hp hp9 hpu
      have hp3 := prime_eq_three_of_dvd_nine hp hp9
      rw [hp3] at hpu
      exact hu3 (nat_mod_zero_of_dvd hpu)
    exact ⟨nat_coprime_dvd_of_dvd_mul hcop9u (by rw [heq]; exact ⟨w, rfl⟩), hu3⟩

/-- If `gcd(u, v) = 1` and `u * v = 4 * w`, then either `4 ∣ u ∧ v % 2 = 1` or `4 ∣ v ∧ u % 2 = 1`. -/
private theorem coprime_mul_eq_four_mul {u v w : Nat}
    (hcop : Nat.Coprime u v) (heq : u * v = 4 * w) :
    (4 ∣ u ∧ v % 2 = 1) ∨ (4 ∣ v ∧ u % 2 = 1) := by
  have h2_uv : 2 ∣ u * v := ⟨2 * w, by omega⟩
  rcases nat_prime_dvd_mul nat_prime_two h2_uv with h2u | h2v
  · left
    have hv2 : v % 2 = 1 := by
      by_contra hv0
      exact nat_not_common_prime hcop nat_prime_two h2u ⟨v / 2, by omega⟩
    have hcop4v : Nat.Coprime 4 v := by
      apply nat_coprime_of_no_common_prime
      intro p hp hp4 hpv
      have hp2 := prime_eq_two_of_dvd_four hp hp4
      rw [hp2] at hpv; rcases hpv with ⟨c, hc⟩; omega
    exact ⟨nat_coprime_dvd_of_dvd_mul hcop4v (by rw [Nat.mul_comm v u, heq]; exact ⟨w, rfl⟩), hv2⟩
  · right
    have hu2 : u % 2 = 1 := by
      by_contra hu0
      exact nat_not_common_prime hcop nat_prime_two ⟨u / 2, by omega⟩ h2v
    have hcop4u : Nat.Coprime 4 u := by
      apply nat_coprime_of_no_common_prime
      intro p hp hp4 hpu
      have hp2 := prime_eq_two_of_dvd_four hp hp4
      rw [hp2] at hpu; rcases hpu with ⟨c, hc⟩; omega
    exact ⟨nat_coprime_dvd_of_dvd_mul hcop4u (by rw [heq]; exact ⟨w, rfl⟩), hu2⟩

/-- **Key Descent Theorem 3A**: `r⁴ + 36 s⁴ = m²` has NO positive integer solutions `r, s ≥ 1`. -/
theorem no_pos_r4_plus_36s4_sq :
    ∀ (r s m : Nat), 1 ≤ r → 1 ≤ s → r ^ 4 + 36 * (s ^ 4) ≠ m * m := by
  have wf : ∀ n : Nat, ∀ r s m : Nat, r * s = n → 1 ≤ r → 1 ≤ s →
      r ^ 4 + 36 * (s ^ 4) ≠ m * m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro r s m hrsn hr1 hs1 heq
      by_cases hcop : Nat.Coprime r s
      · by_cases hr_even : r % 2 = 0
        · obtain ⟨r1, rfl⟩ : ∃ r1, r = 2 * r1 := ⟨r / 2, by omega⟩
          have hr1_pos : 1 ≤ r1 := by omega
          by_cases hr3 : (2 * r1) % 3 = 0
          · -- Split A: 6 ∣ r
            have hr1_3 : r1 % 3 = 0 := by omega
            obtain ⟨r2, rfl⟩ : ∃ r2, r1 = 3 * r2 := ⟨r1 / 3, by omega⟩
            have hr2_pos : 1 ≤ r2 := by omega
            have h36 : 36 * (s ^ 4 + 36 * (r2 ^ 4)) = m * m := by
              have : (2 * (3 * r2)) ^ 4 + 36 * (s ^ 4) = 36 * (s ^ 4 + 36 * (r2 ^ 4)) := by
                simp [Nat.pow_succ]; grind
              rw [← this]; exact heq
            have h6_dvd : 6 ∣ m := by
              have h2 := nat_prime_dvd_sq (w := m) nat_prime_two ⟨18 * (s ^ 4 + 36 * (r2 ^ 4)), by omega⟩
              have h3 := nat_prime_dvd_sq (w := m) nat_prime_three ⟨12 * (s ^ 4 + 36 * (r2 ^ 4)), by omega⟩
              rcases h2 with ⟨k2, hk2⟩
              rcases h3 with ⟨k3, hk3⟩
              exact ⟨k2 / 3, by omega⟩
            rcases h6_dvd with ⟨m2, rfl⟩
            have hdesc : s ^ 4 + 36 * (r2 ^ 4) = m2 * m2 := by
              have : (6 * m2) * (6 * m2) = 36 * (m2 * m2) := by grind
              omega
            have hlt : s * r2 < n := by
              rw [← hrsn]
              have : 6 * (s * r2) = 2 * (3 * r2) * s := by grind
              have hpos : 1 ≤ s * r2 := Nat.mul_le_mul hs1 hr2_pos
              omega
            exact ih (s * r2) hlt s r2 m2 rfl hs1 hr2_pos hdesc
          · -- Split B: 2 ∣ r and 3 ∤ r
            have hs_odd : s % 2 = 1 := by
              by_contra hse
              exact nat_not_common_prime hcop nat_prime_two ⟨r1, rfl⟩ ⟨s / 2, by omega⟩
            have hm_ev : 2 ∣ m := by
              have h2mm : 2 ∣ m * m := by
                rw [← heq]
                have : (2 * r1) ^ 4 + 36 * (s ^ 4) = 2 * (8 * (r1 ^ 4) + 18 * (s ^ 4)) := by
                  simp [Nat.pow_succ]; grind
                exact ⟨_, this⟩
              exact nat_prime_dvd_sq (w := m) nat_prime_two h2mm
            rcases hm_ev with ⟨m1, rfl⟩
            have h94 : 9 * (s ^ 4) + 4 * (r1 ^ 4) = m1 * m1 := by
              have h1 : (2 * r1) ^ 4 + 36 * (s ^ 4) = 4 * (9 * (s ^ 4) + 4 * (r1 ^ 4)) := by
                simp [Nat.pow_succ]; grind
              have h2 : (2 * m1) * (2 * m1) = 4 * (m1 * m1) := by grind
              omega
            have hcop_sr1 : Nat.Coprime s r1 :=
              Nat.Coprime.coprime_dvd_right (dvd_mul_right_nat 2 r1) (Nat.Coprime.symm hcop)
            exact no_9x4_plus_4y4_sq hs1 hr1_pos hcop_sr1 hs_odd (by omega) h94
        · -- r is ODD
          have hr_odd : r % 2 = 1 := by omega
          by_cases hr3 : r % 3 = 0
          · -- Split C: r odd and 3 ∣ r
            obtain ⟨r1, rfl⟩ : ∃ r1, r = 3 * r1 := ⟨r / 3, by omega⟩
            have hr1_pos : 1 ≤ r1 := by omega
            have hr1_odd : r1 % 2 = 1 := by omega
            have hs_not3 : s % 3 ≠ 0 := fun hs0 =>
              nat_not_common_prime hcop nat_prime_three ⟨r1, rfl⟩ ⟨s / 3, by omega⟩
            have hm3 : 3 ∣ m := by
              have h3mm : 3 ∣ m * m := by
                rw [← heq]
                have : (3 * r1) ^ 4 + 36 * (s ^ 4) = 3 * (27 * (r1 ^ 4) + 12 * (s ^ 4)) := by
                  simp [Nat.pow_succ]; grind
                exact ⟨_, this⟩
              exact nat_prime_dvd_sq (w := m) nat_prime_three h3mm
            rcases hm3 with ⟨m1, rfl⟩
            have h94 : 9 * (r1 ^ 4) + 4 * (s ^ 4) = m1 * m1 := by
              have h1 : (3 * r1) ^ 4 + 36 * (s ^ 4) = 9 * (9 * (r1 ^ 4) + 4 * (s ^ 4)) := by
                simp [Nat.pow_succ]; grind
              have h2 : (3 * m1) * (3 * m1) = 9 * (m1 * m1) := by grind
              omega
            have hcop_r1s : Nat.Coprime r1 s :=
              Nat.Coprime.coprime_dvd_left (dvd_mul_right_nat 3 r1) hcop
            exact no_9x4_plus_4y4_sq hr1_pos hs1 hcop_r1s hr1_odd hs_not3 h94
          · -- Split D: r is ODD and 3 ∤ r
            have hs_even : s % 2 = 0 := by
              by_contra hs_odd
              have hs1_mod : s % 2 = 1 := by omega
              have hr8 := nat_odd_pow4_mod8 hr_odd
              have hs8 := nat_odd_pow4_mod8 hs1_mod
              have hm8 := nat_sq_mod8 m
              have hl8 : (r ^ 4 + 36 * (s ^ 4)) % 8 = 5 := by omega
              rw [heq] at hl8
              rcases hm8 with h | h | h <;> omega
            obtain ⟨s1, rfl⟩ : ∃ s1, s = 2 * s1 := ⟨s / 2, by omega⟩
            have hs1_pos : 1 ≤ s1 := by omega
            have h576 : r ^ 4 + 576 * (s1 ^ 4) = m * m := by
              have : 36 * ((2 * s1) ^ 4) = 576 * (s1 ^ 4) := by simp [Nat.pow_succ]; grind
              rw [← this]; exact heq
            have hm_odd : m % 2 = 1 := by
              by_contra hme
              have hm0 : m % 2 = 0 := by omega
              have : (m * m) % 2 = 0 := by rw [Nat.mul_mod, hm0]
              have := nat_odd_pow4_mod8 hr_odd
              omega
            have hm_gt : r * r < m := by
              by_contra hle
              have hle' : m ≤ r * r := by omega
              have hsq_le : m * m ≤ (r * r) * (r * r) := Nat.mul_le_mul hle' hle'
              have h4 : (r * r) * (r * r) = r ^ 4 := by simp [Nat.pow_succ]; grind
              have hs1_4 : 1 ≤ s1 ^ 4 := Nat.pow_pos hs1_pos
              omega
            have hr2_odd : (r * r) % 2 = 1 := by
              have hm2 := Nat.mul_mod r r 2; rw [hr_odd] at hm2; omega
            obtain ⟨u, h2u⟩ : ∃ u : Nat, 2 * u = m + r * r :=
              ⟨(m + r * r) / 2, by omega⟩
            obtain ⟨v, h2v⟩ : ∃ v : Nat, 2 * v = m - r * r :=
              ⟨(m - r * r) / 2, by omega⟩
            have huv_add : v + r * r = u := by omega
            have huv_prod : u * v = 9 * ((2 * s1) ^ 4) := by
              have h4uv : 4 * (u * v) = (2 * u) * (2 * v) := by grind
              have hdiff : (m + r * r) * (m - r * r) + r ^ 4 = m * m := by
                obtain ⟨d, hd⟩ : ∃ d, m = r * r + d := ⟨m - r * r, by omega⟩
                rw [hd]
                have hc : r * r + d - r * r = d := by omega
                have h4 : (r * r) * (r * r) = r ^ 4 := by simp [Nat.pow_succ]; grind
                rw [hc, ← h4]; grind
              have h9_16 : 576 * (s1 ^ 4) = 4 * (9 * ((2 * s1) ^ 4)) := by
                simp [Nat.pow_succ]; grind
              rw [h2u, h2v] at h4uv
              omega
            have hcop_uv : Nat.Coprime u v := by
              apply nat_coprime_of_no_common_prime
              intro p hp hpu hpv
              have hp_r2 : p ∣ r * r :=
                nat_dvd_of_dvd_add_left hpv (by rw [huv_add]; exact hpu)
              have hpr : p ∣ r := nat_prime_dvd_sq hp hp_r2
              have hp_rhs : p ∣ 9 * ((2 * s1) ^ 4) := by
                rw [← huv_prod]; exact Nat.dvd_mul_right_of_dvd hpu v
              rcases nat_prime_dvd_mul hp hp_rhs with hp9 | hps4
              · have hp3 := prime_eq_three_of_dvd_nine hp hp9
                rw [hp3] at hpr
                exact hr3 (nat_mod_zero_of_dvd hpr)
              · have hps : p ∣ 2 * s1 := nat_prime_dvd_pow hp 4 hps4
                exact nat_not_common_prime hcop hp hpr hps
            rcases coprime_mul_eq_nine_mul hcop_uv huv_prod with ⟨⟨u1, rfl⟩, _⟩ | ⟨⟨v1, rfl⟩, hu3⟩
            · -- Subcase D1
              have hcop_u1v : Nat.Coprime u1 v :=
                Nat.Coprime.coprime_dvd_left (dvd_mul_right_nat 9 u1) hcop_uv
              have hprod1 : u1 * v = (2 * s1) ^ 4 :=
                Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) (by rw [← Nat.mul_assoc]; exact huv_prod)
              obtain ⟨a, b, ha_eq, hb_eq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcop_u1v hprod1
              rw [ha_eq, hb_eq] at huv_add
              have hr2_3 : (r * r) % 3 = 1 := by
                rcases nat_sq_mod3 r with h0 | h1
                · exfalso; exact hr3 (nat_mod_zero_of_dvd (dvd_three_of_sq_mod3_zero h0))
                · exact h1
              rcases nat_pow4_mod3 b with hb0 | hb1 <;> omega
            · -- Subcase D2
              have hcop_uv1 : Nat.Coprime u v1 :=
                Nat.Coprime.coprime_dvd_right (dvd_mul_right_nat 9 v1) hcop_uv
              have hprod1 : u * v1 = (2 * s1) ^ 4 :=
                Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) (by
                  have : 9 * (u * v1) = u * (9 * v1) := by grind
                  rw [this]; exact huv_prod)
              obtain ⟨b, a, rfl, rfl⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcop_uv1 hprod1
              have hab_eq : b * a = 2 * s1 :=
                nat_eq_of_pow_eq (by decide : 1 ≤ 4) (by rw [Nat.mul_pow, hprod1])
              have h2s1_pos : 1 ≤ b * a := by rw [hab_eq]; omega
              have hb_pos : 1 ≤ b := pos_of_mul_pos_left h2s1_pos
              have ha_pos : 1 ≤ a := pos_of_mul_pos_right h2s1_pos
              have hb_not3 : b % 3 ≠ 0 := by
                intro hb0
                apply hu3
                obtain ⟨k, rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
                have hfac3 : (3 * k) ^ 4 = 3 * (27 * (k ^ 4)) := by simp [Nat.pow_succ]; grind
                rw [hfac3]; omega
              have hcop_ba : Nat.Coprime b a := by
                apply nat_coprime_of_no_common_prime
                intro p hp hpb hpa
                have hp_b4 : p ∣ b ^ 4 := by
                  rcases hpb with ⟨k, rfl⟩; exact ⟨k * ((p * k) ^ 3), by simp [Nat.pow_succ]; grind⟩
                have hp_a4 : p ∣ a ^ 4 := by
                  rcases hpa with ⟨k, rfl⟩; exact ⟨k * ((p * k) ^ 3), by simp [Nat.pow_succ]; grind⟩
                exact nat_not_common_prime hcop_uv1 hp hp_b4 hp_a4
              have hb_odd : b % 2 = 1 := by
                by_contra hbe
                have hb0 : b % 2 = 0 := by omega
                have ha_odd : a % 2 = 1 := by
                  by_contra hae
                  exact nat_not_common_prime hcop_ba nat_prime_two ⟨b / 2, by omega⟩ ⟨a / 2, by omega⟩
                have hb8 := nat_even_pow4_mod8 hb0
                have ha8 := nat_odd_pow4_mod8 ha_odd
                have hr8 := nat_odd_sq_mod8 hr_odd
                have h9a8 : (9 * (a ^ 4)) % 8 = 1 := by omega
                omega
              have ha_even : a % 2 = 0 := by
                by_contra ha_odd
                have hb8 := nat_odd_pow4_mod8 hb_odd
                have ha8 := nat_odd_pow4_mod8 (by omega : a % 2 = 1)
                have hr8 := nat_odd_sq_mod8 hr_odd
                omega
              obtain ⟨a1, rfl⟩ : ∃ a1, a = 2 * a1 := ⟨a / 2, by omega⟩
              have ha1_pos : 1 ≤ a1 := by omega
              have hba1_eq : b * a1 = s1 :=
                Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
                  have : 2 * (b * a1) = b * (2 * a1) := by grind
                  rw [this]; exact hab_eq)
              have hb2_gt : r < b * b := by
                by_contra hle
                have hle' : b * b ≤ r := by omega
                have hsq_le : (b * b) * (b * b) ≤ r * r := Nat.mul_le_mul hle' hle'
                have h4 : (b * b) * (b * b) = b ^ 4 := by simp [Nat.pow_succ]; grind
                have ha1_4 : 1 ≤ (2 * a1) ^ 4 := Nat.pow_pos (by omega)
                omega
              have hb2_odd : (b * b) % 2 = 1 := by
                have hm2 := Nat.mul_mod b b 2; rw [hb_odd] at hm2; omega
              obtain ⟨U, h2U⟩ : ∃ U : Nat, 2 * U = b * b + r :=
                ⟨(b * b + r) / 2, by omega⟩
              obtain ⟨V, h2V⟩ : ∃ V : Nat, 2 * V = b * b - r :=
                ⟨(b * b - r) / 2, by omega⟩
              have hUV_sum : U + V = b * b := by omega
              have hUV_prod : U * V = 36 * (a1 ^ 4) := by
                have h4UV : 4 * (U * V) = (2 * U) * (2 * V) := by grind
                have hdiff : (b * b + r) * (b * b - r) + r * r = b ^ 4 := by
                  obtain ⟨d, hd⟩ : ∃ d, b * b = r + d := ⟨b * b - r, by omega⟩
                  have h4 : (b * b) * (b * b) = b ^ 4 := by simp [Nat.pow_succ]; grind
                  rw [← h4, hd]
                  have hc : r + d - r = d := by omega
                  rw [hc]; grind
                have h144 : 9 * ((2 * a1) ^ 4) = 4 * (36 * (a1 ^ 4)) := by
                  simp [Nat.pow_succ]; grind
                rw [h2U, h2V] at h4UV
                omega
              have hcop_UV : Nat.Coprime U V := by
                apply nat_coprime_of_no_common_prime
                intro p hp hpU hpV
                have hpb2 : p ∣ b * b := by rw [← hUV_sum]; exact Nat.dvd_add hpU hpV
                have hpb : p ∣ b := nat_prime_dvd_sq hp hpb2
                have hp36 : p ∣ 36 * (a1 ^ 4) := by rw [← hUV_prod]; exact Nat.dvd_mul_right_of_dvd hpU V
                rcases nat_prime_dvd_mul hp hp36 with hp_36 | hp_a1_4
                · have h36_eq : (36 : Nat) = 4 * 9 := rfl
                  rw [h36_eq] at hp_36
                  rcases nat_prime_dvd_mul hp hp_36 with hp4 | hp9
                  · have hp2 := prime_eq_two_of_dvd_four hp hp4
                    rw [hp2] at hpb; rcases hpb with ⟨c, hc⟩; omega
                  · have hp3 := prime_eq_three_of_dvd_nine hp hp9
                    rw [hp3] at hpb; exact hb_not3 (nat_mod_zero_of_dvd hpb)
                · have hpa1 : p ∣ a1 := nat_prime_dvd_pow hp 4 hp_a1_4
                  exact nat_not_common_prime hcop_ba hp hpb (Nat.dvd_mul_left_of_dvd hpa1 2)
              have hUV_9 : U * V = 9 * (4 * (a1 ^ 4)) := by omega
              have hUV_4 : U * V = 4 * (9 * (a1 ^ 4)) := by omega
              rcases coprime_mul_eq_nine_mul hcop_UV hUV_9 with ⟨⟨U9, rfl⟩, hV3⟩ | ⟨⟨V9, rfl⟩, hU3⟩ <;>
                rcases coprime_mul_eq_four_mul hcop_UV hUV_4 with ⟨h4U, _⟩ | ⟨h4V, _⟩
              · -- 36 ∣ U
                have h4_U9 : 4 ∣ U9 :=
                  nat_coprime_dvd_of_dvd_mul (by decide : Nat.Coprime 4 9) h4U
                rcases h4_U9 with ⟨U36, rfl⟩
                have hcop_sub : Nat.Coprime U36 V :=
                  Nat.Coprime.coprime_dvd_left (⟨36, by grind⟩ : U36 ∣ 9 * (4 * U36)) hcop_UV
                have hprod_sub : U36 * V = a1 ^ 4 :=
                  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 36) (by
                    have : 36 * (U36 * V) = (9 * (4 * U36)) * V := by grind
                    rw [this]; exact hUV_prod)
                obtain ⟨c, d, rfl, rfl⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcop_sub hprod_sub
                have hcd_eq : d * c = a1 :=
                  nat_eq_of_pow_eq (by decide : 1 ≤ 4) (by rw [Nat.mul_comm d c, Nat.mul_pow, hprod_sub])
                have hcd_pos : 1 ≤ d * c := by rw [hcd_eq]; exact ha1_pos
                have hd_pos : 1 ≤ d := pos_of_mul_pos_left hcd_pos
                have hc_pos : 1 ≤ c := pos_of_mul_pos_right hcd_pos
                have hlt_n : d * c < n := by
                  rw [hcd_eq, ← hrsn]
                  have hs1_ge : a1 ≤ s1 := by rw [← hba1_eq]; exact Nat.le_mul_of_pos_left a1 hb_pos
                  have hs_lt : s1 < r * (2 * s1) := by
                    have : 1 * (2 * s1) ≤ r * (2 * s1) := Nat.mul_le_mul_right (2 * s1) hr1
                    omega
                  omega
                have hdesc : d ^ 4 + 36 * (c ^ 4) = b * b := by
                  have : 9 * (4 * (c ^ 4)) = 36 * (c ^ 4) := by omega
                  omega
                exact ih (d * c) hlt_n d c b rfl hd_pos hc_pos hdesc
              · -- U = 9 U9, 4 ∣ V
                rcases h4V with ⟨V4, rfl⟩
                have hcop_sub : Nat.Coprime U9 V4 :=
                  Nat.Coprime.coprime_dvd_left (dvd_mul_right_nat 9 U9)
                    (Nat.Coprime.coprime_dvd_right (dvd_mul_right_nat 4 V4) hcop_UV)
                have hprod_sub : U9 * V4 = a1 ^ 4 :=
                  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 36) (by
                    have : 36 * (U9 * V4) = (9 * U9) * (4 * V4) := by grind
                    rw [this]; exact hUV_prod)
                obtain ⟨c, d, rfl, rfl⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcop_sub hprod_sub
                have hcd_eq : c * d = a1 :=
                  nat_eq_of_pow_eq (by decide : 1 ≤ 4) (by rw [Nat.mul_pow, hprod_sub])
                have hcd_pos : 1 ≤ c * d := by rw [hcd_eq]; exact ha1_pos
                have hc_pos : 1 ≤ c := pos_of_mul_pos_left hcd_pos
                have hd_pos : 1 ≤ d := pos_of_mul_pos_right hcd_pos
                have hc_odd : c % 2 = 1 := by
                  by_contra hce
                  have := nat_even_pow4_mod8 (by omega : c % 2 = 0)
                  omega
                have hd_not3 : d % 3 ≠ 0 := by
                  intro hd0
                  obtain ⟨k, rfl⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
                  have hfac3 : 4 * ((3 * k) ^ 4) = 3 * (108 * (k ^ 4)) := by simp [Nat.pow_succ]; grind
                  rw [hfac3] at hV3; omega
                have hcop_cd : Nat.Coprime c d := by
                  apply nat_coprime_of_no_common_prime
                  intro p hp hpc hpd
                  have hpc4 : p ∣ c ^ 4 := by rcases hpc with ⟨k, rfl⟩; exact ⟨k * ((p * k) ^ 3), by simp [Nat.pow_succ]; grind⟩
                  have hpd4 : p ∣ d ^ 4 := by rcases hpd with ⟨k, rfl⟩; exact ⟨k * ((p * k) ^ 3), by simp [Nat.pow_succ]; grind⟩
                  exact nat_not_common_prime hcop_sub hp hpc4 hpd4
                exact no_9x4_plus_4y4_sq hc_pos hd_pos hcop_cd hc_odd hd_not3 hUV_sum
              · -- 4 ∣ U, V = 9 V9
                rcases h4U with ⟨U4, rfl⟩
                have hcop_sub : Nat.Coprime U4 V9 :=
                  Nat.Coprime.coprime_dvd_left (dvd_mul_right_nat 4 U4)
                    (Nat.Coprime.coprime_dvd_right (dvd_mul_right_nat 9 V9) hcop_UV)
                have hprod_sub : U4 * V9 = a1 ^ 4 :=
                  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 36) (by
                    have : 36 * (U4 * V9) = (4 * U4) * (9 * V9) := by grind
                    rw [this]; exact hUV_prod)
                obtain ⟨c, d, rfl, rfl⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcop_sub hprod_sub
                have hcd_eq : c * d = a1 :=
                  nat_eq_of_pow_eq (by decide : 1 ≤ 4) (by rw [Nat.mul_pow, hprod_sub])
                have hcd_pos : 1 ≤ c * d := by rw [hcd_eq]; exact ha1_pos
                have hc_pos : 1 ≤ c := pos_of_mul_pos_left hcd_pos
                have hd_pos : 1 ≤ d := pos_of_mul_pos_right hcd_pos
                have hd_odd : d % 2 = 1 := by
                  by_contra hde
                  have := nat_even_pow4_mod8 (by omega : d % 2 = 0)
                  omega
                have hc_not3 : c % 3 ≠ 0 := by
                  intro hc0
                  obtain ⟨k, rfl⟩ : ∃ k, c = 3 * k := ⟨c / 3, by omega⟩
                  have hfac3 : 4 * ((3 * k) ^ 4) = 3 * (108 * (k ^ 4)) := by simp [Nat.pow_succ]; grind
                  rw [hfac3] at hU3; omega
                have hcop_dc : Nat.Coprime d c := by
                  apply nat_coprime_of_no_common_prime
                  intro p hp hpd hpc
                  have hpc4 : p ∣ c ^ 4 := by rcases hpc with ⟨k, rfl⟩; exact ⟨k * ((p * k) ^ 3), by simp [Nat.pow_succ]; grind⟩
                  have hpd4 : p ∣ d ^ 4 := by rcases hpd with ⟨k, rfl⟩; exact ⟨k * ((p * k) ^ 3), by simp [Nat.pow_succ]; grind⟩
                  exact nat_not_common_prime hcop_sub hp hpc4 hpd4
                exact no_9x4_plus_4y4_sq (m := b) hd_pos hc_pos hcop_dc hd_odd hc_not3 (by omega)
              · -- 36 ∣ V
                have h4_V9 : 4 ∣ V9 :=
                  nat_coprime_dvd_of_dvd_mul (by decide : Nat.Coprime 4 9) h4V
                rcases h4_V9 with ⟨V36, rfl⟩
                have hcop_sub : Nat.Coprime U V36 :=
                  Nat.Coprime.coprime_dvd_right (⟨36, by grind⟩ : V36 ∣ 9 * (4 * V36)) hcop_UV
                have hprod_sub : U * V36 = a1 ^ 4 :=
                  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 36) (by
                    have : 36 * (U * V36) = U * (9 * (4 * V36)) := by grind
                    rw [this]; exact hUV_prod)
                obtain ⟨d, c, rfl, rfl⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcop_sub hprod_sub
                have hcd_eq : d * c = a1 :=
                  nat_eq_of_pow_eq (by decide : 1 ≤ 4) (by rw [Nat.mul_pow, hprod_sub])
                have hcd_pos : 1 ≤ d * c := by rw [hcd_eq]; exact ha1_pos
                have hd_pos : 1 ≤ d := pos_of_mul_pos_left hcd_pos
                have hc_pos : 1 ≤ c := pos_of_mul_pos_right hcd_pos
                have hlt_n : d * c < n := by
                  rw [hcd_eq, ← hrsn]
                  have hs1_ge : a1 ≤ s1 := by rw [← hba1_eq]; exact Nat.le_mul_of_pos_left a1 hb_pos
                  have hs_lt : s1 < r * (2 * s1) := by
                    have : 1 * (2 * s1) ≤ r * (2 * s1) := Nat.mul_le_mul_right (2 * s1) hr1
                    omega
                  omega
                have hdesc : d ^ 4 + 36 * (c ^ 4) = b * b := by
                  have : 9 * (4 * (c ^ 4)) = 36 * (c ^ 4) := by omega
                  omega
                exact ih (d * c) hlt_n d c b rfl hd_pos hc_pos hdesc
      · -- Not coprime: cancel g = gcd r s ≥ 2
        let g := Nat.gcd r s
        have hg2 : 2 ≤ g := by
          have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s hr1
          unfold Nat.Coprime at hcop
          omega
        obtain ⟨r', hr'⟩ := Nat.gcd_dvd_left r s
        obtain ⟨s', hs'⟩ := Nat.gcd_dvd_right r s
        change r = g * r' at hr'
        change s = g * s' at hs'
        have hr'_pos : 1 ≤ r' := pos_of_mul_pos_right (by rw [← hr']; exact hr1)
        have hs'_pos : 1 ≤ s' := pos_of_mul_pos_right (by rw [← hs']; exact hs1)
        have hg4_dvd : (g ^ 4) ∣ (m * m) := by
          refine ⟨r' ^ 4 + 36 * (s' ^ 4), ?_⟩
          rw [← heq, hr', hs', Nat.mul_pow, Nat.mul_pow]
          grind
        obtain ⟨m', hm'⟩ := nat_sq_dvd_of_pow4_dvd_sq g m (by omega) hg4_dvd
        have hg4_pos : 0 < g ^ 4 := Nat.pow_pos (by omega)
        have heq' : r' ^ 4 + 36 * (s' ^ 4) = m' * m' := by
          apply Nat.eq_of_mul_eq_mul_left hg4_pos
          have hl : (g ^ 4) * (r' ^ 4 + 36 * (s' ^ 4)) = r ^ 4 + 36 * (s ^ 4) := by
            rw [hr', hs', Nat.mul_pow, Nat.mul_pow]; grind
          have hr_m : (g ^ 4) * (m' * m') = m * m := by
            rw [hm']; simp [Nat.pow_succ]; grind
          rw [hl, hr_m]; exact heq
        have hlt_n : r' * s' < n := by
          rw [← hrsn, hr', hs']
          have hgg : 4 ≤ g * g := Nat.mul_le_mul hg2 hg2
          have hrs_pos : 1 ≤ r' * s' := Nat.mul_le_mul hr'_pos hs'_pos
          have hmul : 4 * (r' * s') ≤ (g * g) * (r' * s') := Nat.mul_le_mul_right _ hgg
          have hrew : (g * r') * (g * s') = (g * g) * (r' * s') := by grind
          omega
        exact ih (r' * s') hlt_n r' s' m' rfl hr'_pos hs'_pos heq'
  exact fun r s m hr hs => wf (r * s) r s m rfl hr hs

/-- Homogeneous rational exclusion on `C: W² = X (X² + 36 B⁴)` (`B ≥ 1`): forces `X = 0`! -/
theorem homogeneous_curve_C_forces_zero {X W : Int} {B : Nat}
    (hB : 1 ≤ B) (heq : W * W = X * (X * X + 36 * ((B : Int) ^ (4 : Nat)))) :
    X = 0 := by
  by_contra hX0
  have hquad_pos : 0 < X * X + 36 * ((B : Int) ^ (4 : Nat)) := by
    have h1 := int_sq_nonneg X
    have h2 : 0 < (B : Int) ^ (4 : Nat) := int_pow_pos (by omega) 4
    omega
  have hX_pos : 0 < X := by
    by_contra hle
    have hneg : X < 0 := by omega
    have hprod_neg : X * (X * X + 36 * ((B : Int) ^ (4 : Nat))) < 0 :=
      Int.mul_neg_of_neg_of_pos hneg hquad_pos
    have hW_nn := int_sq_nonneg W
    omega
  obtain ⟨xn, hX_eq⟩ : ∃ xn : Nat, X = (xn : Int) := ⟨X.toNat, by omega⟩
  have hxn_pos : 1 ≤ xn := by omega
  let wn : Nat := W.natAbs
  have hWW_eq : W * W = ((wn * wn : Nat) : Int) := by
    rw [nat_cast_mul]; exact (int_natAbs_sq W).symm
  have hnat_eq : xn * (xn * xn + 36 * (B ^ 4)) = wn * wn := by
    have hint : ((xn * (xn * xn + 36 * (B ^ 4)) : Nat) : Int) = ((wn * wn : Nat) : Int) := by
      rw [← hWW_eq, heq, hX_eq, ← nat_cast_pow B 4]
      rfl
    omega
  have wf : ∀ b : Nat, 1 ≤ b → ∀ x w : Nat, 1 ≤ x →
      x * (x * x + 36 * (b ^ 4)) ≠ w * w := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb1 x w hx1 hcurve
      by_cases hcop_xb : Nat.Coprime x b
      · by_cases h3x : 3 ∣ x
        · rcases h3x with ⟨x1, rfl⟩
          have hb_not3 : b % 3 ≠ 0 := fun hb0 =>
            nat_not_common_prime hcop_xb nat_prime_three ⟨x1, rfl⟩ ⟨b / 3, by omega⟩
          have hb4_3 : (b ^ 4) % 3 = 1 := by
            rcases nat_pow4_mod3 b with h0 | h1
            · exfalso
              have := nat_prime_dvd_pow (a := b) nat_prime_three 4 ⟨(b ^ 4) / 3, by omega⟩
              exact hb_not3 (nat_mod_zero_of_dvd this)
            · exact h1
          have h27 : 27 * (x1 * (x1 * x1 + 4 * (b ^ 4))) = w * w := by
            have : (3 * x1) * ((3 * x1) * (3 * x1) + 36 * (b ^ 4)) =
                27 * (x1 * (x1 * x1 + 4 * (b ^ 4))) := by grind
            rw [← this]; exact hcurve
          have h3w : 3 ∣ w := nat_prime_dvd_sq (w := w) nat_prime_three ⟨9 * (x1 * (x1 * x1 + 4 * (b ^ 4))), by omega⟩
          rcases h3w with ⟨w1, rfl⟩
          have h3w1 : 3 * (x1 * (x1 * x1 + 4 * (b ^ 4))) = w1 * w1 := by
            have : (3 * w1) * (3 * w1) = 9 * (w1 * w1) := by grind
            omega
          have h3_w1 : 3 ∣ w1 := nat_prime_dvd_sq (w := w1) nat_prime_three ⟨x1 * (x1 * x1 + 4 * (b ^ 4)), h3w1.symm⟩
          rcases h3_w1 with ⟨w2, rfl⟩
          have h3_lhs : x1 * (x1 * x1 + 4 * (b ^ 4)) = 3 * (w2 * w2) := by
            have : (3 * w2) * (3 * w2) = 9 * (w2 * w2) := by grind
            omega
          have hnot3_quad : (x1 * x1 + 4 * (b ^ 4)) % 3 ≠ 0 := by
            rcases nat_sq_mod3 x1 with h0 | h1 <;> omega
          have h3_x1 : 3 ∣ x1 := by
            rcases nat_prime_dvd_mul nat_prime_three ⟨w2 * w2, h3_lhs⟩ with h | h
            · exact h
            · exfalso; exact hnot3_quad (nat_mod_zero_of_dvd h)
          rcases h3_x1 with ⟨x2, rfl⟩
          have hx2_pos : 1 ≤ x2 := by omega
          have heq_x2 : x2 * (9 * (x2 * x2) + 4 * (b ^ 4)) = w2 * w2 :=
            Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by
              have : 3 * (x2 * (9 * (x2 * x2) + 4 * (b ^ 4))) =
                  (3 * x2) * ((3 * x2) * (3 * x2) + 4 * (b ^ 4)) := by grind
              rw [this]; exact h3_lhs)
          by_cases hx2_ev : x2 % 2 = 0
          · obtain ⟨x3, rfl⟩ : ∃ x3, x2 = 2 * x3 := ⟨x2 / 2, by omega⟩
            have hb_odd : b % 2 = 1 := by
              by_contra hbe
              have h2x_full : 2 ∣ 3 * (3 * (2 * x3)) :=
                Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (dvd_mul_left_nat 2 x3) 3) 3
              exact nat_not_common_prime hcop_xb nat_prime_two h2x_full ⟨b / 2, by omega⟩
            by_cases hx3_ev : x3 % 2 = 0
            · obtain ⟨x4, rfl⟩ : ∃ x4, x3 = 2 * x4 := ⟨x3 / 2, by omega⟩
              have hx4_pos : 1 ≤ x4 := by omega
              have h16 : 16 * (x4 * (b ^ 4 + 36 * (x4 * x4))) = w2 * w2 := by
                have : (2 * (2 * x4)) * (9 * ((2 * (2 * x4)) * (2 * (2 * x4))) + 4 * (b ^ 4)) =
                    16 * (x4 * (b ^ 4 + 36 * (x4 * x4))) := by grind
                rw [← this]; exact heq_x2
              have h4_w2 : 4 ∣ w2 := by
                have h2a := nat_prime_dvd_sq (w := w2) nat_prime_two ⟨8 * (x4 * (b ^ 4 + 36 * (x4 * x4))), by omega⟩
                rcases h2a with ⟨wa, rfl⟩
                have h4wa : 4 * (x4 * (b ^ 4 + 36 * (x4 * x4))) = wa * wa := by
                  have : (2 * wa) * (2 * wa) = 4 * (wa * wa) := by grind
                  omega
                have h2b := nat_prime_dvd_sq (w := wa) nat_prime_two ⟨2 * (x4 * (b ^ 4 + 36 * (x4 * x4))), by omega⟩
                rcases h2b with ⟨wb, rfl⟩
                exact ⟨wb, by omega⟩
              rcases h4_w2 with ⟨w3, rfl⟩
              have hprod_x4 : x4 * (b ^ 4 + 36 * (x4 * x4)) = w3 ^ 2 := by
                have h1 : (4 * w3) * (4 * w3) = 16 * (w3 ^ 2) := by simp [Nat.pow_succ]; grind
                omega
              have hcop_x4 : Nat.Coprime x4 (b ^ 4 + 36 * (x4 * x4)) := by
                apply nat_coprime_of_no_common_prime
                intro p hp hpx4 hpsum
                have hp_36x4 : p ∣ 36 * (x4 * x4) :=
                  Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hpx4 x4) 36
                have hpb4 : p ∣ b ^ 4 := nat_dvd_of_dvd_add_right hp_36x4 hpsum
                have hpx_full : p ∣ 3 * (3 * (2 * (2 * x4))) :=
                  Nat.dvd_mul_left_of_dvd
                    (Nat.dvd_mul_left_of_dvd
                      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hpx4 2) 2) 3) 3
                exact nat_not_common_prime hcop_xb hp hpx_full (nat_prime_dvd_pow hp 4 hpb4)
              obtain ⟨r0, m0, hr0, hm0⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_x4 hprod_x4
              have hr0_pos : 1 ≤ r0 := pos_of_pow_pos (by decide : 1 ≤ 2) (by rw [← hr0]; exact hx4_pos)
              have h36_r0 : b ^ 4 + 36 * (r0 ^ 4) = m0 * m0 := by
                have hr4 : x4 * x4 = r0 ^ 4 := by rw [hr0]; simp [Nat.pow_succ]; grind
                have hm2 : m0 ^ 2 = m0 * m0 := by simp [Nat.pow_succ]
                rw [← hr4, hm0, hm2]
              exact no_pos_r4_plus_36s4_sq b r0 m0 hb1 hr0_pos h36_r0
            · have hx3_odd : x3 % 2 = 1 := by omega
              have hsum_even : (9 * (x3 * x3) + b ^ 4) % 2 = 0 := by
                have h1 := nat_odd_sq_mod8 hx3_odd
                have h2 := nat_odd_pow4_mod8 hb_odd
                omega
              obtain ⟨qodd, h2q⟩ : ∃ qodd : Nat, 2 * qodd = 9 * (x3 * x3) + b ^ 4 :=
                ⟨(9 * (x3 * x3) + b ^ 4) / 2, by omega⟩
              have h16 : 16 * (x3 * qodd) = w2 * w2 := by
                have : (2 * x3) * (9 * ((2 * x3) * (2 * x3)) + 4 * (b ^ 4)) =
                    8 * (x3 * (9 * (x3 * x3) + b ^ 4)) := by grind
                rw [this, ← h2q] at heq_x2
                have : 8 * (x3 * (2 * qodd)) = 16 * (x3 * qodd) := by grind
                omega
              have h4_w2 : 4 ∣ w2 := by
                have h2a := nat_prime_dvd_sq (w := w2) nat_prime_two ⟨8 * (x3 * qodd), by omega⟩
                rcases h2a with ⟨wa, rfl⟩
                have h4wa : 4 * (x3 * qodd) = wa * wa := by
                  have : (2 * wa) * (2 * wa) = 4 * (wa * wa) := by grind
                  omega
                have h2b := nat_prime_dvd_sq (w := wa) nat_prime_two ⟨2 * (x3 * qodd), by omega⟩
                rcases h2b with ⟨wb, rfl⟩
                exact ⟨wb, by omega⟩
              rcases h4_w2 with ⟨w3, rfl⟩
              have hprod_x3 : x3 * qodd = w3 ^ 2 := by
                have : (4 * w3) * (4 * w3) = 16 * (w3 ^ 2) := by simp [Nat.pow_succ]; grind
                omega
              have hcop_x3 : Nat.Coprime x3 qodd := by
                apply nat_coprime_of_no_common_prime
                intro p hp hpx3 hpq
                have hp_2q : p ∣ 9 * (x3 * x3) + b ^ 4 := by
                  rw [← h2q]; exact Nat.dvd_mul_left_of_dvd hpq 2
                have hp_9x3 : p ∣ 9 * (x3 * x3) :=
                  Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hpx3 x3) 9
                have hpb4 : p ∣ b ^ 4 := nat_dvd_of_dvd_add_left hp_9x3 hp_2q
                have hpx_full : p ∣ 3 * (3 * (2 * x3)) :=
                  Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hpx3 2) 3) 3
                exact nat_not_common_prime hcop_xb hp hpx_full (nat_prime_dvd_pow hp 4 hpb4)
              obtain ⟨_, m0, _, hm0⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_x3 hprod_x3
              have h2m0 : 2 * (m0 * m0) = 9 * (x3 * x3) + b ^ 4 := by
                have hm2 : m0 ^ 2 = m0 * m0 := by simp [Nat.pow_succ]
                rw [← hm2, ← hm0, h2q]
              rcases nat_sq_mod3 m0 with hm3_0 | hm3_1 <;> omega
          · have hx2_odd : x2 % 2 = 1 := by omega
            have hcop_x2 : Nat.Coprime x2 (9 * (x2 * x2) + 4 * (b ^ 4)) := by
              apply nat_coprime_of_no_common_prime
              intro p hp hpx2 hpsum
              have hp_9x2 : p ∣ 9 * (x2 * x2) :=
                Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hpx2 x2) 9
              have hp_4b4 : p ∣ 4 * (b ^ 4) := nat_dvd_of_dvd_add_left hp_9x2 hpsum
              rcases nat_prime_dvd_mul hp hp_4b4 with hp4 | hpb4
              · have hp2 := prime_eq_two_of_dvd_four hp hp4
                rw [hp2] at hpx2; rcases hpx2 with ⟨c, hc⟩; omega
              · have hpx_full : p ∣ 3 * (3 * x2) :=
                  Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hpx2 3) 3
                exact nat_not_common_prime hcop_xb hp hpx_full (nat_prime_dvd_pow hp 4 hpb4)
            have hprod_x2 : x2 * (9 * (x2 * x2) + 4 * (b ^ 4)) = w2 ^ 2 := by
              have hw2 : w2 ^ 2 = w2 * w2 := by simp [Nat.pow_succ]
              rw [hw2]; exact heq_x2
            obtain ⟨r0, m0, hr0, hm0⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_x2 hprod_x2
            have hr0_pos : 1 ≤ r0 := pos_of_pow_pos (by decide : 1 ≤ 2) (by rw [← hr0]; exact hx2_pos)
            have hr0_odd : r0 % 2 = 1 := by
              by_contra hre
              have hr0_0 : r0 % 2 = 0 := by omega
              have hr0_2 : r0 ^ 2 = r0 * r0 := by simp [Nat.pow_succ]
              have : (r0 ^ 2) % 2 = 0 := by rw [hr0_2, Nat.mul_mod, hr0_0]
              omega
            have hcop_r0b : Nat.Coprime r0 b := by
              apply nat_coprime_of_no_common_prime
              intro p hp hpr0 hpb
              have hpx2 : p ∣ x2 := by
                rw [hr0]; rcases hpr0 with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
              have hpx_full : p ∣ 3 * (3 * x2) :=
                Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hpx2 3) 3
              exact nat_not_common_prime hcop_xb hp hpx_full hpb
            have h94 : 9 * (r0 ^ 4) + 4 * (b ^ 4) = m0 * m0 := by
              have hr4 : 9 * (x2 * x2) = 9 * (r0 ^ 4) := by rw [hr0]; simp [Nat.pow_succ]; grind
              have hm2 : m0 ^ 2 = m0 * m0 := by simp [Nat.pow_succ]
              rw [← hr4, hm0, hm2]
            exact no_9x4_plus_4y4_sq hr0_pos hb1 hcop_r0b hr0_odd hb_not3 h94
        · -- 3 ∤ x
          have hx_not3 : x % 3 ≠ 0 := fun h0 => h3x ⟨x / 3, by omega⟩
          by_cases h2x : x % 2 = 0
          · obtain ⟨x1, rfl⟩ : ∃ x1, x = 2 * x1 := ⟨x / 2, by omega⟩
            have hb_odd : b % 2 = 1 := by
              by_contra hbe
              exact nat_not_common_prime hcop_xb nat_prime_two ⟨x1, rfl⟩ ⟨b / 2, by omega⟩
            by_cases hx1_ev : x1 % 2 = 0
            · obtain ⟨x2, rfl⟩ : ∃ x2, x1 = 2 * x2 := ⟨x1 / 2, by omega⟩
              have hx2_pos : 1 ≤ x2 := by omega
              have h16 : 16 * (x2 * (9 * (b ^ 4) + 4 * (x2 * x2))) = w * w := by
                have : (2 * (2 * x2)) * ((2 * (2 * x2)) * (2 * (2 * x2)) + 36 * (b ^ 4)) =
                    16 * (x2 * (9 * (b ^ 4) + 4 * (x2 * x2))) := by grind
                rw [← this]; exact hcurve
              have h4_w : 4 ∣ w := by
                have h2a := nat_prime_dvd_sq (w := w) nat_prime_two ⟨8 * (x2 * (9 * (b ^ 4) + 4 * (x2 * x2))), by omega⟩
                rcases h2a with ⟨wa, rfl⟩
                have h4wa : 4 * (x2 * (9 * (b ^ 4) + 4 * (x2 * x2))) = wa * wa := by
                  have : (2 * wa) * (2 * wa) = 4 * (wa * wa) := by grind
                  omega
                have h2b := nat_prime_dvd_sq (w := wa) nat_prime_two ⟨2 * (x2 * (9 * (b ^ 4) + 4 * (x2 * x2))), by omega⟩
                rcases h2b with ⟨wb, rfl⟩
                exact ⟨wb, by omega⟩
              rcases h4_w with ⟨w2, rfl⟩
              have hprod_x2 : x2 * (9 * (b ^ 4) + 4 * (x2 * x2)) = w2 ^ 2 := by
                have : (4 * w2) * (4 * w2) = 16 * (w2 ^ 2) := by simp [Nat.pow_succ]; grind
                omega
              have hcop_x2 : Nat.Coprime x2 (9 * (b ^ 4) + 4 * (x2 * x2)) := by
                apply nat_coprime_of_no_common_prime
                intro p hp hpx2 hpsum
                have hp_4x2 : p ∣ 4 * (x2 * x2) :=
                  Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hpx2 x2) 4
                have hp_9b4 : p ∣ 9 * (b ^ 4) := nat_dvd_of_dvd_add_right hp_4x2 hpsum
                have hpx_full : p ∣ 2 * (2 * x2) :=
                  Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hpx2 2) 2
                rcases nat_prime_dvd_mul hp hp_9b4 with hp9 | hpb4
                · have hp3 := prime_eq_three_of_dvd_nine hp hp9
                  rw [hp3] at hpx_full
                  exact hx_not3 (nat_mod_zero_of_dvd hpx_full)
                · exact nat_not_common_prime hcop_xb hp hpx_full (nat_prime_dvd_pow hp 4 hpb4)
              obtain ⟨r0, m0, hr0, hm0⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_x2 hprod_x2
              have hr0_pos : 1 ≤ r0 := pos_of_pow_pos (by decide : 1 ≤ 2) (by rw [← hr0]; exact hx2_pos)
              have hr0_not3 : r0 % 3 ≠ 0 := by
                intro hr0_0
                apply hx_not3
                obtain ⟨k, rfl⟩ : ∃ k, r0 = 3 * k := ⟨r0 / 3, by omega⟩
                have hfac3 : 2 * (2 * ((3 * k) ^ 2)) = 3 * (12 * (k * k)) := by simp [Nat.pow_succ]; grind
                rw [hr0, hfac3]; omega
              have hcop_br0 : Nat.Coprime b r0 := by
                apply nat_coprime_of_no_common_prime
                intro p hp hpb hpr0
                have hpx2 : p ∣ x2 := by
                  rw [hr0]; rcases hpr0 with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
                have hpx_full : p ∣ 2 * (2 * x2) :=
                  Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hpx2 2) 2
                exact nat_not_common_prime hcop_xb hp hpx_full hpb
              have h94 : 9 * (b ^ 4) + 4 * (r0 ^ 4) = m0 * m0 := by
                have hr4 : 4 * (x2 * x2) = 4 * (r0 ^ 4) := by rw [hr0]; simp [Nat.pow_succ]; grind
                have hm2 : m0 ^ 2 = m0 * m0 := by simp [Nat.pow_succ]
                rw [← hr4, hm0, hm2]
              exact no_9x4_plus_4y4_sq hb1 hr0_pos hcop_br0 hb_odd hr0_not3 h94
            · have hx1_odd : x1 % 2 = 1 := by omega
              have hsum_even : (x1 * x1 + 9 * (b ^ 4)) % 2 = 0 := by
                have h1 := nat_odd_sq_mod8 hx1_odd
                have h2 := nat_odd_pow4_mod8 hb_odd
                omega
              obtain ⟨qodd, h2q⟩ : ∃ qodd : Nat, 2 * qodd = x1 * x1 + 9 * (b ^ 4) :=
                ⟨(x1 * x1 + 9 * (b ^ 4)) / 2, by omega⟩
              have h16 : 16 * (x1 * qodd) = w * w := by
                have : (2 * x1) * ((2 * x1) * (2 * x1) + 36 * (b ^ 4)) =
                    8 * (x1 * (x1 * x1 + 9 * (b ^ 4))) := by grind
                rw [this, ← h2q] at hcurve
                have : 8 * (x1 * (2 * qodd)) = 16 * (x1 * qodd) := by grind
                omega
              have h4_w : 4 ∣ w := by
                have h2a := nat_prime_dvd_sq (w := w) nat_prime_two ⟨8 * (x1 * qodd), by omega⟩
                rcases h2a with ⟨wa, rfl⟩
                have h4wa : 4 * (x1 * qodd) = wa * wa := by
                  have : (2 * wa) * (2 * wa) = 4 * (wa * wa) := by grind
                  omega
                have h2b := nat_prime_dvd_sq (w := wa) nat_prime_two ⟨2 * (x1 * qodd), by omega⟩
                rcases h2b with ⟨wb, rfl⟩
                exact ⟨wb, by omega⟩
              rcases h4_w with ⟨w2, rfl⟩
              have hprod_x1 : x1 * qodd = w2 ^ 2 := by
                have : (4 * w2) * (4 * w2) = 16 * (w2 ^ 2) := by simp [Nat.pow_succ]; grind
                omega
              have hcop_x1 : Nat.Coprime x1 qodd := by
                apply nat_coprime_of_no_common_prime
                intro p hp hpx1 hpq
                have hp_2q : p ∣ x1 * x1 + 9 * (b ^ 4) := by
                  rw [← h2q]; exact Nat.dvd_mul_left_of_dvd hpq 2
                have hp_x1sq : p ∣ x1 * x1 := Nat.dvd_mul_right_of_dvd hpx1 x1
                have hp_9b4 : p ∣ 9 * (b ^ 4) := nat_dvd_of_dvd_add_left hp_x1sq hp_2q
                have hpx_full : p ∣ 2 * x1 := Nat.dvd_mul_left_of_dvd hpx1 2
                rcases nat_prime_dvd_mul hp hp_9b4 with hp9 | hpb4
                · have hp3 := prime_eq_three_of_dvd_nine hp hp9
                  rw [hp3] at hpx_full
                  exact hx_not3 (nat_mod_zero_of_dvd hpx_full)
                · exact nat_not_common_prime hcop_xb hp hpx_full (nat_prime_dvd_pow hp 4 hpb4)
              obtain ⟨_, m0, _, hm0⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_x1 hprod_x1
              have h2m0 : 2 * (m0 * m0) = x1 * x1 + 9 * (b ^ 4) := by
                have hm2 : m0 ^ 2 = m0 * m0 := by simp [Nat.pow_succ]
                rw [← hm2, ← hm0, h2q]
              have hx1_sq3 : (x1 * x1) % 3 = 1 := by
                rcases nat_sq_mod3 x1 with h0 | h1
                · exfalso
                  exact hx_not3 (nat_mod_zero_of_dvd (Nat.dvd_mul_left_of_dvd (dvd_three_of_sq_mod3_zero h0) 2))
                · exact h1
              rcases nat_sq_mod3 m0 with hm3_0 | hm3_1 <;> omega
          · have hx_odd : x % 2 = 1 := by omega
            have hcop_x : Nat.Coprime x (x * x + 36 * (b ^ 4)) := by
              apply nat_coprime_of_no_common_prime
              intro p hp hpx hpsum
              have hp36b : p ∣ 36 * (b ^ 4) :=
                nat_dvd_of_dvd_add_left (Nat.dvd_mul_right_of_dvd hpx x) hpsum
              rcases nat_prime_dvd_mul hp hp36b with hp36 | hpb4
              · have h36_eq : (36 : Nat) = 4 * 9 := rfl
                rw [h36_eq] at hp36
                rcases nat_prime_dvd_mul hp hp36 with hp4 | hp9
                · have hp2 := prime_eq_two_of_dvd_four hp hp4
                  rw [hp2] at hpx; rcases hpx with ⟨c, hc⟩; omega
                · have hp3 := prime_eq_three_of_dvd_nine hp hp9
                  rw [hp3] at hpx; exact h3x hpx
              · exact nat_not_common_prime hcop_xb hp hpx (nat_prime_dvd_pow hp 4 hpb4)
            have hprod_x : x * (x * x + 36 * (b ^ 4)) = w ^ 2 := by
              have hw2 : w ^ 2 = w * w := by simp [Nat.pow_succ]
              rw [hw2]; exact hcurve
            obtain ⟨r0, m0, hr0, hm0⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_x hprod_x
            have hr0_pos : 1 ≤ r0 := pos_of_pow_pos (by decide : 1 ≤ 2) (by rw [← hr0]; exact hx1)
            have hdesc : r0 ^ 4 + 36 * (b ^ 4) = m0 * m0 := by
              have hr4 : x * x = r0 ^ 4 := by rw [hr0]; simp [Nat.pow_succ]; grind
              have hm2 : m0 ^ 2 = m0 * m0 := by simp [Nat.pow_succ]
              rw [← hr4, hm0, hm2]
            exact no_pos_r4_plus_36s4_sq r0 b m0 hr0_pos hb1 hdesc
      · -- Not coprime: cancel prime p ∣ gcd(x, b)
        have hg2 : 2 ≤ Nat.gcd x b := by
          have := Nat.gcd_pos_of_pos_left b hx1
          unfold Nat.Coprime at hcop_xb; omega
        obtain ⟨p, hp, hpg⟩ := exists_nat_prime_dvd hg2
        have hp_pos : 2 ≤ p := hp.1
        have hpp_pos : 0 < p * p := Nat.mul_pos (by omega) (by omega)
        obtain ⟨x1, hx1_eq⟩ := Nat.dvd_trans hpg (Nat.gcd_dvd_left x b)
        obtain ⟨b1, hb1_eq⟩ := Nat.dvd_trans hpg (Nat.gcd_dvd_right x b)
        have hb1_pos : 1 ≤ b1 := pos_of_mul_pos_right (by rw [← hb1_eq]; exact hb1)
        rw [hx1_eq, hb1_eq] at hcurve
        have hp_w : p ∣ w := nat_prime_dvd_sq hp
          ⟨x1 * ((p * x1) * (p * x1) + 36 * ((p * b1) ^ 4)), by rw [← hcurve]; grind⟩
        rcases hp_w with ⟨w1, rfl⟩
        have hstep1 : p * (x1 * (x1 * x1 + 36 * (p * p) * (b1 ^ 4))) = w1 * w1 := by
          apply Nat.eq_of_mul_eq_mul_left hpp_pos
          have h1 : (p * p) * (p * (x1 * (x1 * x1 + 36 * (p * p) * (b1 ^ 4)))) =
              (p * x1) * ((p * x1) * (p * x1) + 36 * ((p * b1) ^ 4)) := by
            simp [Nat.pow_succ]; grind
          have h2 : (p * p) * (w1 * w1) = (p * w1) * (p * w1) := by grind
          rw [h1, h2, hcurve]
        have hp_w1 : p ∣ w1 := nat_prime_dvd_sq hp ⟨x1 * (x1 * x1 + 36 * (p * p) * (b1 ^ 4)), hstep1.symm⟩
        rcases hp_w1 with ⟨w2, rfl⟩
        have hstep2 : x1 * (x1 * x1 + 36 * (p * p) * (b1 ^ 4)) = p * (w2 * w2) := by
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
          have h2 : p * (p * (w2 * w2)) = (p * w2) * (p * w2) := by grind
          rw [h2, ← hstep1]
        have hp_x1_3 : p ∣ x1 ^ 3 := by
          have hcube_eq : x1 ^ 3 + p * (36 * p * x1 * (b1 ^ 4)) = p * (w2 * w2) := by
            have : x1 * (x1 * x1 + 36 * (p * p) * (b1 ^ 4)) = x1 ^ 3 + p * (36 * p * x1 * (b1 ^ 4)) := by
              simp [Nat.pow_succ]; grind
            rw [← this]; exact hstep2
          exact nat_dvd_of_dvd_add_right ⟨36 * p * x1 * (b1 ^ 4), rfl⟩ ⟨w2 * w2, hcube_eq⟩
        obtain ⟨x2, hx2_eq⟩ := nat_prime_dvd_pow hp 3 hp_x1_3
        have hx1_pos : 1 ≤ x1 := pos_of_mul_pos_right (by rw [← hx1_eq]; exact hx1)
        have hx2_pos : 1 ≤ x2 := pos_of_mul_pos_right (by rw [← hx2_eq]; exact hx1_pos)
        rw [hx2_eq] at hstep2
        have hstep3 : (p * p) * (x2 * (x2 * x2 + 36 * (b1 ^ 4))) = w2 * w2 := by
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
          have h1 : p * ((p * p) * (x2 * (x2 * x2 + 36 * (b1 ^ 4)))) =
              (p * x2) * ((p * x2) * (p * x2) + 36 * (p * p) * (b1 ^ 4)) := by grind
          rw [h1, hstep2]
        have hp_w2 : p ∣ w2 := nat_prime_dvd_sq hp ⟨p * (x2 * (x2 * x2 + 36 * (b1 ^ 4))), by rw [← hstep3]; grind⟩
        rcases hp_w2 with ⟨w3, rfl⟩
        have hdesc : x2 * (x2 * x2 + 36 * (b1 ^ 4)) = w3 * w3 := by
          apply Nat.eq_of_mul_eq_mul_left hpp_pos
          have : (p * p) * (w3 * w3) = (p * w3) * (p * w3) := by grind
          rw [this, ← hstep3]
        have hlt_b : b1 < b := by
          rw [hb1_eq]
          have : 1 * b1 < p * b1 := Nat.mul_lt_mul_of_pos_right (by omega) hb1_pos
          omega
        exact ih b1 hlt_b hb1_pos x2 w3 hx2_pos hdesc
  exact wf B hB xn wn hxn_pos hnat_eq

/-! ## Section 3: Unconditional Proof of Proposition 3(2) (`α² + β⁴ = 1` in `Z[ζ₃]`) -/

private theorem im_sq_zero_split {z : EInt} (h : (z ^ (2 : Nat)).im = 0) :
    z.im = 0 ∨ z = ofInt z.re * rho := by
  rw [pow_two] at h; simp at h
  have hfac : z.im * (2 * z.re - z.im) = 0 := by
    have : z.im * (2 * z.re - z.im) = z.re * z.im + z.im * z.re - z.im * z.im := by grind
    omega
  rcases Int.mul_eq_zero.mp hfac with hi | hpure
  · exact .inl hi
  · right; apply ext <;> simp [rho] <;> omega

private theorem ring_scale_C_3 (v1 ur k : Int)
    (h : -3 * (v1 * v1) = ur * ur * ur + 4 * k * ur) :
    (9 * v1) * (9 * v1) = (-3 * ur) * ((-3 * ur) * (-3 * ur) + 36 * k) := by
  grind

private theorem ring_v1_rho_re (v rhs : Int) (h : v * v - v * 2 * (v * 2) = rhs) :
    -3 * (v * v) = rhs := by grind

private theorem ring_int_pow4_assoc (z : Int) : z * z * z * z = (z * z) * (z * z) := by grind

private theorem ring_one_sub_sq (z : EInt) : (1 - z) * (1 + z) = 1 - (z ^ (2 : Nat)) := by
  rw [pow_two]; apply ext <;> simp <;> grind

private theorem ring_ofInt_rho_sq (r : Int) : (ofInt r * rho) ^ (2 : Nat) = ofInt (-3 * (r * r)) := by
  rw [pow_two]; apply ext <;> simp [rho] <;> grind

private theorem ring_eint_sq_sq (z : EInt) : (z ^ (2 : Nat)) ^ (2 : Nat) = z ^ (4 : Nat) := by
  rw [pow_two, pow_two, pow_four]; apply ext <;> simp <;> grind

private theorem ring_ofInt_rho_pow4 (r : Int) :
    (ofInt r * rho) ^ (4 : Nat) = ofInt (9 * ((r * r) * (r * r))) := by
  rw [pow_four]; apply ext <;> simp [rho] <;> grind

private theorem ring_scale_C_9 (w u d4 z4 : Int)
    (h : -3 * (w * w) = u * (u * u + 4 * d4 * z4)) :
    (9 * w) * (9 * w) = (-3 * u) * ((-3 * u) * (-3 * u) + 36 * (d4 * z4)) := by
  grind

private theorem ring_B4_split (dn ba b : Int) (hbsq : ba * ba = b * b) :
    (dn * ba * 3) ^ (4 : Nat) = (dn ^ (4 : Nat)) * ((3 * b) * (3 * b) * (3 * b) * (3 * b)) := by
  simp [Int.pow_succ]; grind

private theorem ring_four_pow4 (d : Int) : 4 * (d ^ (4 : Nat)) = 4 * (d * d) * (d * d) := by
  simp [Int.pow_succ]; grind

private theorem ring_pow4_sq (d : Int) : d ^ (4 : Nat) = (d * d) * (d * d) := by
  simp [Int.pow_succ]; grind

private theorem ring_cancel_4b (a b : Int) (h : 4 * a * b = 4 * b * b) :
    b * (4 * a - 4 * b) = 0 := by grind

private theorem ring_cancel_b (a b : Int) (h : a * b = b * b) :
    b * (a - b) = 0 := by grind

private theorem ring_norm_1pm_trace (z : EInt) (h : norm (1 + z) = norm (1 - z)) :
    2 * z.re - z.im = 0 := by
  unfold norm at h; simp at h; grind

private theorem ring_mod3_not_1p3a_sq (k a : Int) :
    (3 * k) ^ (4 : Nat) ≠ (1 + 3 * a) * (1 + 3 * a) := by
  intro h
  have h1 : (3 * k) ^ (4 : Nat) = 3 * (27 * (k * k * k * k)) := by simp [Int.pow_succ]; grind
  have h2 : (1 + 3 * a) * (1 + 3 * a) = 1 + 3 * (2 * a + 3 * a * a) := by grind
  omega

private theorem prop3_2_birational_curve_id (X Y : EInt)
    (heq : Y ^ (2 : Nat) + X ^ (4 : Nat) = 1) :
    (ofInt 4 * (1 + Y) * ((conj X) ^ (3 : Nat))) ^ (2 : Nat) =
      (ofInt 2 * (1 + Y) * ((conj X) ^ (2 : Nat))) ^ (3 : Nat) +
      ofInt (4 * ((norm X) ^ (4 : Nat))) * (ofInt 2 * (1 + Y) * ((conj X) ^ (2 : Nat))) := by
  have hY2 : Y * Y + X * X * X * X = 1 := by
    rw [← pow_two, ← pow_four]; exact heq
  have hre := congrArg EInt.re hY2
  have him := congrArg EInt.im hY2
  rw [pow_two, pow_two, pow_three, pow_three]
  unfold norm
  apply ext <;> simp [Int.pow_succ] at hre him ⊢ <;> grind

private theorem prop3_2_VX_rel (X Y : EInt) :
    (ofInt 4 * (1 + Y) * ((conj X) ^ (3 : Nat))) * X =
      ofInt (2 * norm X) * (ofInt 2 * (1 + Y) * ((conj X) ^ (2 : Nat))) := by
  rw [pow_three, pow_two]
  unfold norm
  apply ext <;> simp <;> grind

private theorem prop3_2_UX2_rel (X Y : EInt) :
    (ofInt 2 * (1 + Y) * ((conj X) ^ (2 : Nat))) * (X ^ (2 : Nat)) =
      ofInt (2 * (norm X * norm X)) * (1 + Y) := by
  rw [pow_two, pow_two]
  unfold norm
  apply ext <;> simp <;> grind

private theorem prop3_2_trace_S_eval (yr xr : Int) :
    ((ofInt 2 * (1 + ofInt yr * rho) * ((conj (ofInt xr)) ^ (2 : Nat))) +
     conj (ofInt 2 * (1 + ofInt yr * rho) * ((conj (ofInt xr)) ^ (2 : Nat)))).re =
    4 * (xr * xr) := by
  rw [pow_two]; simp [rho]; grind

private theorem prop3_2_chord_hom_id (U0 V0 : EInt) (K4 : Int)
    (hcurve : V0 ^ (2 : Nat) = U0 ^ (3 : Nat) + ofInt K4 * U0) :
    let b := U0.im;
    let S := 2 * U0.re - U0.im;
    let tV := 2 * V0.re - V0.im;
    let pm := -(tV * tV) - 3 * (b * b) * S;
    let ux := 3 * pm;
    let zx := 3 * b;
    let Wv := 3 * tV * (-(tV * tV) - 9 * (b * b) * U0.re) + 27 * (b * b * b) * (V0.re - V0.im);
    (-3) * (Wv * Wv) = ux * (ux * ux + K4 * (zx * zx * zx * zx)) := by
  rw [pow_two, pow_three] at hcurve
  have hre := congrArg EInt.re hcurve
  have him := congrArg EInt.im hcurve
  simp at hre him
  dsimp only
  grind

private theorem prop3_2_miracle_norm_id (U0 V0 : EInt) (K4 : Int)
    (hcurve : V0 ^ (2 : Nat) = U0 ^ (3 : Nat) + ofInt K4 * U0)
    (hb : U0.im ≠ 0)
    (hpm0 : -((2 * V0.re - V0.im) * (2 * V0.re - V0.im)) -
        3 * (U0.im * U0.im) * (2 * U0.re - U0.im) = 0) :
    norm U0 = K4 := by
  rw [pow_two, pow_three] at hcurve
  have hre := congrArg EInt.re hcurve
  have him := congrArg EInt.im hcurve
  simp at hre him
  have hsq : (norm U0 - K4) * (norm U0 - K4) = 0 := by
    unfold norm
    have hmul_b2 : (U0.im * U0.im) * ((U0.re * U0.re - U0.re * U0.im + U0.im * U0.im - K4) *
        (U0.re * U0.re - U0.re * U0.im + U0.im * U0.im - K4)) = 0 := by
      grind
    rcases Int.mul_eq_zero.mp hmul_b2 with hb2 | h0
    · exact absurd (int_sq_eq_zero hb2) hb
    · exact h0
  have := int_sq_eq_zero hsq
  omega

/-- **Proposition 3(2) (Unconditional)**:
    `α² + β⁴ = 1` has NO nonzero solutions `α, β ∈ Z[ζ₃] \ {0}`. -/
theorem prop3_2_no_alpha2_plus_beta4_eq_one {α β : EInt}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + β ^ (4 : Nat) ≠ 1 := by
  intro heq
  have hD_pos : 1 ≤ norm β := norm_pos hβ
  obtain ⟨Dn, hD_eq⟩ : ∃ Dn : Nat, norm β = (Dn : Int) := ⟨(norm β).toNat, by omega⟩
  have hDn_pos : 1 ≤ Dn := by omega
  obtain ⟨U0, hU0_def⟩ : ∃ U0 : EInt, U0 = ofInt 2 * (1 + α) * ((conj β) ^ (2 : Nat)) := ⟨_, rfl⟩
  obtain ⟨V0, hV0_def⟩ : ∃ V0 : EInt, V0 = ofInt 4 * (1 + α) * ((conj β) ^ (3 : Nat)) := ⟨_, rfl⟩
  have hcurve : V0 ^ (2 : Nat) = U0 ^ (3 : Nat) + ofInt (4 * ((norm β) ^ (4 : Nat))) * U0 := by
    rw [hU0_def, hV0_def]; exact prop3_2_birational_curve_id β α heq
  have h1Y_nz : 1 + α ≠ 0 := by
    intro h0
    have hY_m1 : α = -1 := by
      apply ext
      · have := congrArg EInt.re h0; simp at this ⊢; omega
      · have := congrArg EInt.im h0; simp at this ⊢; omega
    have hX4_0 : β ^ (4 : Nat) = 0 := by
      rw [hY_m1, pow_two] at heq
      apply ext
      · have := congrArg EInt.re heq; simp at this ⊢; omega
      · have := congrArg EInt.im heq; simp at this ⊢; omega
    have hn : (norm β) ^ (4 : Nat) = 0 := by rw [← norm_pow, hX4_0]; rfl
    have := int_pow_pos (norm_pos hβ) 4
    omega
  have hcX_nz : conj β ≠ 0 := fun h0 => hβ (by
    have := congrArg conj h0; rw [conj_conj] at this; exact this)
  have hU0_nz : U0 ≠ 0 := by
    rw [hU0_def, pow_two]
    intro h0
    rcases mul_eq_zero h0 with h1 | h2
    · rcases mul_eq_zero h1 with h2z | h1y
      · revert h2z; decide
      · exact h1Y_nz h1y
    · rcases mul_eq_zero h2 with hc | hc <;> exact hcX_nz hc
  have hV0_nz : V0 ≠ 0 := by
    rw [hV0_def, pow_three]
    intro h0
    rcases mul_eq_zero h0 with h1 | h2
    · rcases mul_eq_zero h1 with h4z | h1y
      · revert h4z; decide
      · exact h1Y_nz h1y
    · rcases mul_eq_zero h2 with h2a | hc
      · rcases mul_eq_zero h2a with hc1 | hc2 <;> exact hcX_nz ‹_›
      · exact hcX_nz hc
  by_cases hU0_im : U0.im = 0
  · let ur := U0.re
    have hU0_eq : U0 = ofInt ur := ext rfl hU0_im
    have hV0_sq_int : (V0 ^ (2 : Nat)).im = 0 := by
      rw [hcurve, hU0_eq, pow_three]; simp
    rcases im_sq_zero_split hV0_sq_int with hV0_im | hV0_rho
    · let vr := V0.re
      have hV0_eq : V0 = ofInt vr := ext rfl hV0_im
      have hvr_nz : vr ≠ 0 := fun h0 => hV0_nz (by rw [hV0_eq, h0]; rfl)
      have hVX : V0 * β = ofInt (2 * norm β) * U0 := by
        rw [hU0_def, hV0_def]; exact prop3_2_VX_rel β α
      rw [hV0_eq, hU0_eq, ← ofInt_mul] at hVX
      have hX_im : β.im = 0 := by
        have := congrArg EInt.im hVX; simp at this
        rcases Int.mul_eq_zero.mp this with hbad | him
        · exact absurd hbad hvr_nz
        · exact him
      have hX_eq : β = ofInt β.re := ext rfl hX_im
      have hUX2 : U0 * (β ^ (2 : Nat)) = ofInt (2 * (norm β * norm β)) * (1 + α) := by
        rw [hU0_def]; exact prop3_2_UX2_rel β α
      have hX2_eq : β ^ (2 : Nat) = ofInt (β.re * β.re) := by
        rw [pow_two, hX_eq, ← ofInt_mul]; rfl
      rw [hU0_eq, hX2_eq, ← ofInt_mul] at hUX2
      have hY_im : α.im = 0 := by
        have him_eq := (congrArg EInt.im hUX2).symm
        simp at him_eq
        have hDD_pos : 0 < norm β * norm β := Int.mul_pos (by omega) (by omega)
        rcases Int.mul_eq_zero.mp him_eq with hbad | him
        · omega
        · exact him
      have hY_eq : α = ofInt α.re := ext rfl hY_im
      have hXre_nz : β.re ≠ 0 := fun h0 => hβ (by rw [hX_eq, h0]; rfl)
      have hYre_nz : α.re ≠ 0 := fun h0 => hα (by rw [hY_eq, h0]; rfl)
      have hre_eq : α.re * α.re + (β.re * β.re) * (β.re * β.re) = 1 := by
        rw [hX_eq, hY_eq, pow_two, pow_four] at heq
        have := congrArg EInt.re heq; simp at this
        rw [ring_int_pow4_assoc β.re] at this
        exact this
      have hY2_ge1 := int_nz_sq_ge_one hYre_nz
      have hX2_ge1 := int_nz_sq_ge_one hXre_nz
      have hX4_ge1 : 1 ≤ (β.re * β.re) * (β.re * β.re) :=
        Int.mul_le_mul hX2_ge1 hX2_ge1 (by decide) (by omega)
      omega
    · let v1 := V0.re
      have hneg3 : -3 * (v1 * v1) = ur * ur * ur + 4 * ((norm β) ^ (4 : Nat)) * ur := by
        rw [hV0_rho, hU0_eq, pow_two, pow_three] at hcurve
        have hre_c := congrArg EInt.re hcurve
        simp [rho] at hre_c
        exact ring_v1_rho_re v1 _ hre_c
      have hcurve_C : (9 * v1) * (9 * v1) =
          (-3 * ur) * ((-3 * ur) * (-3 * ur) + 36 * ((Dn : Int) ^ (4 : Nat))) := by
        rw [← hD_eq]
        exact ring_scale_C_3 v1 ur ((norm β) ^ (4 : Nat)) hneg3
      have h0 := homogeneous_curve_C_forces_zero hDn_pos hcurve_C
      have hur0 : ur = 0 := by omega
      exact hU0_nz (by rw [hU0_eq, hur0]; rfl)
  · have hchord := prop3_2_chord_hom_id U0 V0 (4 * ((norm β) ^ (4 : Nat))) hcurve
    dsimp at hchord
    let b := U0.im
    let S := 2 * U0.re - U0.im
    let tV := 2 * V0.re - V0.im
    let pm := -(tV * tV) - 3 * (b * b) * S
    let ux := 3 * pm
    let zx := 3 * b
    let Wv := 3 * tV * (-(tV * tV) - 9 * (b * b) * U0.re) + 27 * (b * b * b) * (V0.re - V0.im)
    let B_tot : Nat := Dn * b.natAbs * 3
    have hB_tot_pos : 1 ≤ B_tot := by
      dsimp [B_tot]
      have hb_pos : 1 ≤ b.natAbs := by
        by_contra h0
        exact hU0_im (Int.natAbs_eq_zero.mp (by omega))
      have := Nat.mul_le_mul hDn_pos hb_pos
      omega
    have hB4_eq : (B_tot : Int) ^ (4 : Nat) = ((norm β) ^ (4 : Nat)) * (zx * zx * zx * zx) := by
      rw [show B_tot = Dn * b.natAbs * 3 from rfl, show zx = 3 * b from rfl, hD_eq]
      exact ring_B4_split (Dn : Int) (b.natAbs : Int) b (int_natAbs_sq b)
    have hcurve_C : (9 * Wv) * (9 * Wv) =
        (-3 * ux) * ((-3 * ux) * (-3 * ux) + 36 * ((B_tot : Int) ^ (4 : Nat))) := by
      rw [hB4_eq]
      exact ring_scale_C_9 Wv ux ((norm β) ^ (4 : Nat)) (zx * zx * zx * zx) hchord
    have hxc0 : -3 * ux = 0 := homogeneous_curve_C_forces_zero hB_tot_pos hcurve_C
    have hpm0 : pm = 0 := by rw [show ux = 3 * pm from rfl] at hxc0; omega
    have hnormU : norm U0 = 4 * ((norm β) ^ (4 : Nat)) :=
      prop3_2_miracle_norm_id U0 V0 (4 * ((norm β) ^ (4 : Nat))) hcurve hU0_im hpm0
    have hnorm_U0_expand : norm U0 = 4 * norm (1 + α) * (norm β * norm β) := by
      rw [hU0_def, norm_mul, norm_mul, norm_ofInt, norm_pow, norm_conj]
      simp [Int.pow_succ]
    have hD4_expand : 4 * ((norm β) ^ (4 : Nat)) = 4 * (norm β * norm β) * (norm β * norm β) :=
      ring_four_pow4 (norm β)
    have hDD_pos : 0 < norm β * norm β := Int.mul_pos (by omega) (by omega)
    have hnorm_1pY : norm (1 + α) = norm β * norm β := by
      rw [hnorm_U0_expand, hD4_expand] at hnormU
      have hcancel := ring_cancel_4b (norm (1 + α)) (norm β * norm β) hnormU
      rcases Int.mul_eq_zero.mp hcancel with hbad | h0 <;> omega
    have hnorm_diff : norm (1 - α) * norm (1 + α) = (norm β * norm β) * (norm β * norm β) := by
      have hfac : (1 - α) * (1 + α) = β ^ (4 : Nat) := by
        rw [ring_one_sub_sq α]
        apply ext
        · have := congrArg EInt.re heq; simp at this ⊢; omega
        · have := congrArg EInt.im heq; simp at this ⊢; omega
      rw [← norm_mul, hfac, norm_pow]
      exact ring_pow4_sq (norm β)
    have hnorm_1mY : norm (1 - α) = norm β * norm β := by
      rw [hnorm_1pY] at hnorm_diff
      have hcancel := ring_cancel_b (norm (1 - α)) (norm β * norm β) hnorm_diff
      rcases Int.mul_eq_zero.mp hcancel with hbad | h0 <;> omega
    have hY_trace0 : 2 * α.re - α.im = 0 :=
      ring_norm_1pm_trace α (by rw [hnorm_1pY, hnorm_1mY])
    have hY_rho : α = ofInt α.re * rho := by
      apply ext <;> simp [rho] <;> omega
    have hX4_int : β ^ (4 : Nat) = ofInt (1 + 3 * (α.re * α.re)) := by
      rw [hY_rho, ring_ofInt_rho_sq α.re] at heq
      apply ext
      · have := congrArg EInt.re heq; simp at this ⊢; omega
      · have := congrArg EInt.im heq; simp at this ⊢; omega
    have hD_not3 : (norm β) % 3 ≠ 0 := by
      intro hD3
      have hD4_eq : (norm β) ^ (4 : Nat) = (1 + 3 * (α.re * α.re)) * (1 + 3 * (α.re * α.re)) := by
        rw [← norm_pow, hX4_int, norm_ofInt]
      obtain ⟨k, hk⟩ : ∃ k, norm β = 3 * k := ⟨(norm β) / 3, by omega⟩
      rw [hk] at hD4_eq
      exact ring_mod3_not_1p3a_sq k (α.re * α.re) hD4_eq
    obtain ⟨X2, hX2_def⟩ : ∃ X2 : EInt, X2 = β ^ (2 : Nat) := ⟨_, rfl⟩
    have hX4_im : (X2 ^ (2 : Nat)).im = 0 := by
      rw [hX2_def, ring_eint_sq_sq β, hX4_int]; rfl
    rcases im_sq_zero_split hX4_im with hX2_im | hX2_rho
    · have hX2_im' : (β ^ (2 : Nat)).im = 0 := by rw [← hX2_def]; exact hX2_im
      rcases im_sq_zero_split hX2_im' with hX_im | hX_rho
      · have hX_eq : β = ofInt β.re := ext rfl hX_im
        have hXre_nz : β.re ≠ 0 := fun h0 => hβ (by rw [hX_eq, h0]; rfl)
        have hS_eq : S = 4 * (β.re * β.re) := by
          have hSev : S = (U0 + conj U0).re := by simp [S]; omega
          rw [hSev, hU0_def, hX_eq, hY_rho]
          exact prop3_2_trace_S_eval α.re β.re
        have hS_pos : 0 < S := by
          rw [hS_eq]; have := int_nz_sq_ge_one hXre_nz; omega
        have hb2_pos : 0 < b * b := by
          have := int_nz_sq_ge_one hU0_im; dsimp [b]; omega
        have htV2_nn := int_sq_nonneg tV
        have h3bS_pos : 0 < 3 * (b * b) * S := Int.mul_pos (by omega) hS_pos
        change -((tV * tV)) - 3 * (b * b) * S = 0 at hpm0
        omega
      · rw [hX_rho, ring_ofInt_rho_pow4 β.re] at hX4_int
        have hre := congrArg EInt.re hX4_int; simp at hre
        omega
    · let x2r := X2.re
      have hX2_rho' : X2 = ofInt x2r * rho := hX2_rho
      have hD2 : norm β * norm β = 3 * (x2r * x2r) := by
        have hn : norm X2 = norm β * norm β := by
          rw [hX2_def, norm_pow]; simp [Int.pow_succ]
        rw [← hn, hX2_rho', norm_mul, norm_ofInt, norm_rho]; omega
      exact hD_not3 (int_sq_mod3_zero (by omega))

/-! ## Section 4: Unconditional Descent for `E_σ(ℚ)` (`V² = U³ + σ Z⁶`) and Proposition 3(1) -/

private theorem unit_eq_pm_sq {u : EInt} (hu : IsUnitE u) :
    ∃ v : EInt, IsUnitE v ∧ (u = v ^ (2 : Nat) ∨ u = -(v ^ (2 : Nat))) := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, ⟨1, by decide⟩, .inl (by decide)⟩
  · exact ⟨1, ⟨1, by decide⟩, .inr (by decide)⟩
  · exact ⟨omega2, ⟨omega, by decide⟩, .inl (by decide)⟩
  · exact ⟨omega2, ⟨omega, by decide⟩, .inr (by decide)⟩
  · exact ⟨omega, ⟨omega2, by decide⟩, .inl (by decide)⟩
  · exact ⟨omega, ⟨omega2, by decide⟩, .inr (by decide)⟩

private theorem q2_to_q1_step {σ : Int} {s r : Nat} {M : Int}
    (hσ : IsSign σ) (hs1 : 1 ≤ s) (hr1 : 1 ≤ r) (hcop : Nat.Coprime s r)
    (heq : (s : Int) ^ (4 : Nat) + 6 * σ * ((s : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
           3 * ((r : Int) ^ (4 : Nat)) = M * M) :
    ∃ (A' B' : Nat) (C' : Int),
      1 ≤ A' ∧ 1 ≤ B' ∧ Nat.Coprime A' B' ∧ A' % 3 ≠ 0 ∧ A' * B' = r ∧
      (A' : Int) ^ (4 : Nat) - 3 * σ * ((A' : Int) ^ (2 : Nat)) * ((B' : Int) ^ (2 : Nat)) +
        3 * ((B' : Int) ^ (4 : Nat)) = C' * C' := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
  -- 1) Show s % 3 ≠ 0
  have hs_not3 : s % 3 ≠ 0 := by
    intro hs0
    obtain ⟨s1, rfl⟩ : ∃ s1, s = 3 * s1 := ⟨s / 3, by omega⟩
    have hM3 : M % 3 = 0 := by
      have hfac3 : ((3 * s1 : Nat) : Int) ^ (4 : Nat) +
          6 * σ * (((3 * s1 : Nat) : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
          3 * ((r : Int) ^ (4 : Nat)) =
          3 * (27 * ((s1 : Int) ^ (4 : Nat)) +
               18 * σ * ((s1 : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
               (r : Int) ^ (4 : Nat)) := by
        simp [nat_cast_mul, Int.pow_succ]; grind
      exact int_sq_mod3_zero (by rw [← heq, hfac3]; omega)
    obtain ⟨m1, hm1⟩ : ∃ m1 : Int, M = 3 * m1 := ⟨M / 3, by omega⟩
    have hr4_3 : (r ^ 4) % 3 = 0 := by
      have hr4_int : ((r ^ 4 : Nat) : Int) =
          3 * (9 * ((s1 : Int) ^ (4 : Nat)) +
               6 * σ * ((s1 : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
               m1 * m1) := by
        rw [nat_cast_pow]
        rw [hm1] at heq
        simp [nat_cast_mul, Int.pow_succ] at heq ⊢
        grind
      omega
    have h3r : 3 ∣ r := nat_prime_dvd_pow nat_prime_three 4 ⟨(r ^ 4) / 3, by omega⟩
    exact nat_not_common_prime hcop nat_prime_three ⟨s1, rfl⟩ h3r
  -- 2) Show s % 2 = 1
  have hs_odd : s % 2 = 1 := by
    by_contra hse
    have hr_odd : r % 2 = 1 := by
      by_contra hre
      exact nat_not_common_prime hcop nat_prime_two ⟨s / 2, by omega⟩ ⟨r / 2, by omega⟩
    obtain ⟨s1, rfl⟩ : ∃ s1, s = 2 * s1 := ⟨s / 2, by omega⟩
    have hr4_8 := nat_odd_pow4_mod8 hr_odd
    have hlhs8 : (M * M) % 8 = 5 := by
      have hfac8 : ((2 * s1 : Nat) : Int) ^ (4 : Nat) +
          6 * σ * (((2 * s1 : Nat) : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
          3 * ((r : Int) ^ (4 : Nat)) =
          8 * (2 * ((s1 : Int) ^ (4 : Nat)) +
               3 * σ * ((s1 : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat))) -
          3 * ((r ^ 4 : Nat) : Int) := by
        rw [nat_cast_pow r 4]
        simp [nat_cast_mul, Int.pow_succ]; grind
      rw [← heq, hfac8]
      omega
    exact int_sq_mod8_ne_five M hlhs8
  -- 3) Factor (K - Mn) * (K + Mn) = 12 * r⁴
  let Mn : Int := (M.natAbs : Int)
  have hMM : Mn * Mn = M * M := int_natAbs_sq M
  have hMn_nn : 0 ≤ Mn := by dsimp [Mn]; omega
  let K : Int := ((s * s : Nat) : Int) + 3 * σ * ((r * r : Nat) : Int)
  have hK_sq : K * K - Mn * Mn = 12 * ((r : Int) ^ (4 : Nat)) := by
    rw [hMM, ← heq]
    dsimp [K]
    simp [nat_cast_mul, Int.pow_succ]
    grind
  have hK_pos : 0 < K := by
    change 0 < ((s * s : Nat) : Int) + 3 * σ * ((r * r : Nat) : Int)
    rcases hσ with hσ1 | hσm1
    · rw [hσ1]
      have : 1 ≤ s * s := Nat.mul_le_mul hs1 hs1
      omega
    · rw [hσm1] at heq ⊢
      by_contra hle
      have hs2_le : s * s ≤ 3 * (r * r) := by omega
      have hs4_le : (s * s) * (s * s) ≤ (3 * (r * r)) * (s * s) :=
        Nat.mul_le_mul_right (s * s) hs2_le
      have hr4_pos : 1 ≤ r ^ 4 := Nat.pow_pos hr1
      have hneg : (s : Int) ^ (4 : Nat) + 6 * (-1) * ((s : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
          3 * ((r : Int) ^ (4 : Nat)) < 0 := by
        have h1 : (s : Int) * (s : Int) * (s : Int) * (s : Int) ≤
            3 * ((r : Int) * (r : Int)) * ((s : Int) * (s : Int)) := by
          have hc : (((s * s) * (s * s) : Nat) : Int) ≤ (((3 * (r * r)) * (s * s) : Nat) : Int) := by omega
          rw [nat_cast_mul, nat_cast_mul, nat_cast_mul, nat_cast_mul, nat_cast_mul] at hc
          grind
        have h2 : 0 < (r : Int) * (r : Int) * (r : Int) * (r : Int) := by
          have hc : (0 : Int) < ((r ^ 4 : Nat) : Int) := by omega
          rw [nat_cast_pow] at hc; simpa [Int.pow_succ] using hc
        have h3 : 0 ≤ ((r : Int) * (r : Int)) * ((s : Int) * (s : Int)) :=
          Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
        simp [Int.pow_succ]
        grind
      rw [heq] at hneg
      have hM2_nn := int_sq_nonneg M
      omega
  have hK_gt_Mn : Mn < K := by
    by_contra hle
    have hsq_le : K * K ≤ Mn * Mn := Int.mul_le_mul (by omega) (by omega) (by omega) hMn_nn
    have hr4_pos : 0 < (r : Int) ^ (4 : Nat) := int_pow_pos (by omega) 4
    omega
  have hKM_even : (K + Mn) % 2 = 0 ∧ (K - Mn) % 2 = 0 := by
    have hprod_ev : ((K - Mn) * (K + Mn)) % 2 = 0 := by
      have : (K - Mn) * (K + Mn) = K * K - Mn * Mn := by grind
      rw [this, hK_sq]; omega
    have hm := Int.mul_emod (K - Mn) (K + Mn) 2
    have hsame : (K + Mn) % 2 = (K - Mn) % 2 := by omega
    have h01 : (K - Mn) % 2 = 0 ∨ (K - Mn) % 2 = 1 := by
      have := Int.emod_nonneg (K - Mn) (by decide : (2 : Int) ≠ 0)
      have := Int.emod_lt_of_pos (K - Mn) (by decide : (0 : Int) < 2)
      omega
    rcases h01 with h0 | h1
    · exact ⟨by omega, h0⟩
    · rw [hsame, h1] at hm; omega
  obtain ⟨Un, h2U_int⟩ : ∃ Un : Nat, 2 * (Un : Int) = K + Mn :=
    ⟨((K + Mn) / 2).toNat, by omega⟩
  obtain ⟨Vn, h2V_int⟩ : ∃ Vn : Nat, 2 * (Vn : Int) = K - Mn :=
    ⟨((K - Mn) / 2).toNat, by omega⟩
  have hUV_sum_int : ((Un + Vn : Nat) : Int) = K := by
    rw [nat_cast_add]; omega
  have hUV_prod : Un * Vn = 3 * (r ^ 4) := by
    have hint : 4 * ((Un * Vn : Nat) : Int) = ((4 * (3 * (r ^ 4)) : Nat) : Int) := by
      rw [nat_cast_mul Un Vn, nat_cast_mul 4, nat_cast_mul 3, nat_cast_pow r 4]
      have h4 : 4 * ((Un : Int) * (Vn : Int)) = (2 * (Un : Int)) * (2 * (Vn : Int)) := by grind
      rw [h4, h2U_int, h2V_int]
      have hdiff : (K + Mn) * (K - Mn) = K * K - Mn * Mn := by grind
      rw [hdiff, hK_sq]; omega
    omega
  have hcop_UV : Nat.Coprime Un Vn := by
    apply nat_coprime_of_no_common_prime
    intro p hp hpU hpV
    have hp_sum : p ∣ Un + Vn := Nat.dvd_add hpU hpV
    have hp_3r4 : p ∣ 3 * (r ^ 4) := by rw [← hUV_prod]; exact Nat.dvd_mul_right_of_dvd hpU Vn
    rcases nat_prime_dvd_mul hp hp_3r4 with hp3 | hpr4
    · rcases nat_prime_three.2 p hp3 with h1 | rfl
      · have := hp.1; omega
      · rcases hp_sum with ⟨k, hk⟩
        have hk_int : ((3 * k : Nat) : Int) = ((s * s : Nat) : Int) + 3 * (σ * ((r * r : Nat) : Int)) := by
          have h1 : ((Un + Vn : Nat) : Int) = ((s * s : Nat) : Int) + 3 * σ * ((r * r : Nat) : Int) := hUV_sum_int
          rw [hk, Int.mul_assoc 3 σ] at h1
          exact h1
        rw [nat_cast_mul] at hk_int
        have hs2_3 : (s * s) % 3 = 0 := by omega
        exact hs_not3 (nat_mod_zero_of_dvd (dvd_three_of_sq_mod3_zero hs2_3))
    · have hpr : p ∣ r := nat_prime_dvd_pow hp 4 hpr4
      rcases hp_sum with ⟨k, hk⟩
      rcases hpr with ⟨kr, rfl⟩
      rw [hk] at hUV_sum_int
      dsimp [K] at hUV_sum_int
      have hp_s2 : (p : Int) ∣ ((s * s : Nat) : Int) := by
        refine ⟨(k : Int) - 3 * σ * ((p * kr * kr : Nat) : Int), ?_⟩
        simp [nat_cast_mul] at hUV_sum_int ⊢
        grind
      have hp_s2_nat : p ∣ s * s := int_dvd_iff_natAbs.mp hp_s2
      have hps : p ∣ s := nat_prime_dvd_sq hp hp_s2_nat
      exact nat_not_common_prime hcop hp hps ⟨kr, rfl⟩
  have h3_UV : 3 ∣ Un * Vn := ⟨r ^ 4, hUV_prod⟩
  have finish_branch : ∀ (P Q : Nat),
      Nat.Coprime P Q → P * Q = r ^ 4 → Q % 3 ≠ 0 → 3 * P + Q = Un + Vn →
      ∃ (A' B' : Nat) (C' : Int),
        1 ≤ A' ∧ 1 ≤ B' ∧ Nat.Coprime A' B' ∧ A' % 3 ≠ 0 ∧ A' * B' = r ∧
        (A' : Int) ^ (4 : Nat) - 3 * σ * ((A' : Int) ^ (2 : Nat)) * ((B' : Int) ^ (2 : Nat)) +
          3 * ((B' : Int) ^ (4 : Nat)) = C' * C' := by
    intro P Q hcopPQ hPQ hQ3 hsumPQ
    obtain ⟨a, b, rfl, rfl⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 4) hcopPQ hPQ
    have hab_r : b * a = r :=
      nat_eq_of_pow_eq (by decide : 1 ≤ 4) (by rw [Nat.mul_comm b a, Nat.mul_pow, hPQ])
    have hr_ba_pos : 1 ≤ b * a := by rw [hab_r]; exact hr1
    have hb_pos : 1 ≤ b := pos_of_mul_pos_left hr_ba_pos
    have ha_pos : 1 ≤ a := pos_of_mul_pos_right hr_ba_pos
    have hb_not3 : b % 3 ≠ 0 := by
      intro hb0
      obtain ⟨k, rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
      have hfac3 : (3 * k) ^ 4 = 3 * (27 * (k ^ 4)) := by simp [Nat.pow_succ]; grind
      rw [hfac3] at hQ3; omega
    have hcop_ba : Nat.Coprime b a := by
      apply nat_coprime_of_no_common_prime
      intro p hp hpb hpa
      have hpb4 : p ∣ b ^ 4 := by rcases hpb with ⟨k, rfl⟩; exact ⟨k * ((p * k) ^ 3), by simp [Nat.pow_succ]; grind⟩
      have hpa4 : p ∣ a ^ 4 := by rcases hpa with ⟨k, rfl⟩; exact ⟨k * ((p * k) ^ 3), by simp [Nat.pow_succ]; grind⟩
      exact nat_not_common_prime hcopPQ hp hpa4 hpb4
    refine ⟨b, a, (s : Int), hb_pos, ha_pos, hcop_ba, hb_not3, hab_r, ?_⟩
    have hsum_int : ((3 * (a ^ 4) + b ^ 4 : Nat) : Int) =
        ((s * s : Nat) : Int) + 3 * σ * ((r * r : Nat) : Int) := by
      rw [hsumPQ]; exact hUV_sum_int
    rw [← hab_r, nat_cast_add, nat_cast_mul, nat_cast_pow, nat_cast_pow,
        nat_cast_mul s s, nat_cast_mul (b * a) (b * a), nat_cast_mul b a] at hsum_int
    simp [Int.pow_succ] at hsum_int ⊢
    grind
  rcases nat_prime_dvd_mul nat_prime_three h3_UV with ⟨U1, rfl⟩ | ⟨V1, rfl⟩
  · have hV3 : Vn % 3 ≠ 0 := fun hv0 =>
      nat_not_common_prime hcop_UV nat_prime_three ⟨U1, rfl⟩ ⟨Vn / 3, by omega⟩
    have hcop1 : Nat.Coprime U1 Vn :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_right_nat 3 U1) hcop_UV
    have hprod1 : U1 * Vn = r ^ 4 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by rw [← Nat.mul_assoc]; exact hUV_prod)
    exact finish_branch U1 Vn hcop1 hprod1 hV3 rfl
  · have hU3 : Un % 3 ≠ 0 := fun hu0 =>
      nat_not_common_prime hcop_UV nat_prime_three ⟨Un / 3, by omega⟩ ⟨V1, rfl⟩
    have hcop1 : Nat.Coprime V1 Un :=
      Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (dvd_mul_right_nat 3 V1) hcop_UV)
    have hprod1 : V1 * Un = r ^ 4 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by
        have : 3 * (V1 * Un) = Un * (3 * V1) := by grind
        rw [this]; exact hUV_prod)
    exact finish_branch V1 Un hcop1 hprod1 hU3 (by omega)

/-- Forward+reverse 2-isogeny descent proving `A⁴ - 3σ A²B² + 3B⁴ = C²` (`A, B ≥ 1`, `gcd(A,B)=1`,
    `A % 3 ≠ 0`) holds ONLY for `σ = +1 ∧ A = 1 ∧ B = 1`! -/
theorem euler_quartic_q1_unique :
    ∀ {σ : Int} {A B : Nat} {C : Int},
      IsSign σ → 1 ≤ A → 1 ≤ B → Nat.Coprime A B → A % 3 ≠ 0 →
      (A : Int) ^ (4 : Nat) - 3 * σ * ((A : Int) ^ (2 : Nat)) * ((B : Int) ^ (2 : Nat)) +
        3 * ((B : Int) ^ (4 : Nat)) = C * C →
      σ = 1 ∧ A = 1 ∧ B = 1 := by
  have wf : ∀ n : Nat, ∀ (σ : Int) (A B : Nat) (C : Int),
      A * B = n → IsSign σ → 1 ≤ A → 1 ≤ B → Nat.Coprime A B → A % 3 ≠ 0 →
      (A : Int) ^ (4 : Nat) - 3 * σ * ((A : Int) ^ (2 : Nat)) * ((B : Int) ^ (2 : Nat)) +
        3 * ((B : Int) ^ (4 : Nat)) = C * C →
      σ = 1 ∧ A = 1 ∧ B = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ A B C hABn hσ hA1 hB1 hcop hA3 heq
      let Ai : Int := (A : Int)
      let Bi : Int := (B : Int)
      let Z : EInt := ⟨Ai * Ai - σ * (Bi * Bi), σ * (Bi * Bi)⟩
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
      have hnormZ : norm Z = C * C := by
        rw [← heq]
        dsimp [Z, Ai, Bi]; unfold norm
        simp [Int.pow_succ]; grind
      have hZ_prod : Z * conj Z = (1 : EInt) * ((ofInt C) ^ (2 : Nat)) := by
        rw [mul_conj, hnormZ, one_mul, pow_two, ← ofInt_mul]
      have hZ_nd_rho : ¬(rho ∣ₑ Z) := by
        rw [rho_dvd_iff]
        dsimp [Z, Ai, Bi]
        have hsum : ((A : Int) * (A : Int) - σ * ((B : Int) * (B : Int))) +
            σ * ((B : Int) * (B : Int)) = ((A * A : Nat) : Int) := by
          rw [nat_cast_mul]; omega
        rw [hsum]
        rcases nat_sq_mod3 A with h0 | h1
        · exfalso; exact hA3 (nat_mod_zero_of_dvd (dvd_three_of_sq_mod3_zero h0))
        · omega
      have hcop_Z : IsCoprimeE Z (conj Z) := by
        rw [isCoprimeE_iff_no_common_nonunit]
        intro d hdZ hdZc
        by_contra hdnu
        have hd0 : d ≠ 0 := fun h0 => hZ_nd_rho (by
          rcases hdZ with ⟨c, hc⟩; rw [hc, h0, zero_mul]; exact dvdE_zero rho)
        obtain ⟨π, hπ, hπd⟩ := exists_primeE_dvd hd0 hdnu
        have hπZ := dvdE_trans hπd hdZ
        have hπZc := dvdE_trans hπd hdZc
        have hnot_π_rho : ¬(π ∣ₑ rho) := by
          intro hπr
          rcases hπr with ⟨cr, hcr⟩
          have hn3 : 3 = norm π * norm cr := by
            have := congrArg norm hcr; rw [norm_rho, norm_mul] at this; exact this
          have hnπ : 3 ≤ norm π := norm_ge_three_of_nonunit hπ.1 hπ.2.1
          have hcr0 : cr ≠ 0 := fun h0 => by rw [h0, mul_zero] at hcr; revert hcr; decide
          have hncr_pos : 1 ≤ norm cr := norm_pos hcr0
          have hncr1 : norm cr = 1 := by
            by_cases h2 : 2 ≤ norm cr
            · have := Int.mul_le_mul hnπ h2 (by decide) (by omega); omega
            · omega
          rcases (isUnitE_iff_norm_eq_one cr).mpr hncr1 with ⟨cinv, hcinv⟩
          have hrπ : rho ∣ₑ π := ⟨cinv, by rw [hcr, mul_assoc, hcinv, mul_one]⟩
          exact hZ_nd_rho (dvdE_trans hrπ hπZ)
        have hlinB : Z - conj Z = ofInt (σ * (Bi * Bi)) * rho := by
          dsimp [Z, rho]; apply ext <;> simp <;> grind
        have hlinA : (omega2 - 1) * Z + (1 - omega) * conj Z = ofInt (-(Ai * Ai)) * rho := by
          dsimp [Z, rho, omega, omega2]; apply ext <;> simp <;> grind
        have hπ_B : π ∣ₑ ofInt (Bi * Bi) := by
          have h1 : π ∣ₑ (ofInt (σ * (Bi * Bi)) * rho) := by rw [← hlinB]; exact dvdE_sub hπZ hπZc
          rcases hπ.2.2 _ _ h1 with hBσ | hr
          · refine dvdE_trans hBσ ⟨ofInt σ, ?_⟩
            rw [← ofInt_mul]; congr 1; grind
          · exact absurd hr hnot_π_rho
        have hπ_A : π ∣ₑ ofInt (Ai * Ai) := by
          have h1 : π ∣ₑ (ofInt (-(Ai * Ai)) * rho) := by
            rw [← hlinA]
            exact dvdE_add (dvdE_mul_left (omega2 - 1) hπZ) (dvdE_mul_left (1 - omega) hπZc)
          rcases hπ.2.2 _ _ h1 with hAm | hr
          · exact dvdE_trans hAm ⟨ofInt (-1), by rw [← ofInt_mul]; congr 1; omega⟩
          · exact absurd hr hnot_π_rho
        have hcop_sq : Nat.Coprime (A * A) (B * B) :=
          Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop hcop) (Nat.Coprime.mul_right hcop hcop)
        obtain ⟨u_int, v_int, huv⟩ := int_bezout_of_nat_coprime (B * B) (A * A) hcop_sq
        have hAA : ofInt (Ai * Ai) = ofInt ((A * A : Nat) : Int) := rfl
        have hBB : ofInt (Bi * Bi) = ofInt ((B * B : Nat) : Int) := rfl
        rw [hAA] at hπ_A; rw [hBB] at hπ_B
        have hπ_one : π ∣ₑ (1 : EInt) := by
          have := dvdE_add (dvdE_mul_left (ofInt u_int) hπ_A) (dvdE_mul_left (ofInt v_int) hπ_B)
          rw [← ofInt_mul, ← ofInt_mul, ← ofInt_add, huv] at this
          exact this
        rcases hπ_one with ⟨winv, hwinv⟩
        exact hπ.2.1 ⟨winv, hwinv.symm⟩
      obtain ⟨u1, W0, _, _, hu1, _, hZ_W0, _⟩ :=
        coprimeE_mul_eq_unit_mul_pow (by decide : 1 ≤ 2) hcop_Z ⟨1, one_mul 1⟩ hZ_prod
      obtain ⟨vu, _, hvu_cases⟩ := unit_eq_pm_sq hu1
      have hZ_sq : ∃ W : EInt, Z = W ^ (2 : Nat) := by
        rcases hvu_cases with rfl | rfl
        · exact ⟨vu * W0, by rw [hZ_W0, ← mul_pow]⟩
        · exfalso
          obtain ⟨W1, hW1_def⟩ : ∃ W1 : EInt, W1 = vu * W0 := ⟨_, rfl⟩
          have hneg : Z = -(W1 * W1) := by
            rw [hZ_W0, neg_mul, ← mul_pow, ← hW1_def, pow_two]
          have hre : (A : Int) * (A : Int) - σ * ((B : Int) * (B : Int)) = -(W1.re * W1.re - W1.im * W1.im) :=
            congrArg EInt.re hneg
          have him : σ * ((B : Int) * (B : Int)) = -(W1.re * W1.im + W1.im * W1.re - W1.im * W1.im) :=
            congrArg EInt.im hneg
          have hmod3 : ((A * A : Nat) : Int) + (W1.re + W1.im) * (W1.re + W1.im) =
              3 * (W1.im * W1.im) := by
            rw [nat_cast_mul]; grind
          have hA2_3 : (A * A) % 3 = 1 := by
            rcases nat_sq_mod3 A with h0 | h1
            · exfalso; exact hA3 (nat_mod_zero_of_dvd (dvd_three_of_sq_mod3_zero h0))
            · exact h1
          let t3 := (W1.re + W1.im) % 3
          have ht0 : 0 ≤ t3 ∧ t3 < 3 :=
            ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
          have htm := Int.mul_emod (W1.re + W1.im) (W1.re + W1.im) 3
          change _ = (t3 * t3) % 3 at htm
          have htc : t3 = 0 ∨ t3 = 1 ∨ t3 = 2 := by omega
          rcases htc with h | h | h <;> rw [h] at htm <;> omega
      rcases hZ_sq with ⟨W_raw, hZW_raw⟩
      have hexW : ∃ W : EInt, Z = W ^ (2 : Nat) ∧ 0 ≤ W.im := by
        by_cases hw : 0 ≤ W_raw.im
        · exact ⟨W_raw, hZW_raw, hw⟩
        · refine ⟨-W_raw, ?_, by simp; omega⟩
          rw [pow_two] at hZW_raw
          rw [pow_two, hZW_raw]
          apply ext <;> simp <;> grind
      rcases hexW with ⟨W, hZW, hW_im_nn⟩
      let x : Int := W.re
      obtain ⟨yn, hy_eq⟩ : ∃ yn : Nat, W.im = (yn : Int) := ⟨W.im.toNat, by omega⟩
      have hZW2 : Z = W * W := by rw [← pow_two]; exact hZW
      have hB_im : σ * (Bi * Bi) = W.im * (2 * x - W.im) := by
        have him : σ * (Bi * Bi) = W.re * W.im + W.im * W.re - W.im * W.im := congrArg EInt.im hZW2
        dsimp only [x]; grind
      have hA_sum : Ai * Ai = (x + W.im) * (x + W.im) - 3 * (W.im * W.im) := by
        have hre : Ai * Ai - σ * (Bi * Bi) = W.re * W.re - W.im * W.im := congrArg EInt.re hZW2
        have him : σ * (Bi * Bi) = W.re * W.im + W.im * W.re - W.im * W.im := congrArg EInt.im hZW2
        dsimp only [x]; grind
      have hyn_pos : 1 ≤ yn := by
        by_contra h0
        have hz : yn = 0 := by omega
        rw [hy_eq, hz] at hB_im
        simp at hB_im
        have hBi_pos : 0 < Bi * Bi := Int.mul_pos (by dsimp [Bi]; omega) (by dsimp [Bi]; omega)
        rcases hσ with rfl | rfl <;> omega
      have hcop_xy : Nat.Coprime x.natAbs yn := by
        apply nat_coprime_of_no_common_prime
        intro p hp hpx hpy
        obtain ⟨kx, hkx⟩ := int_dvd_iff_natAbs.mpr hpx
        obtain ⟨ky, hky⟩ : (p : Int) ∣ W.im := by
          rcases hpy with ⟨k, hk⟩; rw [hy_eq, hk, nat_cast_mul]; exact ⟨(k : Int), rfl⟩
        have hp_A2 : p ∣ A * A := by
          have hint : (p : Int) ∣ ((A * A : Nat) : Int) := by
            rw [nat_cast_mul]
            change (p : Int) ∣ Ai * Ai
            rw [hA_sum, hkx, hky]
            exact ⟨(p : Int) * ((kx + ky) * (kx + ky) - 3 * (ky * ky)), by grind⟩
          exact int_dvd_iff_natAbs.mp hint
        have hp_B2 : p ∣ B * B := by
          have hint : (p : Int) ∣ ((B * B : Nat) : Int) := by
            rw [nat_cast_mul]
            have hBB : Bi * Bi = σ * (σ * (Bi * Bi)) := by rw [← Int.mul_assoc, hσ2, Int.one_mul]
            change (p : Int) ∣ Bi * Bi
            rw [hBB, hB_im, hkx, hky]
            exact ⟨σ * ky * (2 * (p : Int) * kx - (p : Int) * ky), by grind⟩
          exact int_dvd_iff_natAbs.mp hint
        exact nat_not_common_prime hcop hp (nat_prime_dvd_sq hp hp_A2) (nat_prime_dvd_sq hp hp_B2)
      by_cases hyn_odd : yn % 2 = 1
      · -- Case 1: yn is ODD
        let zn_int : Int := σ * (2 * x - W.im)
        have hzn_prod_int : (yn : Int) * zn_int = ((B * B : Nat) : Int) := by
          rw [nat_cast_mul, ← hy_eq]; dsimp [zn_int, Bi] at hB_im ⊢
          have h1 : W.im * (σ * (2 * x - W.im)) = σ * (W.im * (2 * x - W.im)) := by grind
          rw [h1, ← hB_im, ← Int.mul_assoc, hσ2, Int.one_mul]
        have hzn_pos : 0 < zn_int := by
          have hBB_pos : 0 < ((B * B : Nat) : Int) := by
            have := Nat.mul_le_mul hB1 hB1; omega
          by_contra hle
          have hle0 : zn_int ≤ 0 := by omega
          have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (yn : Int)) hle0
          omega
        obtain ⟨zn, hzn_eq⟩ : ∃ zn : Nat, zn_int = (zn : Int) := ⟨zn_int.toNat, by omega⟩
        have hprod_B2 : yn * zn = B ^ 2 := by
          rw [hzn_eq, ← nat_cast_mul] at hzn_prod_int
          have hb2 : B ^ 2 = B * B := by simp [Nat.pow_succ]
          rw [hb2]; omega
        have hcop_yz : Nat.Coprime yn zn := by
          apply nat_coprime_of_no_common_prime
          intro p hp hpy hpz
          have hp_2x : (p : Int) ∣ 2 * x := by
            rcases hpy with ⟨ky, hky⟩
            rcases hpz with ⟨kz, hkz⟩
            have h1 : 2 * x = σ * zn_int + W.im := by
              dsimp [zn_int]; rw [← Int.mul_assoc, hσ2, Int.one_mul]; omega
            rw [h1, hzn_eq, hy_eq, hky, hkz, nat_cast_mul, nat_cast_mul]
            exact ⟨σ * (kz : Int) + (ky : Int), by grind⟩
          have hp_2x_nat : p ∣ 2 * x.natAbs := by
            have h := int_dvd_iff_natAbs.mp hp_2x
            rwa [Int.natAbs_mul] at h
          rcases nat_prime_dvd_mul hp hp_2x_nat with hp2 | hpx
          · rcases nat_prime_two.2 p hp2 with h1 | rfl
            · have := hp.1; omega
            · rcases hpy with ⟨c, hc⟩; omega
          · exact nat_not_common_prime (Nat.Coprime.symm hcop_xy) hp hpy hpx
        obtain ⟨r, s, hr_eq, hs_eq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_yz hprod_B2
        have hrs_B : r * s = B :=
          nat_eq_of_pow_eq (by decide : 1 ≤ 2) (by rw [Nat.mul_pow, ← hr_eq, ← hs_eq, hprod_B2])
        have hB_rs_pos : 1 ≤ r * s := by rw [hrs_B]; exact hB1
        have hr1 : 1 ≤ r := pos_of_mul_pos_left hB_rs_pos
        have hs1 : 1 ≤ s := pos_of_mul_pos_right hB_rs_pos
        have hcop_sr : Nat.Coprime s r := by
          apply nat_coprime_of_no_common_prime
          intro p hp hps hpr
          have hpr2 : p ∣ yn := by rw [hr_eq]; rcases hpr with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
          have hps2 : p ∣ zn := by rw [hs_eq]; rcases hps with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
          exact nat_not_common_prime hcop_yz hp hpr2 hps2
        have hQ2 : (s : Int) ^ (4 : Nat) + 6 * σ * ((s : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
            3 * ((r : Int) ^ (4 : Nat)) = (2 * Ai) * (2 * Ai) := by
          have h2x_eq : 2 * x = ((r * r : Nat) : Int) + σ * ((s * s : Nat) : Int) := by
            have h1 : 2 * x = W.im + σ * zn_int := by
              dsimp [zn_int]; rw [← Int.mul_assoc, hσ2, Int.one_mul]; omega
            rw [h1, hy_eq, hzn_eq, hr_eq, hs_eq]
            simp [Nat.pow_succ]
          have hy_r2 : W.im = ((r * r : Nat) : Int) := by rw [hy_eq, hr_eq]; simp [Nat.pow_succ]
          have h4A : (2 * Ai) * (2 * Ai) = (2 * x + 2 * W.im) * (2 * x + 2 * W.im) - 12 * (W.im * W.im) := by
            have : (2 * Ai) * (2 * Ai) = 4 * (Ai * Ai) := by grind
            rw [this, hA_sum]; grind
          rw [h4A, h2x_eq, hy_r2]
          simp [nat_cast_mul, Int.pow_succ]
          grind
        obtain ⟨A', B', C', hA'1, hB'1, hcop', hA'3, hA'B'_r, hQ1'⟩ :=
          q2_to_q1_step hσ hs1 hr1 hcop_sr hQ2
        by_cases hfixed : A = 1 ∧ s = 1
        · rcases hfixed with ⟨hA_eq1, hs_eq1⟩
          have hAi1 : Ai = 1 := by dsimp [Ai]; rw [hA_eq1]; rfl
          rw [hAi1, hs_eq1] at hQ2
          rw [hs_eq1, Nat.mul_one] at hrs_B
          rcases hσ with rfl | rfl
          · have hB_eq1 : B = 1 := by
              rw [← hrs_B]
              by_cases hr2 : 2 ≤ r
              · have hr2_4 : 4 ≤ r * r := Nat.mul_le_mul hr2 hr2
                have hri : (4 : Int) ≤ (r : Int) * (r : Int) := by
                  have hc : (4 : Int) ≤ ((r * r : Nat) : Int) := by omega
                  rwa [nat_cast_mul] at hc
                have hmul := Int.mul_le_mul_of_nonneg_left hri (int_sq_nonneg (r : Int))
                simp [Int.pow_succ] at hQ2
                grind
              · omega
            exact ⟨rfl, hA_eq1, hB_eq1⟩
          · have hr1_int : (1 : Int) ≤ (r : Int) := by omega
            have hr2_1 : (1 : Int) ≤ (r : Int) * (r : Int) :=
              Int.mul_le_mul hr1_int hr1_int (by decide) (by omega)
            have hr4_nn : (0 : Int) ≤ ((r : Int) * (r : Int)) * ((r : Int) * (r : Int)) :=
              Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
            simp [Int.pow_succ] at hQ2
            grind
        · have hlt_n : A' * B' < n := by
            rw [hA'B'_r, ← hABn, ← hrs_B]
            by_cases hA_gt1 : 2 ≤ A
            · have hrs_pos : 1 ≤ r * s := Nat.mul_le_mul hr1 hs1
              have h1 : r ≤ r * s := Nat.le_mul_of_pos_right r hs1
              have h2 : 1 * (r * s) < A * (r * s) := Nat.mul_lt_mul_of_pos_right (by omega) hrs_pos
              omega
            · have hA_eq1 : A = 1 := by omega
              have hs_gt1 : 2 ≤ s := by omega
              rw [hA_eq1, Nat.one_mul]
              have : r * 1 < r * s := Nat.mul_lt_mul_of_pos_left (by omega) hr1
              omega
          obtain ⟨hσ1, hA'1_eq, hB'1_eq⟩ := ih (A' * B') hlt_n σ A' B' C' rfl hσ hA'1 hB'1 hcop' hA'3 hQ1'
          have hr_eq1 : r = 1 := by rw [← hA'B'_r, hA'1_eq, hB'1_eq]
          rw [hσ1, hr_eq1] at hQ2
          have h12 : (((s * s : Nat) : Int) + 3 - 2 * Ai) * (((s * s : Nat) : Int) + 3 + 2 * Ai) = 12 := by
            rw [nat_cast_mul]
            simp [Int.pow_succ] at hQ2 ⊢
            grind
          have hd2_ge6 : 6 ≤ ((s * s : Nat) : Int) + 3 + 2 * Ai := by
            have : 1 ≤ s * s := Nat.mul_le_mul hs1 hs1
            dsimp [Ai]; omega
          have hd1_pos : 1 ≤ ((s * s : Nat) : Int) + 3 - 2 * Ai := by
            by_contra hle0
            have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : ((s * s : Nat) : Int) + 3 - 2 * Ai ≤ 0) (by omega : 0 ≤ ((s * s : Nat) : Int) + 3 + 2 * Ai)
            omega
          have hd1_le2 : ((s * s : Nat) : Int) + 3 - 2 * Ai ≤ 2 := by
            by_contra hgt2
            have := Int.mul_le_mul (by omega : 3 ≤ ((s * s : Nat) : Int) + 3 - 2 * Ai) hd2_ge6 (by decide) (by omega)
            omega
          have hd1_cases : ((s * s : Nat) : Int) + 3 - 2 * Ai = 1 ∨ ((s * s : Nat) : Int) + 3 - 2 * Ai = 2 := by omega
          rcases hd1_cases with hd1 | hd2
          · rw [hd1, Int.one_mul] at h12
            omega
          · rw [hd2] at h12
            have hd2_6 : ((s * s : Nat) : Int) + 3 + 2 * Ai = 6 := by omega
            have hA_1 : A = 1 := by dsimp [Ai] at hd2 hd2_6; omega
            have hs2_1 : s * s = 1 := by omega
            have hs_1 : s = 1 := by
              by_cases hs2 : 2 ≤ s
              · have := Nat.mul_le_mul hs2 hs2; omega
              · omega
            exact absurd ⟨hA_1, hs_1⟩ hfixed
      · -- Case 2: yn is EVEN
        obtain ⟨y1, hy1_2⟩ : ∃ y1, yn = 2 * y1 := ⟨yn / 2, by omega⟩
        have hy1_pos : 1 ≤ y1 := by omega
        have hB_even : B % 2 = 0 := by
          have h2_B2 : 2 ∣ B * B := by
            have hint : (((B * B : Nat) : Int)) % 2 = 0 := by
              rw [nat_cast_mul]
              have hBB : Bi * Bi = σ * (W.im * (2 * x - W.im)) := by
                rw [← hB_im, ← Int.mul_assoc, hσ2, Int.one_mul]
              change (Bi * Bi) % 2 = 0
              rw [hBB, hy_eq, hy1_2, nat_cast_mul]
              have hfac2 : σ * (((2 : Nat) : Int) * (y1 : Int) * (2 * x - ((2 : Nat) : Int) * (y1 : Int))) =
                  2 * (σ * (y1 : Int) * (2 * x - 2 * (y1 : Int))) := by
                change σ * ((2 * (y1 : Int)) * (2 * x - 2 * (y1 : Int))) = _
                grind
              rw [hfac2]; omega
            exact ⟨(B * B) / 2, by omega⟩
          exact nat_mod_zero_of_dvd (nat_prime_dvd_sq nat_prime_two h2_B2)
        obtain ⟨B1, hB1_2⟩ : ∃ B1, B = 2 * B1 := ⟨B / 2, by omega⟩
        have hB1_pos : 1 ≤ B1 := by omega
        let zn_int : Int := σ * (x - (y1 : Int))
        have hprod_int : (y1 : Int) * zn_int = ((B1 * B1 : Nat) : Int) := by
          have h1 : 4 * ((y1 : Int) * zn_int) = σ * (σ * (Bi * Bi)) := by
            rw [hB_im, hy_eq, hy1_2, nat_cast_mul]; dsimp [zn_int]
            change 4 * ((y1 : Int) * (σ * (x - (y1 : Int)))) =
                σ * ((2 * (y1 : Int)) * (2 * x - 2 * (y1 : Int)))
            grind
          rw [← Int.mul_assoc σ σ, hσ2, Int.one_mul] at h1
          have hBi_4 : Bi * Bi = 4 * ((B1 * B1 : Nat) : Int) := by
            change (B : Int) * (B : Int) = 4 * ((B1 * B1 : Nat) : Int)
            rw [hB1_2, nat_cast_mul, nat_cast_mul]
            change (2 * (B1 : Int)) * (2 * (B1 : Int)) = 4 * ((B1 : Int) * (B1 : Int))
            grind
          rw [hBi_4] at h1; omega
        have hzn_pos : 0 < zn_int := by
          have hB1_sq : 0 < ((B1 * B1 : Nat) : Int) := by
            have := Nat.mul_le_mul hB1_pos hB1_pos; omega
          by_contra hle
          have hle0 : zn_int ≤ 0 := by omega
          have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (y1 : Int)) hle0
          omega
        obtain ⟨zn, hzn_eq⟩ : ∃ zn : Nat, zn_int = (zn : Int) := ⟨zn_int.toNat, by omega⟩
        have hprod_B1 : y1 * zn = B1 ^ 2 := by
          rw [hzn_eq, ← nat_cast_mul] at hprod_int
          have hb2 : B1 ^ 2 = B1 * B1 := by simp [Nat.pow_succ]
          rw [hb2]; omega
        have hcop_y1z : Nat.Coprime y1 zn := by
          apply nat_coprime_of_no_common_prime
          intro p hp hpy1 hpz
          have hpx_int : (p : Int) ∣ x := by
            rcases hpy1 with ⟨ky, hky⟩
            rcases hpz with ⟨kz, hkz⟩
            have hx_eq : x = σ * zn_int + (y1 : Int) := by
              dsimp [zn_int]; rw [← Int.mul_assoc, hσ2, Int.one_mul]; omega
            rw [hx_eq, hzn_eq, hky, hkz, nat_cast_mul, nat_cast_mul]
            exact ⟨σ * (kz : Int) + (ky : Int), by grind⟩
          have hpx_nat : p ∣ x.natAbs := int_dvd_iff_natAbs.mp hpx_int
          exact nat_not_common_prime hcop_xy hp hpx_nat (by rw [hy1_2]; exact Nat.dvd_mul_left_of_dvd hpy1 2)
        obtain ⟨r, s, hr_eq, hs_eq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_y1z hprod_B1
        have hrs_B1 : r * s = B1 :=
          nat_eq_of_pow_eq (by decide : 1 ≤ 2) (by rw [Nat.mul_pow, ← hr_eq, ← hs_eq, hprod_B1])
        have hB1_rs_pos : 1 ≤ r * s := by rw [hrs_B1]; exact hB1_pos
        have hr1 : 1 ≤ r := pos_of_mul_pos_left hB1_rs_pos
        have hs1 : 1 ≤ s := pos_of_mul_pos_right hB1_rs_pos
        have hcop_sr : Nat.Coprime s r := by
          apply nat_coprime_of_no_common_prime
          intro p hp hps hpr
          have hpr2 : p ∣ y1 := by rw [hr_eq]; rcases hpr with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
          have hps2 : p ∣ zn := by rw [hs_eq]; rcases hps with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
          exact nat_not_common_prime hcop_y1z hp hpr2 hps2
        have hQ2 : (s : Int) ^ (4 : Nat) + 6 * σ * ((s : Int) ^ (2 : Nat)) * ((r : Int) ^ (2 : Nat)) -
            3 * ((r : Int) ^ (4 : Nat)) = Ai * Ai := by
          have hx_eq : x = ((r * r : Nat) : Int) + σ * ((s * s : Nat) : Int) := by
            have h1 : x = (y1 : Int) + σ * zn_int := by
              dsimp [zn_int]; rw [← Int.mul_assoc, hσ2, Int.one_mul]; omega
            rw [h1, hzn_eq, hr_eq, hs_eq]; simp [Nat.pow_succ]
          have hy_2r2 : W.im = 2 * ((r * r : Nat) : Int) := by
            rw [hy_eq, hy1_2, hr_eq, nat_cast_mul]; simp [Nat.pow_succ]
          rw [hA_sum, hx_eq, hy_2r2]
          simp [nat_cast_mul, Int.pow_succ]
          grind
        obtain ⟨A', B', C', hA'1, hB'1, hcop', hA'3, hA'B'_r, hQ1'⟩ :=
          q2_to_q1_step hσ hs1 hr1 hcop_sr hQ2
        have hlt_n : A' * B' < n := by
          rw [hA'B'_r, ← hABn, hB1_2]
          have hr_le : r ≤ B1 := by rw [← hrs_B1]; exact Nat.le_mul_of_pos_right r hs1
          have hB1_lt : B1 < A * (2 * B1) := by
            have : 1 * (2 * B1) ≤ A * (2 * B1) := Nat.mul_le_mul_right (2 * B1) hA1
            omega
          omega
        obtain ⟨hσ1, hA'1_eq, hB'1_eq⟩ :=
          ih (A' * B') hlt_n σ A' B' C' rfl hσ hA'1 hB'1 hcop' hA'3 hQ1'
        have hr_eq1 : r = 1 := by rw [← hA'B'_r, hA'1_eq, hB'1_eq]
        rw [hσ1, hr_eq1] at hQ2
        have h12 : (((s * s : Nat) : Int) + 3 - Ai) * (((s * s : Nat) : Int) + 3 + Ai) = 12 := by
          rw [nat_cast_mul]
          simp [Int.pow_succ] at hQ2 ⊢
          grind
        have hd2_ge5 : 5 ≤ ((s * s : Nat) : Int) + 3 + Ai := by
          have : 1 ≤ s * s := Nat.mul_le_mul hs1 hs1
          dsimp [Ai]; omega
        have hd1_pos : 1 ≤ ((s * s : Nat) : Int) + 3 - Ai := by
          by_contra hle0
          have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : ((s * s : Nat) : Int) + 3 - Ai ≤ 0) (by omega : 0 ≤ ((s * s : Nat) : Int) + 3 + Ai)
          omega
        have hd1_le2 : ((s * s : Nat) : Int) + 3 - Ai ≤ 2 := by
          by_contra hgt2
          have := Int.mul_le_mul (by omega : 3 ≤ ((s * s : Nat) : Int) + 3 - Ai) hd2_ge5 (by decide) (by omega)
          omega
        have hd1_cases : ((s * s : Nat) : Int) + 3 - Ai = 1 ∨ ((s * s : Nat) : Int) + 3 - Ai = 2 := by omega
        rcases hd1_cases with hd1 | hd2
        · rw [hd1, Int.one_mul] at h12
          omega
        · rw [hd2] at h12
          have hd2_6 : ((s * s : Nat) : Int) + 3 + Ai = 6 := by omega
          have hA_2 : A = 2 := by dsimp [Ai] at hd2 hd2_6; omega
          exfalso
          exact nat_not_common_prime hcop nat_prime_two
            (by rw [hA_2]; exact ⟨1, by omega⟩) (by rw [hB1_2]; exact ⟨B1, rfl⟩)
  exact fun {σ A B C} hσ hA hB hcop hA3 heq => wf (A * B) σ A B C rfl hσ hA hB hcop hA3 heq

/-- Complete classification of homogeneous points on `E_σ(ℚ): V² = U³ + σ Z⁶` (`Z ≥ 1`). -/
theorem homogeneous_euler_E_sigma :
    ∀ {σ U V : Int} {Z : Nat},
      IsSign σ → 1 ≤ Z →
      V * V = U * U * U + σ * ((Z : Int) ^ (6 : Nat)) →
      (σ = 1 ∧ (U = -((Z : Int) ^ (2 : Nat)) ∨ U = 0 ∨ U = 2 * ((Z : Int) ^ (2 : Nat)))) ∨
      (σ = -1 ∧ U = (Z : Int) ^ (2 : Nat)) := by
  intro σ U V Z
  induction Z using Nat.strongRecOn generalizing U V with
  | ind Z ih =>
    intro hσ hZ1 heq
    by_cases hcop : Nat.Coprime U.natAbs Z
    · let Zi : Int := (Z : Int)
      let pi : Int := U + σ * (Zi * Zi)
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
      have hfac : V * V = pi * (pi * pi - 3 * σ * pi * (Zi * Zi) + 3 * (Zi * Zi * Zi * Zi)) := by
        rw [heq]; dsimp [pi, Zi]; simp [Int.pow_succ]; grind
      by_cases hpi0 : pi = 0
      · dsimp [pi, Zi] at hpi0
        rcases hσ with rfl | rfl
        · left; refine ⟨rfl, .inl ?_⟩; simp [Int.pow_succ]; omega
        · right; refine ⟨rfl, ?_⟩; simp [Int.pow_succ]; omega
      · have hquad_pos : 0 < pi * pi - 3 * σ * pi * (Zi * Zi) + 3 * (Zi * Zi * Zi * Zi) := by
          have h4 : 4 * (pi * pi - 3 * σ * pi * (Zi * Zi) + 3 * (Zi * Zi * Zi * Zi)) =
              (2 * pi - 3 * σ * (Zi * Zi)) * (2 * pi - 3 * σ * (Zi * Zi)) +
              3 * ((Zi * Zi) * (Zi * Zi)) := by grind
          have h1 := int_sq_nonneg (2 * pi - 3 * σ * (Zi * Zi))
          have h2 : 0 < (Zi * Zi) * (Zi * Zi) :=
            Int.mul_pos (Int.mul_pos (by dsimp [Zi]; omega) (by dsimp [Zi]; omega))
                        (Int.mul_pos (by dsimp [Zi]; omega) (by dsimp [Zi]; omega))
          omega
        have hpi_pos : 0 < pi := by
          by_contra hle
          have hneg : pi < 0 := by omega
          have := Int.mul_neg_of_neg_of_pos hneg hquad_pos
          have := int_sq_nonneg V
          omega
        obtain ⟨pn, hpi_eq⟩ : ∃ pn : Nat, pi = (pn : Int) := ⟨pi.toNat, by omega⟩
        have hpn_pos : 1 ≤ pn := by omega
        obtain ⟨qn, hqn_eq⟩ : ∃ qn : Nat, (qn : Int) = pi * pi - 3 * σ * pi * (Zi * Zi) + 3 * (Zi * Zi * Zi * Zi) :=
          ⟨(pi * pi - 3 * σ * pi * (Zi * Zi) + 3 * (Zi * Zi * Zi * Zi)).toNat, by omega⟩
        obtain ⟨vn, hvn_def⟩ : ∃ vn : Nat, vn = V.natAbs := ⟨V.natAbs, rfl⟩
        have hvv_eq : V * V = ((vn * vn : Nat) : Int) := by
          rw [nat_cast_mul, hvn_def]; exact (int_natAbs_sq V).symm
        have hnat_prod : pn * qn = vn ^ 2 := by
          have hint : ((pn * qn : Nat) : Int) = ((vn * vn : Nat) : Int) := by
            rw [nat_cast_mul, ← hpi_eq, hqn_eq, ← hfac, hvv_eq]
          have hv2 : vn ^ 2 = vn * vn := by simp [Nat.pow_succ]
          rw [hv2]; omega
        have hcop_pZ : Nat.Coprime pn Z := by
          apply nat_coprime_of_no_common_prime
          intro p hp hpp hpZ
          have hpU_int : (p : Int) ∣ U := by
            rcases hpp with ⟨kp, hkp⟩
            rcases hpZ with ⟨kZ, hkZ⟩
            have hU_eq : U = pi - σ * (Zi * Zi) := by dsimp [pi]; omega
            rw [hU_eq, hpi_eq, hkp]; dsimp [Zi]; rw [hkZ]
            exact ⟨(kp : Int) - σ * ((p * kZ * kZ : Nat) : Int), by simp [nat_cast_mul]; grind⟩
          have hpU_nat : p ∣ U.natAbs := int_dvd_iff_natAbs.mp hpU_int
          exact nat_not_common_prime hcop hp hpU_nat hpZ
        by_cases h3p : pn % 3 = 0
        · obtain ⟨p1, rfl⟩ : ∃ p1, pn = 3 * p1 := ⟨pn / 3, by omega⟩
          have hp1_pos : 1 ≤ p1 := by omega
          have hZ_not3 : Z % 3 ≠ 0 := fun hZ0 =>
            nat_not_common_prime hcop_pZ nat_prime_three ⟨p1, rfl⟩ ⟨Z / 3, by omega⟩
          have h3_vn : 3 ∣ vn := nat_prime_dvd_sq (w := vn) nat_prime_three ⟨p1 * qn, by
            have : vn * vn = vn ^ 2 := by simp [Nat.pow_succ]
            rw [this, ← hnat_prod]; grind⟩
          rcases h3_vn with ⟨v1, rfl⟩
          have h3_qn : p1 * qn = 3 * (v1 * v1) :=
            Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by
              have h9 : (3 * v1) ^ 2 = 3 * (3 * (v1 * v1)) := by simp [Nat.pow_succ]; grind
              rw [← Nat.mul_assoc, hnat_prod, h9])
          let q1_int : Int := 3 * ((p1 : Int) * (p1 : Int)) - 3 * σ * (p1 : Int) * (Zi * Zi) +
              (Zi * Zi * Zi * Zi)
          have h3q1 : (qn : Int) = 3 * q1_int := by
            rw [hqn_eq, hpi_eq, show q1_int = 3 * ((p1 : Int) * (p1 : Int)) - 3 * σ * (p1 : Int) * (Zi * Zi) + (Zi * Zi * Zi * Zi) from rfl, nat_cast_mul]
            grind
          obtain ⟨q1, hq1_eq⟩ : ∃ q1 : Nat, q1_int = (q1 : Int) := ⟨q1_int.toNat, by omega⟩
          have hqn_3q1 : qn = 3 * q1 := by omega
          have hprod1 : p1 * q1 = v1 ^ 2 := by
            rw [hqn_3q1] at h3_qn
            have hv2 : v1 ^ 2 = v1 * v1 := by simp [Nat.pow_succ]
            rw [hv2]
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by
              have : 3 * (p1 * q1) = p1 * (3 * q1) := by grind
              rw [this]; exact h3_qn)
          have hcop_p1q1 : Nat.Coprime p1 q1 := by
            apply nat_coprime_of_no_common_prime
            intro p hp hpp1 hpq1
            have hp_Z4 : (p : Int) ∣ ((Z ^ 4 : Nat) : Int) := by
              rw [nat_cast_pow]
              have hZi4_eq : (Z : Int) ^ (4 : Nat) = Zi * Zi * Zi * Zi := by
                dsimp [Zi]; simp [Int.pow_succ]
              rw [hZi4_eq]
              rcases hpp1 with ⟨kp, hkp⟩
              rcases hpq1 with ⟨kq, hkq⟩
              have hZ4_eq : Zi * Zi * Zi * Zi = q1_int - 3 * ((p1 : Int) * (p1 : Int)) +
                  3 * σ * (p1 : Int) * (Zi * Zi) := by dsimp [q1_int]; omega
              rw [hZ4_eq, hq1_eq, hkq, hkp]
              exact ⟨(kq : Int) - 3 * ((p * kp * kp : Nat) : Int) + 3 * σ * (kp : Int) * (Zi * Zi), by
                simp [nat_cast_mul]; grind⟩
            have hp_Z4_nat : p ∣ Z ^ 4 := int_dvd_iff_natAbs.mp hp_Z4
            exact nat_not_common_prime hcop_pZ hp (Nat.dvd_mul_left_of_dvd hpp1 3)
              (nat_prime_dvd_pow hp 4 hp_Z4_nat)
          obtain ⟨B, C_nat, hB_eq, hC_eq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_p1q1 hprod1
          have hB1 : 1 ≤ B := pos_of_pow_pos (by decide : 1 ≤ 2) (by rw [← hB_eq]; exact hp1_pos)
          have hcop_ZB : Nat.Coprime Z B := by
            apply nat_coprime_of_no_common_prime
            intro p hp hpZ hpB
            have hpp1 : p ∣ p1 := by rw [hB_eq]; rcases hpB with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
            exact nat_not_common_prime hcop_pZ hp (Nat.dvd_mul_left_of_dvd hpp1 3) hpZ
          have hQ1 : (Z : Int) ^ (4 : Nat) - 3 * σ * ((Z : Int) ^ (2 : Nat)) * ((B : Int) ^ (2 : Nat)) +
              3 * ((B : Int) ^ (4 : Nat)) = (C_nat : Int) * (C_nat : Int) := by
            have h1 : ((C_nat * C_nat : Nat) : Int) = q1_int := by
              rw [hq1_eq, hC_eq]; simp [Nat.pow_succ]
            dsimp [q1_int, Zi] at h1
            rw [hB_eq] at h1
            simp [Nat.pow_succ, Int.pow_succ, nat_cast_mul] at h1 ⊢
            grind
          have ⟨hσ1, hZ_eq1, hB_eq1⟩ := euler_quartic_q1_unique hσ hZ1 hB1 hcop_ZB hZ_not3 hQ1
          have hpi_unfold : U + σ * ((Z : Int) * (Z : Int)) = ((3 * p1 : Nat) : Int) := hpi_eq
          rw [hB_eq1] at hB_eq
          have hp1_1 : p1 = 1 := by simpa using hB_eq
          rw [hσ1, hZ_eq1, hp1_1] at hpi_unfold
          rw [hσ1, hZ_eq1]
          left; refine ⟨rfl, .inr (.inr ?_)⟩
          simp [Int.pow_succ] at hpi_unfold ⊢; omega
        · have hcop_pq : Nat.Coprime pn qn := by
            apply nat_coprime_of_no_common_prime
            intro p hp hpp hpq
            have hp_3Z4 : (p : Int) ∣ ((3 * (Z ^ 4) : Nat) : Int) := by
              rw [nat_cast_mul, nat_cast_pow]
              have hZi4_eq : ((3 : Nat) : Int) * ((Z : Int) ^ (4 : Nat)) = 3 * (Zi * Zi * Zi * Zi) := by
                dsimp [Zi]; simp [Int.pow_succ]
              rw [hZi4_eq]
              rcases hpp with ⟨kp, hkp⟩
              rcases hpq with ⟨kq, hkq⟩
              have h3Z4 : 3 * (Zi * Zi * Zi * Zi) = (qn : Int) - pi * pi + 3 * σ * pi * (Zi * Zi) := by
                rw [hqn_eq]; omega
              rw [h3Z4, hpi_eq, hkp, hkq]
              exact ⟨(kq : Int) - ((p * kp * kp : Nat) : Int) + 3 * σ * (kp : Int) * (Zi * Zi), by
                simp [nat_cast_mul]; grind⟩
            have hp_3Z4_nat : p ∣ 3 * (Z ^ 4) := int_dvd_iff_natAbs.mp hp_3Z4
            rcases nat_prime_dvd_mul hp hp_3Z4_nat with hp3 | hpZ4
            · rcases nat_prime_three.2 p hp3 with h1 | rfl
              · have := hp.1; omega
              · exact h3p (nat_mod_zero_of_dvd hpp)
            · exact nat_not_common_prime hcop_pZ hp hpp (nat_prime_dvd_pow hp 4 hpZ4)
          obtain ⟨A, C_nat, hA_eq, hC_eq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_pq hnat_prod
          have hA1 : 1 ≤ A := pos_of_pow_pos (by decide : 1 ≤ 2) (by rw [← hA_eq]; exact hpn_pos)
          have hA_not3 : A % 3 ≠ 0 := by
            intro hA0
            obtain ⟨k, rfl⟩ : ∃ k, A = 3 * k := ⟨A / 3, by omega⟩
            have hfac3 : (3 * k) ^ 2 = 3 * (3 * (k * k)) := by simp [Nat.pow_succ]; grind
            rw [hA_eq, hfac3] at h3p; omega
          have hcop_AZ : Nat.Coprime A Z := by
            apply nat_coprime_of_no_common_prime
            intro p hp hpA hpZ
            have hpp : p ∣ pn := by rw [hA_eq]; rcases hpA with ⟨k, rfl⟩; exact ⟨p * k * k, by simp [Nat.pow_succ]; grind⟩
            exact nat_not_common_prime hcop_pZ hp hpp hpZ
          have hQ1 : (A : Int) ^ (4 : Nat) - 3 * σ * ((A : Int) ^ (2 : Nat)) * ((Z : Int) ^ (2 : Nat)) +
              3 * ((Z : Int) ^ (4 : Nat)) = (C_nat : Int) * (C_nat : Int) := by
            have h1 : ((C_nat * C_nat : Nat) : Int) = (qn : Int) := by rw [hC_eq]; simp [Nat.pow_succ]
            rw [hqn_eq, hpi_eq, hA_eq] at h1
            dsimp [Zi] at h1
            simp [Nat.pow_succ, Int.pow_succ, nat_cast_mul] at h1 ⊢
            grind
          have ⟨hσ1, hA_eq1, hZ_eq1⟩ := euler_quartic_q1_unique hσ hA1 hZ1 hcop_AZ hA_not3 hQ1
          have hpi_unfold : U + σ * ((Z : Int) * (Z : Int)) = (pn : Int) := hpi_eq
          rw [hA_eq1] at hA_eq
          have hpn_1 : pn = 1 := by simpa using hA_eq
          rw [hσ1, hZ_eq1, hpn_1] at hpi_unfold
          left; refine ⟨hσ1, .inr (.inl ?_)⟩
          omega
    · -- Not coprime: cancel prime p ∣ gcd(U.natAbs, Z)
      have hg2 : 2 ≤ Nat.gcd U.natAbs Z := by
        have := Nat.gcd_pos_of_pos_right U.natAbs hZ1
        unfold Nat.Coprime at hcop; omega
      obtain ⟨p, hp, hpg⟩ := exists_nat_prime_dvd hg2
      have hp_pos : 2 ≤ p := hp.1
      obtain ⟨Z1, hZ1_eq⟩ := Nat.dvd_trans hpg (Nat.gcd_dvd_right U.natAbs Z)
      have hZ1_pos : 1 ≤ Z1 := pos_of_mul_pos_right (by rw [← hZ1_eq]; exact hZ1)
      rw [hZ1_eq] at heq ⊢
      obtain ⟨U1, hU1⟩ := int_dvd_iff_natAbs.mpr (Nat.dvd_trans hpg (Nat.gcd_dvd_left U.natAbs Z))
      have hpi_nz : (p : Int) ≠ 0 := by omega
      have hpi2_nz : (p : Int) * (p : Int) ≠ 0 := by
        have := Int.mul_pos (by omega : (0 : Int) < (p : Int)) (by omega : (0 : Int) < (p : Int))
        omega
      have hV_p : (p : Int) ∣ V := int_prime_dvd_sq hp ⟨((p : Int) * (p : Int)) * (U1 * U1 * U1) +
          σ * ((p : Int) ^ (5 : Nat)) * ((Z1 : Int) ^ (6 : Nat)), by
        rw [heq, hU1, nat_cast_mul]; simp [Int.pow_succ]; grind⟩
      rcases hV_p with ⟨V1, rfl⟩
      have hstep1 : V1 * V1 = (p : Int) * (U1 * U1 * U1 + σ * ((p : Int) ^ (3 : Nat)) * ((Z1 : Int) ^ (6 : Nat))) := by
        have hdiff : ((p : Int) * (p : Int)) * (V1 * V1 - (p : Int) * (U1 * U1 * U1 +
            σ * ((p : Int) ^ (3 : Nat)) * ((Z1 : Int) ^ (6 : Nat)))) = 0 := by
          have heq' := heq; rw [hU1, nat_cast_mul] at heq'
          simp [Int.pow_succ] at heq' ⊢; grind
        rcases Int.mul_eq_zero.mp hdiff with hb | h0
        · exact absurd hb hpi2_nz
        · omega
      have hV1_p : (p : Int) ∣ V1 := int_prime_dvd_sq hp ⟨_, hstep1⟩
      rcases hV1_p with ⟨V2, rfl⟩
      have hstep2 : (p : Int) * (V2 * V2) = U1 * U1 * U1 + σ * ((p : Int) ^ (3 : Nat)) * ((Z1 : Int) ^ (6 : Nat)) := by
        have hdiff : (p : Int) * ((p : Int) * (V2 * V2) - (U1 * U1 * U1 +
            σ * ((p : Int) ^ (3 : Nat)) * ((Z1 : Int) ^ (6 : Nat)))) = 0 := by
          have hs1 := hstep1; grind
        rcases Int.mul_eq_zero.mp hdiff with hb | h0
        · exact absurd hb hpi_nz
        · omega
      have hU1_p : (p : Int) ∣ U1 := int_prime_dvd_cube hp ⟨V2 * V2 - σ * ((p : Int) * (p : Int)) * ((Z1 : Int) ^ (6 : Nat)), by
        simp [Int.pow_succ] at hstep2; grind⟩
      rcases hU1_p with ⟨U2, hU2_eq⟩
      rw [hU2_eq] at hU1 hstep2
      have hstep3 : V2 * V2 = ((p : Int) * (p : Int)) * (U2 * U2 * U2 + σ * ((Z1 : Int) ^ (6 : Nat))) := by
        have hdiff : (p : Int) * (V2 * V2 - ((p : Int) * (p : Int)) * (U2 * U2 * U2 + σ * ((Z1 : Int) ^ (6 : Nat)))) = 0 := by
          simp [Int.pow_succ] at hstep2; grind
        rcases Int.mul_eq_zero.mp hdiff with hb | h0
        · exact absurd hb hpi_nz
        · omega
      have hV2_p : (p : Int) ∣ V2 := int_prime_dvd_sq hp ⟨(p : Int) * (U2 * U2 * U2 + σ * ((Z1 : Int) ^ (6 : Nat))), by
        rw [hstep3]; grind⟩
      rcases hV2_p with ⟨V3, rfl⟩
      have hdesc : V3 * V3 = U2 * U2 * U2 + σ * ((Z1 : Int) ^ (6 : Nat)) := by
        have hdiff : ((p : Int) * (p : Int)) * (V3 * V3 - (U2 * U2 * U2 + σ * ((Z1 : Int) ^ (6 : Nat)))) = 0 := by
          grind
        rcases Int.mul_eq_zero.mp hdiff with hb | h0
        · exact absurd hb hpi2_nz
        · omega
      have hlt_Z : Z1 < Z := by
        rw [hZ1_eq]
        have : 1 * Z1 < p * Z1 := Nat.mul_lt_mul_of_pos_right (by omega) hZ1_pos
        omega
      rcases ih Z1 hlt_Z hσ hZ1_pos hdesc with ⟨rfl, hc1⟩ | ⟨rfl, hc2⟩
      · left; refine ⟨rfl, ?_⟩
        rcases hc1 with h1 | h2 | h3
        · left; rw [hU1, h1, nat_cast_mul]; simp [Int.pow_succ]; grind
        · right; left; rw [hU1, h2]; simp
        · right; right; rw [hU1, h3, nat_cast_mul]; simp [Int.pow_succ]; grind
      · right; refine ⟨rfl, ?_⟩
        rw [hU1, hc2, nat_cast_mul]; simp [Int.pow_succ]; grind

/-! ### Explicit 3-Isogeny Exclusion on Twisted Curve `E_σ^(-3)(ℚ): -3 W² = U³ + σ Z⁶` -/

private theorem no_pos_w2_eq_3_z6 :
    ∀ z w : Nat, 1 ≤ z → w * w ≠ 3 * (z ^ 6) := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro w hz1 heq
    have h3w : 3 ∣ w := nat_prime_dvd_sq (w := w) nat_prime_three ⟨z ^ 6, heq⟩
    rcases h3w with ⟨w1, rfl⟩
    have h3_z6 : 3 * (w1 * w1) = z ^ 6 := by
      have : (3 * w1) * (3 * w1) = 3 * (3 * (w1 * w1)) := by grind
      omega
    have h3z : 3 ∣ z := nat_prime_dvd_pow nat_prime_three 6 ⟨w1 * w1, h3_z6.symm⟩
    rcases h3z with ⟨z1, hz1_eq⟩
    have hz1_pos : 1 ≤ z1 := pos_of_mul_pos_right (by rw [← hz1_eq]; exact hz1)
    rw [hz1_eq] at h3_z6
    have h729 : (3 * z1) ^ 6 = 729 * (z1 ^ 6) := by simp [Nat.pow_succ]; grind
    rw [h729] at h3_z6
    have h3_w1 : 3 ∣ w1 := nat_prime_dvd_sq (w := w1) nat_prime_three ⟨81 * (z1 ^ 6), by omega⟩
    rcases h3_w1 with ⟨wa, rfl⟩
    have h3_wa : 3 ∣ wa := nat_prime_dvd_sq (w := wa) nat_prime_three ⟨9 * (z1 ^ 6), by
      have : 3 * ((3 * wa) * (3 * wa)) = 27 * (wa * wa) := by grind
      omega⟩
    rcases h3_wa with ⟨w2, rfl⟩
    have hdesc : w2 * w2 = 3 * (z1 ^ 6) := by
      have : 3 * ((3 * (3 * w2)) * (3 * (3 * w2))) = 243 * (w2 * w2) := by grind
      omega
    exact ih z1 (by rw [hz1_eq]; omega) w2 hz1_pos hdesc

private theorem ring_cubic_pull_p (p u1 z1 : Int)
    (h : (p * u1) * (p * u1) * (p * u1) +
         6 * ((p * u1) * (p * u1)) * ((p * z1) ^ (2 : Nat)) +
         4 * ((p * z1) ^ (6 : Nat)) = 0) :
    (p * p * p) * (u1 * u1 * u1 + p * (6 * (u1 * u1) * (z1 ^ (2 : Nat)) +
      4 * (p * p) * (z1 ^ (6 : Nat)))) = 0 := by
  simp [Int.pow_succ] at h ⊢; grind

private theorem ring_cubic_pull_p2 (p u2 z1 : Int)
    (h : (p * u2) * (p * u2) * (p * u2) +
         p * (6 * ((p * u2) * (p * u2)) * (z1 ^ (2 : Nat)) +
              4 * (p * p) * (z1 ^ (6 : Nat))) = 0) :
    (p * p * p) * (u2 * u2 * u2 + 6 * (u2 * u2) * (z1 ^ (2 : Nat)) +
      4 * (z1 ^ (6 : Nat))) = 0 := by
  grind

private theorem no_cubic_u3_plus_6u2_plus_4 :
    ∀ (u : Int) (z : Nat), 1 ≤ z →
      u * u * u + 6 * (u * u) * ((z : Int) ^ (2 : Nat)) +
        4 * ((z : Int) ^ (6 : Nat)) ≠ 0 := by
  intro u z
  induction z using Nat.strongRecOn generalizing u with
  | ind z ih =>
    intro hz1 heq
    by_cases hcop : Nat.Coprime u.natAbs z
    · have hz_eq1 : z = 1 := by
        by_contra hne1
        obtain ⟨p, hp, hpz⟩ := exists_nat_prime_dvd (by omega : 2 ≤ z)
        have hp_u : (p : Int) ∣ u := by
          apply int_prime_dvd_cube hp
          rcases hpz with ⟨kz, hkz⟩
          refine ⟨-(6 * (u * u) * (p : Int) * ((kz : Int) ^ (2 : Nat)) +
              4 * ((p : Int) ^ (5 : Nat)) * ((kz : Int) ^ (6 : Nat))), ?_⟩
          rw [hkz, nat_cast_mul p kz] at heq
          simp [Int.pow_succ] at heq ⊢
          grind
        exact nat_not_common_prime hcop hp (int_dvd_iff_natAbs.mp hp_u) hpz
      rw [hz_eq1] at heq
      simp [Int.pow_succ] at heq
      by_cases hu1 : 1 ≤ u
      · have hpos : 0 < u * u * u + 6 * (u * u) + 4 := by
          have h1 := int_sq_nonneg u
          have h2 : 0 ≤ u * (u * u) := Int.mul_nonneg (by omega) h1
          have : u * u * u = u * (u * u) := by grind
          omega
        omega
      · by_cases hum7 : u ≤ -7
        · have h49 : 49 ≤ u * u := int_sq_ge_of_le_neg (a := 7) (by decide) hum7
          have hle1 : (u + 6) * (u * u) ≤ (-1) * (u * u) :=
            Int.mul_le_mul_of_nonneg_right (by omega : u + 6 ≤ -1) (int_sq_nonneg u)
          have hrw : u * u * u + 6 * (u * u) = (u + 6) * (u * u) := by grind
          omega
        · have : u = 0 ∨ u = -1 ∨ u = -2 ∨ u = -3 ∨ u = -4 ∨ u = -5 ∨ u = -6 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · have hg2 : 2 ≤ Nat.gcd u.natAbs z := by
        have := Nat.gcd_pos_of_pos_right u.natAbs hz1
        unfold Nat.Coprime at hcop; omega
      obtain ⟨p, hp, hpg⟩ := exists_nat_prime_dvd hg2
      have hp_pos : 2 ≤ p := hp.1
      obtain ⟨z1, hz1_eq⟩ := Nat.dvd_trans hpg (Nat.gcd_dvd_right u.natAbs z)
      have hz1_pos : 1 ≤ z1 := pos_of_mul_pos_right (by rw [← hz1_eq]; exact hz1)
      rw [hz1_eq] at heq
      obtain ⟨u1, hu1⟩ := int_dvd_iff_natAbs.mpr (Nat.dvd_trans hpg (Nat.gcd_dvd_left u.natAbs z))
      have hp3_pos : 0 < (p : Int) * (p : Int) * (p : Int) :=
        Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
      have hstep1 : u1 * u1 * u1 + (p : Int) * (6 * (u1 * u1) * ((z1 : Int) ^ (2 : Nat)) +
          4 * ((p : Int) * (p : Int)) * ((z1 : Int) ^ (6 : Nat))) = 0 := by
        rw [hu1, nat_cast_mul p z1] at heq
        have hmul := ring_cubic_pull_p (p : Int) u1 (z1 : Int) heq
        rcases Int.mul_eq_zero.mp hmul with hb | h0
        · omega
        · exact h0
      obtain ⟨u2, hu2⟩ : (p : Int) ∣ u1 := int_prime_dvd_cube hp
        ⟨-(6 * (u1 * u1) * ((z1 : Int) ^ (2 : Nat)) +
            4 * ((p : Int) * (p : Int)) * ((z1 : Int) ^ (6 : Nat))), by grind⟩
      have hdesc : u2 * u2 * u2 + 6 * (u2 * u2) * ((z1 : Int) ^ (2 : Nat)) +
          4 * ((z1 : Int) ^ (6 : Nat)) = 0 := by
        rw [hu2] at hstep1
        have hmul := ring_cubic_pull_p2 (p : Int) u2 (z1 : Int) hstep1
        rcases Int.mul_eq_zero.mp hmul with hb | h0
        · omega
        · exact h0
      exact ih z1 (by
        rw [hz1_eq]
        have : 1 * z1 < p * z1 := Nat.mul_lt_mul_of_pos_right (by omega) hz1_pos
        omega) u2 hz1_pos hdesc

private theorem no_cubic_u3_eq_neg_4z6 :
    ∀ (u : Int) (z : Nat), 1 ≤ z → u * u * u + 4 * ((z : Int) ^ (6 : Nat)) ≠ 0 := by
  intro u z
  induction z using Nat.strongRecOn generalizing u with
  | ind z ih =>
    intro hz1 heq
    obtain ⟨u1, hu1⟩ : ((2 : Nat) : Int) ∣ u :=
      int_prime_dvd_cube nat_prime_two ⟨-2 * ((z : Int) ^ (6 : Nat)), by change _ = 2 * _; omega⟩
    change u = 2 * u1 at hu1
    rw [hu1] at heq
    have hstep1 : 2 * (u1 * u1 * u1) + (z : Int) ^ (6 : Nat) = 0 := by grind
    have h2_z6 : 2 ∣ z ^ 6 := by
      have : (((z ^ 6 : Nat) : Int)) % 2 = 0 := by
        rw [nat_cast_pow]; omega
      exact ⟨(z ^ 6) / 2, by omega⟩
    obtain ⟨z1, hz1_eq⟩ := nat_prime_dvd_pow nat_prime_two 6 h2_z6
    have hz1_pos : 1 ≤ z1 := pos_of_mul_pos_right (by rw [← hz1_eq]; exact hz1)
    rw [hz1_eq] at hstep1
    have hstep2 : u1 * u1 * u1 + 32 * ((z1 : Int) ^ (6 : Nat)) = 0 := by
      rw [nat_cast_mul] at hstep1
      simp [Int.pow_succ] at hstep1 ⊢; grind
    obtain ⟨u2, hu2⟩ : ((2 : Nat) : Int) ∣ u1 :=
      int_prime_dvd_cube nat_prime_two ⟨-16 * ((z1 : Int) ^ (6 : Nat)), by change _ = 2 * _; omega⟩
    change u1 = 2 * u2 at hu2
    rw [hu2] at hstep2
    have hdesc : u2 * u2 * u2 + 4 * ((z1 : Int) ^ (6 : Nat)) = 0 := by grind
    exact ih z1 (by rw [hz1_eq]; omega) u2 hz1_pos hdesc

private theorem ring_Zn_hom_sq (u z : Int) :
    (3 * u * z) ^ (2 : Nat) = 9 * (u * u) * (z ^ (2 : Nat)) := by
  simp [Int.pow_succ]; grind

private theorem ring_3isog_pos (u w z6 : Int) (h : -3 * (w * w) = u * u * u + 1 * z6) :
    (9 * w * (8 * z6 - u * u * u)) * (9 * w * (8 * z6 - u * u * u)) =
      (-3 * (4 * z6 + u * u * u)) * (-3 * (4 * z6 + u * u * u)) * (-3 * (4 * z6 + u * u * u)) +
      1 * (729 * ((u * u) * (u * u) * (u * u)) * z6) := by
  grind

private theorem ring_3isog_pos_m1 (u z : Int)
    (h : -3 * (4 * (z ^ (6 : Nat)) + u * u * u) = -(9 * (u * u) * (z ^ (2 : Nat)))) :
    (u + z ^ (2 : Nat)) * ((u - 2 * (z ^ (2 : Nat))) * (u - 2 * (z ^ (2 : Nat)))) = 0 := by
  have h3 : -3 * ((u + z ^ (2 : Nat)) * ((u - 2 * (z ^ (2 : Nat))) * (u - 2 * (z ^ (2 : Nat))))) = 0 := by
    simp [Int.pow_succ] at h ⊢; grind
  omega

private theorem ring_3isog_pos_2 (u z : Int)
    (h : -3 * (4 * (z ^ (6 : Nat)) + u * u * u) = 2 * (9 * (u * u) * (z ^ (2 : Nat)))) :
    u * u * u + 6 * (u * u) * (z ^ (2 : Nat)) + 4 * (z ^ (6 : Nat)) = 0 := by
  have h3 : -3 * (u * u * u + 6 * (u * u) * (z ^ (2 : Nat)) + 4 * (z ^ (6 : Nat))) = 0 := by
    grind
  omega

private theorem ring_3isog_neg (u w z6 : Int) (h : -3 * (w * w) = u * u * u + (-1) * z6) :
    (9 * w * (u * u * u + 8 * z6)) * (9 * w * (u * u * u + 8 * z6)) =
      (3 * (4 * z6 - u * u * u)) * (3 * (4 * z6 - u * u * u)) * (3 * (4 * z6 - u * u * u)) +
      (-1) * (729 * ((u * u) * (u * u) * (u * u)) * z6) := by
  grind

private theorem ring_3isog_neg_1 (u z : Int)
    (h : 3 * (4 * (z ^ (6 : Nat)) - u * u * u) = 9 * (u * u) * (z ^ (2 : Nat))) :
    (u - z ^ (2 : Nat)) * ((u + 2 * (z ^ (2 : Nat))) * (u + 2 * (z ^ (2 : Nat)))) = 0 := by
  have h3 : -3 * ((u - z ^ (2 : Nat)) * ((u + 2 * (z ^ (2 : Nat))) * (u + 2 * (z ^ (2 : Nat))))) = 0 := by
    simp [Int.pow_succ] at h ⊢; grind
  omega

private theorem ring_2z2_cube_pos (z : Int) :
    (2 * (z ^ (2 : Nat))) * (2 * (z ^ (2 : Nat))) * (2 * (z ^ (2 : Nat))) + 1 * (z ^ (6 : Nat)) =
      9 * (z ^ (6 : Nat)) := by
  simp [Int.pow_succ]; grind

private theorem ring_2z2_cube_neg (z : Int) :
    (-2 * (z ^ (2 : Nat))) * (-2 * (z ^ (2 : Nat))) * (-2 * (z ^ (2 : Nat))) + (-1) * (z ^ (6 : Nat)) =
      -9 * (z ^ (6 : Nat)) := by
  simp [Int.pow_succ]; grind

/-- Explicit polynomial 3-isogeny proving `-3 W² = U³ + σ Z⁶` (`Z ≥ 1`) forces `U = -σ Z²`! -/
theorem homogeneous_twisted_E_sigma_forces_torsion {σ U W : Int} {Z : Nat}
    (hσ : IsSign σ) (hZ1 : 1 ≤ Z)
    (heq : -3 * (W * W) = U * U * U + σ * ((Z : Int) ^ (6 : Nat))) :
    U = -σ * ((Z : Int) ^ (2 : Nat)) := by
  by_cases hU0 : U = 0
  · rw [hU0] at heq
    rcases hσ with rfl | rfl
    · have hZ6_pos : 0 < (Z : Int) ^ (6 : Nat) := int_pow_pos (by omega) 6
      have hW2_nn := int_sq_nonneg W
      omega
    · exfalso
      have h3W2 : 3 * (W.natAbs * W.natAbs) = Z ^ 6 := by
        have hint : ((3 * (W.natAbs * W.natAbs) : Nat) : Int) = ((Z ^ 6 : Nat) : Int) := by
          rw [nat_cast_mul, nat_cast_mul, int_natAbs_sq, nat_cast_pow]
          change 3 * (W * W) = (Z : Int) ^ (6 : Nat)
          omega
        omega
      have h3Z : 3 ∣ Z := nat_prime_dvd_pow nat_prime_three 6 ⟨_, h3W2.symm⟩
      rcases h3Z with ⟨Z1, hZ1_eq⟩
      have hZ1_pos : 1 ≤ Z1 := pos_of_mul_pos_right (by rw [← hZ1_eq]; exact hZ1)
      rw [hZ1_eq] at h3W2
      have h243 : W.natAbs * W.natAbs = 243 * (Z1 ^ 6) := by
        have : (3 * Z1) ^ 6 = 3 * (243 * (Z1 ^ 6)) := by simp [Nat.pow_succ]; grind
        omega
      have h3a : 3 ∣ W.natAbs := nat_prime_dvd_sq (w := W.natAbs) nat_prime_three ⟨81 * (Z1 ^ 6), by omega⟩
      rcases h3a with ⟨wa, hwa⟩
      rw [hwa] at h243
      have h3b : 3 ∣ wa := nat_prime_dvd_sq (w := wa) nat_prime_three ⟨9 * (Z1 ^ 6), by
        have : (3 * wa) * (3 * wa) = 9 * (wa * wa) := by grind
        omega⟩
      rcases h3b with ⟨W1, rfl⟩
      have hdesc : W1 * W1 = 3 * (Z1 ^ 6) := by
        have : (3 * (3 * W1)) * (3 * (3 * W1)) = 81 * (W1 * W1) := by grind
        omega
      exact no_pos_w2_eq_3_z6 Z1 W1 hZ1_pos hdesc
  · let Zn_hom : Nat := 3 * U.natAbs * Z
    have hZn_pos : 1 ≤ Zn_hom := by
      dsimp [Zn_hom]
      have hu_pos : 1 ≤ U.natAbs := by
        by_contra h0; exact hU0 (Int.natAbs_eq_zero.mp (by omega))
      exact Nat.mul_le_mul (by omega : 1 ≤ 3 * U.natAbs) hZ1
    have hZn2_eq : (Zn_hom : Int) ^ (2 : Nat) = 9 * (U * U) * ((Z : Int) ^ (2 : Nat)) := by
      rw [show (Zn_hom : Int) = 3 * (U.natAbs : Int) * (Z : Int) from rfl]
      rw [ring_Zn_hom_sq (U.natAbs : Int) (Z : Int), int_natAbs_sq U]
    have hZn6_eq : (Zn_hom : Int) ^ (6 : Nat) =
        729 * ((U * U) * (U * U) * (U * U)) * ((Z : Int) ^ (6 : Nat)) := by
      have h6 : (Zn_hom : Int) ^ (6 : Nat) =
          ((Zn_hom : Int) ^ (2 : Nat)) * ((Zn_hom : Int) ^ (2 : Nat)) * ((Zn_hom : Int) ^ (2 : Nat)) := by
        simp [Int.pow_succ]; grind
      rw [h6, hZn2_eq]; simp [Int.pow_succ]; grind
    rcases hσ with rfl | rfl
    · let U_hom := -3 * (4 * ((Z : Int) ^ (6 : Nat)) + U * U * U)
      let V_hom := 9 * W * (8 * ((Z : Int) ^ (6 : Nat)) - U * U * U)
      have hU_hom_def : U_hom = -3 * (4 * ((Z : Int) ^ (6 : Nat)) + U * U * U) := rfl
      have hV_hom_def : V_hom = 9 * W * (8 * ((Z : Int) ^ (6 : Nat)) - U * U * U) := rfl
      have h3isog : V_hom * V_hom = U_hom * U_hom * U_hom + 1 * ((Zn_hom : Int) ^ (6 : Nat)) := by
        rw [hZn6_eq, hU_hom_def, hV_hom_def]
        exact ring_3isog_pos U W ((Z : Int) ^ (6 : Nat)) heq
      rcases homogeneous_euler_E_sigma (.inl rfl) hZn_pos h3isog with ⟨_, hc⟩ | ⟨hbad, _⟩
      · rcases hc with h_m1 | h_0 | h_2
        · rw [hZn2_eq, hU_hom_def] at h_m1
          have hfac := ring_3isog_pos_m1 U (Z : Int) h_m1
          rcases Int.mul_eq_zero.mp hfac with h1 | h2
          · simp [Int.pow_succ] at h1 ⊢; omega
          · exfalso
            have hu2 : U = 2 * ((Z : Int) ^ (2 : Nat)) := by
              have := int_sq_eq_zero h2; omega
            rw [hu2, ring_2z2_cube_pos (Z : Int)] at heq
            have hZ6_pos : 0 < (Z : Int) ^ (6 : Nat) := int_pow_pos (by omega) 6
            have := int_sq_nonneg W
            omega
        · exfalso
          rw [hU_hom_def] at h_0
          exact no_cubic_u3_eq_neg_4z6 U Z hZ1 (by omega)
        · exfalso
          rw [hZn2_eq, hU_hom_def] at h_2
          exact no_cubic_u3_plus_6u2_plus_4 U Z hZ1 (ring_3isog_pos_2 U (Z : Int) h_2)
      · omega
    · let U_hom := 3 * (4 * ((Z : Int) ^ (6 : Nat)) - U * U * U)
      let V_hom := 9 * W * (U * U * U + 8 * ((Z : Int) ^ (6 : Nat)))
      have hU_hom_def : U_hom = 3 * (4 * ((Z : Int) ^ (6 : Nat)) - U * U * U) := rfl
      have hV_hom_def : V_hom = 9 * W * (U * U * U + 8 * ((Z : Int) ^ (6 : Nat))) := rfl
      have h3isog : V_hom * V_hom = U_hom * U_hom * U_hom + (-1) * ((Zn_hom : Int) ^ (6 : Nat)) := by
        rw [hZn6_eq, hU_hom_def, hV_hom_def]
        exact ring_3isog_neg U W ((Z : Int) ^ (6 : Nat)) heq
      rcases homogeneous_euler_E_sigma (.inr rfl) hZn_pos h3isog with ⟨hbad, _⟩ | ⟨_, h_1⟩
      · omega
      · rw [hZn2_eq, hU_hom_def] at h_1
        have hfac := ring_3isog_neg_1 U (Z : Int) h_1
        rcases Int.mul_eq_zero.mp hfac with h1 | h2
        · simp [Int.pow_succ] at h1 ⊢; omega
        · exfalso
          have hu2 : U = -2 * ((Z : Int) ^ (2 : Nat)) := by
            have := int_sq_eq_zero h2; omega
          rw [hu2, ring_2z2_cube_neg (Z : Int)] at heq
          have hW2_nat : W.natAbs * W.natAbs = 3 * (Z ^ 6) := by
            have hint : ((W.natAbs * W.natAbs : Nat) : Int) = ((3 * (Z ^ 6) : Nat) : Int) := by
              rw [nat_cast_mul, int_natAbs_sq, nat_cast_mul, nat_cast_pow]
              change W * W = 3 * ((Z : Int) ^ (6 : Nat))
              omega
            omega
          exact no_pos_w2_eq_3_z6 Z W.natAbs hZ1 hW2_nat

/-! ### Complete Classification of `Y² = X³ + σ` in `Z[ζ₃]` (Proposition 3(1)) -/

private theorem prop3_1_chord_hom_id (X Y : EInt) (σ : Int)
    (hcurve : Y ^ (2 : Nat) = X ^ (3 : Nat) + ofInt σ) :
    let b := X.im;
    let S := 2 * X.re - X.im;
    let tY := 2 * Y.re - Y.im;
    let pm := -(tY * tY) - 3 * (b * b) * S;
    let ux := 3 * pm;
    let zx := 3 * b;
    let Wv := 3 * tY * (-(tY * tY) - 9 * (b * b) * X.re) + 27 * (b * b * b) * (Y.re - Y.im);
    (-3) * (Wv * Wv) = ux * ux * ux + σ * (zx * zx * zx * zx * zx * zx) := by
  rw [pow_two, pow_three] at hcurve
  have hre := congrArg EInt.re hcurve
  have him := congrArg EInt.im hcurve
  simp at hre him
  dsimp only
  grind

private theorem four_norm_from_sq (Y : EInt) :
    4 * norm Y = 2 * ((2 * Y.re - Y.im) * (2 * Y.re - Y.im)) -
      4 * (Y ^ (2 : Nat)).re + 2 * (Y ^ (2 : Nat)).im := by
  rw [pow_two]; unfold norm; simp; grind

private theorem miracle_norm3_bivar (xr xi σ : Int) (hσ : σ = 1 ∨ σ = -1) :
    let A := xr * xr * xr - 3 * xr * (xi * xi) + xi * xi * xi + σ;
    let B := 3 * (xr * xr) * xi - 3 * xr * (xi * xi);
    let tY2 := 3 * (xi * xi) * (σ - 2 * xr + xi);
    let fnY := 2 * tY2 - 4 * A + 2 * B;
    fnY * fnY - 16 * (A * A - A * B + B * B) =
      (-12) * (xi * xi) *
        (((xr + σ) * (xr + σ) - (xr + σ) * xi + xi * xi - 3) *
         ((xr + σ) * (xr + σ) - (xr + σ) * xi + xi * xi - 3)) := by
  dsimp only
  rcases hσ with rfl | rfl <;> grind

private theorem ring_htY2_lin (t k r i s : Int) (h : -t - k * (2 * r - i) = -s * k) :
    t = k * (s - 2 * r + i) := by grind

private theorem prop3_1_miracle_norm_three (X Y : EInt) (σ : Int)
    (hσ : IsSign σ)
    (hcurve : Y ^ (2 : Nat) = X ^ (3 : Nat) + ofInt σ)
    (hb : X.im ≠ 0)
    (hpm : -((2 * Y.re - Y.im) * (2 * Y.re - Y.im)) - 3 * (X.im * X.im) * (2 * X.re - X.im) =
           -σ * (3 * (X.im * X.im))) :
    norm (X + ofInt σ) = 3 := by
  have hY2_re : (Y ^ (2 : Nat)).re =
      X.re * X.re * X.re - 3 * X.re * (X.im * X.im) + X.im * X.im * X.im + σ := by
    rw [hcurve, pow_three]; simp; grind
  have hY2_im : (Y ^ (2 : Nat)).im =
      3 * (X.re * X.re) * X.im - 3 * X.re * (X.im * X.im) := by
    rw [hcurve, pow_three]; simp; grind
  have htY2 : (2 * Y.re - Y.im) * (2 * Y.re - Y.im) = 3 * (X.im * X.im) * (σ - 2 * X.re + X.im) :=
    ring_htY2_lin _ (3 * (X.im * X.im)) X.re X.im σ hpm
  have hfnY : 4 * norm Y =
      2 * (3 * (X.im * X.im) * (σ - 2 * X.re + X.im)) -
      4 * (X.re * X.re * X.re - 3 * X.re * (X.im * X.im) + X.im * X.im * X.im + σ) +
      2 * (3 * (X.re * X.re) * X.im - 3 * X.re * (X.im * X.im)) := by
    have h4 := four_norm_from_sq Y
    rw [htY2, hY2_re, hY2_im] at h4
    exact h4
  have h16 : (4 * norm Y) * (4 * norm Y) =
      16 * ((X.re * X.re * X.re - 3 * X.re * (X.im * X.im) + X.im * X.im * X.im + σ) *
              (X.re * X.re * X.re - 3 * X.re * (X.im * X.im) + X.im * X.im * X.im + σ) -
            (X.re * X.re * X.re - 3 * X.re * (X.im * X.im) + X.im * X.im * X.im + σ) *
              (3 * (X.re * X.re) * X.im - 3 * X.re * (X.im * X.im)) +
            (3 * (X.re * X.re) * X.im - 3 * X.re * (X.im * X.im)) *
              (3 * (X.re * X.re) * X.im - 3 * X.re * (X.im * X.im))) := by
    have hn : norm (Y ^ (2 : Nat)) = norm Y * norm Y := by
      rw [norm_pow]; simp [Int.pow_succ]
    have hn_ab : norm (Y ^ (2 : Nat)) = (Y ^ (2 : Nat)).re * (Y ^ (2 : Nat)).re -
        (Y ^ (2 : Nat)).re * (Y ^ (2 : Nat)).im + (Y ^ (2 : Nat)).im * (Y ^ (2 : Nat)).im := rfl
    rw [hY2_re, hY2_im] at hn_ab
    have h16n : (4 * norm Y) * (4 * norm Y) = 16 * (norm Y * norm Y) := by grind
    rw [h16n, ← hn, hn_ab]
  have hbiv := miracle_norm3_bivar X.re X.im σ hσ
  dsimp only at hbiv
  rw [← hfnY, h16] at hbiv
  have hzero : (-12) * (X.im * X.im) *
      ((norm (X + ofInt σ) - 3) * (norm (X + ofInt σ) - 3)) = 0 := by
    unfold norm; simp; omega
  rcases Int.mul_eq_zero.mp hzero with h12b | hsq
  · rcases Int.mul_eq_zero.mp h12b with h12 | hb2
    · omega
    · exact absurd (int_sq_eq_zero hb2) hb
  · have := int_sq_eq_zero hsq; omega

private theorem ring_int_pow6_cube (z : Int) : z ^ (6 : Nat) = (z ^ (2 : Nat)) * (z ^ (2 : Nat)) * (z ^ (2 : Nat)) := by
  simp [Int.pow_succ]; grind

private theorem ring_diff_three_sq {y : Int} (h : y * y = 9) : (y - 3) * (y + 3) = 0 := by grind

private theorem ring_neg3_sq_eq3 {r : Int} (h : r * r - r * 2 * (r * 2) = 3) : -3 * (r * r) = 3 := by grind

private theorem ring_Zn2_3b (ba b : Int) (h : ba * ba = b * b) :
    ((3 * ba) ^ (2 : Nat)) = (3 * b) * (3 * b) := by
  simp [Int.pow_succ]; grind

private theorem ring_Zn6_3b (z2 z : Int) (h : z2 = z * z) :
    z2 * z2 * z2 = z * z * z * z * z * z := by
  rw [h]; grind

private theorem ring_pm_div3 (p s b : Int) (h : 3 * p = -s * ((3 * b) * (3 * b))) :
    p = -s * (3 * (b * b)) := by
  have h1 : -s * ((3 * b) * (3 * b)) = 3 * (-s * (3 * (b * b))) := by grind
  omega

private theorem norm_eq_three_cases {z : EInt} (hn : norm z = 3) :
    z = rho ∨ z = -rho ∨ z = omega * rho ∨ z = -(omega * rho) ∨
    z = omega2 * rho ∨ z = -(omega2 * rho) := by
  have h3_div : (z.re + z.im) % 3 = 0 := by
    unfold norm at hn
    have h1 : (z.re + z.im) * (z.re + z.im) =
        (z.re * z.re - z.re * z.im + z.im * z.im) + 3 * (z.re * z.im) := by grind
    rw [hn] at h1
    exact int_sq_mod3_zero (by omega)
  obtain ⟨u, rfl⟩ := (rho_dvd_iff z).mpr h3_div
  rw [norm_mul, norm_rho] at hn
  have hnu : IsUnitE u := (isUnitE_iff_norm_eq_one u).mpr (by omega)
  rcases unit_cases hnu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (by decide)
  · exact .inr (.inl (by decide))
  · exact .inr (.inr (.inl (mul_comm rho omega)))
  · exact .inr (.inr (.inr (.inl (by rw [mul_neg, mul_comm rho omega]))))
  · exact .inr (.inr (.inr (.inr (.inl (mul_comm rho omega2)))))
  · exact .inr (.inr (.inr (.inr (.inr (by rw [mul_neg, mul_comm rho omega2])))))

private theorem not_sq_if_v2_one {z : EInt}
    (hz2 : ofInt 2 ∣ₑ z) (hnot4 : ¬(ofInt 4 ∣ₑ z)) (y : EInt) :
    y ^ (2 : Nat) ≠ z := by
  intro hy
  rw [← hy, pow_two] at hz2 hnot4
  rcases primeE_two.2.2 y y hz2 with ⟨cy, rfl⟩ | ⟨cy, rfl⟩
  · exact hnot4 ⟨cy * cy, by apply ext <;> simp <;> grind⟩
  · exact hnot4 ⟨cy * cy, by apply ext <;> simp <;> grind⟩

private theorem four_dvd_iff_mod4 (z : EInt) :
    (ofInt 4 ∣ₑ z) ↔ (z.re % 4 = 0 ∧ z.im % 4 = 0) := by
  constructor
  · rintro ⟨c, rfl⟩; simp
  · rintro ⟨h1, h2⟩; refine ⟨⟨z.re / 4, z.im / 4⟩, ?_⟩; apply ext <;> simp <;> omega

private theorem solve_Y2_eq_9 {y : EInt} (hy : y ^ (2 : Nat) = ofInt 9) :
    y = ofInt 3 ∨ y = ofInt (-3) := by
  have hfac : (y - ofInt 3) * (y + ofInt 3) = 0 := by
    rw [pow_two] at hy
    apply ext
    · have := congrArg EInt.re hy; simp at this ⊢; grind
    · have := congrArg EInt.im hy; simp at this ⊢; grind
  rcases mul_eq_zero hfac with h1 | h2
  · left; apply ext
    · have := congrArg EInt.re h1; simp at this ⊢; omega
    · have := congrArg EInt.im h1; simp at this ⊢; omega
  · right; apply ext
    · have := congrArg EInt.re h2; simp at this ⊢; omega
    · have := congrArg EInt.im h2; simp at this ⊢; omega

private theorem not_sq_neg9 (y : EInt) : y ^ (2 : Nat) ≠ ofInt (-9) := by
  intro hy
  have him0 : (y ^ (2 : Nat)).im = 0 := by rw [hy]; rfl
  rcases im_sq_zero_split him0 with hi0 | hpure
  · have hre := congrArg EInt.re hy; rw [pow_two] at hre; simp [hi0] at hre
    have := int_sq_nonneg y.re; omega
  · rw [hpure, pow_two] at hy
    have hre := congrArg EInt.re hy; simp [rho] at hre
    have h3 : y.re * y.re = 3 := by grind
    by_cases hge2 : 2 ≤ y.re
    · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) hge2; omega
    · by_cases hlem2 : y.re ≤ -2
      · have := int_sq_ge_of_le_neg (a := 2) (by decide) hlem2; omega
      · have : y.re = -1 ∨ y.re = 0 ∨ y.re = 1 := by omega
        rcases this with h | h | h <;> rw [h] at h3 <;> omega

/-- **Proposition 3(1a) (Unconditional)**:
    In `Z[ζ₃]`, `Y² = X³ + σ` (`σ ∈ {+1, -1}`, `X ≠ 0`, `Y ≠ 0`) holds ONLY when
    `σ = +1`, `X ∈ {2, 2ω, 2ω²}`, and `Y ∈ {3, -3}`! -/
theorem prop3_1_weierstrass_eisenstein_points {σ : Int} {X Y : EInt}
    (hσ : IsSign σ) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hcurve : Y ^ (2 : Nat) = X ^ (3 : Nat) + ofInt σ) :
    σ = 1 ∧ (X = ofInt 2 ∨ X = ofInt 2 * omega ∨ X = ofInt 2 * omega2) ∧
    (Y = ofInt 3 ∨ Y = ofInt (-3)) := by
  by_cases hX_im : X.im = 0
  · let xr := X.re
    have hX_eq : X = ofInt xr := ext rfl hX_im
    have hxr_nz : xr ≠ 0 := fun h0 => hX (by rw [hX_eq, h0]; rfl)
    have hY2_im : (Y ^ (2 : Nat)).im = 0 := by rw [hcurve, hX_eq, pow_three]; simp
    rcases im_sq_zero_split hY2_im with hY_im | hY_rho
    · let yr := Y.re
      have hY_eq : Y = ofInt yr := ext rfl hY_im
      have hyr_nz : yr ≠ 0 := fun h0 => hY (by rw [hY_eq, h0]; rfl)
      have hint : yr * yr = xr * xr * xr + σ * (((1 : Nat) : Int) ^ (6 : Nat)) := by
        rw [hX_eq, hY_eq, pow_two, pow_three] at hcurve
        have := congrArg EInt.re hcurve; simpa using this
      rcases homogeneous_euler_E_sigma hσ (by decide : 1 ≤ 1) hint with ⟨hσ1, hc⟩ | ⟨hσ1, h1⟩
      · simp [Int.pow_succ] at hc
        rcases hc with hxm1 | hx0 | hx2
        · rw [hσ1, hxm1] at hint; simp at hint
          exact absurd (int_sq_eq_zero hint) hyr_nz
        · exact absurd hx0 hxr_nz
        · rw [hσ1, hx2] at hint; simp at hint
          have hyr_cases : yr = 3 ∨ yr = -3 := by
            have hfac := ring_diff_three_sq hint
            rcases Int.mul_eq_zero.mp hfac with h | h <;> omega
          refine ⟨hσ1, .inl (by rw [hX_eq, hx2]), ?_⟩
          rcases hyr_cases with h | h
          · exact .inl (by rw [hY_eq, h])
          · exact .inr (by rw [hY_eq, h])
      · simp [Int.pow_succ] at h1
        rw [hσ1, h1] at hint; simp at hint
        exact absurd (int_sq_eq_zero hint) hyr_nz
    · have hint : -3 * (Y.re * Y.re) = xr * xr * xr + σ * (((1 : Nat) : Int) ^ (6 : Nat)) := by
        rw [hX_eq, hY_rho, pow_two, pow_three] at hcurve
        have hre_c := congrArg EInt.re hcurve; simp [rho] at hre_c
        have hlin : -3 * (Y.re * Y.re) = xr * xr * xr + σ := ring_v1_rho_re Y.re _ hre_c
        simpa using hlin
      have hxr := homogeneous_twisted_E_sigma_forces_torsion hσ (by decide : 1 ≤ 1) hint
      simp [Int.pow_succ] at hxr
      rw [hxr] at hint
      have hy0 : Y.re = 0 := by
        rcases hσ with rfl | rfl <;> (simp at hint; exact int_sq_eq_zero (by omega : Y.re * Y.re = 0))
      rw [hy0] at hY_rho
      exact absurd hY_rho hY
  · have hchord := prop3_1_chord_hom_id X Y σ hcurve
    dsimp at hchord
    let b := X.im
    let S := 2 * X.re - X.im
    let tY := 2 * Y.re - Y.im
    let pm := -(tY * tY) - 3 * (b * b) * S
    let ux := 3 * pm
    let zx := 3 * b
    let Wv := 3 * tY * (-(tY * tY) - 9 * (b * b) * X.re) + 27 * (b * b * b) * (Y.re - Y.im)
    let Zn : Nat := 3 * b.natAbs
    have hZn_pos : 1 ≤ Zn := by
      dsimp [Zn]
      have : 1 ≤ b.natAbs := by
        by_contra h0; exact hX_im (Int.natAbs_eq_zero.mp (by omega))
      omega
    have hZn2 : (Zn : Int) ^ (2 : Nat) = zx * zx := by
      rw [show (Zn : Int) = 3 * (b.natAbs : Int) from rfl, show zx = 3 * b from rfl]
      exact ring_Zn2_3b (b.natAbs : Int) b (int_natAbs_sq b)
    have hZn6 : (Zn : Int) ^ (6 : Nat) = zx * zx * zx * zx * zx * zx := by
      rw [ring_int_pow6_cube (Zn : Int)]
      exact ring_Zn6_3b ((Zn : Int) ^ (2 : Nat)) zx hZn2
    rw [← hZn6] at hchord
    have hux := homogeneous_twisted_E_sigma_forces_torsion hσ hZn_pos hchord
    rw [hZn2, show zx = 3 * b from rfl] at hux
    have hpm : pm = -σ * (3 * (b * b)) := ring_pm_div3 pm σ b hux
    have hn3 : norm (X + ofInt σ) = 3 :=
      prop3_1_miracle_norm_three X Y σ hσ hcurve hX_im hpm
    have hX_sub : ∀ w : EInt, X + ofInt σ = w → X = w - ofInt σ := by
      intro w hw; apply ext
      · have := congrArg EInt.re hw; simp at this ⊢; omega
      · have := congrArg EInt.im hw; simp at this ⊢; omega
    rcases hσ with rfl | rfl <;>
      rcases norm_eq_three_cases hn3 with hx | hx | hx | hx | hx | hx
    · have hX_val : X = ofInt 2 * omega := by rw [hX_sub _ hx]; decide
      rw [hX_val] at hcurve
      have h9 : (ofInt 2 * omega) ^ (3 : Nat) + ofInt 1 = ofInt 9 := by decide
      rw [h9] at hcurve
      exact ⟨rfl, .inr (.inl hX_val), solve_Y2_eq_9 hcurve⟩
    · have hX_val : X = ofInt 2 * omega2 := by rw [hX_sub _ hx]; decide
      rw [hX_val] at hcurve
      have h9 : (ofInt 2 * omega2) ^ (3 : Nat) + ofInt 1 = ofInt 9 := by decide
      rw [h9] at hcurve
      exact ⟨rfl, .inr (.inr hX_val), solve_Y2_eq_9 hcurve⟩
    · have hX_val := hX_sub _ hx
      rw [hX_val] at hcurve
      exfalso
      exact not_sq_if_v2_one ((two_dvd_iff _).mpr (by decide))
        (fun h4 => absurd ((four_dvd_iff_mod4 _).mp h4) (by decide)) Y hcurve
    · have hX_val := hX_sub _ hx
      rw [hX_val] at hcurve
      have h0 : (-(omega * rho) - ofInt 1) ^ (3 : Nat) + ofInt 1 = 0 := by decide
      rw [h0] at hcurve
      have hn0 : norm (Y ^ (2 : Nat)) = 0 := by rw [hcurve]; rfl
      rw [norm_pow] at hn0
      exact absurd ((norm_eq_zero_iff Y).mp (int_sq_eq_zero (by simpa [Int.pow_succ] using hn0))) hY
    · have hX_val := hX_sub _ hx
      rw [hX_val] at hcurve
      have h0 : (omega2 * rho - ofInt 1) ^ (3 : Nat) + ofInt 1 = 0 := by decide
      rw [h0] at hcurve
      have hn0 : norm (Y ^ (2 : Nat)) = 0 := by rw [hcurve]; rfl
      rw [norm_pow] at hn0
      exact absurd ((norm_eq_zero_iff Y).mp (int_sq_eq_zero (by simpa [Int.pow_succ] using hn0))) hY
    · have hX_val := hX_sub _ hx
      rw [hX_val] at hcurve
      exfalso
      exact not_sq_if_v2_one ((two_dvd_iff _).mpr (by decide))
        (fun h4 => absurd ((four_dvd_iff_mod4 _).mp h4) (by decide)) Y hcurve
    · have hX_val := hX_sub _ hx
      rw [hX_val] at hcurve
      have hm9 : (rho - ofInt (-1)) ^ (3 : Nat) + ofInt (-1) = ofInt (-9) := by decide
      rw [hm9] at hcurve
      exact absurd hcurve (not_sq_neg9 Y)
    · have hX_val := hX_sub _ hx
      rw [hX_val] at hcurve
      have hm9 : (-rho - ofInt (-1)) ^ (3 : Nat) + ofInt (-1) = ofInt (-9) := by decide
      rw [hm9] at hcurve
      exact absurd hcurve (not_sq_neg9 Y)
    · have hX_val := hX_sub _ hx
      rw [hX_val] at hcurve
      have h0 : (omega * rho - ofInt (-1)) ^ (3 : Nat) + ofInt (-1) = 0 := by decide
      rw [h0] at hcurve
      have hn0 : norm (Y ^ (2 : Nat)) = 0 := by rw [hcurve]; rfl
      rw [norm_pow] at hn0
      exact absurd ((norm_eq_zero_iff Y).mp (int_sq_eq_zero (by simpa [Int.pow_succ] using hn0))) hY
    · have hX_val := hX_sub _ hx
      rw [hX_val] at hcurve
      exfalso
      exact not_sq_if_v2_one ((two_dvd_iff _).mpr (by decide))
        (fun h4 => absurd ((four_dvd_iff_mod4 _).mp h4) (by decide)) Y hcurve
    · have hX_val := hX_sub _ hx
      rw [hX_val] at hcurve
      exfalso
      exact not_sq_if_v2_one ((two_dvd_iff _).mpr (by decide))
        (fun h4 => absurd ((four_dvd_iff_mod4 _).mp h4) (by decide)) Y hcurve
    · have hX_val := hX_sub _ hx
      rw [hX_val] at hcurve
      have h0 : (-(omega2 * rho) - ofInt (-1)) ^ (3 : Nat) + ofInt (-1) = 0 := by decide
      rw [h0] at hcurve
      have hn0 : norm (Y ^ (2 : Nat)) = 0 := by rw [hcurve]; rfl
      rw [norm_pow] at hn0
      exact absurd ((norm_eq_zero_iff Y).mp (int_sq_eq_zero (by simpa [Int.pow_succ] using hn0))) hY

/-- **Proposition 3(1b) (Signed `{2, 3}` Catalan Classification in `Z[ζ₃]`)**:
    `ε α² + δ β³ = 1` (`α, β ∈ Z[ζ₃] \ {0}`) holds iff `ε = +1`, `α ∈ {3, -3}`,
    and `β ∈ {-2δ, -2δω, -2δω²}`. -/
theorem prop3_1_signed_2_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  constructor
  · intro heq
    let X := ofInt (-ε * δ) * β
    have hX_nz : X ≠ 0 := by
      change ofInt (-ε * δ) * β ≠ 0; intro h0
      rcases mul_eq_zero h0 with h1 | h2
      · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> revert h1 <;> decide
      · exact hβ h2
    have hcurve : α ^ (2 : Nat) = X ^ (3 : Nat) + ofInt ε := by
      change α ^ (2 : Nat) = (ofInt (-ε * δ) * β) ^ (3 : Nat) + ofInt ε
      rw [pow_two, pow_three] at heq ⊢
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
      all_goals
        apply ext
        · have := congrArg EInt.re heq; simp at this ⊢; grind
        · have := congrArg EInt.im heq; simp at this ⊢; grind
    obtain ⟨rfl, hX_cases, hα_cases⟩ := prop3_1_weierstrass_eisenstein_points hε hX_nz hα hcurve
    refine ⟨rfl, hα_cases, ?_⟩
    dsimp [X] at hX_cases
    rcases hδ with rfl | rfl
    · rcases hX_cases with hx | hx | hx
      · left; apply ext <;> (have := congrArg EInt.re hx; have := congrArg EInt.im hx; simp at *; omega)
      · right; left; apply ext <;> (have := congrArg EInt.re hx; have := congrArg EInt.im hx; simp [omega] at *; omega)
      · right; right; apply ext <;> (have := congrArg EInt.re hx; have := congrArg EInt.im hx; simp [omega2] at *; omega)
    · rcases hX_cases with hx | hx | hx
      · left; apply ext <;> (have := congrArg EInt.re hx; have := congrArg EInt.im hx; simp at *; omega)
      · right; left; apply ext <;> (have := congrArg EInt.re hx; have := congrArg EInt.im hx; simp [omega] at *; omega)
      · right; right; apply ext <;> (have := congrArg EInt.re hx; have := congrArg EInt.im hx; simp [omega2] at *; omega)
  · rintro ⟨rfl, hα_c, hβ_c⟩
    rcases hδ with rfl | rfl <;>
      rcases hα_c with rfl | rfl <;>
      rcases hβ_c with rfl | rfl | rfl <;>
      decide

/-- **Proposition 3(1c) (Signed `{4, 3}` Catalan Classification in `Z[ζ₃]`)**:
    `ε α⁴ + δ β³ = 1` (`α, β ∈ Z[ζ₃] \ {0}`) holds iff `ε = +1`, `α ∈ {ρ, -ρ}`,
    and `β ∈ {-2δ, -2δω, -2δω²}` (producing the unique high-power solution `9 - 8 = 1`!). -/
theorem prop3_1_signed_4_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (4 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = rho ∨ α = -rho) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  have h4_eq : α ^ (4 : Nat) = (α ^ (2 : Nat)) ^ (2 : Nat) := by
    rw [pow_two, pow_two, pow_four]; apply ext <;> simp <;> grind
  constructor
  · intro heq
    rw [h4_eq] at heq
    have hα2_nz : α ^ (2 : Nat) ≠ 0 := by
      intro h0; have : (norm α) ^ (2 : Nat) = 0 := by rw [← norm_pow, h0]; rfl
      have := int_pow_pos (norm_pos hα) 2; omega
    obtain ⟨rfl, hα2_cases, hβ_cases⟩ := (prop3_1_signed_2_3 hε hδ hα2_nz hβ).mp heq
    refine ⟨rfl, ?_, hβ_cases⟩
    rcases hα2_cases with h3 | hm3
    · exfalso
      have him0 : (α ^ (2 : Nat)).im = 0 := by rw [h3]; rfl
      rcases im_sq_zero_split him0 with hi0 | hpure
      · rw [pow_two] at h3
        have hre := congrArg EInt.re h3; simp [hi0] at hre
        by_cases h2 : 2 ≤ α.re
        · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) h2; omega
        · by_cases hm2 : α.re ≤ -2
          · have := int_sq_ge_of_le_neg (a := 2) (by decide) hm2; omega
          · have : α.re = -1 ∨ α.re = 0 ∨ α.re = 1 := by omega
            rcases this with h | h | h <;> rw [h] at hre <;> omega
      · rw [hpure, pow_two] at h3
        have hre := congrArg EInt.re h3; simp [rho] at hre
        have hneg := ring_neg3_sq_eq3 hre
        have := int_sq_nonneg α.re
        omega
    · have hfac : (α - rho) * (α + rho) = 0 := by
        rw [pow_two] at hm3
        apply ext
        · have := congrArg EInt.re hm3; simp [rho] at this ⊢; grind
        · have := congrArg EInt.im hm3; simp [rho] at this ⊢; grind
      rcases mul_eq_zero hfac with h1 | h2
      · left; apply ext
        · have := congrArg EInt.re h1; simp at this ⊢; omega
        · have := congrArg EInt.im h1; simp at this ⊢; omega
      · right; apply ext
        · have := congrArg EInt.re h2; simp at this ⊢; omega
        · have := congrArg EInt.im h2; simp at this ⊢; omega
  · rintro ⟨rfl, hα_c, hβ_c⟩
    rcases hδ with rfl | rfl <;>
      rcases hα_c with rfl | rfl <;>
      rcases hβ_c with rfl | rfl | rfl <;>
      decide

end EisensteinCatalan
