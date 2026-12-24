module

/-
  EisensteinCatalan/Z12BranchB.lean
  Part II (Stage 2): Complete pure-kernel exclusion of Branch B (`w.im = 0`),
  i.e., the 1D exponential Diophantine equation `u^p + 1 = 3 * a²` (`4 ≤ u`,
  `5 ≤ p ≤ 61` prime, `u^p + 1 < 2^124`).

  100% self-contained on top of core Lean 4 Init + Basic + UnitsAndATGBound + Z12Int,
  zero Mathlib dependencies, zero sorry, zero native_decide, zero custom axioms.
-/

public import EisensteinCatalan.Basic
public import EisensteinCatalan.UnitsAndATGBound
public import EisensteinCatalan.Z12Int

@[expose] public section

namespace EisensteinCatalan

open EInt

/-! ## Section 1: Elementary `Nat` Power & Modular Arithmetic Helpers -/

theorem int_ofNat_pow (u : Nat) : ∀ k : Nat, (Int.ofNat u) ^ k = Int.ofNat (u ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Nat.pow_succ, int_ofNat_pow u k]
    rfl

private theorem nat_pow_one (x : Nat) : x ^ (1 : Nat) = x := by
  rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem nat_pow_two (x : Nat) : x ^ (2 : Nat) = x * x := by
  rw [Nat.pow_succ, nat_pow_one]

private theorem nat_pow_add (x m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, nat_pow_add x m n, Nat.mul_assoc]

private theorem nat_sq_mono {a b : Nat} (h : a ≤ b) : a * a ≤ b * b :=
  Nat.mul_le_mul h h

private theorem nat_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b :=
  Nat.mul_le_mul_left c h

private theorem nat_pow_mono_base {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k :=
  Nat.pow_le_pow_left h k

private theorem nat_pow_mono_exp {a : Nat} (ha : 1 ≤ a) {m n : Nat} (hmn : m ≤ n) :
    a ^ m ≤ a ^ n :=
  Nat.pow_le_pow_right (by omega) hmn

private theorem nat_add_mod (a b q : Nat) : (a + b) % q = ((a % q) + (b % q)) % q :=
  Nat.add_mod a b q

private theorem nat_mul_mod (a b q : Nat) : (a * b) % q = ((a % q) * (b % q)) % q :=
  Nat.mul_mod a b q

private theorem nat_mod_lt (a : Nat) {q : Nat} (hq : 0 < q) : a % q < q :=
  Nat.mod_lt a hq

private theorem one_mod_of_gt_one {q : Nat} (hq : 1 < q) : 1 % q = 1 :=
  Nat.mod_eq_of_lt hq

theorem prime_odd_of_ge_five {p : Nat} (hp : IntUFD.IsNatPrime p) (hp5 : 5 ≤ p) :
    p % 2 = 1 := by
  by_contra hne
  have hev : 2 ∣ p := ⟨p / 2, by omega⟩
  rcases hp.2 2 hev with h | h <;> omega

private def checkPrime5To61 (p : Nat) : Bool :=
  if 5 ≤ p && p ≤ 61 && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 then
    decide (p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨
            p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61)
  else
    true

private def allPrime5To61Aux : Nat → Bool
  | 0 => true
  | n + 1 => checkPrime5To61 n && allPrime5To61Aux n

private theorem allPrime5To61Aux_sound : ∀ n p : Nat,
    allPrime5To61Aux n = true → p < n → checkPrime5To61 p = true
  | 0, _, _, hp => by omega
  | n + 1, p, h, hp => by
    unfold allPrime5To61Aux at h
    cases hc : checkPrime5To61 n with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h; simp at h
      by_cases heq : p = n
      · subst heq; exact hc
      · exact allPrime5To61Aux_sound n p h (by omega)

private theorem allPrime5To61_verified : allPrime5To61Aux 62 = true := by decide

theorem prime_5_to_61_cases {p : Nat} (hp : IntUFD.IsNatPrime p) (h5 : 5 ≤ p) (h61 : p ≤ 61) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨
    p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 := by
  have hnot2 : p % 2 ≠ 0 := by
    intro h; rcases hp.2 2 ⟨p / 2, by omega⟩ with h1 | h2 <;> omega
  have hnot3 : p % 3 ≠ 0 := by
    intro h; rcases hp.2 3 ⟨p / 3, by omega⟩ with h1 | h2 <;> omega
  by_cases h5d : p % 5 = 0
  · rcases hp.2 5 ⟨p / 5, by omega⟩ with h1 | h2
    · omega
    · exact .inl h2.symm
  · by_cases h7d : p % 7 = 0
    · rcases hp.2 7 ⟨p / 7, by omega⟩ with h1 | h2
      · omega
      · exact .inr (.inl h2.symm)
    · have hchk := allPrime5To61Aux_sound 62 p allPrime5To61_verified (by omega)
      unfold checkPrime5To61 at hchk
      have hp_odd : p % 2 = 1 := by omega
      have hcond : (5 ≤ p && p ≤ 61 && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0) = true := by
        simp [h5, h61, hp_odd, hnot3, h5d, h7d]
      rw [hcond] at hchk
      simp only [↓reduceIte] at hchk
      exact .inr (.inr (of_decide_eq_true hchk))

/-! ## Section 2: Subtraction-Free Cyclotomic Quotient `oddQuotNat` for `(u^p + 1) / (u + 1)` -/

/-- For `1 ≤ u` and `m : Nat`, `oddQuotNat u m = (u^(2m+1) + 1) / (u + 1)` in `Nat`. -/
def oddQuotNat (u : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => oddQuotNat u m + (u - 1) * (u ^ (2 * m + 1))

theorem mul_oddQuotNat {u : Nat} (hu : 1 ≤ u) :
    ∀ m : Nat, (u + 1) * oddQuotNat u m = u ^ (2 * m + 1) + 1
  | 0 => by
    simp only [oddQuotNat]
    rw [nat_pow_one, Nat.mul_one]
  | m + 1 => by
    have ih := mul_oddQuotNat hu m
    unfold oddQuotNat
    have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hexp, Nat.pow_succ u ((2 * m + 1) + 1), Nat.pow_succ u (2 * m + 1), Nat.left_distrib, ih]
    obtain ⟨v, rfl⟩ : ∃ v : Nat, u = v + 1 := ⟨u - 1, by omega⟩
    have hv : v + 1 - 1 = v := by omega
    rw [hv]
    generalize (v + 1) ^ (2 * m + 1) = P
    have hmul1 : (v + 1 + 1) * (v * P) = v * (v * P) + v * P + v * P := by
      rw [Nat.right_distrib, Nat.right_distrib, Nat.one_mul]
    have hmul2 : P * (v + 1) * (v + 1) = v * (v * P) + v * P + v * P + P := by
      calc
        P * (v + 1) * (v + 1)
          = (P * v + P * 1) * (v + 1) := by rw [Nat.left_distrib P v 1]
        _ = (P * v + P) * v + (P * v + P) * 1 := by
          rw [Nat.mul_one P, Nat.left_distrib (P * v + P) v 1]
        _ = (P * v) * v + P * v + (P * v + P) := by
          rw [Nat.right_distrib (P * v) P v, Nat.mul_one (P * v + P)]
        _ = v * (v * P) + v * P + v * P + P := by
          rw [Nat.mul_comm P v, Nat.mul_comm (v * P) v]
          omega
    omega

private theorem even_pow_mod_u_add_one {u : Nat} (hu : 1 ≤ u) :
    ∀ m : Nat, ∃ E : Nat, u ^ (2 * m) = (u + 1) * E + 1
  | 0 => ⟨0, by simp⟩
  | m + 1 => by
    obtain ⟨E, hE⟩ := even_pow_mod_u_add_one hu m
    refine ⟨(u - 1) + (u * u) * E, ?_⟩
    have hexp : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.pow_succ, hE]
    obtain ⟨v, rfl⟩ : ∃ v : Nat, u = v + 1 := ⟨u - 1, by omega⟩
    have hv : v + 1 - 1 = v := by omega
    rw [hv]
    grind

theorem oddQuotNat_mod_u_add_one {u : Nat} (hu : 2 ≤ u) :
    ∀ m : Nat, ∃ K : Nat, oddQuotNat u m = (u + 1) * K + (2 * m + 1)
  | 0 => ⟨0, by simp [oddQuotNat]⟩
  | m + 1 => by
    obtain ⟨K, hK⟩ := oddQuotNat_mod_u_add_one (u := u) hu m
    obtain ⟨E, hE⟩ := even_pow_mod_u_add_one (u := u) (by omega) m
    refine ⟨K + ((u - 1) * u) * E + (u - 2), ?_⟩
    unfold oddQuotNat
    rw [Nat.pow_succ, hK, hE]
    obtain ⟨w, rfl⟩ : ∃ w : Nat, u = w + 2 := ⟨u - 2, by omega⟩
    have hw1 : w + 2 - 1 = w + 1 := by omega
    have hw2 : w + 2 - 2 = w := by omega
    rw [hw1, hw2]
    grind

theorem oddQuotNat_mod4_of_mod4_eq_2 {u : Nat} (hu2 : u % 4 = 2) :
    ∀ m : Nat, 1 ≤ m → oddQuotNat u m % 4 = 3
  | 0, hm => by omega
  | k + 1, _ => by
    by_cases hk0 : k = 0
    · subst hk0
      unfold oddQuotNat
      simp only [oddQuotNat]
      rw [nat_pow_one]
      have hv4 : (u - 1) % 4 = 1 := by omega
      have hmul4 : ((u - 1) * u) % 4 = 2 := by
        have h := nat_mul_mod (u - 1) u 4
        rw [hv4, hu2] at h
        omega
      omega
    · have ih := oddQuotNat_mod4_of_mod4_eq_2 hu2 k (by omega)
      unfold oddQuotNat
      let e := 2 * k - 1
      have hexp : 2 * k + 1 = e + 1 + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      have huu4 : (u * u) % 4 = 0 := by
        have h := nat_mul_mod u u 4; rw [hu2] at h; omega
      have hpow4 : (u ^ e * (u * u)) % 4 = 0 := by
        have h := nat_mul_mod (u ^ e) (u * u) 4; rw [huu4] at h; omega
      have hterm4 : ((u - 1) * (u ^ e * (u * u))) % 4 = 0 := by
        have h := nat_mul_mod (u - 1) (u ^ e * (u * u)) 4; rw [hpow4] at h; omega
      omega

theorem oddQuotNat_mod4_of_mod4_eq_0 {u : Nat} (hu0 : u % 4 = 0) :
    ∀ m : Nat, oddQuotNat u m % 4 = 1
  | 0 => rfl
  | k + 1 => by
    have ih := oddQuotNat_mod4_of_mod4_eq_0 hu0 k
    unfold oddQuotNat
    rw [Nat.pow_succ]
    have hpow4 : (u ^ (2 * k) * u) % 4 = 0 := by
      have h := nat_mul_mod (u ^ (2 * k)) u 4; rw [hu0] at h; omega
    have hterm4 : ((u - 1) * (u ^ (2 * k) * u)) % 4 = 0 := by
      have h := nat_mul_mod (u - 1) (u ^ (2 * k) * u) 4; rw [hpow4] at h; omega
    omega

/-! ## Section 3: Algebraic Square-Splitting of `u^p + 1 = 3 * a²` -/

private theorem nat_pow_mod3_zero_or_one {u : Nat} :
    ∀ p : Nat, 1 ≤ p → (u % 3 = 0 → (u ^ p) % 3 = 0) ∧ (u % 3 = 1 → (u ^ p) % 3 = 1)
  | 0, hp => by omega
  | 1, _ => by rw [nat_pow_one]; exact ⟨fun h => h, fun h => h⟩
  | k + 2, _ => by
    have ih := nat_pow_mod3_zero_or_one (u := u) (k + 1) (by omega)
    rw [Nat.pow_succ]
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · have h := nat_mul_mod (u ^ (k + 1)) u 3
      rw [ih.1 h0, h0] at h; omega
    · have h := nat_mul_mod (u ^ (k + 1)) u 3
      rw [ih.2 h1, h1] at h; omega

/-- Every solution `u, a : Nat` (`4 ≤ u`) to `u^p + 1 = 3 * a²` for an odd prime `p ≥ 5`
    splits into either:
    - **Subcase B1**: `p % 3 = 1` and `u = 12 * k² - 1` (`1 ≤ k`); or
    - **Subcase B2**: `u = 12 * p * k² - 1` (`1 ≤ k`). -/
theorem branchB_structural_splitting {p u a : Nat}
    (hp : IntUFD.IsNatPrime p) (hp5 : 5 ≤ p) (hu4 : 4 ≤ u)
    (heq : u ^ p + 1 = 3 * (a * a)) :
    (p % 3 = 1 ∧ ∃ k : Nat, 1 ≤ k ∧ u = 12 * (k * k) - 1) ∨
    (∃ k : Nat, 1 ≤ k ∧ u = 12 * p * (k * k) - 1) := by
  have hp_odd : p % 2 = 1 := prime_odd_of_ge_five hp hp5
  let m := p / 2
  have hp_eq : p = 2 * m + 1 := by omega
  have hm2 : 2 ≤ m := by omega
  let Q := oddQuotNat u m
  have hfac : (u + 1) * Q = 3 * (a * a) := by
    dsimp [Q]
    rw [mul_oddQuotNat (by omega) m, ← hp_eq, heq]
  obtain ⟨K, hQK⟩ := oddQuotNat_mod_u_add_one (u := u) (by omega) m
  rw [← hp_eq] at hQK
  have hQK' : Q = (u + 1) * K + p := hQK
  -- 1. Prove `3 ∣ (u + 1)`
  have hu1_mod3 : (u + 1) % 3 = 0 := by
    by_contra hne
    have huc : u % 3 = 0 ∨ u % 3 = 1 := by omega
    have hpm := nat_pow_mod3_zero_or_one (u := u) p (by omega)
    rcases huc with h0 | h1
    · have := hpm.1 h0; omega
    · have := hpm.2 h1; omega
  let m0 := (u + 1) / 3
  have hu1_eq : u + 1 = 3 * m0 := by dsimp [m0]; omega
  have hm0_pos : 1 ≤ m0 := by omega
  have hp_mod3_ne0 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.2 3 ⟨p / 3, by omega⟩ with h | h <;> omega
  have hQ_mod3 : Q % 3 = p % 3 := by
    have : Q = 3 * (m0 * K) + p := by
      rw [hQK', hu1_eq, Nat.mul_assoc]
    omega
  have hm0Q : m0 * Q = a * a := by
    have : 3 * (m0 * Q) = 3 * (a * a) := by
      rw [← Nat.mul_assoc, ← hu1_eq, hfac]
    exact Nat.eq_of_mul_eq_mul_left (by decide) this
  -- 2. Prove `g := Nat.gcd m0 Q ∈ {1, p}`
  let g := Nat.gcd m0 Q
  have hg_dvd_m0 : g ∣ m0 := Nat.gcd_dvd_left m0 Q
  have hg_dvd_Q  : g ∣ Q  := Nat.gcd_dvd_right m0 Q
  have hg_pos : 1 ≤ g := by
    by_contra hg0
    have hz : g = 0 := by omega
    rcases hg_dvd_m0 with ⟨c, hc⟩
    rw [hz] at hc; omega
  have hg_dvd_p : g ∣ p := by
    rcases hg_dvd_m0 with ⟨c1, hc1⟩
    rcases hg_dvd_Q with ⟨c2, hc2⟩
    have heq_g : g * c2 = g * (3 * c1 * K) + p := by
      have : (u + 1) * K = g * (3 * c1 * K) := by
        rw [hu1_eq, hc1]; grind
      rw [← hc2, hQK', this]
    have hle_c : 3 * c1 * K ≤ c2 := by
      by_contra hgt
      have h1 : c2 + 1 ≤ 3 * c1 * K := by omega
      have h2 := nat_mul_le_mul_left g h1
      have h3 : g * (c2 + 1) = g * c2 + g := by grind
      omega
    obtain ⟨d, hd⟩ : ∃ d : Nat, c2 = 3 * c1 * K + d := ⟨c2 - 3 * c1 * K, by omega⟩
    refine ⟨d, ?_⟩
    rw [hd] at heq_g
    have hdist : g * (3 * c1 * K + d) = g * (3 * c1 * K) + g * d := by grind
    rw [hdist] at heq_g
    omega
  rcases hp.2 g hg_dvd_p with hg1 | hgp
  · -- Subcase B1: `g = 1`
    left
    have hcop : Nat.Coprime m0 Q := hg1
    obtain ⟨s, t, hs, ht⟩ :=
      IntUFD.nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop (by rw [nat_pow_two]; exact hm0Q)
    rw [nat_pow_two] at hs ht
    have ht_mod3 : (t * t) % 3 = 0 ∨ (t * t) % 3 = 1 := by
      have hm := nat_mul_mod t t 3
      have htc : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases htc with h | h | h <;> rw [h] at hm <;> omega
    have hp_mod3_eq1 : p % 3 = 1 := by
      rw [ht] at hQ_mod3
      omega
    have hs_even : s % 2 = 0 := by
      by_contra hodd_s
      have hs4 : (s * s) % 4 = 1 := by
        have hm := nat_mul_mod s s 4
        have hsc : s % 4 = 1 ∨ s % 4 = 3 := by omega
        rcases hsc with h | h <;> rw [h] at hm <;> omega
      have hu1_4 : (u + 1) % 4 = 3 := by
        rw [hu1_eq, hs]; omega
      have hu4_eq2 : u % 4 = 2 := by omega
      have hQ4 : Q % 4 = 3 := oddQuotNat_mod4_of_mod4_eq_2 hu4_eq2 m (by omega)
      have ht4 : (t * t) % 4 = 0 ∨ (t * t) % 4 = 1 := by
        have hm := nat_mul_mod t t 4
        have htc : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
        rcases htc with h | h | h | h <;> rw [h] at hm <;> omega
      rw [ht] at hQ4
      omega
    let k := s / 2
    have hs_2k : s = 2 * k := by dsimp [k]; omega
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz] at hs_2k; rw [hs_2k] at hs; omega
    have hu1_12 : u + 1 = 12 * (k * k) := by
      rw [hu1_eq, hs, hs_2k]; grind
    exact ⟨hp_mod3_eq1, ⟨k, hk_pos, by omega⟩⟩
  · -- Subcase B2: `g = p`
    right
    have hp_dvd_m0 : p ∣ m0 := by rwa [← hgp]
    have hp_dvd_Q  : p ∣ Q  := by rwa [← hgp]
    rcases hp_dvd_m0 with ⟨w1, hw1⟩
    rcases hp_dvd_Q with ⟨q1, hq1⟩
    have hw1_pos : 1 ≤ w1 := by
      by_contra hw0
      have hz : w1 = 0 := by omega
      rw [hz, Nat.mul_zero] at hw1; omega
    have hcop_wq : Nat.Coprime w1 q1 := by
      unfold Nat.Coprime
      let d := Nat.gcd w1 q1
      have hdw : d ∣ w1 := Nat.gcd_dvd_left w1 q1
      have hdq : d ∣ q1 := Nat.gcd_dvd_right w1 q1
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have hz : d = 0 := by omega
        rcases hdw with ⟨c, hc⟩; rw [hz] at hc; omega
      rcases hdw with ⟨c1, hc1⟩
      rcases hdq with ⟨c2, hc2⟩
      have hpd_m0 : (p * d) ∣ m0 := ⟨c1, by rw [hw1, hc1, Nat.mul_assoc]⟩
      have hpd_Q  : (p * d) ∣ Q  := ⟨c2, by rw [hq1, hc2, Nat.mul_assoc]⟩
      have hpd_g  : (p * d) ∣ p  := by
        have := Nat.dvd_gcd hpd_m0 hpd_Q
        rwa [show Nat.gcd m0 Q = g from rfl, hgp] at this
      have hpd_le : p * d ≤ p := Nat.le_of_dvd (by omega) hpd_g
      by_contra hne1
      have hd2 : 2 ≤ d := by omega
      have h2p : p * 2 ≤ p * d := nat_mul_le_mul_left p hd2
      omega
    have hpp_wq : (p * p) * (w1 * q1) = a * a := by
      rw [hw1, hq1] at hm0Q
      have e1 : (p * w1) * (p * q1) = (p * p) * (w1 * q1) := by grind
      rw [← e1, hm0Q]
    have hp_dvd_aa : p ∣ a * a := ⟨p * (w1 * q1), by rw [← Nat.mul_assoc, hpp_wq]⟩
    have hp_dvd_a : p ∣ a := by
      rcases IntUFD.nat_prime_dvd_mul hp hp_dvd_aa with h | h <;> exact h
    rcases hp_dvd_a with ⟨a1, ha1⟩
    have hwq_sq : w1 * q1 = a1 * a1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p * p by
        have := nat_sq_mono hp5; omega)
      rw [hpp_wq, ha1]; grind
    obtain ⟨s, t, hs, ht⟩ :=
      IntUFD.nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_wq (by rw [nat_pow_two]; exact hwq_sq)
    rw [nat_pow_two] at hs ht
    have hs_even : s % 2 = 0 := by
      by_contra hodd_s
      have hs4 : (s * s) % 4 = 1 := by
        have hm := nat_mul_mod s s 4
        have hsc : s % 4 = 1 ∨ s % 4 = 3 := by omega
        rcases hsc with h | h <;> rw [h] at hm <;> omega
      have ht4 : (t * t) % 4 = 0 ∨ (t * t) % 4 = 1 := by
        have hm := nat_mul_mod t t 4
        have htc : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
        rcases htc with h | h | h | h <;> rw [h] at hm <;> omega
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with hp4_1 | hp4_3
      · have hps4 : (p * (s * s)) % 4 = 1 := by
          have hm := nat_mul_mod p (s * s) 4; rw [hp4_1, hs4] at hm; omega
        have hu1_4 : (u + 1) % 4 = 3 := by
          rw [hu1_eq, hw1, hs]; omega
        have hu4_eq2 : u % 4 = 2 := by omega
        have hQ4 : Q % 4 = 3 := oddQuotNat_mod4_of_mod4_eq_2 hu4_eq2 m (by omega)
        have hQt4 : Q % 4 = (t * t) % 4 := by
          rw [hq1, ht]
          have hm := nat_mul_mod p (t * t) 4
          rw [hp4_1] at hm
          omega
        omega
      · have hps4 : (p * (s * s)) % 4 = 3 := by
          have hm := nat_mul_mod p (s * s) 4; rw [hp4_3, hs4] at hm; omega
        have hu1_4 : (u + 1) % 4 = 1 := by
          rw [hu1_eq, hw1, hs]; omega
        have hu4_eq0 : u % 4 = 0 := by omega
        have hQ4 : Q % 4 = 1 := oddQuotNat_mod4_of_mod4_eq_0 hu4_eq0 m
        have hQt4 : Q % 4 = (3 * ((t * t) % 4)) % 4 := by
          rw [hq1, ht]
          have hm := nat_mul_mod p (t * t) 4
          rw [hp4_3] at hm
          omega
        omega
    let k := s / 2
    have hs_2k : s = 2 * k := by dsimp [k]; omega
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz] at hs_2k; rw [hs_2k] at hs; omega
    have hu1_12p : u + 1 = 12 * p * (k * k) := by
      rw [hu1_eq, hw1, hs, hs_2k]; grind
    exact ⟨k, hk_pos, by omega⟩

/-! ## Section 4: `UInt64`-Bitmask Quadratic-Residue Sieve & Pure-Kernel Exhaustion -/

def allBelowNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelowNat n f

private theorem allBelowNat_sound : ∀ {n : Nat} {f : Nat → Bool},
    allBelowNat n f = true → ∀ r : Nat, r < n → f r = true
  | 0, _, _, _, hr => by omega
  | n + 1, f, h, r, hr => by
    unfold allBelowNat at h
    cases hfn : f n with
    | false => rw [hfn] at h; simp at h
    | true =>
      rw [hfn] at h; simp at h
      by_cases heq : r = n
      · subst heq; exact hfn
      · exact allBelowNat_sound h r (by omega)

def modPow (base exp q : Nat) : Nat :=
  match exp with
  | 0 => 1 % q
  | e + 1 => (modPow base e q * base) % q

theorem modPow_eq (u q : Nat) : ∀ p : Nat, modPow (u % q) p q = (u ^ p) % q
  | 0 => rfl
  | e + 1 => by
    calc
      modPow (u % q) (e + 1) q
        = (modPow (u % q) e q * (u % q)) % q := rfl
      _ = (((u ^ e) % q) * (u % q)) % q := by rw [modPow_eq u q e]
      _ = (u ^ e * u) % q := (nat_mul_mod (u ^ e) u q).symm
      _ = (u ^ (e + 1)) % q := by rw [Nat.pow_succ]

/-- Recursion-free addition-chain modular exponentiation for `p ∈ {5, 7, 11, 13, 19, 31}`. -/
def fastModPow (r p q : Nat) : Nat :=
  match p with
  | 5 =>
    let r2 := (r * r) % q
    let r4 := (r2 * r2) % q
    (r4 * r) % q
  | 7 =>
    let r2 := (r * r) % q
    let r3 := (r2 * r) % q
    let r6 := (r3 * r3) % q
    (r6 * r) % q
  | 11 =>
    let r2 := (r * r) % q
    let r4 := (r2 * r2) % q
    let r5 := (r4 * r) % q
    let r10 := (r5 * r5) % q
    (r10 * r) % q
  | 13 =>
    let r2 := (r * r) % q
    let r3 := (r2 * r) % q
    let r6 := (r3 * r3) % q
    let r12 := (r6 * r6) % q
    (r12 * r) % q
  | 19 =>
    let r2 := (r * r) % q
    let r3 := (r2 * r) % q
    let r6 := (r3 * r3) % q
    let r9 := (r6 * r3) % q
    let r18 := (r9 * r9) % q
    (r18 * r) % q
  | 31 =>
    let r2 := (r * r) % q
    let r3 := (r2 * r) % q
    let r6 := (r3 * r3) % q
    let r12 := (r6 * r6) % q
    let r15 := (r12 * r3) % q
    let r30 := (r15 * r15) % q
    (r30 * r) % q
  | _ => modPow r p q

private theorem mul_mod_pow_step {u q m n a b : Nat}
    (ha : a = (u ^ m) % q) (hb : b = (u ^ n) % q) :
    (a * b) % q = (u ^ (m + n)) % q := by
  rw [ha, hb, ← nat_mul_mod (u ^ m) (u ^ n) q, ← nat_pow_add u m n]

theorem fastModPow_eq (u p q : Nat) : fastModPow (u % q) p q = (u ^ p) % q := by
  have h1 : u % q = (u ^ 1) % q := by rw [nat_pow_one]
  by_cases hp5 : p = 5
  · subst hp5; unfold fastModPow
    have h2 := mul_mod_pow_step h1 h1
    have h4 := mul_mod_pow_step h2 h2
    exact mul_mod_pow_step h4 h1
  · by_cases hp7 : p = 7
    · subst hp7; unfold fastModPow
      have h2 := mul_mod_pow_step h1 h1
      have h3 := mul_mod_pow_step h2 h1
      have h6 := mul_mod_pow_step h3 h3
      exact mul_mod_pow_step h6 h1
    · by_cases hp11 : p = 11
      · subst hp11; unfold fastModPow
        have h2 := mul_mod_pow_step h1 h1
        have h4 := mul_mod_pow_step h2 h2
        have h5 := mul_mod_pow_step h4 h1
        have h10 := mul_mod_pow_step h5 h5
        exact mul_mod_pow_step h10 h1
      · by_cases hp13 : p = 13
        · subst hp13; unfold fastModPow
          have h2 := mul_mod_pow_step h1 h1
          have h3 := mul_mod_pow_step h2 h1
          have h6 := mul_mod_pow_step h3 h3
          have h12 := mul_mod_pow_step h6 h6
          exact mul_mod_pow_step h12 h1
        · by_cases hp19 : p = 19
          · subst hp19; unfold fastModPow
            have h2 := mul_mod_pow_step h1 h1
            have h3 := mul_mod_pow_step h2 h1
            have h6 := mul_mod_pow_step h3 h3
            have h9 := mul_mod_pow_step h6 h3
            have h18 := mul_mod_pow_step h9 h9
            exact mul_mod_pow_step h18 h1
          · by_cases hp31 : p = 31
            · subst hp31; unfold fastModPow
              have h2 := mul_mod_pow_step h1 h1
              have h3 := mul_mod_pow_step h2 h1
              have h6 := mul_mod_pow_step h3 h3
              have h12 := mul_mod_pow_step h6 h6
              have h15 := mul_mod_pow_step h12 h3
              have h30 := mul_mod_pow_step h15 h15
              exact mul_mod_pow_step h30 h1
            · have hdef : fastModPow (u % q) p q = modPow (u % q) p q := by
                unfold fastModPow
                split <;> first | omega | rfl
              rw [hdef, modPow_eq]

/-- Precomputed `UInt64` bitmasks of `{ (3 * x²) % q | 0 ≤ x < q }` for `q ∈ [5..47]`. -/
def mask3Sq : Nat → UInt64
  | 5  => 0xd
  | 7  => 0x69
  | 11 => 0x23b
  | 13 => 0x161b
  | 17 => 0x5ce9
  | 19 => 0x4f50d
  | 23 => 0x5335f
  | 29 => 0xc2edd0d
  | 31 => 0x6de2b849
  | 37 => 0x165e211e9b
  | 41 => 0x4c7d4af8c9
  | 43 => 0x4a77c5c11ad
  | 47 => 0x4351b2753df
  | _  => 0xffffffffffffffff

def has3SqBit (q rem : Nat) : Bool :=
  (((mask3Sq q) >>> rem.toUInt64) &&& 1) == 1

def checkPrime3SqMask (q : Nat) : Bool :=
  decide (1 < q) && allBelowNat q (fun x => has3SqBit q ((3 * (x * x)) % q))

def modPrimeList : List Nat := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private theorem modPrimeList_masks_verified :
    modPrimeList.all checkPrime3SqMask = true := by decide

def isModObstructedAt (u p q : Nat) : Bool :=
  !has3SqBit q ((fastModPow (u % q) p q + 1) % q)

theorem isModObstructedAt_sound {u p q a : Nat}
    (hmask : checkPrime3SqMask q = true)
    (h : isModObstructedAt u p q = true) : u ^ p + 1 ≠ 3 * (a * a) := by
  intro heq
  unfold checkPrime3SqMask at hmask
  have hq : 1 < q := by
    cases h1 : decide (1 < q) with
    | false => rw [h1] at hmask; simp at hmask
    | true => exact of_decide_eq_true h1
  have hall : allBelowNat q (fun x => has3SqBit q ((3 * (x * x)) % q)) = true := by
    have hd : decide (1 < q) = true := decide_eq_true hq
    rw [hd] at hmask; simpa using hmask
  have hlhs : (fastModPow (u % q) p q + 1) % q = (u ^ p + 1) % q := by
    calc
      (fastModPow (u % q) p q + 1) % q
        = ((u ^ p) % q + 1 % q) % q := by rw [fastModPow_eq u p q, one_mod_of_gt_one hq]
      _ = (u ^ p + 1) % q := (nat_add_mod (u ^ p) 1 q).symm
  have hrhs : (3 * (a * a)) % q = (3 * ((a % q) * (a % q))) % q := by
    calc
      (3 * (a * a)) % q
        = ((3 % q) * ((a * a) % q)) % q := nat_mul_mod 3 (a * a) q
      _ = ((3 % q) * (((a % q) * (a % q)) % q)) % q := by rw [nat_mul_mod a a q]
      _ = (3 * ((a % q) * (a % q))) % q := (nat_mul_mod 3 ((a % q) * (a % q)) q).symm
  have hrem_eq : (fastModPow (u % q) p q + 1) % q = (3 * ((a % q) * (a % q))) % q := by
    rw [hlhs, heq, hrhs]
  have hbit : has3SqBit q ((fastModPow (u % q) p q + 1) % q) = true := by
    rw [hrem_eq]
    exact allBelowNat_sound hall (a % q) (nat_mod_lt a (by omega))
  unfold isModObstructedAt at h
  rw [hbit] at h
  simp at h

def isModObstructed (u p : Nat) : List Nat → Bool
  | [] => false
  | q :: qs => if isModObstructedAt u p q then true else isModObstructed u p qs

theorem isModObstructed_sound {u p a : Nat} :
    ∀ qs : List Nat, qs.all checkPrime3SqMask = true →
      isModObstructed u p qs = true → u ^ p + 1 ≠ 3 * (a * a)
  | [], _, h => by simp [isModObstructed] at h
  | q :: qs, hmasks, h => by
    have hq_mask : checkPrime3SqMask q = true := by
      cases hc : checkPrime3SqMask q with
      | false => simp [List.all, hc] at hmasks
      | true => rfl
    have hqs_masks : qs.all checkPrime3SqMask = true := by
      simpa [List.all, hq_mask] using hmasks
    unfold isModObstructed at h
    by_cases hq : isModObstructedAt u p q = true
    · exact isModObstructedAt_sound hq_mask hq
    · simp [hq] at h
      exact isModObstructed_sound qs hqs_masks h

/-- Balanced binary-tree range check (`depth ≤ 12` for `count ≤ 4096`) preventing
    deep linear recursion in pure-kernel `by decide`. -/
def allRangeTree : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, start, count, f =>
    if count == 0 then true
    else if count == 1 then f start
    else false
  | fuel + 1, start, count, f =>
    if count == 0 then true
    else if count == 1 then f start
    else
      let half := count / 2
      allRangeTree fuel start half f && allRangeTree fuel (start + half) (count - half) f

private theorem allRangeTree_sound :
    ∀ (fuel start count : Nat) (f : Nat → Bool),
      allRangeTree fuel start count f = true →
      ∀ k : Nat, start ≤ k → k < start + count → f k = true
  | 0, start, count, f, h, k, hlo, hhi => by
    unfold allRangeTree at h
    by_cases hc0 : count = 0
    · omega
    · by_cases hc1 : count = 1
      · subst hc1
        have hk : k = start := by omega
        subst hk
        simpa using h
      · have b0 : (count == 0) = false := by simp [hc0]
        have b1 : (count == 1) = false := by simp [hc1]
        rw [b0, b1] at h
        simp at h
  | fuel + 1, start, count, f, h, k, hlo, hhi => by
    unfold allRangeTree at h
    by_cases hc0 : count = 0
    · omega
    · by_cases hc1 : count = 1
      · subst hc1
        have hk : k = start := by omega
        subst hk
        simpa using h
      · have b0 : (count == 0) = false := by simp [hc0]
        have b1 : (count == 1) = false := by simp [hc1]
        rw [b0, b1] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        let half := count / 2
        cases hL : allRangeTree fuel start half f with
        | false => rw [hL] at h; simp at h
        | true =>
          rw [hL] at h; simp at h
          by_cases hk : k < start + half
          · exact allRangeTree_sound fuel start half f hL k hlo hk
          · exact allRangeTree_sound fuel (start + half) (count - half) f h k
              (by omega) (by omega)

def allObstructedRange (coeff p K : Nat) : Bool :=
  allRangeTree 12 1 K (fun kk => isModObstructed (coeff * (kk * kk) - 1) p modPrimeList)

theorem allObstructedRange_sound {coeff p k K a : Nat}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (h : allObstructedRange coeff p K = true) :
    (coeff * (k * k) - 1) ^ p + 1 ≠ 3 * (a * a) := by
  have hob := allRangeTree_sound 12 1 K
    (fun kk => isModObstructed (coeff * (kk * kk) - 1) p modPrimeList)
    h k hk1 (by omega)
  exact isModObstructed_sound modPrimeList modPrimeList_masks_verified hob

private theorem k_le_of_pow_bound {C p k kmax u : Nat}
    (hu : u = C * (k * k) - 1)
    (hbound : u ^ p + 1 < 2 ^ 124)
    (hcut : 2 ^ 124 ≤ (C * ((kmax + 1) * (kmax + 1)) - 1) ^ p + 1) :
    k ≤ kmax := by
  by_contra hgt
  have hk1 : kmax + 1 ≤ k := by omega
  have hsq : (kmax + 1) * (kmax + 1) ≤ k * k := nat_sq_mono hk1
  have hC : C * ((kmax + 1) * (kmax + 1)) ≤ C * (k * k) := nat_mul_le_mul_left C hsq
  have hu_ge : C * ((kmax + 1) * (kmax + 1)) - 1 ≤ u := by omega
  have hpow : (C * ((kmax + 1) * (kmax + 1)) - 1) ^ p ≤ u ^ p := nat_pow_mono_base hu_ge p
  omega

/-! ### Pure-Kernel Verification of the 8 Non-Empty Ranges (896 Candidates Total) -/

private theorem cert_b2_p5  : allObstructedRange 60  5  697 = true := by decide
private theorem cert_b1_p7  : allObstructedRange 12  7  133 = true := by decide
private theorem cert_b2_p7  : allObstructedRange 84  7  50  = true := by decide
private theorem cert_b2_p11 : allObstructedRange 132 11 4   = true := by decide
private theorem cert_b1_p13 : allObstructedRange 12  13 7   = true := by decide
private theorem cert_b2_p13 : allObstructedRange 156 13 2   = true := by decide
private theorem cert_b1_p19 : allObstructedRange 12  19 2   = true := by decide
private theorem cert_b1_p31 : allObstructedRange 12  31 1   = true := by decide

private theorem cut_11_37  : 2 ^ 124 ≤ 11 ^ 37 + 1  := by decide
private theorem cut_203_17 : 2 ^ 124 ≤ 203 ^ 17 + 1 := by decide

/-- Complete exclusion of `u^p + 1 = 3 * a²` for all primes `5 ≤ p ≤ 61` with
    `4 ≤ u` and `u^p + 1 < 2^124`. -/
theorem no_nat_up_add_one_eq_three_sq_below_2_124
    {p u a : Nat} (hp : IntUFD.IsNatPrime p) (hp5 : 5 ≤ p) (hp61 : p ≤ 61)
    (hu4 : 4 ≤ u) (hbound : u ^ p + 1 < 2 ^ 124) :
    u ^ p + 1 ≠ 3 * (a * a) := by
  intro heq
  by_cases hp37 : 37 ≤ p
  · -- All primes `37 ≤ p ≤ 61` satisfy `u ≥ 11` in both B1 and B2, violating `11^37 + 1 ≥ 2^124`
    have hu11 : 11 ≤ u := by
      rcases branchB_structural_splitting hp hp5 hu4 heq with ⟨_, k, hk1, huk⟩ | ⟨k, hk1, huk⟩
      · have hkk : 1 ≤ k * k := nat_sq_mono hk1
        have h1 := nat_mul_le_mul_left 12 hkk
        rw [Nat.mul_one] at h1
        omega
      · have hkk : 1 ≤ k * k := nat_sq_mono hk1
        have h1 := nat_mul_le_mul_left (12 * p) hkk
        rw [Nat.mul_one] at h1
        omega
    have hp1 : 11 ^ 37 ≤ 11 ^ p := nat_pow_mono_exp (by decide) hp37
    have hp2 : 11 ^ p ≤ u ^ p := nat_pow_mono_base hu11 p
    have hc  := cut_11_37
    omega
  · -- Remaining 9 primes `p ∈ {5, 7, 11, 13, 17, 19, 23, 29, 31}`
    have hp_cases := prime_5_to_61_cases hp hp5 hp61
    rcases branchB_structural_splitting hp hp5 hu4 heq with ⟨hp3_1, k, hk1, huk⟩ | ⟨k, hk1, huk⟩
    · -- Subcase B1 (`p % 3 = 1`, `u = 12 * k² - 1`): only `p ∈ {7, 13, 19, 31}` survive `p % 3 = 1`
      have hp_b1 : p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31 := by omega
      rcases hp_b1 with rfl | rfl | rfl | rfl
      · have hk := k_le_of_pow_bound (C := 12) (kmax := 133) huk hbound (by decide)
        rw [huk] at heq
        exact allObstructedRange_sound hk1 hk cert_b1_p7 heq
      · have hk := k_le_of_pow_bound (C := 12) (kmax := 7) huk hbound (by decide)
        rw [huk] at heq
        exact allObstructedRange_sound hk1 hk cert_b1_p13 heq
      · have hk := k_le_of_pow_bound (C := 12) (kmax := 2) huk hbound (by decide)
        rw [huk] at heq
        exact allObstructedRange_sound hk1 hk cert_b1_p19 heq
      · have hk := k_le_of_pow_bound (C := 12) (kmax := 1) huk hbound (by decide)
        rw [huk] at heq
        exact allObstructedRange_sound hk1 hk cert_b1_p31 heq
    · -- Subcase B2 (`u = 12 * p * k² - 1`)
      by_cases hp17 : 17 ≤ p
      · -- For `17 ≤ p < 37`, `u ≥ 12 * 17 - 1 = 203`, violating `203^17 + 1 ≥ 2^124`
        have hkk : 1 ≤ k * k := nat_sq_mono hk1
        have h1 := nat_mul_le_mul_left (12 * p) hkk
        rw [Nat.mul_one] at h1
        have hu203 : 203 ≤ u := by omega
        have hp1 : 203 ^ 17 ≤ 203 ^ p := nat_pow_mono_exp (by decide) hp17
        have hp2 : 203 ^ p ≤ u ^ p := nat_pow_mono_base hu203 p
        have hc  := cut_203_17
        omega
      · -- Only `p ∈ {5, 7, 11, 13}` remain
        have hp_b2 : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by omega
        rcases hp_b2 with rfl | rfl | rfl | rfl
        · have hk := k_le_of_pow_bound (C := 60) (kmax := 697) huk hbound (by decide)
          rw [huk] at heq
          exact allObstructedRange_sound hk1 hk cert_b2_p5 heq
        · have hk := k_le_of_pow_bound (C := 84) (kmax := 50) huk hbound (by decide)
          rw [huk] at heq
          exact allObstructedRange_sound hk1 hk cert_b2_p7 heq
        · have hk := k_le_of_pow_bound (C := 132) (kmax := 4) huk hbound (by decide)
          rw [huk] at heq
          exact allObstructedRange_sound hk1 hk cert_b2_p11 heq
        · have hk := k_le_of_pow_bound (C := 156) (kmax := 2) huk hbound (by decide)
          rw [huk] at heq
          exact allObstructedRange_sound hk1 hk cert_b2_p13 heq

/-! ## Section 5: Stage 2 Master Theorem — Complete Exclusion of Branch B (`w.im = 0`) -/

private theorem natCast_pow_eq (u : Nat) : ∀ k : Nat, ((u ^ k : Nat) : Int) = (u : Int) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, natCast_pow_eq u k]

/-- **Stage 2 Main Theorem**: Under `CoverXZ12BoundSpec`, the `w.im = 0` branch of
    `β² + 1 = αᵖ` (`p ≥ 5` prime, `α ≠ 0` non-unit in `Z[ζ₃]`) has no solutions. -/
theorem branchB_impossible_of_coverXZ12 (hATG12 : CoverXZ12BoundSpec)
    {α β : EInt} {w : GInt} {p : Nat}
    (hp : IntUFD.IsNatPrime p) (hp5 : 5 ≤ p)
    (hα0 : α ≠ 0) (hαu : ¬IsUnitE α)
    (heq : β ^ (2 : Nat) + 1 = α ^ p)
    (hwp : w ^ p = ⟨EInt.norm β - 1, 2 * β.re - β.im⟩)
    (hge13 : 13 ≤ GInt.norm w)
    (him0 : w.im = 0) :
    False := by
  have hp61 : p ≤ 61 := prime_le_61_of_coverXZ12 hATG12 hp hp5 hα0 hαu heq
  have hodd : p % 2 = 1 := prime_odd_of_ge_five hp hp5
  obtain ⟨hw4, hβ_rho, heq_int⟩ :=
    branchB_v_eq_zero_reduction (by omega : 3 ≤ p) hodd hwp hge13 him0
  have hnormβ_lt : EInt.norm β < (2 : Int) ^ (124 : Nat) :=
    (hATG12.bound_sq_add_one_eq_pow α β p hp hp5 hα0 hαu heq).2.2
  have hnormβ_eq : EInt.norm β = 3 * (β.re * β.re) := by
    rw [hβ_rho, EInt.norm_mul, EInt.norm_ofInt, EInt.norm_rho]
    grind
  let u : Nat := w.re.toNat
  let a : Nat := β.re.natAbs
  have hu_cast : (u : Int) = w.re := by dsimp [u]; omega
  have hu4 : 4 ≤ u := by omega
  have ha_sq : ((a * a : Nat) : Int) = β.re * β.re := by
    rw [Int.natCast_mul]
    dsimp [a]
    by_cases hb : 0 ≤ β.re
    · have ha_eq : (β.re.natAbs : Int) = β.re := by omega
      rw [ha_eq]
    · have ha_eq : (β.re.natAbs : Int) = -β.re := by omega
      rw [ha_eq]; grind
  have hup_cast : ((u ^ p + 1 : Nat) : Int) = w.re ^ p + 1 := by
    rw [Int.natCast_add, natCast_pow_eq, hu_cast]
    rfl
  have h3a_cast : ((3 * (a * a) : Nat) : Int) = 3 * (β.re * β.re) := by
    rw [Int.natCast_mul, ha_sq]
    rfl
  have heq_nat : u ^ p + 1 = 3 * (a * a) := by omega
  have h2_124 : (2 : Int) ^ (124 : Nat) = ((2 ^ 124 : Nat) : Int) := by
    rw [natCast_pow_eq]; rfl
  have hbound_nat : u ^ p + 1 < 2 ^ 124 := by omega
  exact no_nat_up_add_one_eq_three_sq_below_2_124 hp hp5 hp61 hu4 hbound_nat heq_nat

end EisensteinCatalan
