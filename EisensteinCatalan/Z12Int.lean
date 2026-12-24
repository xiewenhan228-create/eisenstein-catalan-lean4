module

/-
  EisensteinCatalan/Z12Int.lean
  Part II (Stage 1): Twelve-cyclotomic arithmetic in Z[ζ₁₂] = Z[ζ₃, i],
  Voronoi-sharpened Euclidean division, UFD coprime power splitting,
  relative-norm elimination of the rank-1 unit group via Z[i],
  and zero-axiom rational interval audit of the Cover-X height bound over Q(ζ₁₂)
  for the remaining classical Catalan subfamily β² + 1 = αᵖ (p ≥ 5 odd prime).

  100% self-contained on top of core Lean 4 Init + Part I's Basic & UnitsAndATGBound,
  zero Mathlib dependencies, zero sorry, zero custom axioms.
-/

public import EisensteinCatalan.Basic
public import EisensteinCatalan.UnitsAndATGBound

@[expose] public section

namespace EisensteinCatalan

open EInt

/-! ## Section 1: Integer Helpers & Voronoi-Sharpened Euclidean Division in Z[ζ₃] -/

private theorem z12_int_pow_add (a : Int) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, z12_int_pow_add a m n, Int.mul_assoc]

private theorem z12_int_pow_mul (a : Int) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.mul_succ, z12_int_pow_add, Int.pow_succ, z12_int_pow_mul a m n]

theorem int_pow_lt_of_lt {a b : Int} (ha : 0 ≤ a) (hab : a < b) :
    ∀ k : Nat, 1 ≤ k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by
    have h1 : a ^ (1 : Nat) = a := by simp [Int.pow_succ]
    have h2 : b ^ (1 : Nat) = b := by simp [Int.pow_succ]
    omega
  | k + 2, _ => by
    have ih := int_pow_lt_of_lt ha hab (k + 1) (by omega)
    have hak_nn : 0 ≤ a ^ (k + 1) := by
      have h0 : (0 : Int) ^ (k + 1) = 0 := by
        clear ih; induction k with
        | zero => rfl
        | succ m ihm => simp [Int.pow_succ, ihm]
      have := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 0) ha (k + 1)
      omega
    rw [Int.pow_succ a (k + 1), Int.pow_succ b (k + 1)]
    have hdiff : b ^ (k + 1) * b - a ^ (k + 1) * a =
        (b ^ (k + 1) - a ^ (k + 1)) * b + a ^ (k + 1) * (b - a) := by grind
    have h1 : 1 * 1 ≤ (b ^ (k + 1) - a ^ (k + 1)) * b :=
      Int.mul_le_mul (by omega) (by omega) (by decide) (by omega)
    have h2 : 0 ≤ a ^ (k + 1) * (b - a) := Int.mul_nonneg hak_nn (by omega)
    omega

theorem int_pow_inj_nonneg {a b : Int} {p : Nat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) (heq : a ^ p = b ^ p) : a = b := by
  by_cases hlt : a < b
  · have := int_pow_lt_of_lt ha hlt p hp; omega
  · by_cases hgt : b < a
    · have := int_pow_lt_of_lt hb hgt p hp; omega
    · omega

theorem int_sq_eq_three_mul_sq_zero {a b : Int} (h : a * a = 3 * (b * b)) :
    a = 0 ∧ b = 0 := by
  have wf : ∀ n : Nat, ∀ x y : Int, (x * x).toNat = n → x * x = 3 * (y * y) → x = 0 ∧ y = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x y hxn hxy
      by_cases hx0 : x = 0
      · subst hx0
        have hy2 : y * y = 0 := by omega
        exact ⟨rfl, int_sq_eq_zero hy2⟩
      · exfalso
        have hx2_pos : 0 < x * x := by
          by_cases hge : 1 ≤ x
          · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 1) hge; omega
          · have hle : x ≤ -1 := by omega
            have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 1) hle; omega
        have hmod3 : (x * x) % 3 = 0 := by omega
        have hx_rem : x % 3 = 0 := by
          have hm := Int.mul_emod x x 3
          have hc : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
          rcases hc with h0 | h1 | h2
          · exact h0
          · rw [h1] at hm; omega
          · rw [h2] at hm; omega
        let x1 := x / 3
        have hx_eq : x = 3 * x1 := by
          have hd := Int.mul_ediv_add_emod x 3
          dsimp [x1]; omega
        have hy_eq : y * y = 3 * (x1 * x1) := by
          have : x * x = 9 * (x1 * x1) := by rw [hx_eq]; grind
          omega
        have hx1_nn := int_sq_nonneg x1
        have hy2_nn := int_sq_nonneg y
        have hlt_int : y * y < x * x := by
          have : x * x = 9 * (x1 * x1) := by rw [hx_eq]; grind
          omega
        have hlt_nat : (y * y).toNat < n := by omega
        have ⟨hy0, hx10⟩ := ih (y * y).toNat hlt_nat y x1 rfl hy_eq
        have : x = 0 := by rw [hx_eq, hx10]; rfl
        exact hx0 this
  exact wf (a * a).toNat a b rfl h

theorem int_hex_quad_le {a b N : Int} (hN : 0 ≤ N)
    (ha1 : -N ≤ a) (ha2 : a ≤ N) (hb1 : -N ≤ b) (hb2 : b ≤ N)
    (hab1 : -N ≤ a + b) (hab2 : a + b ≤ N) :
    a * a + a * b + b * b ≤ N * N := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hsq : (a + b) * (a + b) ≤ N * N := Int.mul_le_mul hab2 hab2 (by omega) hN
      have hab_nn : 0 ≤ a * b := Int.mul_nonneg ha hb
      have hid : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by grind
      omega
    · let c := -b
      have hc0 : 0 ≤ c := by omega
      have hcN : c ≤ N := by omega
      have hid : a * a + a * b + b * b = a * a - a * c + c * c := by dsimp [c]; grind
      rw [hid]
      by_cases hca : c ≤ a
      · have h1 : 0 ≤ c * (a - c) := Int.mul_nonneg hc0 (by omega)
        have h2 : a * a ≤ N * N := Int.mul_le_mul ha2 ha2 ha hN
        have h3 : a * a - (a * a - a * c + c * c) = c * (a - c) := by grind
        omega
      · have h1 : 0 ≤ a * (c - a) := Int.mul_nonneg ha (by omega)
        have h2 : c * c ≤ N * N := Int.mul_le_mul hcN hcN hc0 hN
        have h3 : c * c - (a * a - a * c + c * c) = a * (c - a) := by grind
        omega
  · by_cases hb : 0 ≤ b
    · let c := -a
      have hc0 : 0 ≤ c := by omega
      have hcN : c ≤ N := by omega
      have hid : a * a + a * b + b * b = c * c - c * b + b * b := by dsimp [c]; grind
      rw [hid]
      by_cases hbc : b ≤ c
      · have h1 : 0 ≤ b * (c - b) := Int.mul_nonneg hb (by omega)
        have h2 : c * c ≤ N * N := Int.mul_le_mul hcN hcN hc0 hN
        have h3 : c * c - (c * c - c * b + b * b) = b * (c - b) := by grind
        omega
      · have h1 : 0 ≤ c * (b - c) := Int.mul_nonneg hc0 (by omega)
        have h2 : b * b ≤ N * N := Int.mul_le_mul hb2 hb2 hb hN
        have h3 : b * b - (c * c - c * b + b * b) = c * (b - c) := by grind
        omega
    · let a' := -a
      let b' := -b
      have ha' : 0 ≤ a' := by omega
      have hb' : 0 ≤ b' := by omega
      have hab' : a' + b' ≤ N := by omega
      have hsq : (a' + b') * (a' + b') ≤ N * N := Int.mul_le_mul hab' hab' (by omega) hN
      have hab_nn : 0 ≤ a' * b' := Int.mul_nonneg ha' hb'
      have hid1 : (a' + b') * (a' + b') = a * a + 2 * (a' * b') + b * b := by
        dsimp [a', b']; grind
      have hid2 : a' * b' = a * b := by dsimp [a', b']; grind
      omega

namespace EInt

def cdiv (x N : Int) : Int := (2 * x + N) / (2 * N)

theorem cdiv_rem_bounds {x N : Int} (hN : 0 < N) :
    -N ≤ 2 * (x - N * cdiv x N) ∧ 2 * (x - N * cdiv x N) < N := by
  have h2N_pos : 0 < 2 * N := by omega
  have h2N_ne : 2 * N ≠ 0 := by omega
  have hdiv := Int.mul_ediv_add_emod (2 * x + N) (2 * N)
  have hlo := Int.emod_nonneg (2 * x + N) h2N_ne
  have hhi := Int.emod_lt_of_pos (2 * x + N) h2N_pos
  have hid : (2 * N) * ((2 * x + N) / (2 * N)) = 2 * (N * cdiv x N) := by
    unfold cdiv; grind
  omega

def hexQuoPair (U V N : Int) : Int × Int :=
  let q1 := cdiv U N
  let q2 := cdiv V N
  let r1 := U - N * q1
  let r2 := V - N * q2
  if 2 * r1 - r2 > N then
    if r1 + r2 ≥ 0 then (q1 + 1, q2) else (q1, q2 - 1)
  else if 2 * r1 - r2 < -N then
    if r1 + r2 ≤ 0 then (q1 - 1, q2) else (q1, q2 + 1)
  else if 2 * r2 - r1 > N then
    (q1, q2 + 1)
  else if 2 * r2 - r1 < -N then
    (q1, q2 - 1)
  else
    (q1, q2)

theorem hexQuoPair_bounds {U V N : Int} (hN : 0 < N) :
    let pq := hexQuoPair U V N;
    let rr1 := U - N * pq.1;
    let rr2 := V - N * pq.2;
    -N ≤ 2 * rr1 - rr2 ∧ 2 * rr1 - rr2 ≤ N ∧
    -N ≤ 2 * rr2 - rr1 ∧ 2 * rr2 - rr1 ≤ N ∧
    -N ≤ rr1 + rr2 ∧ rr1 + rr2 ≤ N := by
  have hb1 := cdiv_rem_bounds (x := U) hN
  have hb2 := cdiv_rem_bounds (x := V) hN
  dsimp [hexQuoPair]
  by_cases c1 : 2 * (U - N * cdiv U N) - (V - N * cdiv V N) > N
  · simp only [c1, ↓reduceIte]
    by_cases s1 : (U - N * cdiv U N) + (V - N * cdiv V N) ≥ 0
    · simp only [s1, ↓reduceIte]
      have e1 : U - N * (cdiv U N + 1) = (U - N * cdiv U N) - N := by grind
      rw [e1]; omega
    · simp only [s1, ↓reduceIte]
      have e2 : V - N * (cdiv V N - 1) = (V - N * cdiv V N) + N := by grind
      rw [e2]; omega
  · simp only [c1, ↓reduceIte]
    by_cases c2 : 2 * (U - N * cdiv U N) - (V - N * cdiv V N) < -N
    · simp only [c2, ↓reduceIte]
      by_cases s2 : (U - N * cdiv U N) + (V - N * cdiv V N) ≤ 0
      · simp only [s2, ↓reduceIte]
        have e1 : U - N * (cdiv U N - 1) = (U - N * cdiv U N) + N := by grind
        rw [e1]; omega
      · simp only [s2, ↓reduceIte]
        have e2 : V - N * (cdiv V N + 1) = (V - N * cdiv V N) - N := by grind
        rw [e2]; omega
    · simp only [c2, ↓reduceIte]
      by_cases c3 : 2 * (V - N * cdiv V N) - (U - N * cdiv U N) > N
      · simp only [c3, ↓reduceIte]
        have e2 : V - N * (cdiv V N + 1) = (V - N * cdiv V N) - N := by grind
        rw [e2]; omega
      · simp only [c3, ↓reduceIte]
        by_cases c4 : 2 * (V - N * cdiv V N) - (U - N * cdiv U N) < -N
        · simp only [c4, ↓reduceIte]
          have e2 : V - N * (cdiv V N - 1) = (V - N * cdiv V N) + N := by grind
          rw [e2]; omega
        · simp only [c4, ↓reduceIte]; omega

/-- Voronoi-sharpened Euclidean quotient in `Z[ζ₃]`, achieving `3 * N(hrem a b) ≤ N(b)`. -/
def hquo (a b : EInt) : EInt :=
  let n := norm b
  if n = 0 then 0
  else
    let u := a * conj b
    let pq := hexQuoPair u.re u.im n
    ⟨pq.1, pq.2⟩

def hrem (a b : EInt) : EInt := a - b * hquo a b

theorem hquo_add_hrem (a b : EInt) : b * hquo a b + hrem a b = a := by
  unfold hrem; apply ext <;> simp <;> omega

theorem three_mul_norm_hrem_le (a b : EInt) (hb : b ≠ 0) :
    3 * norm (hrem a b) ≤ norm b := by
  have hn_pos : 0 < norm b := norm_pos hb
  have hn_ne : norm b ≠ 0 := by omega
  let N := norm b
  let u := a * conj b
  let pq := hexQuoPair u.re u.im N
  have hprod : hrem a b * conj b = ⟨u.re - N * pq.1, u.im - N * pq.2⟩ := by
    have hrem_mul : hrem a b * conj b = u - (b * conj b) * hquo a b := by
      unfold hrem
      apply ext <;> simp [u] <;> grind
    rw [hrem_mul, mul_conj]
    unfold hquo
    simp [hn_ne]
    apply ext <;> simp [u, N, pq]
  have hbnds := hexQuoPair_bounds (U := u.re) (V := u.im) hn_pos
  dsimp at hbnds
  let rr1 := u.re - N * pq.1
  let rr2 := u.im - N * pq.2
  have hquad : (2 * rr1 - rr2) * (2 * rr1 - rr2) +
      (2 * rr1 - rr2) * (2 * rr2 - rr1) +
      (2 * rr2 - rr1) * (2 * rr2 - rr1) ≤ N * N := by
    apply int_hex_quad_le (by omega : 0 ≤ N)
      hbnds.1 hbnds.2.1 hbnds.2.2.1 hbnds.2.2.2.1
    · have : (2 * rr1 - rr2) + (2 * rr2 - rr1) = rr1 + rr2 := by omega
      rw [this]; exact hbnds.2.2.2.2.1
    · have : (2 * rr1 - rr2) + (2 * rr2 - rr1) = rr1 + rr2 := by omega
      rw [this]; exact hbnds.2.2.2.2.2
  have hnorm_id : 3 * norm ⟨rr1, rr2⟩ =
      (2 * rr1 - rr2) * (2 * rr1 - rr2) +
      (2 * rr1 - rr2) * (2 * rr2 - rr1) +
      (2 * rr2 - rr1) * (2 * rr2 - rr1) := by
    unfold norm; simp; grind
  have hmul_le : (3 * norm (hrem a b)) * N ≤ N * N := by
    have heq : (3 * norm (hrem a b)) * N = 3 * norm (hrem a b * conj b) := by
      rw [norm_mul, norm_conj]; grind
    rw [heq, hprod]
    change 3 * norm ⟨rr1, rr2⟩ ≤ N * N
    rw [hnorm_id]; exact hquad
  by_contra hgt
  have hge1 : N + 1 ≤ 3 * norm (hrem a b) := by omega
  have hmul2 : (N + 1) * N ≤ (3 * norm (hrem a b)) * N :=
    Int.mul_le_mul_of_nonneg_right hge1 (by omega)
  have hexp : (N + 1) * N = N * N + N := by grind
  omega

end EInt

/-! ## Section 2: Modular Obstructions & Minimum Norm `N(α) ≥ 13` for `β² + 1 = αᵖ` -/

theorem not_four_dvd_sq_add_one (β : EInt) : ¬(ofInt 4 ∣ₑ (β ^ (2 : Nat) + 1)) := by
  rintro ⟨c, hc⟩
  have hre := congrArg EInt.re hc
  have him := congrArg EInt.im hc
  rw [pow_two] at hre him
  simp at hre him
  have h1 : (β.re * β.re - β.im * β.im + 1) % 4 = 0 := by omega
  have h2 : (2 * β.re * β.im - β.im * β.im) % 4 = 0 := by
    have : 2 * β.re * β.im - β.im * β.im = β.re * β.im + β.im * β.re - β.im * β.im := by grind
    omega
  have hr_cases : β.re % 4 = 0 ∨ β.re % 4 = 1 ∨ β.re % 4 = 2 ∨ β.re % 4 = 3 := by omega
  have hi_cases : β.im % 4 = 0 ∨ β.im % 4 = 1 ∨ β.im % 4 = 2 ∨ β.im % 4 = 3 := by omega
  have em1 : (β.re * β.re - β.im * β.im + 1) % 4 =
      (((β.re % 4) * (β.re % 4) - (β.im % 4) * (β.im % 4)) + 1) % 4 := by
    rw [Int.add_emod, Int.sub_emod, Int.mul_emod β.re, Int.mul_emod β.im,
        ← Int.sub_emod, ← Int.add_emod]
  have em2 : (2 * β.re * β.im - β.im * β.im) % 4 =
      (2 * (((β.re % 4) * (β.im % 4)) % 4) - (β.im % 4) * (β.im % 4)) % 4 := by
    have h2m : 2 * β.re * β.im = 2 * (β.re * β.im) := by grind
    rw [h2m, Int.sub_emod, Int.mul_emod 2, Int.mul_emod β.re β.im,
        Int.mul_emod β.im β.im]
    simp
  rcases hr_cases with hr | hr | hr | hr <;>
    rcases hi_cases with hi | hi | hi | hi <;>
    rw [hr, hi] at em1 em2 <;> omega

theorem not_two_dvd_base_of_sq_add_one_eq_pow {α β : EInt} {p : Nat}
    (hp : 2 ≤ p) (heq : β ^ (2 : Nat) + 1 = α ^ p) :
    ¬(ofInt 2 ∣ₑ α) := by
  rintro ⟨c, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k : Nat, p = 2 + k := ⟨p - 2, by omega⟩
  have h4 : ofInt 4 ∣ₑ (β ^ (2 : Nat) + 1) := by
    refine ⟨((ofInt 2) ^ k) * (c ^ (2 + k)), ?_⟩
    rw [heq, mul_pow, pow_add (ofInt 2) 2 k]
    have h22 : (ofInt 2) ^ (2 : Nat) = ofInt 4 := by decide
    rw [h22]
    apply EInt.ext <;> simp <;> grind
  exact not_four_dvd_sq_add_one β h4

theorem not_two_dvd_sq_add_one_of_eq_pow {α β : EInt} {p : Nat}
    (hp : 2 ≤ p) (heq : β ^ (2 : Nat) + 1 = α ^ p) :
    ¬(ofInt 2 ∣ₑ (β ^ (2 : Nat) + 1)) := by
  intro h2
  rw [heq] at h2
  exact not_two_dvd_base_of_sq_add_one_eq_pow hp heq (primeE_dvd_pow primeE_two p h2)

theorem norm_sq_add_one_eq_sum_sq (β : EInt) :
    norm (β ^ (2 : Nat) + 1) =
      (norm β - 1) * (norm β - 1) + (2 * β.re - β.im) * (2 * β.re - β.im) := by
  rw [pow_two]
  unfold norm
  simp
  grind

private theorem sum_sq_mod3_eq_zero {x y : Int} (h : (x * x + y * y) % 3 = 0) :
    x % 3 = 0 ∧ y % 3 = 0 := by
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hm : (x * x + y * y) % 3 = ((x % 3) * (x % 3) + (y % 3) * (y % 3)) % 3 := by
    rw [Int.add_emod, Int.mul_emod x, Int.mul_emod y, ← Int.add_emod]
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rw [hx, hy] at hm <;> omega

private theorem sum_sq_mod7_eq_zero {x y : Int} (h : (x * x + y * y) % 7 = 0) :
    x % 7 = 0 ∧ y % 7 = 0 := by
  have hx : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
            x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  have hy : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨
            y % 7 = 4 ∨ y % 7 = 5 ∨ y % 7 = 6 := by omega
  have hm : (x * x + y * y) % 7 = ((x % 7) * (x % 7) + (y % 7) * (y % 7)) % 7 := by
    rw [Int.add_emod, Int.mul_emod x, Int.mul_emod y, ← Int.add_emod]
  rcases hx with hx | hx | hx | hx | hx | hx | hx <;>
    rcases hy with hy | hy | hy | hy | hy | hy | hy <;>
    rw [hx, hy] at hm <;> omega

private theorem int_dvd_pow_of_dvd {q N : Int} (h : N % q = 0) :
    ∀ k : Nat, 1 ≤ k → (N ^ k) % q = 0
  | 0, hk => by omega
  | k + 1, _ => by
    rw [Int.pow_succ, Int.mul_emod, h]
    simp

theorem norm_sq_add_one_mod3_ne_zero (β : EInt) :
    norm (β ^ (2 : Nat) + 1) % 3 ≠ 0 := by
  intro h0
  rw [norm_sq_add_one_eq_sum_sq] at h0
  have ⟨h1, h2⟩ := sum_sq_mod3_eq_zero h0
  have h4 := four_mul_norm β
  have hnb : norm β % 3 = 1 := by omega
  have lhs_mod : (4 * norm β) % 3 = 1 := by
    rw [Int.mul_emod, hnb]; decide
  have rhs_mod : ((2 * β.re - β.im) * (2 * β.re - β.im) + 3 * (β.im * β.im)) % 3 = 0 := by
    rw [Int.add_emod, Int.mul_emod (2 * β.re - β.im), h2]
    have : (3 * (β.im * β.im)) % 3 = 0 := by omega
    rw [this]; decide
  omega

theorem norm_sq_add_one_mod7_ne_zero (β : EInt) :
    norm (β ^ (2 : Nat) + 1) % 7 ≠ 0 := by
  intro h0
  rw [norm_sq_add_one_eq_sum_sq] at h0
  have ⟨h1, h2⟩ := sum_sq_mod7_eq_zero h0
  have h4 := four_mul_norm β
  have hnb : norm β % 7 = 1 := by omega
  have lhs_mod : (4 * norm β) % 7 = 4 := by
    rw [Int.mul_emod, hnb]; decide
  have hb_cases : β.im % 7 = 0 ∨ β.im % 7 = 1 ∨ β.im % 7 = 2 ∨ β.im % 7 = 3 ∨
                  β.im % 7 = 4 ∨ β.im % 7 = 5 ∨ β.im % 7 = 6 := by omega
  have rhs_eq : ((2 * β.re - β.im) * (2 * β.re - β.im) + 3 * (β.im * β.im)) % 7 =
      (3 * (((β.im % 7) * (β.im % 7)) % 7)) % 7 := by
    rw [Int.add_emod, Int.mul_emod (2 * β.re - β.im), h2]
    have h3m : (3 * (β.im * β.im)) % 7 = (3 * (((β.im % 7) * (β.im % 7)) % 7)) % 7 := by
      rw [Int.mul_emod 3, Int.mul_emod β.im]
      simp
    rw [h3m]; simp
  rw [h4] at lhs_mod
  rcases hb_cases with hb | hb | hb | hb | hb | hb | hb <;>
    rw [hb] at rhs_eq <;> omega

theorem norm_mod3_ne_two (α : EInt) : norm α % 3 ≠ 2 := by
  intro h2
  have h4 := four_mul_norm α
  have lhs_mod : (4 * norm α) % 3 = 2 := by rw [Int.mul_emod, h2]; decide
  let s := 2 * α.re - α.im
  have hs : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  have rhs_eq : (s * s + 3 * (α.im * α.im)) % 3 = ((s % 3) * (s % 3)) % 3 := by
    rw [Int.add_emod, Int.mul_emod s]
    have : (3 * (α.im * α.im)) % 3 = 0 := by omega
    rw [this]; simp
  change 4 * norm α = s * s + 3 * (α.im * α.im) at h4
  rw [h4] at lhs_mod
  rcases hs with hs | hs | hs <;> rw [hs] at rhs_eq <;> omega

theorem norm_even_iff_two_dvd (α : EInt) : norm α % 2 = 0 ↔ (ofInt 2 ∣ₑ α) := by
  rw [two_dvd_iff]
  unfold norm
  have hr : α.re % 2 = 0 ∨ α.re % 2 = 1 := by omega
  have hi : α.im % 2 = 0 ∨ α.im % 2 = 1 := by omega
  have hm : (α.re * α.re - α.re * α.im + α.im * α.im) % 2 =
      ((α.re % 2) * (α.re % 2) - (α.re % 2) * (α.im % 2) + (α.im % 2) * (α.im % 2)) % 2 := by
    rw [Int.add_emod, Int.sub_emod, Int.mul_emod α.re α.re, Int.mul_emod α.re α.im,
        Int.mul_emod α.im α.im, ← Int.sub_emod, ← Int.add_emod]
  rcases hr with hr | hr <;> rcases hi with hi | hi <;> rw [hr, hi] at hm ⊢ <;> omega

/-- Every non-unit solution to `β² + 1 = αᵖ` (`p ≥ 2`) satisfies `13 ≤ N(α)`. -/
theorem norm_base_ge_thirteen_of_sq_add_one_eq_pow {α β : EInt} {p : Nat}
    (hp : 2 ≤ p) (hα0 : α ≠ 0) (hαu : ¬IsUnitE α)
    (heq : β ^ (2 : Nat) + 1 = α ^ p) :
    13 ≤ norm α := by
  have hge3 : 3 ≤ norm α := norm_ge_three_of_nonunit hα0 hαu
  have hnot2 : norm α % 2 ≠ 0 := by
    intro hev
    exact not_two_dvd_base_of_sq_add_one_eq_pow hp heq ((norm_even_iff_two_dvd α).mp hev)
  have hnorm_eq : norm (β ^ (2 : Nat) + 1) = (norm α) ^ p := by
    rw [heq, norm_pow]
  have hnot3 : norm α % 3 ≠ 0 := by
    intro hm3
    have := int_dvd_pow_of_dvd hm3 p (by omega)
    rw [← hnorm_eq] at this
    exact norm_sq_add_one_mod3_ne_zero β this
  have hnot7 : norm α % 7 ≠ 0 := by
    intro hm7
    have := int_dvd_pow_of_dvd hm7 p (by omega)
    rw [← hnorm_eq] at this
    exact norm_sq_add_one_mod7_ne_zero β this
  have hne2mod3 : norm α % 3 ≠ 2 := norm_mod3_ne_two α
  omega

/-! ## Section 3: Gaussian Integers `GInt = Z[i]` and Odd-Power Unit Absorption -/

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

instance : OfNat GInt n := ⟨⟨Int.ofNat n, 0⟩⟩

def iG : GInt := ⟨0, 1⟩
def add (x y : GInt) : GInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : GInt) : GInt := ⟨-x.re, -x.im⟩
def sub (x y : GInt) : GInt := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : GInt) : GInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : GInt) : GInt := ⟨x.re, -x.im⟩
def norm (x : GInt) : Int := x.re * x.re + x.im * x.im

def gpow (x : GInt) : Nat → GInt
  | 0 => 1
  | k + 1 => mul (gpow x k) x

instance : Add GInt := ⟨add⟩
instance : Neg GInt := ⟨neg⟩
instance : Sub GInt := ⟨sub⟩
instance : Mul GInt := ⟨mul⟩
instance : Pow GInt Nat := ⟨gpow⟩

@[ext]
theorem ext {x y : GInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : GInt).re = Int.ofNat n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : GInt).im = 0 := rfl
@[simp] theorem one_re : (1 : GInt).re = 1 := rfl
@[simp] theorem one_im : (1 : GInt).im = 0 := rfl
@[simp] theorem add_re (x y : GInt) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : GInt) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : GInt) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : GInt) : (-x).im = -x.im := rfl
@[simp] theorem mul_re (x y : GInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : GInt) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem conj_re (x : GInt) : (conj x).re = x.re := rfl
@[simp] theorem conj_im (x : GInt) : (conj x).im = -x.im := rfl
@[simp] theorem pow_zero (x : GInt) : x ^ (0 : Nat) = 1 := rfl
@[simp] theorem pow_succ (x : GInt) (k : Nat) : x ^ (k + 1) = (x ^ k) * x := rfl

theorem mul_one (x : GInt) : x * 1 = x := by apply ext <;> simp
theorem one_mul (x : GInt) : 1 * x = x := by apply ext <;> simp
theorem mul_assoc (x y z : GInt) : x * y * z = x * (y * z) := by apply ext <;> simp <;> grind
theorem mul_comm (x y : GInt) : x * y = y * x := by apply ext <;> simp <;> grind

theorem mul_conj (x : GInt) : x * conj x = ⟨norm x, 0⟩ := by
  apply ext <;> simp [norm] <;> grind

theorem one_pow : ∀ k : Nat, (1 : GInt) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_pow k, mul_one]

theorem pow_add (x : GInt) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp [mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, pow_add x m n, mul_assoc]

theorem pow_mul (x : GInt) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_succ, pow_mul x m n]

theorem mul_pow (x y : GInt) : ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y k]
    apply ext <;> simp <;> grind

theorem norm_nonneg (x : GInt) : 0 ≤ norm x := by
  unfold norm
  have h1 := int_sq_nonneg x.re
  have h2 := int_sq_nonneg x.im
  omega

theorem norm_mul (x y : GInt) : norm (x * y) = norm x * norm y := by
  unfold norm; simp; grind

theorem norm_pow (x : GInt) : ∀ k : Nat, norm (x ^ k) = (norm x) ^ k
  | 0 => by simp [norm]
  | k + 1 => by rw [pow_succ, norm_mul, norm_pow x k, Int.pow_succ]

theorem ofInt_re_pow (u : Int) : ∀ k : Nat, (⟨u, 0⟩ : GInt) ^ k = ⟨u ^ k, 0⟩
  | 0 => by apply ext <;> simp
  | k + 1 => by
    rw [pow_succ, ofInt_re_pow u k, Int.pow_succ]
    apply ext <;> simp

def IsUnitG (u : GInt) : Prop := norm u = 1

instance (u : GInt) : Decidable (IsUnitG u) :=
  inferInstanceAs (Decidable (norm u = 1))

theorem unitG_cases {u : GInt} (hu : IsUnitG u) :
    u = 1 ∨ u = -1 ∨ u = iG ∨ u = -iG := by
  rcases u with ⟨a, b⟩
  unfold IsUnitG norm at hu
  simp at hu
  have ha2 := int_sq_nonneg a
  have hb2 := int_sq_nonneg b
  have ha_le : a = -1 ∨ a = 0 ∨ a = 1 := by
    by_cases h2 : 2 ≤ a
    · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) h2; omega
    · by_cases hm2 : a ≤ -2
      · have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) hm2; omega
      · omega
  have hb_le : b = -1 ∨ b = 0 ∨ b = 1 := by
    by_cases h2 : 2 ≤ b
    · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) h2; omega
    · by_cases hm2 : b ≤ -2
      · have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) hm2; omega
      · omega
  rcases ha_le with rfl | rfl | rfl <;> rcases hb_le with rfl | rfl | rfl
  · omega
  · exact .inr (.inl rfl)
  · omega
  · exact .inr (.inr (.inr rfl))
  · omega
  · exact .inr (.inr (.inl rfl))
  · omega
  · exact .inl rfl
  · omega

theorem unitG_pow_four {u : GInt} (hu : IsUnitG u) : u ^ (4 : Nat) = 1 := by
  rcases unitG_cases hu with rfl | rfl | rfl | rfl <;> decide

theorem unitG_pow_mod4 {u : GInt} (hu : IsUnitG u) (m : Nat) :
    u ^ m = u ^ (m % 4) := by
  have hdiv : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  conv => lhs; rw [hdiv]
  rw [pow_add, pow_mul, unitG_pow_four hu, one_pow, one_mul]

/-- Every Gaussian unit `{±1, ±i}` is an exact `p`-th power in `Z[i]` for every odd `p`. -/
theorem unitG_eq_pow_of_odd {u : GInt} {p : Nat} (hu : IsUnitG u) (hodd : p % 2 = 1) :
    ∃ w : GInt, u = w ^ p := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with h1 | h3
  · refine ⟨u, ?_⟩
    rw [unitG_pow_mod4 hu p, h1]
    rcases unitG_cases hu with rfl | rfl | rfl | rfl <;> decide
  · have hcu : IsUnitG (conj u) := by
      rcases unitG_cases hu with rfl | rfl | rfl | rfl <;> decide
    refine ⟨conj u, ?_⟩
    rw [unitG_pow_mod4 hcu p, h3]
    rcases unitG_cases hu with rfl | rfl | rfl | rfl <;> decide

end GInt

/-! ## Section 4: Twelfth Cyclotomic Integers `Z12Int = Z[ζ₁₂] = Z[ζ₃][i]` -/

/-- An element `re + im * i` of `Z[ζ₁₂] = Z[ζ₃, i]`, where `re, im ∈ Z[ζ₃]` and `i² = -1`. -/
structure Z12Int where
  re : EInt
  im : EInt
  deriving DecidableEq, Repr

namespace Z12Int

def ofEInt (x : EInt) : Z12Int := ⟨x, 0⟩
def ofGInt (g : GInt) : Z12Int := ⟨EInt.ofInt g.re, EInt.ofInt g.im⟩
def ofInt (n : Int) : Z12Int := ⟨EInt.ofInt n, 0⟩

instance : OfNat Z12Int n := ⟨⟨OfNat.ofNat n, 0⟩⟩

def i12 : Z12Int := ⟨0, 1⟩
def zeta12 : Z12Int := ⟨0, -EInt.omega⟩
def pi2 : Z12Int := ⟨1, 1⟩

def add (z w : Z12Int) : Z12Int := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : Z12Int) : Z12Int := ⟨-z.re, -z.im⟩
def sub (z w : Z12Int) : Z12Int := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : Z12Int) : Z12Int :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def zpow (z : Z12Int) : Nat → Z12Int
  | 0 => 1
  | k + 1 => mul (zpow z k) z

instance : Add Z12Int := ⟨add⟩
instance : Neg Z12Int := ⟨neg⟩
instance : Sub Z12Int := ⟨sub⟩
instance : Mul Z12Int := ⟨mul⟩
instance : Pow Z12Int Nat := ⟨zpow⟩

@[ext]
theorem ext {z w : Z12Int} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : Z12Int).re = OfNat.ofNat n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : Z12Int).im = 0 := rfl
@[simp] theorem zero_re : (0 : Z12Int).re = 0 := rfl
@[simp] theorem zero_im : (0 : Z12Int).im = 0 := rfl
@[simp] theorem one_re  : (1 : Z12Int).re = 1 := rfl
@[simp] theorem one_im  : (1 : Z12Int).im = 0 := rfl
@[simp] theorem ofEInt_re (x : EInt) : (ofEInt x).re = x := rfl
@[simp] theorem ofEInt_im (x : EInt) : (ofEInt x).im = 0 := rfl
@[simp] theorem ofGInt_re (g : GInt) : (ofGInt g).re = EInt.ofInt g.re := rfl
@[simp] theorem ofGInt_im (g : GInt) : (ofGInt g).im = EInt.ofInt g.im := rfl
@[simp] theorem ofInt_re (n : Int) : (ofInt n).re = EInt.ofInt n := rfl
@[simp] theorem ofInt_im (n : Int) : (ofInt n).im = 0 := rfl
@[simp] theorem add_re (z w : Z12Int) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : Z12Int) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : Z12Int) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Z12Int) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : Z12Int) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : Z12Int) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : Z12Int) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : Z12Int) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem pow_zero (z : Z12Int) : z ^ (0 : Nat) = 1 := rfl
@[simp] theorem pow_succ (z : Z12Int) (k : Nat) : z ^ (k + 1) = (z ^ k) * z := rfl

/-! ### Commutative Ring Laws (Linearized over `EInt` for Instant Typechecking) -/

theorem add_comm (z w : Z12Int) : z + w = w + z := by
  apply ext <;> simp [EInt.add_comm]

theorem add_assoc (x y z : Z12Int) : x + y + z = x + (y + z) := by
  apply ext <;> simp [EInt.add_assoc]

theorem zero_add (z : Z12Int) : 0 + z = z := by
  apply ext <;> simp [EInt.zero_add]

theorem add_zero (z : Z12Int) : z + 0 = z := by
  apply ext <;> simp [EInt.add_zero]

theorem add_neg_cancel (z : Z12Int) : z + (-z) = 0 := by
  apply ext <;> simp [EInt.add_neg_cancel]

theorem sub_self (z : Z12Int) : z - z = 0 := by
  apply ext <;> simp [EInt.sub_self]

theorem sub_eq_add_neg (z w : Z12Int) : z - w = z + (-w) := by
  apply ext <;> simp [EInt.sub_eq_add_neg]

theorem one_mul (z : Z12Int) : 1 * z = z := by
  apply ext <;> simp only [mul_re, mul_im, one_re, one_im, EInt.one_mul, EInt.zero_mul]
  · apply EInt.ext <;> simp
  · apply EInt.ext <;> simp

theorem mul_one (z : Z12Int) : z * 1 = z := by
  apply ext <;> simp only [mul_re, mul_im, one_re, one_im, EInt.mul_one, EInt.mul_zero]
  · apply EInt.ext <;> simp
  · apply EInt.ext <;> simp

theorem zero_mul (z : Z12Int) : 0 * z = 0 := by
  apply ext <;> simp [EInt.zero_mul, EInt.sub_self, EInt.add_zero]

theorem mul_zero (z : Z12Int) : z * 0 = 0 := by
  apply ext <;> simp [EInt.mul_zero, EInt.sub_self, EInt.add_zero]

theorem mul_comm (z w : Z12Int) : z * w = w * z := by
  apply ext <;> simp [EInt.mul_comm, EInt.add_comm]

theorem mul_assoc (x y z : Z12Int) : x * y * z = x * (y * z) := by
  apply ext <;> simp only [mul_re, mul_im]
  · rw [EInt.sub_mul, EInt.right_distrib, EInt.mul_sub, EInt.left_distrib,
        EInt.mul_assoc, EInt.mul_assoc, EInt.mul_assoc, EInt.mul_assoc]
    generalize x.re * (y.re * z.re) = p1
    generalize x.im * (y.im * z.re) = p2
    generalize x.re * (y.im * z.im) = p3
    generalize x.im * (y.re * z.im) = p4
    apply EInt.ext <;> simp <;> omega
  · rw [EInt.sub_mul, EInt.right_distrib, EInt.left_distrib, EInt.mul_sub,
        EInt.mul_assoc, EInt.mul_assoc, EInt.mul_assoc, EInt.mul_assoc]
    generalize x.re * (y.re * z.im) = p1
    generalize x.im * (y.im * z.im) = p2
    generalize x.re * (y.im * z.re) = p3
    generalize x.im * (y.re * z.re) = p4
    apply EInt.ext <;> simp <;> omega

theorem left_distrib (x y z : Z12Int) : x * (y + z) = x * y + x * z := by
  apply ext <;> simp only [mul_re, mul_im, add_re, add_im]
  · rw [EInt.left_distrib, EInt.left_distrib]
    generalize x.re * y.re = p1; generalize x.re * z.re = p2
    generalize x.im * y.im = p3; generalize x.im * z.im = p4
    apply EInt.ext <;> simp <;> omega
  · rw [EInt.left_distrib, EInt.left_distrib]
    generalize x.re * y.im = p1; generalize x.re * z.im = p2
    generalize x.im * y.re = p3; generalize x.im * z.re = p4
    apply EInt.ext <;> simp <;> omega

theorem right_distrib (x y z : Z12Int) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_sub (x y z : Z12Int) : x * (y - z) = x * y - x * z := by
  apply ext <;> simp only [mul_re, mul_im, sub_re, sub_im]
  · rw [EInt.mul_sub, EInt.mul_sub]
    generalize x.re * y.re = p1; generalize x.re * z.re = p2
    generalize x.im * y.im = p3; generalize x.im * z.im = p4
    apply EInt.ext <;> simp <;> omega
  · rw [EInt.mul_sub, EInt.mul_sub]
    generalize x.re * y.im = p1; generalize x.re * z.im = p2
    generalize x.im * y.re = p3; generalize x.im * z.re = p4
    apply EInt.ext <;> simp <;> omega

theorem sub_mul (x y z : Z12Int) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : Z12Int) : (-x) * y = -(x * y) := by
  apply ext <;> simp only [mul_re, mul_im, neg_re, neg_im, EInt.neg_mul]
  · generalize x.re * y.re = p1; generalize x.im * y.im = p2
    apply EInt.ext <;> simp <;> omega
  · generalize x.re * y.im = p1; generalize x.im * y.re = p2
    apply EInt.ext <;> simp <;> omega

theorem mul_neg (x y : Z12Int) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem pow_one (z : Z12Int) : z ^ (1 : Nat) = z := one_mul z
theorem pow_two (z : Z12Int) : z ^ (2 : Nat) = z * z := by change (1 * z) * z = z * z; rw [one_mul]

theorem one_pow : ∀ k : Nat, (1 : Z12Int) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_pow k, mul_one]

theorem mul_pow (z w : Z12Int) : ∀ k : Nat, (z * w) ^ k = z ^ k * w ^ k
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow z w k]
    rw [mul_assoc (z ^ k) z, ← mul_assoc z (w ^ k), mul_comm z (w ^ k),
        mul_assoc (w ^ k) z, ← mul_assoc (z ^ k)]

theorem ofEInt_add (a b : EInt) : ofEInt (a + b) = ofEInt a + ofEInt b := by
  apply ext <;> simp [EInt.add_zero]

theorem ofEInt_mul (a b : EInt) : ofEInt (a * b) = ofEInt a * ofEInt b := by
  apply ext <;> apply EInt.ext <;> simp

theorem ofEInt_pow (a : EInt) : ∀ k : Nat, ofEInt (a ^ k) = (ofEInt a) ^ k
  | 0 => rfl
  | k + 1 => by rw [EInt.pow_succ, ofEInt_mul, ofEInt_pow a k, pow_succ]

theorem ofEInt_inj {a b : EInt} (h : ofEInt a = ofEInt b) : a = b := congrArg Z12Int.re h

theorem ofGInt_mul (a b : GInt) : ofGInt (a * b) = ofGInt a * ofGInt b := by
  apply ext <;> simp [ofGInt, ← EInt.ofInt_mul, ← EInt.ofInt_sub, ← EInt.ofInt_add]

theorem ofGInt_inj {a b : GInt} (h : ofGInt a = ofGInt b) : a = b :=
  GInt.ext (EInt.ofInt_inj (congrArg Z12Int.re h)) (EInt.ofInt_inj (congrArg Z12Int.im h))

theorem cyclotomic_zeta12 :
    zeta12 ^ (4 : Nat) - zeta12 ^ (2 : Nat) + 1 = 0 ∧
    zeta12 ^ (3 : Nat) = i12 ∧
    zeta12 ^ (4 : Nat) = ofEInt EInt.omega := by
  decide

/-! ### Galois Automorphisms `σ₇, σ₅`, Relative Norms to `Z[ζ₃]` & `Z[i]`, and 4D Norm -/

/-- `σ₇` fixes `Z[ζ₃]` and maps `i ↦ -i` (`ζ₁₂ ↦ -ζ₁₂`). -/
def sigma7 (z : Z12Int) : Z12Int := ⟨z.re, -z.im⟩

/-- `σ₅` fixes `Z[i]` and conjugates `ζ₃ ↦ ζ₃²` (`ζ₁₂ ↦ ζ₁₂⁵`). -/
def sigma5 (z : Z12Int) : Z12Int := ⟨EInt.conj z.re, EInt.conj z.im⟩

/-- Relative norm `N_{Q(ζ₁₂)/Q(ζ₃)}(z) = z * σ₇(z) = z.re² + z.im² ∈ Z[ζ₃]`. -/
def normToE (z : Z12Int) : EInt := z.re * z.re + z.im * z.im

/-- Relative norm `N_{Q(ζ₁₂)/Q(i)}(z) = z * σ₅(z) ∈ Z[i]`. -/
def normToG (z : Z12Int) : GInt :=
  let w := z.re * EInt.conj z.im
  ⟨EInt.norm z.re - EInt.norm z.im, 2 * w.re - w.im⟩

/-- Full algebraic norm `N_{Q(ζ₁₂)/Q}(z) ∈ Z_{≥ 0}`. -/
def norm12 (z : Z12Int) : Int := GInt.norm (normToG z)

theorem mul_sigma7 (z : Z12Int) : z * sigma7 z = ofEInt (normToE z) := by
  apply ext <;> simp only [mul_re, mul_im, sigma7, ofEInt_re, ofEInt_im, normToE]
  · rw [EInt.mul_neg]
    generalize z.re * z.re = a; generalize z.im * z.im = b
    apply EInt.ext <;> simp <;> omega
  · rw [EInt.mul_neg, EInt.mul_comm z.im z.re]
    generalize z.re * z.im = a
    apply EInt.ext <;> simp <;> omega

theorem sigma7_mul (z w : Z12Int) : sigma7 (z * w) = sigma7 z * sigma7 w := by
  apply ext <;> simp only [sigma7, mul_re, mul_im]
  · rw [EInt.neg_mul, EInt.mul_neg, EInt.neg_neg]
  · rw [EInt.mul_neg, EInt.neg_mul]
    generalize z.re * w.im = a; generalize z.im * w.re = b
    apply EInt.ext <;> simp <;> omega

theorem normToE_mul (z w : Z12Int) : normToE (z * w) = normToE z * normToE w := by
  apply ofEInt_inj
  rw [← mul_sigma7, sigma7_mul, ofEInt_mul, ← mul_sigma7, ← mul_sigma7]
  rw [mul_assoc z w, ← mul_assoc w (sigma7 z), mul_comm w (sigma7 z),
      mul_assoc (sigma7 z) w, ← mul_assoc z]

private theorem add_conj_eq_ofInt_trace (u : EInt) :
    u + EInt.conj u = EInt.ofInt (2 * u.re - u.im) := by
  apply EInt.ext <;> simp <;> omega

theorem mul_sigma5 (z : Z12Int) : z * sigma5 z = ofGInt (normToG z) := by
  apply ext <;> simp only [mul_re, mul_im, sigma5, ofGInt_re, ofGInt_im, normToG]
  · rw [EInt.mul_conj, EInt.mul_conj, ← EInt.ofInt_sub]
  · have hc : z.im * EInt.conj z.re = EInt.conj (z.re * EInt.conj z.im) := by
      rw [EInt.conj_mul, EInt.conj_conj, EInt.mul_comm]
    rw [hc, add_conj_eq_ofInt_trace]

theorem sigma5_mul (z w : Z12Int) : sigma5 (z * w) = sigma5 z * sigma5 w := by
  apply ext <;> simp [sigma5, EInt.conj_sub, EInt.conj_add, EInt.conj_mul]

theorem normToG_mul (z w : Z12Int) : normToG (z * w) = normToG z * normToG w := by
  apply ofGInt_inj
  rw [← mul_sigma5, sigma5_mul, ofGInt_mul, ← mul_sigma5, ← mul_sigma5]
  rw [mul_assoc z w, ← mul_assoc w (sigma5 z), mul_comm w (sigma5 z),
      mul_assoc (sigma5 z) w, ← mul_assoc z]

theorem normToG_pow (z : Z12Int) : ∀ k : Nat, normToG (z ^ k) = (normToG z) ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, normToG_mul, normToG_pow z k, GInt.pow_succ]

theorem normToG_sigma7 (z : Z12Int) : normToG (sigma7 z) = GInt.conj (normToG z) := by
  unfold normToG sigma7
  simp only [EInt.norm_neg, EInt.conj_neg, EInt.mul_neg]
  apply GInt.ext
  · rfl
  · generalize z.re * EInt.conj z.im = w
    simp; omega

theorem norm12_eq_norm_normToE (z : Z12Int) : norm12 z = EInt.norm (normToE z) := by
  have h1 : ofGInt (normToG (z * sigma7 z)) = ofInt (norm12 z) := by
    rw [normToG_mul, normToG_sigma7, GInt.mul_conj]
    rfl
  have h2 : ofGInt (normToG (z * sigma7 z)) = ofInt (EInt.norm (normToE z)) := by
    rw [mul_sigma7]
    unfold normToG ofEInt ofGInt ofInt
    apply ext <;> apply EInt.ext <;> simp [EInt.norm, EInt.conj]
  have heq : ofInt (norm12 z) = ofInt (EInt.norm (normToE z)) := h1.symm.trans h2
  exact EInt.ofInt_inj (congrArg Z12Int.re heq)

theorem norm12_nonneg (z : Z12Int) : 0 ≤ norm12 z := GInt.norm_nonneg (normToG z)

theorem norm12_mul (z w : Z12Int) : norm12 (z * w) = norm12 z * norm12 w := by
  unfold norm12; rw [normToG_mul, GInt.norm_mul]

theorem norm12_sigma7 (z : Z12Int) : norm12 (sigma7 z) = norm12 z := by
  unfold norm12; rw [normToG_sigma7]
  unfold GInt.norm GInt.conj; dsimp; grind

theorem norm12_pow (z : Z12Int) : ∀ k : Nat, norm12 (z ^ k) = (norm12 z) ^ k
  | 0 => by simp [norm12, normToG, GInt.norm, EInt.norm]
  | k + 1 => by rw [pow_succ, norm12_mul, norm12_pow z k, Int.pow_succ]

/-- Exact sum-of-norms envelope: `N₁₂(x + yi) + 3 * Im(x ȳ)² = (N(x) + N(y))²`. -/
theorem norm12_add_three_sq_eq_sum_norm_sq (x y : EInt) :
    norm12 ⟨x, y⟩ + 3 * ((x * EInt.conj y).im * (x * EInt.conj y).im) =
      (EInt.norm x + EInt.norm y) * (EInt.norm x + EInt.norm y) := by
  let w := x * EInt.conj y
  have h4 := EInt.four_mul_norm w
  have hnw : EInt.norm w = EInt.norm x * EInt.norm y := by
    dsimp [w]; rw [EInt.norm_mul, EInt.norm_conj]
  rw [hnw] at h4
  change (EInt.norm x - EInt.norm y) * (EInt.norm x - EInt.norm y) +
      (2 * w.re - w.im) * (2 * w.re - w.im) + 3 * (w.im * w.im) =
    (EInt.norm x + EInt.norm y) * (EInt.norm x + EInt.norm y)
  have hid : (EInt.norm x - EInt.norm y) * (EInt.norm x - EInt.norm y) +
      4 * (EInt.norm x * EInt.norm y) =
    (EInt.norm x + EInt.norm y) * (EInt.norm x + EInt.norm y) := by
    generalize EInt.norm x = nx; generalize EInt.norm y = ny; grind
  omega

theorem norm12_le_sum_norm_sq (x y : EInt) :
    norm12 ⟨x, y⟩ ≤ (EInt.norm x + EInt.norm y) * (EInt.norm x + EInt.norm y) := by
  have hid := norm12_add_three_sq_eq_sum_norm_sq x y
  have hsq := int_sq_nonneg (x * EInt.conj y).im
  omega

theorem norm12_eq_zero_iff (z : Z12Int) : norm12 z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    rcases z with ⟨x, y⟩
    let w := x * EInt.conj y
    have h0' : (EInt.norm x - EInt.norm y) * (EInt.norm x - EInt.norm y) +
        (2 * w.re - w.im) * (2 * w.re - w.im) = 0 := h0
    have hs1 := int_sq_nonneg (EInt.norm x - EInt.norm y)
    have hs2 := int_sq_nonneg (2 * w.re - w.im)
    have hdiff0 : EInt.norm x - EInt.norm y = 0 :=
      int_sq_eq_zero (by omega)
    have htr0 : 2 * w.re - w.im = 0 :=
      int_sq_eq_zero (by omega)
    have hnx_eq : EInt.norm x = EInt.norm y := by omega
    have h4 := EInt.four_mul_norm w
    have hnw : EInt.norm w = EInt.norm x * EInt.norm x := by
      dsimp [w]; rw [EInt.norm_mul, EInt.norm_conj, hnx_eq]
    have h3sq : (2 * EInt.norm x) * (2 * EInt.norm x) = 3 * (w.im * w.im) := by
      rw [hnw, htr0] at h4
      grind
    have ⟨h2nx, _⟩ := int_sq_eq_three_mul_sq_zero h3sq
    have hnx0 : EInt.norm x = 0 := by omega
    have hny0 : EInt.norm y = 0 := by omega
    exact ext ((EInt.norm_eq_zero_iff x).mp hnx0) ((EInt.norm_eq_zero_iff y).mp hny0)
  · rintro rfl; rfl

theorem norm12_pos {z : Z12Int} (hz : z ≠ 0) : 0 < norm12 z := by
  have hnn := norm12_nonneg z
  have hne : norm12 z ≠ 0 := fun h => hz ((norm12_eq_zero_iff z).mp h)
  omega

theorem mul_eq_zero {z w : Z12Int} (h : z * w = 0) : z = 0 ∨ w = 0 := by
  have hn : norm12 z * norm12 w = 0 := by rw [← norm12_mul, h]; rfl
  rcases Int.mul_eq_zero.mp hn with hz | hw
  · exact .inl ((norm12_eq_zero_iff z).mp hz)
  · exact .inr ((norm12_eq_zero_iff w).mp hw)

theorem mul_left_cancel {a z w : Z12Int} (ha : a ≠ 0) (h : a * z = a * w) : z = w := by
  have hsub : a * (z - w) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero hsub with h0 | h0
  · exact absurd h0 ha
  · apply ext
    · have : (z - w).re = 0 := congrArg Z12Int.re h0
      apply EInt.ext
      · have := congrArg EInt.re this; simp at this; omega
      · have := congrArg EInt.im this; simp at this; omega
    · have : (z - w).im = 0 := congrArg Z12Int.im h0
      apply EInt.ext
      · have := congrArg EInt.re this; simp at this; omega
      · have := congrArg EInt.im this; simp at this; omega

/-! ### Divisibility, Rank-1 Units, Norm Gap (`N₁₂ ≠ 2`), and 4D Euclidean Division -/

def Dvd12 (a b : Z12Int) : Prop := ∃ c : Z12Int, b = a * c

infix:50 " ∣₁₂ " => Dvd12

theorem dvd12_refl (a : Z12Int) : a ∣₁₂ a := ⟨1, (mul_one a).symm⟩
theorem dvd12_zero (a : Z12Int) : a ∣₁₂ 0 := ⟨0, (mul_zero a).symm⟩

theorem dvd12_trans {a b c : Z12Int} (h1 : a ∣₁₂ b) (h2 : b ∣₁₂ c) : a ∣₁₂ c := by
  rcases h1 with ⟨u, rfl⟩; rcases h2 with ⟨v, rfl⟩
  exact ⟨u * v, mul_assoc a u v⟩

theorem dvd12_add {a x y : Z12Int} (hx : a ∣₁₂ x) (hy : a ∣₁₂ y) : a ∣₁₂ (x + y) := by
  rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
  exact ⟨u + v, (left_distrib a u v).symm⟩

theorem dvd12_neg {a x : Z12Int} (hx : a ∣₁₂ x) : a ∣₁₂ (-x) := by
  rcases hx with ⟨u, rfl⟩; exact ⟨-u, (mul_neg a u).symm⟩

theorem dvd12_sub {a x y : Z12Int} (hx : a ∣₁₂ x) (hy : a ∣₁₂ y) : a ∣₁₂ (x - y) := by
  rw [sub_eq_add_neg]; exact dvd12_add hx (dvd12_neg hy)

theorem dvd12_mul_right {a b : Z12Int} (c : Z12Int) (h : a ∣₁₂ b) : a ∣₁₂ (b * c) := by
  rcases h with ⟨u, rfl⟩; exact ⟨u * c, mul_assoc a u c⟩

theorem dvd12_mul_left {a b : Z12Int} (c : Z12Int) (h : a ∣₁₂ b) : a ∣₁₂ (c * b) := by
  rw [mul_comm]; exact dvd12_mul_right c h

theorem normToE_dvdE_of_dvd12 {a b : Z12Int} (h : a ∣₁₂ b) : normToE a ∣ₑ normToE b := by
  rcases h with ⟨c, rfl⟩; exact ⟨normToE c, normToE_mul a c⟩

def adj12 (z : Z12Int) : Z12Int := sigma7 z * ofEInt (EInt.conj (normToE z))

theorem mul_adj12 (z : Z12Int) : z * adj12 z = ofInt (norm12 z) := by
  unfold adj12
  rw [← mul_assoc, mul_sigma7, ← ofEInt_mul, EInt.mul_conj, norm12_eq_norm_normToE]
  rfl

def IsUnit12 (u : Z12Int) : Prop := ∃ v : Z12Int, u * v = 1

theorem isUnit12_iff_norm12_eq_one (u : Z12Int) : IsUnit12 u ↔ norm12 u = 1 := by
  constructor
  · rintro ⟨v, huv⟩
    have hn : norm12 u * norm12 v = 1 := by rw [← norm12_mul, huv]; rfl
    have h1 := norm12_nonneg u
    have h2 := norm12_nonneg v
    have hle1 : norm12 u ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ norm12 u := by omega
      have hv1 : 1 ≤ norm12 v := by
        by_contra hv0
        have h0 : norm12 v = 0 := by omega
        rw [h0] at hn; omega
      have := Int.mul_le_mul hge2 hv1 (by decide) (by omega)
      omega
    have hne0 : norm12 u ≠ 0 := by intro h0; rw [h0] at hn; simp at hn
    omega
  · intro hn
    exact ⟨adj12 u, by rw [mul_adj12, hn]; rfl⟩

theorem isUnit12_mul {u v : Z12Int} (hu : IsUnit12 u) (hv : IsUnit12 v) : IsUnit12 (u * v) := by
  rw [isUnit12_iff_norm12_eq_one] at *
  rw [norm12_mul, hu, hv]; rfl

theorem isUnit12_of_mul_isUnit12_left {u v : Z12Int} (h : IsUnit12 (u * v)) : IsUnit12 u := by
  rcases h with ⟨w, hw⟩; exact ⟨v * w, by rw [← mul_assoc, hw]⟩

theorem isUnit12_pow {u : Z12Int} (hu : IsUnit12 u) : ∀ k : Nat, IsUnit12 (u ^ k)
  | 0 => ⟨1, rfl⟩
  | k + 1 => isUnit12_mul (isUnit12_pow hu k) hu

theorem norm12_ne_two (z : Z12Int) : norm12 z ≠ 2 := by
  rw [norm12_eq_norm_normToE]
  exact EInt.norm_ne_two (normToE z)

theorem norm12_ge_three_of_nonunit {z : Z12Int} (hz : z ≠ 0) (hnu : ¬IsUnit12 z) :
    3 ≤ norm12 z := by
  have hp := norm12_pos hz
  have hne1 : norm12 z ≠ 1 := fun h1 => hnu ((isUnit12_iff_norm12_eq_one z).mpr h1)
  have hne2 : norm12 z ≠ 2 := norm12_ne_two z
  omega

/-- Two-stage Euclidean quotient in `Z[ζ₁₂] = Z[ζ₃][i]` using Voronoi division in `Z[ζ₃]`. -/
def quo12 (a b : Z12Int) : Z12Int :=
  let βb := normToE b
  if βb = 0 then 0
  else
    let u := a * sigma7 b
    ⟨EInt.hquo u.re βb, EInt.hquo u.im βb⟩

def rem12 (a b : Z12Int) : Z12Int := a - b * quo12 a b

theorem quo12_add_rem12 (a b : Z12Int) : b * quo12 a b + rem12 a b = a := by
  unfold rem12
  apply ext <;> apply EInt.ext <;> simp <;> omega

/-- Euclidean norm decrease in `Z[ζ₁₂]`: `9 * N₁₂(rem12 a b) ≤ 4 * N₁₂(b) < 9 * N₁₂(b)`. -/
theorem norm12_rem12_lt (a b : Z12Int) (hb : b ≠ 0) : norm12 (rem12 a b) < norm12 b := by
  let βb := normToE b
  have hM_pos : 0 < norm12 b := norm12_pos hb
  have hM_eq : EInt.norm βb = norm12 b := (norm12_eq_norm_normToE b).symm
  have hβ_ne : βb ≠ 0 := by
    intro h0
    have : EInt.norm βb = 0 := by rw [h0]; rfl
    omega
  let u := a * sigma7 b
  have hprod : rem12 a b * sigma7 b = ⟨EInt.hrem u.re βb, EInt.hrem u.im βb⟩ := by
    have hstep : rem12 a b * sigma7 b = u - quo12 a b * (b * sigma7 b) := by
      unfold rem12
      rw [sub_mul, mul_comm b (quo12 a b), mul_assoc (quo12 a b) b (sigma7 b)]
    rw [hstep, mul_sigma7]
    have hβ_ne' : normToE b ≠ 0 := hβ_ne
    unfold quo12
    simp only [hβ_ne', ↓reduceIte]
    apply ext
    · unfold EInt.hrem
      apply EInt.ext <;> simp [u, βb] <;> grind
    · unfold EInt.hrem
      apply EInt.ext <;> simp [u, βb] <;> grind
  let R0 := EInt.hrem u.re βb
  let R1 := EInt.hrem u.im βb
  have hR0 : 3 * EInt.norm R0 ≤ norm12 b := by
    rw [← hM_eq]; exact EInt.three_mul_norm_hrem_le u.re βb hβ_ne
  have hR1 : 3 * EInt.norm R1 ≤ norm12 b := by
    rw [← hM_eq]; exact EInt.three_mul_norm_hrem_le u.im βb hβ_ne
  have hR0_nn := EInt.norm_nonneg R0
  have hR1_nn := EInt.norm_nonneg R1
  have henv : norm12 ⟨R0, R1⟩ ≤ (EInt.norm R0 + EInt.norm R1) * (EInt.norm R0 + EInt.norm R1) :=
    norm12_le_sum_norm_sq R0 R1
  have h9env : 9 * norm12 ⟨R0, R1⟩ ≤ 4 * (norm12 b * norm12 b) := by
    have hsum_le : 3 * EInt.norm R0 + 3 * EInt.norm R1 ≤ 2 * norm12 b := by omega
    have hsq : (3 * EInt.norm R0 + 3 * EInt.norm R1) * (3 * EInt.norm R0 + 3 * EInt.norm R1) ≤
        (2 * norm12 b) * (2 * norm12 b) :=
      Int.mul_le_mul hsum_le hsum_le (by omega) (by omega)
    have hid1 : 9 * ((EInt.norm R0 + EInt.norm R1) * (EInt.norm R0 + EInt.norm R1)) =
        (3 * EInt.norm R0 + 3 * EInt.norm R1) * (3 * EInt.norm R0 + 3 * EInt.norm R1) := by grind
    have hid2 : (2 * norm12 b) * (2 * norm12 b) = 4 * (norm12 b * norm12 b) := by grind
    have h9le : 9 * norm12 ⟨R0, R1⟩ ≤
        9 * ((EInt.norm R0 + EInt.norm R1) * (EInt.norm R0 + EInt.norm R1)) :=
      Int.mul_le_mul_of_nonneg_left henv (by decide)
    omega
  have hlhs : norm12 ⟨R0, R1⟩ = norm12 (rem12 a b) * norm12 b := by
    have : norm12 (rem12 a b * sigma7 b) = norm12 ⟨R0, R1⟩ := congrArg norm12 hprod
    rw [← this, norm12_mul, norm12_sigma7]
  rw [hlhs] at h9env
  by_contra hge
  have hge2 : norm12 b ≤ norm12 (rem12 a b) := by omega
  have hmul : (9 * norm12 b) * norm12 b ≤ (9 * norm12 (rem12 a b)) * norm12 b :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hmul_pos : 0 < norm12 b * norm12 b := Int.mul_pos hM_pos hM_pos
  have hid3 : (9 * norm12 (rem12 a b)) * norm12 b = 9 * (norm12 (rem12 a b) * norm12 b) := by grind
  have hid4 : (9 * norm12 b) * norm12 b = 9 * (norm12 b * norm12 b) := by grind
  omega

/-! ### Bézout GCD and UFD Coprime `k`-th Power Splitting in `Z[ζ₁₂]` -/

theorem exists_bezout_gcd12 (a b : Z12Int) :
    ∃ g u v : Z12Int, (g ∣₁₂ a) ∧ (g ∣₁₂ b) ∧ (u * a + v * b = g) := by
  have wf : ∀ n : Nat, ∀ a b : Z12Int, (norm12 b).toNat = n →
      ∃ g u v : Z12Int, (g ∣₁₂ a) ∧ (g ∣₁₂ b) ∧ (u * a + v * b = g) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hbn
      by_cases hb : b = 0
      · subst hb
        exact ⟨a, 1, 0, dvd12_refl a, dvd12_zero a, by rw [one_mul, zero_mul, add_zero]⟩
      · let r := rem12 a b
        let q := quo12 a b
        have hlt_int : norm12 r < norm12 b := norm12_rem12_lt a b hb
        have hr_nn := norm12_nonneg r
        have hb_pos := norm12_pos hb
        have hlt_nat : (norm12 r).toNat < n := by omega
        obtain ⟨g, u1, v1, hgb, hgr, hbez⟩ := ih (norm12 r).toNat hlt_nat b r rfl
        have hga : g ∣₁₂ a := by
          rw [← quo12_add_rem12 a b]
          exact dvd12_add (dvd12_mul_right q hgb) hgr
        refine ⟨g, v1, u1 - v1 * q, hga, hgb, ?_⟩
        rw [← hbez]
        have hrem_def : r = a - b * q := rfl
        rw [hrem_def, mul_sub, sub_mul, mul_comm b q, mul_assoc v1 q b]
        generalize u1 * b = p1; generalize v1 * a = p2; generalize v1 * (q * b) = p3
        apply ext <;> apply EInt.ext <;> simp <;> omega
  exact wf (norm12 b).toNat a b rfl

def IsCoprime12 (a b : Z12Int) : Prop := ∃ u v : Z12Int, u * a + v * b = 1

theorem isCoprime12_symm {a b : Z12Int} (h : IsCoprime12 a b) : IsCoprime12 b a := by
  rcases h with ⟨u, v, huv⟩; exact ⟨v, u, by rw [add_comm, huv]⟩

theorem isCoprime12_iff_no_common_nonunit (a b : Z12Int) :
    IsCoprime12 a b ↔ ∀ d : Z12Int, (d ∣₁₂ a) → (d ∣₁₂ b) → IsUnit12 d := by
  constructor
  · rintro ⟨u, v, huv⟩ d ⟨ca, rfl⟩ ⟨cb, rfl⟩
    refine ⟨u * ca + v * cb, ?_⟩
    rw [left_distrib, ← mul_assoc d u ca, mul_comm d u, mul_assoc u d ca,
        ← mul_assoc d v cb, mul_comm d v, mul_assoc v d cb, huv]
  · intro hcommon
    obtain ⟨g, u, v, hga, hgb, hbez⟩ := exists_bezout_gcd12 a b
    obtain ⟨w, hgw⟩ := hcommon g hga hgb
    refine ⟨w * u, w * v, ?_⟩
    rw [mul_assoc w u a, mul_assoc w v b, ← left_distrib w (u * a) (v * b),
        hbez, mul_comm w g, hgw]

theorem euclid_dvd12 {a b c : Z12Int} (hcop : IsCoprime12 a b) (hdvd : a ∣₁₂ (b * c)) :
    a ∣₁₂ c := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨k, hbc⟩
  refine ⟨u * c + v * k, ?_⟩
  calc
    c = 1 * c := (one_mul c).symm
    _ = (u * a + v * b) * c := by rw [huv]
    _ = (u * a) * c + (v * b) * c := right_distrib (u * a) (v * b) c
    _ = a * (u * c) + v * (b * c) := by
      rw [mul_comm u a, mul_assoc a u c, mul_assoc v b c]
    _ = a * (u * c) + a * (v * k) := by
      rw [hbc, ← mul_assoc v a k, mul_comm v a, mul_assoc a v k]
    _ = a * (u * c + v * k) := (left_distrib a (u * c) (v * k)).symm

theorem isCoprime12_mul_left {a b c : Z12Int}
    (hab : IsCoprime12 a c) (hbc : IsCoprime12 b c) :
    IsCoprime12 (a * b) c := by
  rw [isCoprime12_iff_no_common_nonunit]
  intro d hdab hdc
  have hcop_da : IsCoprime12 d a := by
    rw [isCoprime12_iff_no_common_nonunit]
    intro e he_d he_a
    exact (isCoprime12_iff_no_common_nonunit a c).mp hab e he_a (dvd12_trans he_d hdc)
  have hdb : d ∣₁₂ b := euclid_dvd12 hcop_da hdab
  exact (isCoprime12_iff_no_common_nonunit b c).mp hbc d hdb hdc

theorem isCoprime12_pow_left {a b : Z12Int} (h : IsCoprime12 a b) :
    ∀ k : Nat, IsCoprime12 (a ^ k) b
  | 0 => ⟨1, 0, by change 1 * 1 + 0 * b = 1; rw [one_mul, zero_mul, add_zero]⟩
  | k + 1 => by rw [pow_succ]; exact isCoprime12_mul_left (isCoprime12_pow_left h k) h

def Irreducible12 (p : Z12Int) : Prop :=
  p ≠ 0 ∧ ¬IsUnit12 p ∧ ∀ x y : Z12Int, p = x * y → IsUnit12 x ∨ IsUnit12 y

def Prime12 (p : Z12Int) : Prop :=
  p ≠ 0 ∧ ¬IsUnit12 p ∧ ∀ a b : Z12Int, (p ∣₁₂ (a * b)) → (p ∣₁₂ a) ∨ (p ∣₁₂ b)

theorem prime12_of_irreducible12 {p : Z12Int} (hirr : Irreducible12 p) : Prime12 p := by
  rcases hirr with ⟨hp0, hpnu, hfac⟩
  refine ⟨hp0, hpnu, ?_⟩
  intro a b hab
  by_cases hpa : p ∣₁₂ a
  · exact .inl hpa
  · right
    have hcop : IsCoprime12 p a := by
      rw [isCoprime12_iff_no_common_nonunit]
      intro d ⟨k, hpk⟩ hda
      rcases hfac d k hpk with hdu | hku
      · exact hdu
      · exfalso
        rcases hku with ⟨kinv, hkinv⟩
        have hpd : p ∣₁₂ d := ⟨kinv, by rw [hpk, mul_assoc, hkinv, mul_one]⟩
        exact hpa (dvd12_trans hpd hda)
    exact euclid_dvd12 hcop hab

theorem exists_prime12_dvd {c : Z12Int} (hc0 : c ≠ 0) (hcnu : ¬IsUnit12 c) :
    ∃ p : Z12Int, Prime12 p ∧ (p ∣₁₂ c) := by
  have wf : ∀ n : Nat, ∀ c : Z12Int, (norm12 c).toNat = n → c ≠ 0 → ¬IsUnit12 c →
      ∃ p : Z12Int, Prime12 p ∧ (p ∣₁₂ c) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c hcn hc0 hcnu
      by_cases hirr : Irreducible12 c
      · exact ⟨c, prime12_of_irreducible12 hirr, dvd12_refl c⟩
      · unfold Irreducible12 at hirr
        have hsplit : ∃ x y : Z12Int, c = x * y ∧ ¬IsUnit12 x ∧ ¬IsUnit12 y := by
          by_contra hall
          apply hirr
          refine ⟨hc0, hcnu, ?_⟩
          intro x y hxy
          by_contra hneither
          apply hall
          exact ⟨x, y, hxy, fun hx => hneither (.inl hx), fun hy => hneither (.inr hy)⟩
        rcases hsplit with ⟨x, y, rfl, hxnu, hynu⟩
        have hx0 : x ≠ 0 := fun h0 => hc0 (by rw [h0, zero_mul])
        have hy0 : y ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
        have hnx : 3 ≤ norm12 x := norm12_ge_three_of_nonunit hx0 hxnu
        have hny : 3 ≤ norm12 y := norm12_ge_three_of_nonunit hy0 hynu
        have hlt_int : norm12 x < norm12 (x * y) := by
          rw [norm12_mul]
          have : norm12 x * 3 ≤ norm12 x * norm12 y :=
            Int.mul_le_mul_of_nonneg_left hny (by omega)
          omega
        have hlt_nat : (norm12 x).toNat < n := by omega
        obtain ⟨p, hp, hpx⟩ := ih (norm12 x).toNat hlt_nat x rfl hx0 hxnu
        exact ⟨p, hp, dvd12_mul_right y hpx⟩
  exact wf (norm12 c).toNat c rfl hc0 hcnu

/-- UFD Coprime `k`-th Power Splitting Theorem in `Z[ζ₁₂]`. -/
theorem coprime12_mul_eq_unit_mul_pow {a b u c : Z12Int} {k : Nat}
    (hk : 1 ≤ k) (hcop : IsCoprime12 a b) (hu : IsUnit12 u) (heq : a * b = u * (c ^ k)) :
    ∃ u1 a1 u2 b1 : Z12Int,
      IsUnit12 u1 ∧ IsUnit12 u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0k : (0 : Z12Int) ^ k = 0 := by
      cases k with
      | zero => omega
      | succ m => rw [pow_succ, mul_zero]
    rw [h0k, mul_zero] at heq
    rcases mul_eq_zero heq with rfl | rfl
    · have hbu : IsUnit12 b := by
        rcases hcop with ⟨x, y, hxy⟩
        rw [mul_zero, zero_add] at hxy
        exact ⟨y, by rw [mul_comm, hxy]⟩
      exact ⟨1, 0, b, 1, ⟨1, one_mul 1⟩, hbu,
             by rw [h0k, mul_zero], by rw [one_pow, mul_one]⟩
    · have hau : IsUnit12 a := by
        rcases hcop with ⟨x, y, hxy⟩
        rw [mul_zero, add_zero] at hxy
        exact ⟨x, by rw [mul_comm, hxy]⟩
      exact ⟨a, 1, 1, 0, hau, ⟨1, one_mul 1⟩,
             by rw [one_pow, mul_one], by rw [h0k, mul_zero]⟩
  · have wf : ∀ n : Nat, ∀ a b u c : Z12Int, (norm12 c).toNat = n → c ≠ 0 →
        IsCoprime12 a b → IsUnit12 u → a * b = u * (c ^ k) →
        ∃ u1 a1 u2 b1 : Z12Int,
          IsUnit12 u1 ∧ IsUnit12 u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro a b u c hcn hc0 hcop hu heq
        by_cases hc_unit : IsUnit12 c
        · have hab_unit : IsUnit12 (a * b) := by
            rw [heq]; exact isUnit12_mul hu (isUnit12_pow hc_unit k)
          have hau : IsUnit12 a := isUnit12_of_mul_isUnit12_left hab_unit
          have hbu : IsUnit12 b := isUnit12_of_mul_isUnit12_left (by rw [mul_comm]; exact hab_unit)
          exact ⟨a, 1, b, 1, hau, hbu,
                 by rw [one_pow, mul_one], by rw [one_pow, mul_one]⟩
        · obtain ⟨p, hp, c', rfl⟩ := exists_prime12_dvd hc0 hc_unit
          have hc'0 : c' ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
          have hnp : 3 ≤ norm12 p := norm12_ge_three_of_nonunit hp.1 hp.2.1
          have hnc' : 1 ≤ norm12 c' := norm12_pos hc'0
          have hlt_int : norm12 c' < norm12 (p * c') := by
            rw [norm12_mul]
            have : 3 * norm12 c' ≤ norm12 p * norm12 c' :=
              Int.mul_le_mul_of_nonneg_right hnp (by omega)
            omega
          have hlt_nat : (norm12 c').toNat < n := by omega
          have hpk_dvd_ab : (p ^ k) ∣₁₂ (a * b) := by
            refine ⟨u * (c' ^ k), ?_⟩
            rw [heq, mul_pow, ← mul_assoc u (p ^ k), mul_comm u (p ^ k), mul_assoc (p ^ k) u]
          have hp_dvd_ab : p ∣₁₂ (a * b) := by
            have hp_dvd_pk : p ∣₁₂ (p ^ k) := by
              cases k with
              | zero => omega
              | succ m => exact ⟨p ^ m, by rw [pow_succ, mul_comm]⟩
            exact dvd12_trans hp_dvd_pk hpk_dvd_ab
          have hpk0 : p ^ k ≠ 0 := by
            intro h0
            have hn0 : norm12 (p ^ k) = 0 := by rw [h0]; rfl
            rw [norm12_pow] at hn0
            have hp_pos : 0 < (norm12 p) ^ k := int_pow_pos (by omega) k
            omega
          rcases hp.2.2 a b hp_dvd_ab with hpa | hpb
          · have hcop_pb : IsCoprime12 p b := by
              rw [isCoprime12_iff_no_common_nonunit]
              intro d hdp hdb
              exact (isCoprime12_iff_no_common_nonunit a b).mp hcop d (dvd12_trans hdp hpa) hdb
            have hcop_pkb : IsCoprime12 (p ^ k) b := isCoprime12_pow_left hcop_pb k
            obtain ⟨a', rfl⟩ := euclid_dvd12 hcop_pkb (by rw [mul_comm]; exact hpk_dvd_ab)
            have heq' : a' * b = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              rw [← mul_assoc (p ^ k) a' b, heq, mul_pow,
                  ← mul_assoc u (p ^ k), mul_comm u (p ^ k), mul_assoc (p ^ k) u]
            have hcop' : IsCoprime12 a' b := by
              rw [isCoprime12_iff_no_common_nonunit]
              intro d hda' hdb
              exact (isCoprime12_iff_no_common_nonunit ((p ^ k) * a') b).mp hcop d
                (dvd12_mul_left (p ^ k) hda') hdb
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm12 c').toNat hlt_nat a' b u c' rfl hc'0 hcop' hu heq'
            refine ⟨u1, p * a1, u2, b1, hu1, hu2, ?_, rfl⟩
            rw [mul_pow, ← mul_assoc (p ^ k) u1, mul_comm (p ^ k) u1, mul_assoc u1 (p ^ k)]
          · have hcop_pa : IsCoprime12 p a := by
              rw [isCoprime12_iff_no_common_nonunit]
              intro d hdp hda
              exact (isCoprime12_iff_no_common_nonunit a b).mp hcop d hda (dvd12_trans hdp hpb)
            have hcop_pka : IsCoprime12 (p ^ k) a := isCoprime12_pow_left hcop_pa k
            obtain ⟨b', rfl⟩ := euclid_dvd12 hcop_pka hpk_dvd_ab
            have heq' : a * b' = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              rw [← mul_assoc (p ^ k) a b', mul_comm (p ^ k) a, mul_assoc a (p ^ k) b',
                  heq, mul_pow, ← mul_assoc u (p ^ k), mul_comm u (p ^ k), mul_assoc (p ^ k) u]
            have hcop' : IsCoprime12 a b' := by
              rw [isCoprime12_iff_no_common_nonunit]
              intro d hda hdb'
              exact (isCoprime12_iff_no_common_nonunit a ((p ^ k) * b')).mp hcop d
                hda (dvd12_mul_left (p ^ k) hdb')
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm12 c').toNat hlt_nat a b' u c' rfl hc'0 hcop' hu heq'
            refine ⟨u1, a1, u2, p * b1, hu1, hu2, rfl, ?_⟩
            rw [mul_pow, ← mul_assoc (p ^ k) u2, mul_comm (p ^ k) u2, mul_assoc u2 (p ^ k)]
    exact wf (norm12 c).toNat a b u c rfl hc0 hcop hu heq

end Z12Int

/-! ## Section 5: Relative-Norm Elimination of `Z[ζ₁₂]ˣ` for `β² + 1 = αᵖ` -/

/-- Coprimality of `β + i` and `β - i` in `Z[ζ₁₂]` whenever `β² + 1 = αᵖ` (`p ≥ 2`). -/
theorem isCoprime12_beta_add_sub_i {α β : EInt} {p : Nat}
    (hp : 2 ≤ p) (heq : β ^ (2 : Nat) + 1 = α ^ p) :
    Z12Int.IsCoprime12 ⟨β, 1⟩ ⟨β, -1⟩ := by
  rw [Z12Int.isCoprime12_iff_no_common_nonunit]
  intro d hd_plus hd_minus
  by_contra hd_nu
  have hd_diff : d ∣₁₂ (⟨0, EInt.ofInt 2⟩ : Z12Int) := by
    have hsub := Z12Int.dvd12_sub hd_plus hd_minus
    have hid : (⟨β, 1⟩ : Z12Int) - ⟨β, -1⟩ = ⟨0, EInt.ofInt 2⟩ := by
      apply Z12Int.ext <;> apply EInt.ext <;> simp
    rwa [hid] at hsub
  have hne_zero : Z12Int.normToE d ≠ 0 := by
    intro h0
    rcases hd_diff with ⟨c, hc⟩
    have hn : Z12Int.normToE ⟨0, EInt.ofInt 2⟩ = Z12Int.normToE d * Z12Int.normToE c := by
      rw [hc, Z12Int.normToE_mul]
    rw [h0, EInt.zero_mul] at hn
    have : (Z12Int.normToE ⟨0, EInt.ofInt 2⟩).re = 4 := rfl
    rw [hn] at this; simp at this
  have hne_unit : ¬IsUnitE (Z12Int.normToE d) := by
    intro hu
    have hn1 : EInt.norm (Z12Int.normToE d) = 1 := (EInt.isUnitE_iff_norm_eq_one _).mp hu
    rw [← Z12Int.norm12_eq_norm_normToE] at hn1
    exact hd_nu ((Z12Int.isUnit12_iff_norm12_eq_one d).mpr hn1)
  obtain ⟨q, hq_prime, hq_dvd_nd⟩ := EInt.exists_primeE_dvd hne_zero hne_unit
  have hnd_dvd_4 : Z12Int.normToE d ∣ₑ (EInt.ofInt 2) ^ (2 : Nat) := by
    have h1 := Z12Int.normToE_dvdE_of_dvd12 hd_diff
    have h2 : Z12Int.normToE ⟨0, EInt.ofInt 2⟩ = (EInt.ofInt 2) ^ (2 : Nat) := by decide
    rwa [h2] at h1
  have hq_dvd_2 : q ∣ₑ EInt.ofInt 2 :=
    EInt.primeE_dvd_pow hq_prime 2 (EInt.dvdE_trans hq_dvd_nd hnd_dvd_4)
  rcases hq_dvd_2 with ⟨c, h2_eq⟩
  have hnorm4 : 4 = EInt.norm q * EInt.norm c := by
    have : EInt.norm (EInt.ofInt 2) = 4 := rfl
    rw [← this, h2_eq, EInt.norm_mul]
  have hnq3 : 3 ≤ EInt.norm q := EInt.norm_ge_three_of_nonunit hq_prime.1 hq_prime.2.1
  have hnc_nn := EInt.norm_nonneg c
  have hnc1 : EInt.norm c = 1 := by
    by_cases hge2 : 2 ≤ EInt.norm c
    · have := Int.mul_le_mul hnq3 hge2 (by decide) (by omega); omega
    · by_cases h0 : EInt.norm c = 0
      · rw [h0] at hnorm4; omega
      · omega
  obtain ⟨cinv, hcinv⟩ := (EInt.isUnitE_iff_norm_eq_one c).mpr hnc1
  have h2_dvd_q : EInt.ofInt 2 ∣ₑ q :=
    ⟨cinv, by rw [h2_eq, EInt.mul_assoc, hcinv, EInt.mul_one]⟩
  have hnd_dvd_b2p1 : Z12Int.normToE d ∣ₑ (β ^ (2 : Nat) + 1) := by
    have h1 := Z12Int.normToE_dvdE_of_dvd12 hd_plus
    have h2 : Z12Int.normToE ⟨β, 1⟩ = β ^ (2 : Nat) + 1 := by
      unfold Z12Int.normToE
      rw [EInt.pow_two, EInt.mul_one]
    rwa [h2] at h1
  exact not_two_dvd_sq_add_one_of_eq_pow hp heq
    (EInt.dvdE_trans h2_dvd_q (EInt.dvdE_trans hq_dvd_nd hnd_dvd_b2p1))

/-- **Master Relative-Norm Reduction Theorem**:
    Every solution `α, β ∈ Z[ζ₃]` to `β² + 1 = αᵖ` (`p ≥ 3` odd, `α ≠ 0` non-unit)
    yields a Gaussian integer `w = u + i v ∈ Z[i]` completely free of `Z[ζ₁₂]ˣ` units such that:
    1. `(w ^ p).re = N(β) - 1` and `(w ^ p).im = 2 * β.re - β.im`;
    2. `w.re² + w.im² = N(α) ≥ 13`;
    3. `4 * ((w ^ p).re + 1) - (w ^ p).im² = 3 * β.im²`. -/
theorem sq_add_one_eq_odd_pow_gaussian_reduction {α β : EInt} {p : Nat}
    (hp : 3 ≤ p) (hodd : p % 2 = 1) (hα0 : α ≠ 0) (hαu : ¬IsUnitE α)
    (heq : β ^ (2 : Nat) + 1 = α ^ p) :
    ∃ w : GInt,
      w ^ p = ⟨EInt.norm β - 1, 2 * β.re - β.im⟩ ∧
      GInt.norm w = EInt.norm α ∧
      13 ≤ GInt.norm w ∧
      4 * ((w ^ p).re + 1) - (w ^ p).im * (w ^ p).im = 3 * (β.im * β.im) := by
  have hcop : Z12Int.IsCoprime12 ⟨β, 1⟩ ⟨β, -1⟩ :=
    isCoprime12_beta_add_sub_i (by omega) heq
  have hfac : (⟨β, 1⟩ : Z12Int) * ⟨β, -1⟩ = 1 * ((Z12Int.ofEInt α) ^ p) := by
    rw [Z12Int.one_mul, ← Z12Int.ofEInt_pow, ← heq, EInt.pow_two]
    apply Z12Int.ext
    · simp only [Z12Int.mul_re, Z12Int.ofEInt_re]
      have h1m1 : (1 : EInt) * (-1) = -1 := by decide
      rw [h1m1]
      generalize β * β = b2
      apply EInt.ext <;> simp <;> omega
    · simp only [Z12Int.mul_im, Z12Int.ofEInt_im]
      rw [EInt.mul_neg, EInt.mul_one, EInt.one_mul]
      apply EInt.ext <;> simp <;> omega
  obtain ⟨η, γ, _, _, hηu, _, hβi_eq, _⟩ :=
    Z12Int.coprime12_mul_eq_unit_mul_pow (by omega : 1 ≤ p) hcop ⟨1, Z12Int.one_mul 1⟩ hfac
  have hηG_unit : GInt.IsUnitG (Z12Int.normToG η) := by
    unfold GInt.IsUnitG
    change Z12Int.norm12 η = 1
    exact (Z12Int.isUnit12_iff_norm12_eq_one η).mp hηu
  obtain ⟨u0, hu0⟩ := GInt.unitG_eq_pow_of_odd hηG_unit hodd
  let w : GInt := u0 * Z12Int.normToG γ
  have hwp : w ^ p = Z12Int.normToG ⟨β, 1⟩ := by
    dsimp [w]
    rw [GInt.mul_pow, ← hu0, ← Z12Int.normToG_pow, ← Z12Int.normToG_mul, ← hβi_eq]
  have hnormToG_β : Z12Int.normToG ⟨β, 1⟩ = ⟨EInt.norm β - 1, 2 * β.re - β.im⟩ := by
    unfold Z12Int.normToG
    have hc1 : EInt.conj (1 : EInt) = 1 := rfl
    have hn1 : EInt.norm (1 : EInt) = 1 := rfl
    rw [hc1, EInt.mul_one, hn1]
  rw [hnormToG_β] at hwp
  have hnorm_pow_eq : (GInt.norm w) ^ p = (EInt.norm α) ^ p := by
    rw [← GInt.norm_pow, hwp, ← EInt.norm_pow, ← heq, norm_sq_add_one_eq_sum_sq]
    rfl
  have hnorm_eq : GInt.norm w = EInt.norm α :=
    int_pow_inj_nonneg (GInt.norm_nonneg w) (EInt.norm_nonneg α) (by omega) hnorm_pow_eq
  have hge13 : 13 ≤ GInt.norm w := by
    rw [hnorm_eq]
    exact norm_base_ge_thirteen_of_sq_add_one_eq_pow (by omega) hα0 hαu heq
  have hconic : 4 * ((w ^ p).re + 1) - (w ^ p).im * (w ^ p).im = 3 * (β.im * β.im) := by
    rw [hwp]; dsimp
    have h4 := EInt.four_mul_norm β
    omega
  exact ⟨w, hwp, hnorm_eq, hge13, hconic⟩

/-- Branch B (`w.im = 0`) collapses directly to the 1D rational integer equation
    `u^p + 1 = 3 * a²` with `4 ≤ u` and `β = a * ρ`. -/
theorem branchB_v_eq_zero_reduction {β : EInt} {w : GInt} {p : Nat}
    (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (hwp : w ^ p = ⟨EInt.norm β - 1, 2 * β.re - β.im⟩)
    (hge13 : 13 ≤ GInt.norm w) (him0 : w.im = 0) :
    4 ≤ w.re ∧ β = EInt.ofInt β.re * EInt.rho ∧
    w.re ^ p + 1 = 3 * (β.re * β.re) := by
  have hw_eq : w = ⟨w.re, 0⟩ := GInt.ext rfl him0
  have hpow_re : w ^ p = ⟨w.re ^ p, 0⟩ := by rw [hw_eq, GInt.ofInt_re_pow]
  rw [hpow_re] at hwp
  have h1 : w.re ^ p = EInt.norm β - 1 := congrArg GInt.re hwp
  have h2 : 0 = 2 * β.re - β.im := congrArg GInt.im hwp
  have him_eq : β.im = 2 * β.re := by omega
  have hβ_rho : β = EInt.ofInt β.re * EInt.rho := by
    apply EInt.ext <;> simp [EInt.rho, him_eq] <;> omega
  have hnorm_β : EInt.norm β = 3 * (β.re * β.re) := by
    unfold EInt.norm; rw [him_eq]; grind
  have heq_1d : w.re ^ p + 1 = 3 * (β.re * β.re) := by omega
  have hu2_ge13 : 13 ≤ w.re * w.re := by
    unfold GInt.norm at hge13; rw [him0] at hge13; omega
  have hu_ge4_or_le_neg4 : 4 ≤ w.re ∨ w.re ≤ -4 := by
    by_contra hmid
    have hcases : w.re = -3 ∨ w.re = -2 ∨ w.re = -1 ∨ w.re = 0 ∨
                  w.re = 1 ∨ w.re = 2 ∨ w.re = 3 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> rw [h] at hu2_ge13 <;> omega
  rcases hu_ge4_or_le_neg4 with hpos | hneg
  · exact ⟨hpos, hβ_rho, heq_1d⟩
  · exfalso
    let m := -w.re
    have hm4 : 4 ≤ m := by omega
    have hneg_pow : ∀ k : Nat, (-m) ^ (2 * k + 1) = -(m ^ (2 * k + 1)) := by
      intro k
      induction k with
      | zero => simp [Int.pow_succ]
      | succ j ih =>
        have hstep : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
        rw [hstep, Int.pow_succ, Int.pow_succ, ih, Int.pow_succ, Int.pow_succ]
        grind
    have hp_odd_split : p = 2 * (p / 2) + 1 := by omega
    have hmp_ge4 : 4 ≤ m ^ p := by
      obtain ⟨r, hr⟩ : ∃ r : Nat, p = 1 + r := ⟨p - 1, by omega⟩
      rw [hr, z12_int_pow_add]
      have hm1 : m ^ (1 : Nat) = m := by simp [Int.pow_succ]
      rw [hm1]
      have hr_pos : 0 < m ^ r := int_pow_pos (by omega) r
      have hr1 : 1 ≤ m ^ r := by omega
      have := Int.mul_le_mul hm4 hr1 (by decide) (by omega)
      omega
    have hw_le_neg4 : w.re ^ p ≤ -4 := by
      have hm_def : w.re = -m := by omega
      rw [hm_def]
      conv at hmp_ge4 => rw [hp_odd_split]
      rw [hp_odd_split, hneg_pow (p / 2)]
      omega
    have hsq_nn := int_sq_nonneg β.re
    omega

/-! ## Section 6: Zero-Axiom Rational Audit & Explicit Cover-X `Q(ζ₁₂)` Interface -/

namespace QRat

/-- Exact rational audit of the Cover-X spectral height bound over `Q(ζ₁₂)` for
    `A = β + i`, `B = 2i`, `C = β - i` (`β² + 1 = αᵖ`, `p ≥ 5` prime):
    - `5`-full target rate `G_5 = (4 * G_4 + T_X) / 5 = 218171 / 2000000`,
      rate gap `Δ_5 = G_5 - 1/12 = 154513 / 6000000 > 0`;
    - Archimedean weighted average across `id` and `σ₅`: `< 34720 / 100000`;
    - Zero-weight local losses `λ_{w₃} ≤ 7/18` at `p = 3` and `λ_{π₂} ≤ 13/24` at `p = 2`;
    - Certifies `20 * L_A < 1239 * log 2` (`N(α)^{5p} < 2^{1239}`),
      `4 * L_A < 248 * log 2` (`N(α)^p < 2^{248}`), and `H_M < 62 * log 2` (`N(β) < 2^{124}`). -/
def propPart2Z12AuditCheck : Bool :=
  let (log2_lo, log2_hi) := logInterval12 (mkQ 2 1)
  let (_, l15_hi)        := logInterval12 (mkQ 3 2)
  let log3_hi := add log2_hi l15_hi
  let b0 := mkQ 1 65536
  let s  := add (mkQ 1 1) b0
  let q  := add (mkQ 2 1) (mkQ 1 128)
  let six_milli := mkQ 6 1000
  let ok_s  := ltB (sub (mul s s) (mkQ 1 1)) (mul six_milli six_milli)
  let x_plus_hi := add s six_milli
  let y0 := mkQ 10021 10000
  let ok_y0 := ltB x_plus_hi (qpow y0 3)
  let Z0 := mkQ 20025 10000
  let ok_Z0 := ltB (mkQ 0 1) (sub (sub (qpow Z0 3) (mul (mul (mkQ 3 1) y0) Z0)) q)
  let rx_calc := mul (mkQ 1 2) (add log2_hi (mkQ 1 1600))
  let rx_hi := mkQ 34720 100000
  let ok_rx := ltB rx_calc rx_hi
  let G4     := mkQ 10729 100000
  let TX     := div (add (mkQ 30977 100000) (mkQ 15530 100000)) (mkQ 4 1)
  let G5     := div (add (mul (mkQ 4 1) G4) TX) (mkQ 5 1)
  let Delta5 := sub G5 (mkQ 1 12)
  let ok_G5  := eqB G5 (mkQ 218171 2000000) && eqB Delta5 (mkQ 154513 6000000) && ltB G5 TX
  let fX     := mkQ (-31891) 100000
  let rhs0   := add (add (add rx_calc (mul (add (mkQ 1 4) (mkQ 7 18)) log3_hi)) fX)
                    (mul (mkQ 13 24) log2_hi)
  let LA_hi  := div (add rhs0 (mkQ 1 1572840)) Delta5
  let HM_hi  := div (add rhs0 (mul G5 (mkQ 1 131070))) Delta5
  let ok_1239 := ltB (mul (mkQ 20 1) LA_hi) (mul (mkQ 1239 1) log2_lo)
  let ok_248  := ltB (mul (mkQ 4 1) LA_hi)  (mul (mkQ 248 1) log2_lo)
  let ok_M62  := ltB HM_hi                  (mul (mkQ 62 1) log2_lo)
  ok_s && ok_y0 && ok_Z0 && ok_rx && ok_G5 && ok_1239 && ok_248 && ok_M62

theorem propPart2_z12_rational_audit_verified : propPart2Z12AuditCheck = true := by decide

end QRat

/-- Non-rationality precondition for all 12 Cover-X marks `P_U` above `(β + i) - (β - i) = 2i`:
    `σ₇(t⁴) = t⁻⁴` would force `β² = 3`, which has no solution in `Z[ζ₃]`. -/
theorem eint_sq_ne_three (β : EInt) : β ^ (2 : Nat) ≠ EInt.ofInt 3 := by
  intro h3
  have hre := congrArg EInt.re h3
  have him := congrArg EInt.im h3
  rw [EInt.pow_two] at hre him
  simp at hre him
  have him' : β.im * (2 * β.re - β.im) = 0 := by grind
  rcases Int.mul_eq_zero.mp him' with him0 | h2re
  · rw [him0] at hre
    have hsq3 : β.re * β.re = 3 := by omega
    by_cases hge2 : 2 ≤ β.re
    · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) hge2; omega
    · by_cases hle2 : β.re ≤ -2
      · have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) hle2; omega
      · have hc : β.re = -1 ∨ β.re = 0 ∨ β.re = 1 := by omega
        rcases hc with h | h | h <;> rw [h] at hsq3 <;> omega
  · have hbij : β.im = 2 * β.re := by omega
    rw [hbij] at hre
    have : -3 * (β.re * β.re) = 3 := by grind
    have := int_sq_nonneg β.re
    omega

/-- Unconditional small-modulus discharge: whenever `N(β) ≤ (2^17 + 1)² = 17180131329`,
    all three norm bounds of `CoverXZ12BoundSpec` hold purely algebraically without Cover-X
    (confirming that Cover-X is invoked solely when `|\iota(β)| > 2^17 + 1`, i.e., `M_ι > 2^17`
    at all four archimedean embeddings of `Q(ζ₁₂)`). -/
theorem small_beta_bounds_unconditional {α β : EInt} {p : Nat}
    (heq : β ^ (2 : Nat) + 1 = α ^ p)
    (hsmall : EInt.norm β ≤ 17180131329) :
    (EInt.norm α) ^ (5 * p) < (2 : Int) ^ (1239 : Nat) ∧
    (EInt.norm α) ^ p < (2 : Int) ^ (248 : Nat) ∧
    EInt.norm β < (2 : Int) ^ (124 : Nat) := by
  have hnb_nn : 0 ≤ EInt.norm β := EInt.norm_nonneg β
  have h4 := EInt.four_mul_norm β
  have hbi_nn := int_sq_nonneg β.im
  have htr_le : (2 * β.re - β.im) * (2 * β.re - β.im) ≤ 4 * EInt.norm β := by omega
  have hnorm_p : (EInt.norm α) ^ p ≤ (EInt.norm β + 1) * (EInt.norm β + 1) := by
    rw [← EInt.norm_pow, ← heq, norm_sq_add_one_eq_sum_sq]
    have hid : (EInt.norm β - 1) * (EInt.norm β - 1) + 4 * EInt.norm β =
        (EInt.norm β + 1) * (EInt.norm β + 1) := by grind
    omega
  have hsq_bound : (EInt.norm β + 1) * (EInt.norm β + 1) ≤ 17180131330 * 17180131330 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by decide)
  have h_lt_69 : 17180131330 * 17180131330 < (2 : Int) ^ (69 : Nat) := by decide
  have h69_lt_248 : (2 : Int) ^ (69 : Nat) < (2 : Int) ^ (248 : Nat) := by decide
  have hp_lt_248 : (EInt.norm α) ^ p < (2 : Int) ^ (248 : Nat) := by omega
  have hp_nn : 0 ≤ (EInt.norm α) ^ p := by
    rw [← EInt.norm_pow]; exact EInt.norm_nonneg (α ^ p)
  have h5p_eq : (EInt.norm α) ^ (5 * p) = ((EInt.norm α) ^ p) ^ (5 : Nat) := by
    rw [Nat.mul_comm 5 p, z12_int_pow_mul]
  have h5p_le : ((EInt.norm α) ^ p) ^ (5 : Nat) ≤ ((2 : Int) ^ (69 : Nat)) ^ (5 : Nat) :=
    int_pow_ge_of_ge hp_nn (by omega) 5
  have h345_eq : ((2 : Int) ^ (69 : Nat)) ^ (5 : Nat) = (2 : Int) ^ (345 : Nat) := by
    rw [← z12_int_pow_mul]
  have h345_lt_1239 : (2 : Int) ^ (345 : Nat) < (2 : Int) ^ (1239 : Nat) := by
    have e1 : (1239 : Nat) = 345 + (1 + 893) := rfl
    rw [e1, z12_int_pow_add, z12_int_pow_add (2 : Int) 1 893]
    have h21 : (2 : Int) ^ (1 : Nat) = 2 := rfl
    rw [h21]
    have h893_pos : 0 < (2 : Int) ^ (893 : Nat) := int_pow_pos (by decide) 893
    have h345_pos : 0 < (2 : Int) ^ (345 : Nat) := int_pow_pos (by decide) 345
    have hrem_ge2 : 2 ≤ 2 * (2 : Int) ^ (893 : Nat) := by omega
    have hm : (2 : Int) ^ (345 : Nat) * 2 ≤
        (2 : Int) ^ (345 : Nat) * (2 * (2 : Int) ^ (893 : Nat)) :=
      Int.mul_le_mul_of_nonneg_left hrem_ge2 (by omega)
    omega
  have hnb_lt_124 : EInt.norm β < (2 : Int) ^ (124 : Nat) := by
    have : (17180131329 : Int) < (2 : Int) ^ (124 : Nat) := by decide
    omega
  exact ⟨by omega, hp_lt_248, hnb_lt_124⟩

/-- Explicit hypothesis interface isolating the upstream Cover-X spectral height truncation
    over `Q(ζ₁₂)` for `β² + 1 = αᵖ` (`p ≥ 5` prime). -/
structure CoverXZ12BoundSpec : Prop where
  bound_sq_add_one_eq_pow :
    ∀ (α β : EInt) (p : Nat),
      IntUFD.IsNatPrime p → 5 ≤ p →
      α ≠ 0 → ¬IsUnitE α →
      β ^ (2 : Nat) + 1 = α ^ p →
      (EInt.norm α) ^ (5 * p) < (2 : Int) ^ (1239 : Nat) ∧
      (EInt.norm α) ^ p < (2 : Int) ^ (248 : Nat) ∧
      EInt.norm β < (2 : Int) ^ (124 : Nat)

private theorem int_pow_mono_exp {a : Int} (ha : 1 ≤ a) :
    ∀ {m n : Nat}, m ≤ n → a ^ m ≤ a ^ n := by
  intro m n hmn
  obtain ⟨k, rfl⟩ : ∃ k : Nat, n = m + k := ⟨n - m, by omega⟩
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, Int.pow_succ]
    have hpos : 0 < a ^ (m + j) := int_pow_pos (by omega) (m + j)
    have hmul : (a ^ (m + j)) * 1 ≤ (a ^ (m + j)) * a :=
      Int.mul_le_mul_of_nonneg_left ha (by omega)
    have := ih (by omega)
    omega

/-- Under `CoverXZ12BoundSpec`, `N(α) ≥ 13` and `13^335 > 2^1239` strictly truncate
    every prime exponent in `β² + 1 = αᵖ` to the 16 odd primes `5 ≤ p ≤ 61`. -/
theorem prime_le_61_of_coverXZ12 (hATG12 : CoverXZ12BoundSpec)
    {α β : EInt} {p : Nat}
    (hp : IntUFD.IsNatPrime p) (hp5 : 5 ≤ p)
    (hα0 : α ≠ 0) (hαu : ¬IsUnitE α)
    (heq : β ^ (2 : Nat) + 1 = α ^ p) :
    p ≤ 61 := by
  have hb := (hATG12.bound_sq_add_one_eq_pow α β p hp hp5 hα0 hαu heq).1
  have h13 : 13 ≤ EInt.norm α :=
    norm_base_ge_thirteen_of_sq_add_one_eq_pow (by omega) hα0 hαu heq
  have hp_lt_67 : p < 67 := by
    by_contra hge67
    have h335 : 335 ≤ 5 * p := by omega
    have h1 : (13 : Int) ^ (335 : Nat) ≤ (13 : Int) ^ (5 * p) :=
      int_pow_mono_exp (by decide) h335
    have h2 : (13 : Int) ^ (5 * p) ≤ (EInt.norm α) ^ (5 * p) :=
      int_pow_ge_of_ge (by decide) h13 (5 * p)
    have hbig : (2 : Int) ^ (1239 : Nat) < (13 : Int) ^ (335 : Nat) := by
      have h2_split : (2 : Int) ^ (1239 : Nat) =
          ((2 : Int) ^ (200 : Nat)) ^ (6 : Nat) * (2 : Int) ^ (39 : Nat) := by
        have e1 : (1239 : Nat) = 200 * 6 + 39 := rfl
        rw [e1, z12_int_pow_add, z12_int_pow_mul]
      have h13_split : (13 : Int) ^ (335 : Nat) =
          ((13 : Int) ^ (167 : Nat)) ^ (2 : Nat) * (13 : Int) ^ (1 : Nat) := by
        have e2 : (335 : Nat) = 167 * 2 + 1 := rfl
        rw [e2, z12_int_pow_add, z12_int_pow_mul]
      rw [h2_split, h13_split]
      decide
    omega
  by_contra hgt61
  have hcases : p = 62 ∨ p = 63 ∨ p = 64 ∨ p = 65 ∨ p = 66 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rcases hp.2 2 ⟨31, rfl⟩ with h | h <;> omega
  · rcases hp.2 3 ⟨21, rfl⟩ with h | h <;> omega
  · rcases hp.2 2 ⟨32, rfl⟩ with h | h <;> omega
  · rcases hp.2 5 ⟨13, rfl⟩ with h | h <;> omega
  · rcases hp.2 2 ⟨33, rfl⟩ with h | h <;> omega

end EisensteinCatalan
