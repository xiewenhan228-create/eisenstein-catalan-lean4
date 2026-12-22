module

/-
  EisensteinCatalan/PrimeExponents.lean
  - Proposition 4: Equal-odd-prime differences `γ₂^p - γ₁^p ∈ {1, 2}` (p ≥ 5 odd prime)
    via pure integer/Eisenstein norm triangle inequality, chord bisector `γ₂ = -conj γ₁`,
    Newton power-sum recurrence, binomial divisibility, and strict 2-adic valuation growth.
  - Proposition 5: Mixed exponents `{3, p}` (`ε α³ + δ β^p = 1`, p ≥ 5 odd prime)
    via equilateral circumcenter equidistance (`norm(ξ-1)=norm(ξ-ω)=norm(ξ-ω²) ⇒ ξ=0`)
    and `ρ`-adic reduction to Proposition 4(1).
  100% unconditional (zero custom axioms, zero sorry).
-/

public import EisensteinCatalan.CubicDescent

@[expose] public section

namespace EisensteinCatalan

open EInt IntUFD

/-! ## Section 1: Pure Integer Norm Triangle Inequality & Power-Gap Lower Bounds -/

/-- Exact algebraic Cauchy-Schwarz / reverse-triangle inequality for `EInt` norms:
    `(N(x) - N(y))² ≤ N(x - y) · (2 N(x) + 2 N(y) - N(x - y))`. -/
theorem norm_diff_sq_le (x y : EInt) :
    (norm x - norm y) * (norm x - norm y) ≤
      norm (x - y) * (2 * norm x + 2 * norm y - norm (x - y)) := by
  have hid : norm (x - y) * (2 * norm x + 2 * norm y - norm (x - y)) -
      (norm x - norm y) * (norm x - norm y) =
      3 * ((x.re * y.im - x.im * y.re) * (x.re * y.im - x.im * y.re)) := by
    unfold norm; simp; grind
  have hsq := int_sq_nonneg (x.re * y.im - x.im * y.re)
  omega

theorem int_pow_add (x : Int) (a : Nat) : ∀ b : Nat, x ^ (a + b) = (x ^ a) * (x ^ b)
  | 0 => by simp
  | b + 1 => by
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, int_pow_add x a b]
    grind

theorem int_pow_ge_one {x : Int} (hx : 1 ≤ x) : ∀ k : Nat, 1 ≤ x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    have ih := int_pow_ge_one hx k
    have := Int.mul_le_mul ih hx (by decide) (by omega)
    omega

/-- For `1 ≤ n1 < n2` and `5 ≤ p`, `n2^p - n1^p ≥ 5 · n1^(p-1) + 26`. -/
theorem pow_diff_ge_five_base {n1 n2 : Int} (hn1 : 1 ≤ n1) (hlt : n1 < n2) :
    ∀ p : Nat, 5 ≤ p → 5 * (n1 ^ (p - 1)) + 26 ≤ n2 ^ p - n1 ^ p
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by
    change 5 * (n1 ^ (4 : Nat)) + 26 ≤ n2 ^ (5 : Nat) - n1 ^ (5 : Nat)
    have hle : n1 + 1 ≤ n2 := by omega
    have hp5 : (n1 + 1) ^ (5 : Nat) ≤ n2 ^ (5 : Nat) :=
      int_pow_ge_of_ge (by omega) hle 5
    have hexp : (n1 + 1) ^ (5 : Nat) - n1 ^ (5 : Nat) - (5 * (n1 ^ (4 : Nat)) + 26) =
        10 * (n1 ^ (3 : Nat)) + 10 * (n1 ^ (2 : Nat)) + 5 * n1 - 25 := by
      simp [Int.pow_succ]; grind
    have h3 : 1 ≤ n1 ^ (3 : Nat) := int_pow_ge_one hn1 3
    have h2 : 1 ≤ n1 ^ (2 : Nat) := int_pow_ge_one hn1 2
    omega
  | k + 6, _ => by
    have ih := pow_diff_ge_five_base hn1 hlt (k + 5) (by omega)
    have hsub_ih : (k + 5) - 1 = k + 4 := by omega
    rw [hsub_ih] at ih
    have hdecomp : n2 ^ (k + 6) - n1 ^ (k + 6) =
        n2 * (n2 ^ (k + 5) - n1 ^ (k + 5)) + (n2 - n1) * (n1 ^ (k + 5)) := by
      rw [Int.pow_succ n2 (k + 5), Int.pow_succ n1 (k + 5)]; grind
    have hle : n1 + 1 ≤ n2 := by omega
    have h1 : 1 ≤ n1 ^ (k + 4) := int_pow_ge_one hn1 (k + 4)
    have h2 : 1 ≤ n1 ^ (k + 5) := int_pow_ge_one hn1 (k + 5)
    have hmul : (n1 + 1) * (5 * (n1 ^ (k + 4)) + 26) ≤ n2 * (n2 ^ (k + 5) - n1 ^ (k + 5)) :=
      Int.mul_le_mul hle ih (by omega) (by omega)
    have hexp : (n1 + 1) * (5 * (n1 ^ (k + 4)) + 26) =
        5 * (n1 ^ (k + 5)) + 5 * (n1 ^ (k + 4)) + 26 * n1 + 26 := by
      rw [Int.pow_succ n1 (k + 4)]; grind
    have hrem_nn : 0 ≤ (n2 - n1) * (n1 ^ (k + 5)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hsub_idx : (k + 6) - 1 = k + 5 := by omega
    rw [hsub_idx, hdecomp]
    omega

/-- Key power-gap inequality: for `1 ≤ n1 < n2` and `5 ≤ p`,
    `(n2^p - n1^p)² > 8 · (n2^p + n1^p)`. -/
theorem pow_gap_gt_eight_sum {n1 n2 : Int} {p : Nat}
    (hn1 : 1 ≤ n1) (hlt : n1 < n2) (hp : 5 ≤ p) :
    8 * (n2 ^ p + n1 ^ p) < (n2 ^ p - n1 ^ p) * (n2 ^ p - n1 ^ p) := by
  let D := n2 ^ p - n1 ^ p
  let M := n1 ^ (p - 1)
  change 8 * (n2 ^ p + n1 ^ p) < D * D
  have hD_ge : 5 * M + 26 ≤ D := pow_diff_ge_five_base hn1 hlt p hp
  have hM_ge1 : 1 ≤ M := int_pow_ge_one hn1 (p - 1)
  have h2p : M * M = (n1 ^ p) * (n1 ^ (p - 2)) := by
    dsimp [M]
    rw [← int_pow_add, ← int_pow_add]
    have hexp : (p - 1) + (p - 1) = p + (p - 2) := by omega
    rw [hexp]
  have hp2_ge1 : 1 ≤ n1 ^ (p - 2) := int_pow_ge_one hn1 (p - 2)
  have hnp_ge1 : 1 ≤ n1 ^ p := int_pow_ge_one hn1 p
  have hMM_ge : n1 ^ p ≤ M * M := by
    rw [h2p]
    have hmul1 := Int.mul_le_mul_of_nonneg_left hp2_ge1 (by omega : 0 ≤ n1 ^ p)
    rw [Int.mul_one] at hmul1
    exact hmul1
  have hD_prod : (5 * M + 26) * (5 * M + 18) ≤ D * (D - 8) :=
    Int.mul_le_mul hD_ge (by omega) (by omega) (by omega)
  have hexp_prod : (5 * M + 26) * (5 * M + 18) = 25 * (M * M) + 220 * M + 468 := by grind
  have hident : D * D - 8 * (n2 ^ p + n1 ^ p) = D * (D - 8) - 16 * (n1 ^ p) := by
    dsimp [D]; grind
  omega

/-! ## Section 2: `p`-th Root Injectivity & Chord Bisector Reduction -/

theorem prime_ge_five_odd_and_not3 {p : Nat} (hp : IsNatPrime p) (h5 : 5 ≤ p) :
    p % 2 = 1 ∧ p % 3 ≠ 0 := by
  constructor
  · by_contra heven
    have h2 : 2 ∣ p := ⟨p / 2, by omega⟩
    rcases hp.2 2 h2 with h | h <;> omega
  · intro h3
    have hd3 : 3 ∣ p := ⟨p / 3, by omega⟩
    rcases hp.2 3 hd3 with h | h <;> omega

private theorem unit_eq_one_of_pow_mod6 {u : EInt} {e : Nat}
    (hu : IsUnitE u) (he : e = 1 ∨ e = 5) (hup : u ^ e = 1) : u = 1 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl <;>
    (try rfl) <;>
    exact absurd hup (by decide)

private theorem unit_eq_one_of_trace_pow_eq_two {u : EInt} {e : Nat}
    (hu : IsUnitE u) (he : e = 1 ∨ e = 5)
    (htr : u ^ e + (conj u) ^ e = ofInt 2) : u = 1 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl <;>
    (try rfl) <;>
    exact absurd htr (by decide)

theorem pow_inj_of_coprime_six {x y : EInt} {p : Nat}
    (hp_odd : p % 2 = 1) (hp_not3 : p % 3 ≠ 0) (hp1 : 1 ≤ p)
    (hxy : x ^ p = y ^ p) : x = y := by
  by_cases hx0 : x = 0
  · subst hx0
    have hy0_norm : (norm y) ^ p = 0 := by
      rw [← norm_pow, ← hxy, norm_pow]
      have hnorm0 : norm (0 : EInt) = 0 := rfl
      rw [hnorm0]
      cases p with
      | zero => omega
      | succ k => rw [Int.pow_succ]; exact Int.mul_zero _
    by_contra hy_ne
    have := int_pow_pos (norm_pos (Ne.symm hy_ne)) p
    omega
  · have wf : ∀ n : Nat, ∀ x y : EInt, (norm x).toNat = n → x ≠ 0 → x ^ p = y ^ p → x = y := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x y hxn hx0 hxy
        have hy0 : y ≠ 0 := by
          intro h0; subst h0
          have hx0_norm : (norm x) ^ p = 0 := by
            rw [← norm_pow, hxy, norm_pow]
            have hnorm0 : norm (0 : EInt) = 0 := rfl
            rw [hnorm0]
            cases p with
            | zero => omega
            | succ k => rw [Int.pow_succ]; exact Int.mul_zero _
          have := int_pow_pos (norm_pos hx0) p
          omega
        by_cases hcop : IsCoprimeE x y
        · have hcop_p : IsCoprimeE (x ^ p) (y ^ p) := isCoprimeE_pow hcop p p
          have hxu_p : IsUnitE (x ^ p) :=
            (isCoprimeE_iff_no_common_nonunit (x ^ p) (y ^ p)).mp hcop_p (x ^ p)
              (dvdE_refl _) ⟨1, by rw [← hxy, mul_one]⟩
          have hnx_p : (norm x) ^ p = 1 := by
            rw [← norm_pow]; exact (isUnitE_iff_norm_eq_one (x ^ p)).mp hxu_p
          have hnx1 : norm x = 1 := by
            by_contra hne1
            have hx3 : 3 ≤ norm x :=
              norm_ge_three_of_nonunit hx0 (fun h => hne1 ((isUnitE_iff_norm_eq_one x).mp h))
            have h1 : (3 : Int) ^ p ≤ (norm x) ^ p := int_pow_ge_of_ge (by decide) hx3 p
            cases p with
            | zero => omega
            | succ k =>
              rw [Int.pow_succ] at h1
              have hk1 : 1 ≤ (3 : Int) ^ k := int_pow_ge_one (by decide) k
              omega
          have hny1 : norm y = 1 := by
            have hny_p : (norm y) ^ p = 1 := by rw [← norm_pow, ← hxy, norm_pow, hnx1, int_one_pow]
            by_contra hne1
            have hy3 : 3 ≤ norm y :=
              norm_ge_three_of_nonunit hy0 (fun h => hne1 ((isUnitE_iff_norm_eq_one y).mp h))
            have h1 : (3 : Int) ^ p ≤ (norm y) ^ p := int_pow_ge_of_ge (by decide) hy3 p
            cases p with
            | zero => omega
            | succ k =>
              rw [Int.pow_succ] at h1
              have hk1 : 1 ≤ (3 : Int) ^ k := int_pow_ge_one (by decide) k
              omega
          let u := x * conj y
          have hu : IsUnitE u := by
            rw [isUnitE_iff_norm_eq_one]; dsimp [u]; rw [norm_mul, norm_conj, hnx1, hny1]; rfl
          have huy : u * y = x := by
            dsimp [u]; rw [mul_assoc, conj_mul_self, hny1]; exact mul_one x
          have hup : u ^ p = 1 := by
            have hyp_nz : y ^ p ≠ 0 := by
              intro h0; have : (norm y) ^ p = 0 := by rw [← norm_pow, h0]; rfl
              rw [hny1, int_one_pow] at this; omega
            apply mul_left_cancel hyp_nz
            rw [mul_comm (y ^ p) (u ^ p), ← mul_pow, huy, hxy, mul_one]
          rw [unit_pow_mod6 hu p] at hup
          have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
          have hu1 : u = 1 := unit_eq_one_of_pow_mod6 hu hp6 hup
          rw [← huy, hu1, one_mul]
        · rw [isCoprimeE_iff_no_common_nonunit] at hcop
          have hex : ∃ d : EInt, (d ∣ₑ x) ∧ (d ∣ₑ y) ∧ ¬IsUnitE d := by
            by_contra hall; apply hcop; intro d hdx hdy; by_contra hdnu; exact hall ⟨d, hdx, hdy, hdnu⟩
          rcases hex with ⟨d, hdx, hdy, hdnu⟩
          have hd0 : d ≠ 0 := fun h0 => hx0 (by rcases hdx with ⟨c, hc⟩; rw [hc, h0, zero_mul])
          obtain ⟨q, hq, hqd⟩ := exists_primeE_dvd hd0 hdnu
          obtain ⟨x', rfl⟩ := dvdE_trans hqd hdx
          obtain ⟨y', rfl⟩ := dvdE_trans hqd hdy
          have hqp_nz : q ^ p ≠ 0 := by
            intro h0; have : (norm q) ^ p = 0 := by rw [← norm_pow, h0]; rfl
            have := int_pow_pos (norm_pos hq.1) p; omega
          have hxy' : x' ^ p = y' ^ p := by
            apply mul_left_cancel hqp_nz
            rw [← mul_pow, ← mul_pow, hxy]
          have hx'0 : x' ≠ 0 := fun h0 => hx0 (by rw [h0, mul_zero])
          have hnq : 3 ≤ norm q := norm_ge_three_of_nonunit hq.1 hq.2.1
          have hnx'_pos : 1 ≤ norm x' := norm_pos hx'0
          have hlt_int : norm x' < norm (q * x') := by
            rw [norm_mul]
            have h3mul : 3 * norm x' ≤ norm q * norm x' :=
              Int.mul_le_mul_of_nonneg_right hnq (by omega : 0 ≤ norm x')
            omega
          have htoNat_lt : (norm x').toNat < n := by
            rw [← hxn]
            omega
          rw [ih (norm x').toNat htoNat_lt x' y' rfl hx'0 hxy']
    exact wf (norm x).toNat x y rfl hx0 hxy

/-- Steps 1 & 2 of Proposition 4: `γ₂^p - γ₁^p = c` (`c ∈ {1, 2}`, odd prime `p ≥ 5`)
    forces `norm γ₁ = norm γ₂`, `γ₁ = -conj γ₂`, and `γ₂^p + (conj γ₂)^p = ofInt c`. -/
theorem prop4_chord_bisector_reduction {p : Nat} {γ1 γ2 : EInt} {c : Int}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hc : c = 1 ∨ c = 2)
    (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0)
    (heq : γ2 ^ p - γ1 ^ p = ofInt c) :
    norm γ1 = norm γ2 ∧ γ1 = -conj γ2 ∧ (γ2 ^ p + (conj γ2) ^ p = ofInt c) := by
  have ⟨hp_odd, hp_not3⟩ := prime_ge_five_odd_and_not3 hp h5
  -- Step 1: Equal norms!
  have hn_eq : norm γ1 = norm γ2 := by
    have htri := norm_diff_sq_le (γ2 ^ p) (γ1 ^ p)
    rw [heq, norm_ofInt, norm_pow, norm_pow] at htri
    have hc2 : c * c ≤ 4 ∧ 0 ≤ c * c := by rcases hc with rfl | rfl <;> decide
    have hn1_pos : 1 ≤ norm γ1 := norm_pos hγ1
    have hn2_pos : 1 ≤ norm γ2 := norm_pos hγ2
    have hsum_pos : 0 ≤ 2 * ((norm γ2) ^ p) + 2 * ((norm γ1) ^ p) := by
      have h1 := int_pow_pos (by omega : 0 < norm γ2) p
      have h2 := int_pow_pos (by omega : 0 < norm γ1) p
      omega
    have htri8 : ((norm γ2) ^ p - (norm γ1) ^ p) * ((norm γ2) ^ p - (norm γ1) ^ p) ≤
        8 * ((norm γ2) ^ p + (norm γ1) ^ p) := by
      have hle1 : (c * c) * (2 * ((norm γ2) ^ p) + 2 * ((norm γ1) ^ p) - c * c) ≤
          (c * c) * (2 * ((norm γ2) ^ p) + 2 * ((norm γ1) ^ p)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hc2.2
      have hle2 : (c * c) * (2 * ((norm γ2) ^ p) + 2 * ((norm γ1) ^ p)) ≤
          4 * (2 * ((norm γ2) ^ p) + 2 * ((norm γ1) ^ p)) :=
        Int.mul_le_mul_of_nonneg_right hc2.1 hsum_pos
      omega
    by_contra hne
    by_cases hlt : norm γ1 < norm γ2
    · have hgt := pow_gap_gt_eight_sum hn1_pos hlt h5
      omega
    · have hlt2 : norm γ2 < norm γ1 := by omega
      have hgt := pow_gap_gt_eight_sum hn2_pos hlt2 h5
      have hsym1 : ((norm γ1) ^ p - (norm γ2) ^ p) * ((norm γ1) ^ p - (norm γ2) ^ p) =
          ((norm γ2) ^ p - (norm γ1) ^ p) * ((norm γ2) ^ p - (norm γ1) ^ p) := by grind
      have hsym2 : (norm γ1) ^ p + (norm γ2) ^ p = (norm γ2) ^ p + (norm γ1) ^ p := by omega
      rw [hsym1, hsym2] at hgt
      omega
  -- Step 2: Chord perpendicular bisector!
  have hγ2p : γ2 ^ p = γ1 ^ p + ofInt c := by
    apply ext
    · have := congrArg EInt.re heq; simp at this ⊢; omega
    · have := congrArg EInt.im heq; simp at this ⊢; omega
  have hnorm_p : (γ2 ^ p) * conj (γ2 ^ p) = (γ1 ^ p) * conj (γ1 ^ p) := by
    rw [mul_conj, mul_conj, norm_pow, norm_pow, hn_eq]
  have hlin : ofInt c * (γ1 ^ p + conj (γ1 ^ p) + ofInt c) = 0 := by
    have hsub := hnorm_p
    rw [hγ2p, conj_add, conj_ofInt] at hsub
    apply ext
    · have := congrArg EInt.re hsub; simp at this ⊢; try grind
    · have := congrArg EInt.im hsub; simp at this ⊢; try grind
  have hc_nz : ofInt c ≠ 0 := by rcases hc with rfl | rfl <;> decide
  rcases mul_eq_zero hlin with h0 | hsum0
  · exact absurd h0 hc_nz
  · have hγ2p_conj : γ2 ^ p = (-conj γ1) ^ p := by
      obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
      rw [hm, neg_pow_odd (conj γ1) m, ← hm, ← conj_pow]
      rw [hγ2p]
      apply ext
      · have := congrArg EInt.re hsum0; simp at this ⊢; try omega
      · have := congrArg EInt.im hsum0; simp at this ⊢; try omega
    have hγ2_eq : γ2 = -conj γ1 :=
      pow_inj_of_coprime_six hp_odd hp_not3 (by omega) hγ2p_conj
    have hγ1_eq : γ1 = -conj γ2 := by
      have : conj γ2 = -γ1 := by
        rw [hγ2_eq, conj_neg, conj_conj]
      apply ext
      · have := congrArg EInt.re this; simp at this ⊢; omega
      · have := congrArg EInt.im this; simp at this ⊢; omega
    have htrace_eq : γ2 ^ p + (conj γ2) ^ p = ofInt c := by
      obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
      have hγ1p : γ1 ^ p = -((conj γ2) ^ p) := by
        rw [hγ1_eq, hm, neg_pow_odd (conj γ2) m, ← hm]
      rw [hγ1p] at heq
      apply ext
      · have := congrArg EInt.re heq; simp at this ⊢; omega
      · have := congrArg EInt.im heq; simp at this ⊢; omega
    exact ⟨hn_eq, hγ1_eq, htrace_eq⟩

/-! ## Section 3: Binomial Identities, Power-Sum Recurrence, and Proposition 4 -/

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binom n k + binom n (k + 1)

@[simp] theorem binom_zero_right : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ m k : Nat, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k' => rfl
      | succ m' ih =>
        intro k hk; cases k with
        | zero => omega
        | succ k' => simp [binom, ih k' (by omega), ih (k' + 1) (by omega)]
    simp [binom, binom_self n, hgt n (n + 1) (by omega)]

theorem binom_pred_self : ∀ n : Nat, binom (n + 1) n = n + 1
  | 0 => rfl
  | n + 1 => by
    change binom (n + 1) n + binom (n + 1) (n + 1) = n + 2
    rw [binom_pred_self n, binom_self (n + 1)]

theorem binom_gt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp [binom, binom_gt n k (by omega), binom_gt n (k + 1) (by omega)]

theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by simp [binom, binom_one_right n]; omega

theorem succ_mul_binom : ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by simp [binom, binom_one_right]; omega
  | n + 1, k + 1 => by
    have ih1 := succ_mul_binom n k
    have ih2 := succ_mul_binom n (k + 1)
    change (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) =
        (n + 2) * (binom n k + binom n (k + 1))
    have h1 : (k + 2) * binom (n + 1) (k + 1) =
        (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by grind
    rw [Nat.left_distrib, h1, ih1, ih2]
    change (n + 1) * binom n k + (binom n k + binom n (k + 1)) + (n + 1) * binom n (k + 1) =
        (n + 2) * (binom n k + binom n (k + 1))
    grind

/-- For prime `p` and `1 ≤ j < p`, `p ∣ binom p j`. -/
theorem prime_dvd_binom {p j : Nat} (hp : IsNatPrime p) (hj1 : 1 ≤ j) (hj2 : j < p) :
    p ∣ binom p j := by
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    cases j with
    | zero => omega
    | succ j' =>
      have hmul := succ_mul_binom p' j'
      have hdvd : (p' + 1) ∣ (j' + 1) * binom (p' + 1) (j' + 1) := ⟨binom p' j', hmul⟩
      have hcop : Nat.Coprime (p' + 1) (j' + 1) := by
        unfold Nat.Coprime
        have hg_p : Nat.gcd (p' + 1) (j' + 1) ∣ (p' + 1) := Nat.gcd_dvd_left _ _
        have hg_j : Nat.gcd (p' + 1) (j' + 1) ∣ (j' + 1) := Nat.gcd_dvd_right _ _
        rcases hp.2 _ hg_p with h1 | hpeq
        · exact h1
        · exfalso
          have := Nat.le_of_dvd (by omega) hg_j
          omega
      exact nat_coprime_dvd_of_dvd_mul hcop hdvd

/-- Key binomial identity for Proposition 4(2):
    `k * (2k - 1) * binom p (2k) = binom p 2 * binom (p - 2) (2k - 2)` for `p ≥ 2, k ≥ 1`. -/
theorem binom_even_pair_identity {p k : Nat} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    k * (2 * k - 1) * binom p (2 * k) = binom p 2 * binom (p - 2) (2 * k - 2) := by
  obtain ⟨p2, rfl⟩ : ∃ p2, p = p2 + 2 := ⟨p - 2, by omega⟩
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  have h1 := succ_mul_binom (p2 + 1) (2 * k1 + 1)
  have h2 := succ_mul_binom p2 (2 * k1)
  have hb2 := succ_mul_binom (p2 + 1) 1
  have hb1 : binom (p2 + 1) 1 = p2 + 1 := binom_one_right (p2 + 1)
  rw [hb1] at hb2
  -- h1: (2*k1 + 2) * binom (p2 + 2) (2*k1 + 2) = (p2 + 2) * binom (p2 + 1) (2*k1 + 1)
  -- h2: (2*k1 + 1) * binom (p2 + 1) (2*k1 + 1) = (p2 + 1) * binom p2 (2*k1)
  -- hb2: 2 * binom (p2 + 2) 2 = (p2 + 2) * (p2 + 1)
  have hsub1 : 2 * (k1 + 1) - 1 = 2 * k1 + 1 := by omega
  have hsub2 : (p2 + 2) - 2 = p2 := by omega
  have hsub3 : 2 * (k1 + 1) - 2 = 2 * k1 := by omega
  have hsub4 : 2 * (k1 + 1) = 2 * k1 + 2 := by omega
  rw [hsub1, hsub2, hsub3, hsub4]
  -- Multiply both sides by 2 and use h1, h2, hb2:
  have h2mul : 2 * ((k1 + 1) * (2 * k1 + 1) * binom (p2 + 2) (2 * k1 + 2)) =
      2 * (binom (p2 + 2) 2 * binom p2 (2 * k1)) := by
    have lhs_rw : 2 * ((k1 + 1) * (2 * k1 + 1) * binom (p2 + 2) (2 * k1 + 2)) =
        (2 * k1 + 1) * ((2 * k1 + 2) * binom (p2 + 2) (2 * k1 + 2)) := by grind
    rw [lhs_rw, h1]
    have mid_rw : (2 * k1 + 1) * ((p2 + 2) * binom (p2 + 1) (2 * k1 + 1)) =
        (p2 + 2) * ((2 * k1 + 1) * binom (p2 + 1) (2 * k1 + 1)) := by grind
    rw [mid_rw, h2]
    have rhs_rw : (p2 + 2) * ((p2 + 1) * binom p2 (2 * k1)) =
        ((p2 + 2) * (p2 + 1)) * binom p2 (2 * k1) := by grind
    rw [rhs_rw, ← hb2]
    grind
  omega

/-- Finite sum `∑_{j=0}^{n-1} f(j)` in `EInt`. -/
def sumE : Nat → (Nat → EInt) → EInt
  | 0, _ => 0
  | n + 1, f => sumE n f + f n

@[simp] theorem sumE_zero (f : Nat → EInt) : sumE 0 f = 0 := rfl
@[simp] theorem sumE_succ (n : Nat) (f : Nat → EInt) : sumE (n + 1) f = sumE n f + f n := rfl

theorem sumE_add (n : Nat) (f g : Nat → EInt) :
    sumE n (fun j => f j + g j) = sumE n f + sumE n g := by
  induction n with
  | zero => simp [add_zero]
  | succ k ih =>
    simp [ih]
    apply ext <;> simp <;> omega

theorem sumE_mul_right (n : Nat) (f : Nat → EInt) (c : EInt) :
    (sumE n f) * c = sumE n (fun j => f j * c) := by
  induction n with
  | zero => simp [zero_mul]
  | succ k ih => rw [sumE_succ, right_distrib, ih, sumE_succ]

theorem sumE_shift_one (n : Nat) (f : Nat → EInt) :
    sumE (n + 1) f = f 0 + sumE n (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [zero_add, add_zero]
  | succ k ih =>
    rw [sumE_succ (k + 1) f, ih, sumE_succ k, add_assoc]

theorem sumE_congr {n : Nat} {f g : Nat → EInt}
    (h : ∀ j : Nat, j < n → f j = g j) : sumE n f = sumE n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumE_succ, sumE_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

/-- Exact binomial theorem in `EInt`: `(x + y)^n = ∑_{j=0}^n binom(n, j) · x^(n - j) · y^j`. -/
theorem eint_binomial (x y : EInt) :
    ∀ n : Nat, (x + y) ^ n =
      sumE (n + 1) (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j))
  | 0 => by
    change (1 : EInt) = 0 + ofInt 1 * 1 * 1
    decide
  | n + 1 => by
    rw [pow_succ, eint_binomial x y n, left_distrib, sumE_mul_right, sumE_mul_right]
    have hlhs1 := sumE_shift_one n (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j) * x)
    have hlhs2 := sumE_succ n (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j) * y)
    have hrhs1 := sumE_succ (n + 1) (fun j => ofInt (Int.ofNat (binom (n + 1) j)) * (x ^ ((n + 1) - j)) * (y ^ j))
    have hrhs2 := sumE_shift_one n (fun j => ofInt (Int.ofNat (binom (n + 1) j)) * (x ^ ((n + 1) - j)) * (y ^ j))
    rw [hlhs1, hlhs2, hrhs1, hrhs2]
    have h0 : ofInt (Int.ofNat (binom n 0)) * (x ^ (n - 0)) * (y ^ 0) * x =
        ofInt (Int.ofNat (binom (n + 1) 0)) * (x ^ ((n + 1) - 0)) * (y ^ 0) := by
      rw [binom_zero_right, binom_zero_right, Nat.sub_zero, Nat.sub_zero,
          pow_zero, mul_one, mul_one, pow_succ]
      exact mul_assoc _ _ _
    have hlast : ofInt (Int.ofNat (binom n n)) * (x ^ (n - n)) * (y ^ n) * y =
        ofInt (Int.ofNat (binom (n + 1) (n + 1))) * (x ^ ((n + 1) - (n + 1))) * (y ^ (n + 1)) := by
      rw [binom_self n, binom_self (n + 1), Nat.sub_self, Nat.sub_self]
      rw [pow_zero, pow_succ y n]
      exact mul_assoc _ _ _
    have hmid :
        sumE n (fun j => ofInt (Int.ofNat (binom n (j + 1))) * (x ^ (n - (j + 1))) * (y ^ (j + 1)) * x) +
        sumE n (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j) * y) =
        sumE n (fun j =>
          ofInt (Int.ofNat (binom (n + 1) (j + 1))) * (x ^ ((n + 1) - (j + 1))) * (y ^ (j + 1))) := by
      rw [← sumE_add]
      apply sumE_congr
      intro j hj
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      have hsub2 : (n + 1) - (j + 1) = n - j := by omega
      rw [hsub2, hsub, pow_succ x (n - (j + 1)), pow_succ y j]
      change ofInt (Int.ofNat (binom n (j + 1))) * (x ^ (n - (j + 1))) * ((y ^ j) * y) * x +
          ofInt (Int.ofNat (binom n j)) * ((x ^ (n - (j + 1))) * x) * (y ^ j) * y =
          ofInt (Int.ofNat (binom n j + binom n (j + 1))) * ((x ^ (n - (j + 1))) * x) * ((y ^ j) * y)
      apply ext <;> simp <;> grind
    rw [h0, hlast, ← hmid]
    apply ext <;> simp <;> omega

/-- Divisibility of every term in a `sumE` implies divisibility of the `.re` part. -/
theorem int_dvd_sumE_re {d : Int} (n : Nat) (f : Nat → EInt)
    (h : ∀ j : Nat, j < n → d ∣ (f j).re) : d ∣ (sumE n f).re := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    simp
    rcases ih (fun j hj => h j (by omega)) with ⟨a, ha⟩
    rcases h k (by omega) with ⟨b, hb⟩
    exact ⟨a + b, by rw [ha, hb]; grind⟩

def traceE (γ : EInt) : Int := (γ + conj γ).re
def tracePowSum (γ : EInt) (k : Nat) : Int := (γ ^ k + (conj γ) ^ k).re

private theorem int_ofNat_mul (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem int_ofNat_pow (a : Nat) : ∀ k : Nat,
    Int.ofNat (a ^ k) = (Int.ofNat a) ^ k
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, int_ofNat_mul, Int.pow_succ, int_ofNat_pow a k]

/-- Trace power-sum `s_k = tracePowSum γ k` properties:
    `γ^k + (conj γ)^k = ofInt (s_k)`, `t ∣ s_(2m+1)`, and `N ∣ (s_k - t^k)` for `k ≥ 1`. -/
theorem trace_pow_sum_props (γ : EInt) :
    (∀ k : Nat, γ ^ k + (conj γ) ^ k = ofInt (tracePowSum γ k)) ∧
    (∀ m : Nat, traceE γ ∣ tracePowSum γ (2 * m + 1)) ∧
    (∀ k : Nat, 1 ≤ k → norm γ ∣ (tracePowSum γ k - ((traceE γ) ^ k))) := by
  have hreal : ∀ k : Nat, γ ^ k + (conj γ) ^ k = ofInt (tracePowSum γ k) := by
    intro k
    have hc : conj (γ ^ k + (conj γ) ^ k) = γ ^ k + (conj γ) ^ k := by
      rw [conj_add, ← conj_pow, conj_conj, conj_pow, add_comm]
    apply ext
    · rfl
    · have := congrArg EInt.im hc; simp at this ⊢; omega
  have hs0 : tracePowSum γ 0 = 2 := rfl
  have hs1 : tracePowSum γ 1 = traceE γ := by
    unfold tracePowSum traceE; rw [pow_one, pow_one]
  have ht_eq : γ + conj γ = ofInt (traceE γ) := by
    have h1 := hreal 1
    rwa [pow_one, pow_one, hs1] at h1
  have hrec : ∀ k : Nat, tracePowSum γ (k + 2) =
      traceE γ * tracePowSum γ (k + 1) - norm γ * tracePowSum γ k := by
    intro k
    have hid : (γ ^ (k + 2) + (conj γ) ^ (k + 2)) =
        (γ + conj γ) * (γ ^ (k + 1) + (conj γ) ^ (k + 1)) -
        (γ * conj γ) * (γ ^ k + (conj γ) ^ k) := by
      rw [pow_succ _ (k + 1), pow_succ _ k, pow_succ _ (k + 1), pow_succ _ k]
      apply ext <;> simp <;> grind
    rw [hreal (k + 2), ht_eq, hreal (k + 1), mul_conj, hreal k] at hid
    have := congrArg EInt.re hid; simp at this; exact this
  have hdvd_t : ∀ m : Nat, traceE γ ∣ tracePowSum γ (2 * m + 1) := by
    intro m
    induction m with
    | zero => rw [show 2 * 0 + 1 = 1 from rfl, hs1]; exact ⟨1, by omega⟩
    | succ m' ih =>
      have hstep : 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 := by omega
      rw [hstep, hrec (2 * m' + 1)]
      rcases ih with ⟨q, hq⟩
      exact ⟨tracePowSum γ (2 * m' + 2) - norm γ * q, by rw [hq]; grind⟩
  have hmod_N : ∀ k : Nat, 1 ≤ k → norm γ ∣ (tracePowSum γ k - ((traceE γ) ^ k)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk1
      by_cases hk_eq1 : k = 1
      · subst hk_eq1; rw [hs1]; exact ⟨0, by simp [Int.pow_succ]⟩
      · by_cases hk_eq2 : k = 2
        · subst hk_eq2
          have := hrec 0
          rw [hs0, hs1] at this
          refine ⟨-2, ?_⟩
          rw [this]; simp [Int.pow_succ]; grind
        · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 2 := ⟨k - 2, by omega⟩
          have ih1 := ih (k0 + 1) (by omega) (by omega)
          rcases ih1 with ⟨q, hq⟩
          refine ⟨traceE γ * q - tracePowSum γ k0, ?_⟩
          rw [hrec k0, Int.pow_succ (traceE γ) (k0 + 1)]
          have : traceE γ * tracePowSum γ (k0 + 1) - norm γ * tracePowSum γ k0 -
              ((traceE γ) ^ (k0 + 1)) * traceE γ =
              traceE γ * (tracePowSum γ (k0 + 1) - ((traceE γ) ^ (k0 + 1))) -
              norm γ * tracePowSum γ k0 := by grind
          rw [this, hq]; grind
  exact ⟨hreal, hdvd_t, hmod_N⟩

private theorem neg_one_pow_odd_int : ∀ m : Nat, (-1 : Int) ^ (2 * m + 1) = -1
  | 0 => rfl
  | m' + 1 => by
    have : 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 := by omega
    rw [this, int_pow_add, neg_one_pow_odd_int m']; rfl

private theorem pow_neg12_sq_split (m : Int) : ∀ j : Nat,
    ((-12 * m * m) : Int) ^ (j + 1) =
      Int.ofNat (2 ^ (2 * j + 2)) * ((-3 * m * m) ^ (j + 1))
  | 0 => by
    have : (2 : Nat) ^ (2 : Nat) = 4 := rfl
    simp [Int.pow_succ, this]; grind
  | j' + 1 => by
    have hexp : 2 * (j' + 1) + 2 = (2 * j' + 2) + 2 := by omega
    rw [Int.pow_succ _ (j' + 1), pow_neg12_sq_split m j', hexp,
        Nat.pow_add 2 (2 * j' + 2) 2, Int.pow_succ _ (j' + 1)]
    have h22 : Int.ofNat ((2 ^ (2 * j' + 2)) * (2 ^ (2 : Nat))) =
        Int.ofNat (2 ^ (2 * j' + 2)) * 4 := by rw [int_ofNat_mul]; rfl
    rw [h22]; grind

private theorem mid_term_re_factor (p_val qb : Nat) (γ : EInt) (ea j : Nat) :
    ofInt (Int.ofNat (p_val * qb)) * ((γ ^ ea) * (γ ^ (2 : Nat))) * (((conj γ) ^ j) * ((conj γ) ^ (2 : Nat))) =
      ofInt (Int.ofNat p_val * (norm γ * norm γ)) *
      (ofInt (Int.ofNat qb) * (γ ^ ea) * ((conj γ) ^ j)) := by
  have hN2 : (γ ^ (2 : Nat)) * ((conj γ) ^ (2 : Nat)) = ofInt (norm γ * norm γ) := by
    rw [← mul_pow, mul_conj, ← ofInt_pow]; simp [Int.pow_succ]
  have h1 : (γ ^ ea) * (γ ^ (2 : Nat)) * (((conj γ) ^ j) * ((conj γ) ^ (2 : Nat))) =
      ((γ ^ (2 : Nat)) * ((conj γ) ^ (2 : Nat))) * ((γ ^ ea) * ((conj γ) ^ j)) := by
    apply ext <;> simp <;> grind
  have h2 : ofInt (Int.ofNat (p_val * qb)) *
      (((γ ^ (2 : Nat)) * ((conj γ) ^ (2 : Nat))) * ((γ ^ ea) * ((conj γ) ^ j))) =
      (ofInt (Int.ofNat p_val) * ((γ ^ (2 : Nat)) * ((conj γ) ^ (2 : Nat)))) *
      (ofInt (Int.ofNat qb) * (γ ^ ea) * ((conj γ) ^ j)) := by
    rw [int_ofNat_mul, ofInt_mul]; apply ext <;> simp <;> grind
  rw [mul_assoc (ofInt (Int.ofNat (p_val * qb))), h1, h2, hN2, ← ofInt_mul]

private theorem ofInt_mul_re (c : Int) (z : EInt) : (ofInt c * z).re = c * z.re := by
  simp

private theorem two_m_rho_sq (m : Int) :
    (ofInt (2 * m) * rho) ^ (2 : Nat) = ofInt (-12 * m * m) := by
  apply ext <;> simp [rho] <;> grind

private theorem neg2_binom_factor (b p_k m : Int) :
    -2 * b * (p_k * (-12 * m * m)) = 8 * (3 * b * p_k * (m * m)) := by grind

/-- **Proposition 4(1)**: For any odd prime `p ≥ 5` and nonzero `γ₁, γ₂ ∈ Z[ζ₃]`,
    `γ₂^p - γ₁^p = 1` implies `IsUnitE γ₁ ∧ IsUnitE γ₂` (zero non-unit solutions). -/
theorem prop4_same_odd_prime_diff_one {p : Nat} {γ1 γ2 : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0)
    (heq : γ2 ^ p - γ1 ^ p = 1) :
    IsUnitE γ1 ∧ IsUnitE γ2 := by
  have ⟨hn_eq, _, htrace⟩ := prop4_chord_bisector_reduction hp h5 (.inl rfl) hγ1 hγ2 heq
  have ⟨hp_odd, _⟩ := prime_ge_five_odd_and_not3 hp h5
  by_cases hu2 : IsUnitE γ2
  · have hn1 : norm γ1 = 1 := by rw [hn_eq]; exact (isUnitE_iff_norm_eq_one γ2).mp hu2
    exact ⟨(isUnitE_iff_norm_eq_one γ1).mpr hn1, hu2⟩
  · exfalso
    have hN3 : 3 ≤ norm γ2 := norm_ge_three_of_nonunit hγ2 hu2
    have ⟨hreal, hdvd_t, hmod_N⟩ := trace_pow_sum_props γ2
    have hsp1 : tracePowSum γ2 p = 1 := by
      have := congrArg EInt.re htrace; simpa [tracePowSum] using this
    have ht_dvd_1 : traceE γ2 ∣ 1 := by
      have hp_decomp : p = 2 * (p / 2) + 1 := by omega
      have hd := hdvd_t (p / 2)
      rwa [← hp_decomp, hsp1] at hd
    have ht_pm1 : traceE γ2 = 1 ∨ traceE γ2 = -1 := by
      rcases ht_dvd_1 with ⟨q, hq⟩
      have ht_le : traceE γ2 * traceE γ2 ≤ 1 := by
        have hqq : (traceE γ2 * q) * (traceE γ2 * q) = 1 := by rw [← hq]; rfl
        have hq0 : q ≠ 0 := fun h0 => by rw [h0] at hq; omega
        have hq2 : 1 ≤ q * q := by
          by_cases hq_pos : 1 ≤ q
          · exact int_sq_ge_of_ge (by decide) hq_pos
          · exact int_sq_ge_of_le_neg (a := 1) (by decide) (by omega)
        have hprod : (traceE γ2 * traceE γ2) * 1 ≤ (traceE γ2 * traceE γ2) * (q * q) :=
          Int.mul_le_mul_of_nonneg_left hq2 (int_sq_nonneg (traceE γ2))
        have hrew : (traceE γ2 * traceE γ2) * (q * q) = (traceE γ2 * q) * (traceE γ2 * q) := by grind
        omega
      by_cases ht1 : 2 ≤ traceE γ2
      · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) ht1; omega
      · by_cases htm1 : traceE γ2 ≤ -2
        · have := int_sq_ge_of_le_neg (a := 2) (by decide) htm1; omega
        · have : traceE γ2 = -1 ∨ traceE γ2 = 0 ∨ traceE γ2 = 1 := by omega
          rcases this with h | h | h
          · exact .inr h
          · rw [h] at hq; simp at hq
          · exact .inl h
    rcases ht_pm1 with ht1 | htm1
    · -- traceE γ2 = +1: expand (γ2 + conj γ2)^p = 1^p = 1 via eint_binomial!
      have hsum1 : γ2 + conj γ2 = 1 := by
        have h1 := hreal 1
        rw [pow_one, pow_one] at h1
        have hs1 : tracePowSum γ2 1 = traceE γ2 := by unfold tracePowSum traceE; rw [pow_one, pow_one]
        rw [hs1, ht1] at h1
        exact h1
      have hbin := eint_binomial γ2 (conj γ2) p
      rw [hsum1, one_powE] at hbin
      obtain ⟨p4, rfl⟩ : ∃ p4, p = p4 + 4 := ⟨p - 4, by omega⟩
      let F := fun j : Nat => ofInt (Int.ofNat (binom (p4 + 4) j)) * (γ2 ^ ((p4 + 4) - j)) * ((conj γ2) ^ j)
      change (1 : EInt) = sumE (p4 + 5) F at hbin
      rw [sumE_succ (p4 + 4) F, sumE_succ (p4 + 3) F,
          sumE_shift_one (p4 + 2) F, sumE_shift_one (p4 + 1) (fun j => F (j + 1))] at hbin
      have h_ends : F 0 + F (p4 + 4) = 1 := by
        change ofInt (Int.ofNat (binom (p4 + 4) 0)) * (γ2 ^ ((p4 + 4) - 0)) * ((conj γ2) ^ 0) +
            ofInt (Int.ofNat (binom (p4 + 4) (p4 + 4))) * (γ2 ^ ((p4 + 4) - (p4 + 4))) * ((conj γ2) ^ (p4 + 4)) = 1
        rw [binom_zero_right, binom_self (p4 + 4), Nat.sub_self, pow_zero, pow_zero]
        have hof1 : ofInt (Int.ofNat 1) = 1 := rfl
        rw [hof1, mul_one, one_mul, one_mul, one_mul]
        exact htrace
      have h_next : F 1 + F (p4 + 3) =
          ofInt (Int.ofNat (p4 + 4) * norm γ2 * tracePowSum γ2 (p4 + 2)) := by
        change ofInt (Int.ofNat (binom (p4 + 4) 1)) * (γ2 ^ ((p4 + 4) - 1)) * ((conj γ2) ^ 1) +
            ofInt (Int.ofNat (binom (p4 + 4) (p4 + 3))) * (γ2 ^ ((p4 + 4) - (p4 + 3))) * ((conj γ2) ^ (p4 + 3)) =
            ofInt (Int.ofNat (p4 + 4) * norm γ2 * tracePowSum γ2 (p4 + 2))
        have hb1 : binom (p4 + 4) 1 = p4 + 4 := binom_one_right (p4 + 4)
        have hbp1 : binom (p4 + 4) (p4 + 3) = p4 + 4 := binom_pred_self (p4 + 3)
        have hs2 : (p4 + 4) - (p4 + 3) = 1 := by omega
        have hs3 : p4 + 3 = (p4 + 2) + 1 := by omega
        have hs1 : (p4 + 4) - 1 = (p4 + 2) + 1 := by omega
        rw [hb1, hbp1, hs1, hs2, hs3]
        rw [pow_succ γ2 (p4 + 2), pow_one γ2, pow_one (conj γ2), pow_succ (conj γ2) (p4 + 2)]
        have hcomb : ofInt (Int.ofNat (p4 + 4)) * ((γ2 ^ (p4 + 2)) * γ2) * conj γ2 +
            ofInt (Int.ofNat (p4 + 4)) * γ2 * (((conj γ2) ^ (p4 + 2)) * conj γ2) =
            ofInt (Int.ofNat (p4 + 4)) * (γ2 * conj γ2) * (γ2 ^ (p4 + 2) + (conj γ2) ^ (p4 + 2)) := by
          apply ext <;> simp <;> grind
        rw [hcomb, mul_conj, hreal (p4 + 2), ← ofInt_mul, ← ofInt_mul]
      have h_mid_dvd : (Int.ofNat (p4 + 4) * norm γ2 * norm γ2) ∣
          (sumE (p4 + 1) (fun j => F (j + 1 + 1))).re := by
        apply int_dvd_sumE_re
        intro j hj
        have hp_b : (p4 + 4) ∣ binom (p4 + 4) (j + 2) :=
          prime_dvd_binom hp (by omega) (by omega)
        rcases hp_b with ⟨qb, hqb⟩
        have hexp_a : (p4 + 4) - (j + 2) = ((p4 + 2) - (j + 2)) + 2 := by omega
        change (Int.ofNat (p4 + 4) * norm γ2 * norm γ2) ∣
            (ofInt (Int.ofNat (binom (p4 + 4) (j + 2))) * (γ2 ^ ((p4 + 4) - (j + 2))) * ((conj γ2) ^ (j + 2))).re
        rw [hqb, hexp_a, pow_add γ2 _ 2, pow_add (conj γ2) j 2,
            mid_term_re_factor (p4 + 4) qb γ2 ((p4 + 2) - (j + 2)) j,
            ← Int.mul_assoc (Int.ofNat (p4 + 4)) (norm γ2) (norm γ2),
            ofInt_mul_re]
        exact ⟨(ofInt (Int.ofNat qb) * (γ2 ^ ((p4 + 2) - (j + 2))) * ((conj γ2) ^ j)).re, rfl⟩
      rcases h_mid_dvd with ⟨K, hK⟩
      have hre_bin : (1 : Int) = 1 + Int.ofNat (p4 + 4) * norm γ2 * tracePowSum γ2 (p4 + 2) +
          (Int.ofNat (p4 + 4) * norm γ2 * norm γ2) * K := by
        have hre := congrArg EInt.re hbin
        have hre_ends := congrArg EInt.re h_ends
        have hre_next := congrArg EInt.re h_next
        rw [add_re, add_re, add_re, add_re] at hre
        rw [add_re, ofInt_re] at hre_next
        have h1_re : (1 : EInt).re = 1 := rfl
        have h01_eq : (0 + 1 : Nat) = 1 := rfl
        rw [add_re, h1_re] at hre_ends
        rw [h1_re, h01_eq, hK] at hre
        omega
      have hzero_prod : (Int.ofNat (p4 + 4) * norm γ2) * (tracePowSum γ2 (p4 + 2) + norm γ2 * K) = 0 := by grind
      have hp_pos_int : (0 : Int) < Int.ofNat (p4 + 4) := by simp; omega
      have hpN_nz : Int.ofNat (p4 + 4) * norm γ2 ≠ 0 := by
        have := Int.mul_pos hp_pos_int (by omega : 0 < norm γ2)
        omega
      rcases Int.mul_eq_zero.mp hzero_prod with hbad | hsp2
      · exact hpN_nz hbad
      · have hd_mod := hmod_N (p4 + 2) (by omega)
        rw [ht1, int_one_pow] at hd_mod
        rcases hd_mod with ⟨q1, hq1⟩
        have hN_dvd_1 : norm γ2 ∣ 1 := ⟨-K - q1, by
          have : tracePowSum γ2 (p4 + 2) = -(norm γ2 * K) := by omega
          rw [this] at hq1; grind⟩
        rcases hN_dvd_1 with ⟨q2, hq2⟩
        by_cases hq2_pos : 1 ≤ q2
        · have := Int.mul_le_mul hN3 hq2_pos (by decide) (by omega); omega
        · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ norm γ2) (by omega : q2 ≤ 0)
          omega
    · -- traceE γ2 = -1: s p = 1 ≡ (-1)^p = -1 (mod N) ⇒ N ∣ 2, contradicting N ≥ 3!
      have hd_mod := hmod_N p (by omega)
      have hneg1_odd : (-1 : Int) ^ p = -1 := by
        obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
        exact neg_one_pow_odd_int m
      rw [hsp1, htm1, hneg1_odd] at hd_mod
      rcases hd_mod with ⟨q, hq⟩
      by_cases hq_pos : 1 ≤ q
      · have := Int.mul_le_mul hN3 hq_pos (by decide) (by omega); omega
      · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ norm γ2) (by omega : q ≤ 0)
        omega

/-! ### Exact Power-of-2 Extraction for Proposition 4(2) -/

private theorem extract_pow2_nat : ∀ n : Nat, 1 ≤ n →
    ∃ (w q : Nat), n = (2 ^ w) * q ∧ q % 2 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, by simp, hodd⟩
    · have hn2 : 2 ≤ n := by omega
      have hhalf_lt : n / 2 < n := by omega
      have hhalf_ge : 1 ≤ n / 2 := by omega
      obtain ⟨w, q, hq_eq, hq_odd⟩ := ih (n / 2) hhalf_lt hhalf_ge
      refine ⟨w + 1, q, ?_, hq_odd⟩
      have hn_div : n = 2 * (n / 2) := by omega
      rw [hn_div, hq_eq, Nat.pow_succ]
      grind

private theorem pow2_le_lt_pow4 : ∀ k : Nat, 2 ≤ k → k < 2 ^ (2 * k - 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := pow2_le_lt_pow4 (k + 2) (by omega)
    have hexp : 2 * (k + 3) - 2 = (2 * (k + 2) - 2) + 2 := by omega
    rw [hexp, Nat.pow_add 2 (2 * (k + 2) - 2) 2]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4]
    omega

/-- **Proposition 4(2)**: For any odd prime `p ≥ 5` and nonzero `γ₁, γ₂ ∈ Z[ζ₃]` with
    `¬(2 ∣ₑ γ₁)` and `¬(2 ∣ₑ γ₂)`, `γ₂^p - γ₁^p = 2` implies `γ₂ = 1 ∧ γ₁ = -1`. -/
theorem prop4_same_odd_prime_diff_two_odd {p : Nat} {γ1 γ2 : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0)
    (hodd2 : ¬(ofInt 2 ∣ₑ γ2))
    (heq : γ2 ^ p - γ1 ^ p = ofInt 2) :
    γ2 = 1 ∧ γ1 = -1 := by
  have ⟨hn_eq, hγ1_eq, htrace⟩ := prop4_chord_bisector_reduction hp h5 (.inr rfl) hγ1 hγ2 heq
  have ⟨hp_odd, hp_not3⟩ := prime_ge_five_odd_and_not3 hp h5
  by_cases hu2 : IsUnitE γ2
  · -- Check all 6 units γ2 for γ2^p + (conj γ2)^p = 2:
    rw [unit_pow_mod6 hu2 p, ← conj_pow, unit_pow_mod6 hu2 p, conj_pow] at htrace
    have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
    have hγ2_1 : γ2 = 1 := unit_eq_one_of_trace_pow_eq_two hu2 hp6 htrace
    exact ⟨hγ2_1, by rw [hγ1_eq, hγ2_1]; decide⟩
  · exfalso
    let γ := γ2
    let N := norm γ
    have hN3 : 3 ≤ N := norm_ge_three_of_nonunit hγ2 hu2
    -- Show N is odd because ¬(2 ∣ₑ γ):
    have hN_odd : N % 2 = 1 := by
      dsimp [N, norm]
      rw [two_dvd_iff] at hodd2
      have har : γ.re % 2 = 0 ∨ γ.re % 2 = 1 := by omega
      have hai : γ.im % 2 = 0 ∨ γ.im % 2 = 1 := by omega
      have hmod : (γ.re * γ.re - γ.re * γ.im + γ.im * γ.im) % 2 =
          ((γ.re % 2) * (γ.re % 2) - (γ.re % 2) * (γ.im % 2) + (γ.im % 2) * (γ.im % 2)) % 2 := by
        rw [Int.add_emod, Int.sub_emod, Int.mul_emod γ.re, Int.mul_emod γ.re γ.im,
            Int.mul_emod γ.im, ← Int.sub_emod, ← Int.add_emod]
      rcases har with hr | hr <;> rcases hai with hi | hi
      · exfalso; exact hodd2 ⟨hr, hi⟩
      · rw [hmod, hr, hi]; decide
      · rw [hmod, hr, hi]; decide
      · rw [hmod, hr, hi]; decide
    let t := traceE γ
    let s := tracePowSum γ
    have ⟨hreal, hdvd_t, hmod_N⟩ := trace_pow_sum_props γ
    have hsp2 : tracePowSum γ p = 2 := by
      have := congrArg EInt.re htrace; simpa [tracePowSum] using this
    have ht_dvd_2 : traceE γ ∣ 2 := by
      have hp_decomp : p = 2 * (p / 2) + 1 := by omega
      have hd := hdvd_t (p / 2)
      rwa [← hp_decomp, hsp2] at hd
    have ht_cases : traceE γ = 1 ∨ traceE γ = -1 ∨ traceE γ = 2 ∨ traceE γ = -2 := by
      rcases ht_dvd_2 with ⟨q, hq⟩
      have ht2_le : traceE γ * traceE γ ≤ 4 := by
        have hqq : (traceE γ * q) * (traceE γ * q) = 4 := by rw [← hq]; rfl
        have hq0 : q ≠ 0 := fun h0 => by rw [h0] at hq; omega
        have hq2 : 1 ≤ q * q := by
          by_cases hq_pos : 1 ≤ q
          · exact int_sq_ge_of_ge (by decide) hq_pos
          · exact int_sq_ge_of_le_neg (a := 1) (by decide) (by omega)
        have hprod := Int.mul_le_mul_of_nonneg_left hq2 (int_sq_nonneg (traceE γ))
        have hrew : (traceE γ * traceE γ) * (q * q) = (traceE γ * q) * (traceE γ * q) := by grind
        omega
      by_cases ht3 : 3 ≤ traceE γ
      · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 3) ht3; omega
      · by_cases htm3 : traceE γ ≤ -3
        · have := int_sq_ge_of_le_neg (a := 3) (by decide) htm3; omega
        · have : traceE γ = -2 ∨ traceE γ = -1 ∨ traceE γ = 0 ∨ traceE γ = 1 ∨ traceE γ = 2 := by omega
          rcases this with h | h | h | h | h
          · exact .inr (.inr (.inr h))
          · exact .inr (.inl h)
          · rw [h] at hq; simp at hq
          · exact .inl h
          · exact .inr (.inr (.inl h))
    have ht_def : traceE γ = 2 * γ.re - γ.im := by unfold traceE; simp; omega
    have h4N : 4 * N = traceE γ * traceE γ + 3 * (γ.im * γ.im) := by
      rw [ht_def]; exact four_mul_norm γ
    rcases ht_cases with ht1 | htm1 | ht2 | htm2
    · -- t = 1: N ∣ (2 - 1^p) = 1, contradicting N ≥ 3!
      have hd := hmod_N p (by omega)
      rw [hsp2, ht1, int_one_pow] at hd
      rcases hd with ⟨q, hq⟩
      change 2 - 1 = N * q at hq
      by_cases hqp : 1 ≤ q
      · have := Int.mul_le_mul hN3 hqp (by decide) (by omega); omega
      · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ N) (by omega : q ≤ 0); omega
    · -- t = -1: N ∣ (2 - (-1)^p) = 3 ⇒ N = 3 ⇒ 12 = 1 + 3*b² ⇒ 3*b² = 11, impossible!
      have hd := hmod_N p (by omega)
      have hneg1_odd : (-1 : Int) ^ p = -1 := by
        obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
        exact neg_one_pow_odd_int m
      rw [hsp2, htm1, hneg1_odd] at hd
      rcases hd with ⟨q, hq⟩
      change 2 - (-1) = N * q at hq
      have hN_eq3 : N = 3 := by
        by_cases hq2 : 2 ≤ q
        · have := Int.mul_le_mul hN3 hq2 (by decide) (by omega); omega
        · by_cases hq0 : q ≤ 0
          · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ N) hq0; omega
          · have hq1 : q = 1 := by omega
            rw [hq1] at hq; omega
      rw [hN_eq3, htm1] at h4N
      omega
    · -- t = +2: γ = 1 + 2*m*rho (m ≠ 0), (1 + 2m*rho)^p + (1 - 2m*rho)^p = 2!
      have him_mod4 : γ.im % 4 = 0 := by
        have him_even : γ.im % 2 = 0 := by omega
        obtain ⟨b2, hb2⟩ : ∃ b2 : Int, γ.im = 2 * b2 := ⟨γ.im / 2, by omega⟩
        rw [ht2, hb2] at h4N
        have h4b2 : (2 * b2) * (2 * b2) = 4 * (b2 * b2) := by grind
        rw [h4b2] at h4N
        have hNb2 : N = 1 + 3 * (b2 * b2) := by omega
        have hb2_even : b2 % 2 = 0 := by
          by_contra hb2_odd
          have hb1 : b2 % 2 = 1 := by omega
          have hsq_mod : (b2 * b2) % 2 = 1 := by rw [Int.mul_emod, hb1]; decide
          omega
        omega
      let m : Int := γ.im / 4
      have him_4m : γ.im = 4 * m := by dsimp [m]; omega
      have hre_1_2m : γ.re = 1 + 2 * m := by omega
      have hm_nz : m ≠ 0 := by
        intro hm0; rw [ht2, him_4m, hm0] at h4N; omega
      have hγ_form : γ = 1 + ofInt (2 * m) * rho := by
        apply ext <;> simp [rho, hre_1_2m, him_4m] <;> omega
      have hconj_form : conj γ = 1 + (-(ofInt (2 * m) * rho)) := by
        rw [hγ_form, conj_add, conj_mul, conj_ofInt, conj_rho]; apply ext <;> simp <;> grind
      let z := ofInt (2 * m) * rho
      have hz_sq : z ^ (2 : Nat) = ofInt (-12 * m * m) := two_m_rho_sq m
      have hz_even : ∀ k : Nat, z ^ (2 * k) + (-z) ^ (2 * k) =
          ofInt (2 * ((-12 * m * m) ^ k)) := by
        intro k
        rw [neg_pow_even z k, pow_mul z 2 k, hz_sq, ← ofInt_pow]
        apply ext <;> simp <;> omega
      have hz_odd : ∀ k : Nat, z ^ (2 * k + 1) + (-z) ^ (2 * k + 1) = 0 := by
        intro k; rw [neg_pow_odd z k, add_neg_cancel]
      -- Expand (1 + z)^p + (1 + (-z))^p = ofInt 2 using eint_binomial:
      have hbin_sum : sumE (p + 1) (fun j =>
          ofInt (Int.ofNat (binom p j)) * (z ^ j + (-z) ^ j)) = ofInt 2 := by
        have hb1 := eint_binomial 1 z p
        have hb2 := eint_binomial 1 (-z) p
        have hcomb : (1 + z) ^ p + (1 + (-z)) ^ p = ofInt 2 := by
          change γ ^ p + (conj γ) ^ p = ofInt 2 at htrace
          rwa [← hγ_form, ← hconj_form]
        rw [hb1, hb2, ← sumE_add] at hcomb
        have hsimp : sumE (p + 1) (fun j =>
            ofInt (Int.ofNat (binom p j)) * ((1 : EInt) ^ (p - j)) * (z ^ j) +
            ofInt (Int.ofNat (binom p j)) * ((1 : EInt) ^ (p - j)) * ((-z) ^ j)) =
            sumE (p + 1) (fun j => ofInt (Int.ofNat (binom p j)) * (z ^ j + (-z) ^ j)) := by
          have hind : ∀ L : Nat,
              sumE L (fun j =>
                ofInt (Int.ofNat (binom p j)) * ((1 : EInt) ^ (p - j)) * (z ^ j) +
                ofInt (Int.ofNat (binom p j)) * ((1 : EInt) ^ (p - j)) * ((-z) ^ j)) =
              sumE L (fun j => ofInt (Int.ofNat (binom p j)) * (z ^ j + (-z) ^ j)) := by
            intro L; induction L with
            | zero => rfl
            | succ L' ih =>
              rw [sumE_succ, sumE_succ, ih, one_powE, mul_one, left_distrib]
          exact hind (p + 1)
        rwa [← hsimp]
      -- Pair consecutive indices (2k, 2k+1) in sumE (2*K + 2) where p = 2*K + 1 (K ≥ 2):
      obtain ⟨K, rfl⟩ : ∃ K : Nat, p = 2 * K + 1 := ⟨p / 2, by omega⟩
      have hK2 : 2 ≤ K := by omega
      have hpair_sum : ∀ r : Nat,
          sumE (2 * r) (fun j => ofInt (Int.ofNat (binom (2 * K + 1) j)) * (z ^ j + (-z) ^ j)) =
          sumE r (fun k => ofInt (2 * Int.ofNat (binom (2 * K + 1) (2 * k)) * ((-12 * m * m) ^ k))) := by
        intro r; induction r with
        | zero => rfl
        | succ r' ih =>
          have h2r : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
          rw [h2r, sumE_succ, sumE_succ, ih, hz_odd r', mul_zero, add_zero,
              hz_even r', sumE_succ, ← ofInt_mul]
          have : Int.ofNat (binom (2 * K + 1) (2 * r')) * (2 * ((-12 * m * m) ^ r')) =
              2 * Int.ofNat (binom (2 * K + 1) (2 * r')) * ((-12 * m * m) ^ r') := by grind
          rw [this]
      have h2K2 : (2 * K + 1) + 1 = 2 * (K + 1) := by omega
      rw [h2K2, hpair_sum (K + 1), sumE_shift_one K] at hbin_sum
      -- The k = 0 term is ofInt 2! Cancel ofInt 2:
      have hk0_term : ofInt (2 * Int.ofNat (binom (2 * K + 1) 0) * ((-12 * m * m) ^ (0 : Nat))) = ofInt 2 := by
        simp
      change ofInt (2 * Int.ofNat (binom (2 * K + 1) 0) * ((-12 * m * m) ^ (0 : Nat))) +
          sumE K (fun j => ofInt (2 * Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * ((-12 * m * m) ^ (j + 1)))) =
          ofInt 2 at hbin_sum
      rw [hk0_term] at hbin_sum
      have htail_zero : (sumE K (fun j =>
          ofInt (2 * Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * ((-12 * m * m) ^ (j + 1))))).re = 0 := by
        have := congrArg EInt.re hbin_sum
        rw [add_re, ofInt_re] at this
        omega
      -- Extract k = 0 (which is index 2*(0+1) = 2, i.e. T_1):
      obtain ⟨K1, rfl⟩ : ∃ K1 : Nat, K = K1 + 1 := ⟨K - 1, by omega⟩
      rw [sumE_shift_one K1] at htail_zero
      -- Factor out 2 * (-12 * m * m) ≠ 0!
      let A := -12 * m * m
      have hA_nz : 2 * A ≠ 0 := by
        dsimp [A]
        have hm2_pos : 1 ≤ m * m := by
          by_cases hmp : 1 ≤ m
          · exact int_sq_ge_of_ge (by decide) hmp
          · exact int_sq_ge_of_le_neg (a := 1) (by decide) (by omega)
        have hAssoc : -12 * m * m = -12 * (m * m) := by grind
        rw [hAssoc]; omega
      -- Write 2^w * q0 = binom (2*K1 + 3) 2 with q0 odd:
      have hb2_pos : 1 ≤ binom (2 * (K1 + 1) + 1) 2 := by
        have hsb := succ_mul_binom (2 * K1 + 2) 1
        rw [binom_one_right] at hsb
        have hi : 2 * K1 + 2 + 1 = 2 * (K1 + 1) + 1 := by omega
        have h2eq : (1 + 1 : Nat) = 2 := rfl
        rw [hi, h2eq] at hsb
        have hrhs_ge2 : 2 ≤ (2 * (K1 + 1) + 1) * (2 * K1 + 2) :=
          Nat.mul_le_mul (by omega : 2 ≤ 2 * (K1 + 1) + 1) (by omega : 1 ≤ 2 * K1 + 2)
        omega
      obtain ⟨w, q0, hbw_eq, hq0_odd⟩ := extract_pow2_nat (binom (2 * (K1 + 1) + 1) 2) hb2_pos
      -- Show (2^(w+1) * (2 * |A|)) divides every remaining term j < K1 (where k = j + 2 ≥ 2)!
      have h_rem_dvd : ((2 : Int) ^ (w + 1) * (2 * A)) ∣
          (sumE K1 (fun j =>
            ofInt (2 * Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 2))))).re := by
        apply int_dvd_sumE_re
        intro j hj
        let k := j + 2
        have hk_ge2 : 2 ≤ k := by omega
        rw [ofInt_re]
        have hsuff : ((2 : Int) ^ (w + 1)) ∣
            (Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * k)) * (A ^ (j + 1))) := by
          have hnat_dvd : (2 ^ (w + 1)) ∣ (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2))) := by
            obtain ⟨e, k_odd, hk_eq, hk_odd_mod⟩ := extract_pow2_nat k (by omega)
            have he_lt : e + 1 ≤ 2 * j + 2 := by
              have hk_odd_pos : 1 ≤ k_odd := by omega
              have h2e_le : 2 ^ e ≤ k := by
                rw [hk_eq]; exact Nat.le_mul_of_pos_right (2 ^ e) hk_odd_pos
              have hk_lt := pow2_le_lt_pow4 k hk_ge2
              have h2k2 : 2 * k - 2 = 2 * j + 2 := by omega
              rw [h2k2] at hk_lt
              have h2e_lt : 2 ^ e < 2 ^ (2 * j + 2) := Nat.lt_of_le_of_lt h2e_le hk_lt
              by_contra hge
              have hle_exp : 2 * j + 2 ≤ e := by omega
              have hpow_le : 2 ^ (2 * j + 2) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hle_exp
              omega
            have hid := binom_even_pair_identity (p := 2 * (K1 + 1) + 1) (k := k) (by omega) (by omega)
            rw [hbw_eq] at hid
            obtain ⟨rem2, hrem2⟩ : ∃ rem2, 2 * j + 2 = e + (rem2 + 1) :=
              ⟨(2 * j + 2) - (e + 1), by omega⟩
            have hmul_id : (2 ^ e) * ((k_odd * (2 * k - 1)) * (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2)))) =
                (2 ^ e) * ((2 ^ (w + 1)) * (q0 * binom (2 * (K1 + 1) + 1 - 2) (2 * k - 2) * (2 ^ rem2))) := by
              have h1 : (2 ^ e) * ((k_odd * (2 * k - 1)) * (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2)))) =
                  (k * (2 * k - 1) * binom (2 * (K1 + 1) + 1) (2 * k)) * (2 ^ (2 * j + 2)) := by
                rw [hk_eq]; try grind
              rw [h1, hid, hrem2, Nat.pow_add 2 e (rem2 + 1), Nat.pow_succ 2 rem2, Nat.pow_succ 2 w]
              try grind
            have h2e_pos : 0 < 2 ^ e := Nat.pow_pos (by decide)
            have hcancel := Nat.eq_of_mul_eq_mul_left h2e_pos hmul_id
            have hd_prod : (2 ^ (w + 1)) ∣ (k_odd * (2 * k - 1)) * (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2))) :=
              ⟨q0 * binom (2 * (K1 + 1) + 1 - 2) (2 * k - 2) * (2 ^ rem2), hcancel⟩
            have hodd_prod : (k_odd * (2 * k - 1)) % 2 = 1 := by
              have h2k1 : (2 * k - 1) % 2 = 1 := by omega
              rw [Nat.mul_mod, hk_odd_mod, h2k1]
            have hcop2 : Nat.Coprime 2 (k_odd * (2 * k - 1)) := by
              unfold Nat.Coprime
              have hg2 : Nat.gcd 2 (k_odd * (2 * k - 1)) ∣ 2 := Nat.gcd_dvd_left _ _
              have hgk : Nat.gcd 2 (k_odd * (2 * k - 1)) ∣ (k_odd * (2 * k - 1)) := Nat.gcd_dvd_right _ _
              have hle : Nat.gcd 2 (k_odd * (2 * k - 1)) ≤ 2 := Nat.le_of_dvd (by decide) hg2
              have hpos : 0 < Nat.gcd 2 (k_odd * (2 * k - 1)) := Nat.gcd_pos_of_pos_left _ (by decide)
              by_cases heq2 : Nat.gcd 2 (k_odd * (2 * k - 1)) = 2
              · rw [heq2] at hgk; rcases hgk with ⟨c, hc⟩; omega
              · omega
            exact nat_coprime_dvd_of_dvd_mul (Nat.Coprime.pow_left (w + 1) hcop2) hd_prod
          rcases hnat_dvd with ⟨Q_nat, hQ_nat⟩
          have hA_split : A ^ (j + 1) = Int.ofNat (2 ^ (2 * j + 2)) * ((-3 * m * m) ^ (j + 1)) :=
            pow_neg12_sq_split m j
          rw [hA_split]
          have hcast : Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * k)) *
              (Int.ofNat (2 ^ (2 * j + 2)) * ((-3 * m * m) ^ (j + 1))) =
              Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2))) *
              ((-3 * m * m) ^ (j + 1)) := by
            rw [int_ofNat_mul, ← Int.mul_assoc]
          rw [hcast, hQ_nat]
          have hpow_cast : Int.ofNat ((2 ^ (w + 1)) * Q_nat) =
              ((2 : Int) ^ (w + 1)) * Int.ofNat Q_nat := by
            rw [int_ofNat_mul, int_ofNat_pow]; rfl
          rw [hpow_cast]
          exact ⟨Int.ofNat Q_nat * ((-3 * m * m) ^ (j + 1)), by rw [Int.mul_assoc]⟩
        rcases hsuff with ⟨C_k, hC_k⟩
        refine ⟨C_k, ?_⟩
        have hAk : A ^ (j + 2) = (A ^ (j + 1)) * A := Int.pow_succ A (j + 1)
        have hC_k' : Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 1)) =
            ((2 : Int) ^ (w + 1)) * C_k := hC_k
        rw [hAk]
        have hmul_2A : 2 * Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * ((A ^ (j + 1)) * A) =
            (2 * A) * (Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 1))) := by grind
        rw [hmul_2A, hC_k', ← Int.mul_assoc (2 * A) ((2 : Int) ^ (w + 1)) C_k,
            Int.mul_comm (2 * A) ((2 : Int) ^ (w + 1))]
      rcases h_rem_dvd with ⟨R, hR⟩
      rw [add_re, ofInt_re] at htail_zero
      have h01_pow : A ^ (0 + 1 : Nat) = A := by
        rw [show (0 + 1 : Nat) = 1 from rfl, Int.pow_succ, Int.pow_zero, Int.one_mul]
      change 2 * Int.ofNat (binom (2 * (K1 + 1) + 1) 2) * (A ^ (0 + 1 : Nat)) +
          (sumE K1 (fun j =>
            ofInt (2 * Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 2))))).re = 0 at htail_zero
      rw [h01_pow, hR, hbw_eq] at htail_zero
      have hcancel_2A : (2 * A) * (Int.ofNat ((2 ^ w) * q0) + ((2 : Int) ^ (w + 1)) * R) = 0 := by
        have hlin_rw : (2 * A) * (Int.ofNat ((2 ^ w) * q0) + ((2 : Int) ^ (w + 1)) * R) =
            2 * Int.ofNat ((2 ^ w) * q0) * A + ((2 : Int) ^ (w + 1) * (2 * A)) * R := by grind
        rw [hlin_rw, htail_zero]
      rcases Int.mul_eq_zero.mp hcancel_2A with hbad | h2w
      · exact hA_nz hbad
      · have h2w_pos : (0 : Int) < (2 : Int) ^ w := int_pow_pos (by decide) w
        have hrew : Int.ofNat ((2 ^ w) * q0) + ((2 : Int) ^ (w + 1)) * R =
            ((2 : Int) ^ w) * (Int.ofNat q0 + 2 * R) := by
          rw [int_ofNat_mul, int_ofNat_pow, Int.pow_succ]
          change ((2 : Int) ^ w) * Int.ofNat q0 + (((2 : Int) ^ w) * 2) * R =
              ((2 : Int) ^ w) * (Int.ofNat q0 + 2 * R)
          grind
        rw [hrew] at h2w
        rcases Int.mul_eq_zero.mp h2w with hbad2 | hq0_even
        · omega
        · simp at hq0_even; omega
    · -- t = -2: γ = -1 + 2*m*rho (m ≠ 0), (-1 + 2m*rho)^p + (-1 - 2m*rho)^p = 2 ⇒ 4 ∣ -2, impossible!
      have him_mod4 : γ.im % 4 = 0 := by
        have him_even : γ.im % 2 = 0 := by omega
        obtain ⟨b2, hb2⟩ : ∃ b2 : Int, γ.im = 2 * b2 := ⟨γ.im / 2, by omega⟩
        rw [htm2, hb2] at h4N
        have hNb2 : N = 1 + 3 * (b2 * b2) := by grind
        have hb2_even : b2 % 2 = 0 := by
          by_contra hb2_odd
          have hb1 : b2 % 2 = 1 := by omega
          have hsq_mod : (b2 * b2) % 2 = 1 := by rw [Int.mul_emod, hb1]; decide
          omega
        omega
      let m : Int := γ.im / 4
      have him_4m : γ.im = 4 * m := by dsimp [m]; omega
      have hre_m1_2m : γ.re = -1 + 2 * m := by omega
      have hγ_form : γ = (-1) + ofInt (2 * m) * rho := by
        apply ext <;> simp [rho, hre_m1_2m, him_4m] <;> omega
      -- Look modulo 4 in EInt! Notice ofInt (2*m) * rho = 2 * (ofInt m * rho),
      -- so γ = -1 + 2 * τ and conj γ = -1 - 2 * τ (τ = ofInt m * rho)!
      -- Wait: even simpler! Expand ((-1) + z)^p + ((-1) + (-z))^p = ofInt 2 mod 8!
      -- Let z = ofInt (2*m) * rho; then z^2 = ofInt (-12 * m * m) = ofInt 4 * ofInt (-3 * m * m)!
      -- Since (-1)^p = -1 (p odd) and 4 ∣ z^2, (-1 + z)^p + (-1 - z)^p = -2 + 2 * (... * z^2) ≡ -2 (mod 8)!
      -- Let's check (-1 + 2*τ) mod 4 directly, OR use the exact same binomial pairing!
      let z := ofInt (2 * m) * rho
      have hconj_form : conj γ = (-1) + (-z) := by
        dsimp [z]; rw [hγ_form, conj_add, conj_neg, conj_mul, conj_ofInt, conj_rho]
        apply ext <;> simp <;> grind
      have hz_sq : z ^ (2 : Nat) = ofInt (-12 * m * m) := two_m_rho_sq m
      have hz_even : ∀ k : Nat, z ^ (2 * k) + (-z) ^ (2 * k) =
          ofInt (2 * ((-12 * m * m) ^ k)) := by
        intro k
        rw [neg_pow_even z k, pow_mul z 2 k, hz_sq, ← ofInt_pow]
        apply ext <;> simp <;> omega
      have hz_odd : ∀ k : Nat, z ^ (2 * k + 1) + (-z) ^ (2 * k + 1) = 0 := by
        intro k; rw [neg_pow_odd z k, add_neg_cancel]
      have hm1_odd : ∀ k : Nat, (-1 : EInt) ^ (2 * k + 1) = -1 := by
        intro k; rw [neg_pow_odd 1 k, one_powE]
      obtain ⟨K, rfl⟩ : ∃ K : Nat, p = 2 * K + 1 := ⟨p / 2, by omega⟩
      have hbin_sum : sumE (2 * K + 2) (fun j =>
          ofInt (Int.ofNat (binom (2 * K + 1) j)) * ((-1 : EInt) ^ ((2 * K + 1) - j)) * (z ^ j + (-z) ^ j)) =
          ofInt 2 := by
        have hb1 := eint_binomial (-1) z (2 * K + 1)
        have hb2 := eint_binomial (-1) (-z) (2 * K + 1)
        have hcomb : ((-1) + z) ^ (2 * K + 1) + ((-1) + (-z)) ^ (2 * K + 1) = ofInt 2 := by
          change γ ^ (2 * K + 1) + (conj γ) ^ (2 * K + 1) = ofInt 2 at htrace
          rwa [← hγ_form, ← hconj_form]
        rw [hb1, hb2, ← sumE_add] at hcomb
        have hind : ∀ L : Nat,
            sumE L (fun j =>
              ofInt (Int.ofNat (binom (2 * K + 1) j)) * ((-1 : EInt) ^ ((2 * K + 1) - j)) * (z ^ j) +
              ofInt (Int.ofNat (binom (2 * K + 1) j)) * ((-1 : EInt) ^ ((2 * K + 1) - j)) * ((-z) ^ j)) =
            sumE L (fun j =>
              ofInt (Int.ofNat (binom (2 * K + 1) j)) * ((-1 : EInt) ^ ((2 * K + 1) - j)) * (z ^ j + (-z) ^ j)) := by
          intro L; induction L with
          | zero => rfl
          | succ L' ih => rw [sumE_succ, sumE_succ, ih, left_distrib]
        rwa [← hind (2 * K + 2)]
      have hpair_neg : ∀ r : Nat, r ≤ K + 1 →
          sumE (2 * r) (fun j =>
            ofInt (Int.ofNat (binom (2 * K + 1) j)) * ((-1 : EInt) ^ ((2 * K + 1) - j)) * (z ^ j + (-z) ^ j)) =
          sumE r (fun k => ofInt (-2 * Int.ofNat (binom (2 * K + 1) (2 * k)) * ((-12 * m * m) ^ k))) := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r' ih =>
          intro hr
          have h2r : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
          rw [h2r, sumE_succ, sumE_succ, ih (by omega), hz_odd r', mul_zero, add_zero, hz_even r', sumE_succ]
          have hodd_rem : (2 * K + 1) - 2 * r' = 2 * (K - r') + 1 := by omega
          rw [hodd_rem, hm1_odd (K - r')]
          apply ext <;> simp <;> grind
      have h2K2 : 2 * K + 2 = 2 * (K + 1) := by omega
      rw [h2K2, hpair_neg (K + 1) (Nat.le_refl _), sumE_shift_one K] at hbin_sum
      -- k = 0 term is ofInt (-2)! Every k + 1 term has .re divisible by 8 (since 2 * 12 = 24 is divisible by 8)!
      have h8_dvd : (8 : Int) ∣ (sumE K (fun j =>
          ofInt (-2 * Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * ((-12 * m * m) ^ (j + 1))))).re := by
        apply int_dvd_sumE_re
        intro k _
        rw [ofInt_re, Int.pow_succ (-12 * m * m) k]
        exact ⟨3 * Int.ofNat (binom (2 * K + 1) (2 * (k + 1))) * ((-12 * m * m) ^ k) * (m * m),
          neg2_binom_factor _ _ m⟩
      rcases h8_dvd with ⟨Q8, hQ8⟩
      have hre := congrArg EInt.re hbin_sum
      rw [add_re, ofInt_re, ofInt_re, binom_zero_right] at hre
      have hk0_val : (-2 : Int) * Int.ofNat 1 * ((-12 * m * m) ^ (0 : Nat)) = -2 := by simp
      change (-2 : Int) * Int.ofNat 1 * ((-12 * m * m) ^ (0 : Nat)) +
          (sumE K (fun j =>
            ofInt (-2 * Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * ((-12 * m * m) ^ (j + 1))))).re = 2 at hre
      rw [hk0_val, hQ8] at hre
      omega

/-! ## Section 4: Proposition 5 — Mixed Exponents `{3, p}` (`p ≥ 5` Odd Prime) -/

/-- Equilateral circumcenter uniqueness in `Z[ζ₃]`:
    if `N(ξ - 1) = N(ξ - ω) = N(ξ - ω²)`, then `ξ = 0`. -/
theorem circumcenter_zero_of_equidistant {ξ : EInt}
    (h01 : norm (ξ - 1) = norm (ξ - omega))
    (h12 : norm (ξ - omega) = norm (ξ - omega2)) :
    ξ = 0 := by
  unfold norm at h01 h12
  simp [omega, omega2] at h01 h12
  apply ext <;> simp <;> grind

/-- Every unit `u ∈ E^×` is a `p`-th power `u = v^p` when `p % 2 = 1` and `p % 3 ≠ 0`. -/
theorem unit_is_pth_power {u : EInt} {p : Nat}
    (hu : IsUnitE u) (hp_odd : p % 2 = 1) (hp_not3 : p % 3 ≠ 0) :
    ∃ v : EInt, IsUnitE v ∧ u = v ^ p := by
  -- Take v = u^p (since p % 6 ∈ {1, 5}, p * p % 6 = 1, so (u^p)^p = u^(p^2 % 6) = u^1 = u!!)!
  refine ⟨u ^ p, isUnitE_pow hu p, ?_⟩
  rw [← pow_mul, unit_pow_mod6 hu (p * p)]
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hpp6 : (p * p) % 6 = 1 := by
    rw [Nat.mul_mod]
    rcases hp6 with h | h <;> rw [h] <;> decide
  rw [hpp6, pow_one]

/-- Boundary check in Case A of Proposition 5: if `norm x > 1`, `IsUnitE (x - 1)`,
    and `3 ≤ r`, then `norm (x³ - 1) ≤ 49 < 243 ≤ r^p` for `p ≥ 5`. -/
theorem prop5_unit_shift_norm_not_fifth_pow {x : EInt} {r : Int} {p : Nat}
    (hnx : 1 < norm x) (hu : IsUnitE (x - 1)) (hr3 : 3 ≤ r) (h5 : 5 ≤ p) :
    norm (x ^ (3 : Nat) - 1) ≠ r ^ p := by
  let v := x - 1
  have hx_v : x = 1 + v := by dsimp [v]; apply ext <;> simp <;> omega
  have hv : IsUnitE v := hu
  have hnorm_le_49 : norm (x ^ (3 : Nat) - 1) ≤ 49 := by
    rcases unit_cases hv with h | h | h | h | h | h <;>
      (rw [hx_v, h] at hnx ⊢; (try exact absurd hnx (by decide)); (try decide))
  intro heq
  obtain ⟨d, rfl⟩ : ∃ d, p = 5 + d := ⟨p - 5, by omega⟩
  rw [int_pow_add] at heq
  have h1 : (3 : Int) ^ (5 : Nat) ≤ r ^ (5 : Nat) := int_pow_ge_of_ge (by decide) hr3 5
  have h2 : 1 ≤ r ^ d := int_pow_ge_one (by omega) d
  have h35 : (3 : Int) ^ (5 : Nat) = 243 := by decide
  rw [h35] at h1
  have := Int.mul_le_mul h1 h2 (by decide) (by omega)
  omega

private theorem cube_sub_one_factors (ξ : EInt) :
    (ξ - 1) * (omega * (ξ - omega)) * (omega2 * (ξ - omega2)) = ξ ^ (3 : Nat) - 1 := by
  dsimp [omega, omega2]; apply ext <;> simp <;> grind

private theorem cube_sub_one_raw_factors (ξt : EInt) :
    (ξt - 1) * (ξt - omega) * (ξt - omega2) = ξt ^ (3 : Nat) - 1 := by
  dsimp [omega, omega2]; apply ext <;> simp <;> grind

private theorem rho_cube_reorder (G0 G1 G2 : EInt) :
    G1 * G2 * ((rho ^ (3 : Nat)) * G0) = (rho * G0) * (rho * G1) * (rho * G2) := by
  apply ext <;> simp <;> grind

private theorem sign_cube_mul {ε : Int} (hε : IsSign ε) (α : EInt) :
    (ofInt ε * α) ^ (3 : Nat) = ofInt ε * (α ^ (3 : Nat)) := by
  rcases hε with rfl | rfl <;> (apply ext <;> simp <;> grind)

private theorem norm_omega_mul (z : EInt) : norm (omega * z) = norm z := by
  rw [norm_mul]; have h : norm omega = 1 := rfl; rw [h, Int.one_mul]

private theorem norm_omega2_mul (z : EInt) : norm (omega2 * z) = norm z := by
  rw [norm_mul]; have h : norm omega2 = 1 := rfl; rw [h, Int.one_mul]

private theorem omega_mul_cube (z : EInt) : (omega * z) ^ (3 : Nat) = z ^ (3 : Nat) := by
  rw [mul_pow]; have h : omega ^ (3 : Nat) = 1 := rfl; rw [h, one_mul]

private theorem omega2_mul_cube (z : EInt) : (omega2 * z) ^ (3 : Nat) = z ^ (3 : Nat) := by
  rw [mul_pow]; have h : omega2 ^ (3 : Nat) = 1 := rfl; rw [h, one_mul]

private theorem eq_one_add_of_sub_one_eq {a b : EInt} (h : a - 1 = b) : a = 1 + b := by
  apply ext
  · have := congrArg EInt.re h; simp at this ⊢; omega
  · have := congrArg EInt.im h; simp at this ⊢; omega

private theorem prop5_lin01_id (ξ : EInt) :
    omega * (ξ - 1) - omega * (ξ - omega) = -rho := by
  dsimp [omega, rho]; apply ext <;> simp <;> grind

private theorem prop5_lin02_id (ξ : EInt) :
    omega2 * (ξ - 1) - omega2 * (ξ - omega2) = rho := by
  dsimp [omega2, rho]; apply ext <;> simp <;> grind

private theorem prop5_lin12_id (ξ : EInt) :
    omega * (omega * (ξ - omega)) - omega2 * (ξ - omega2) = -(omega2 * rho) := by
  dsimp [omega, omega2, rho]; apply ext <;> simp <;> grind

private theorem prop5_F_sum_zero (ξ : EInt) :
    (ξ - 1) + omega * (ξ - omega) + omega2 * (ξ - omega2) = 0 := by
  dsimp [omega, omega2]; apply ext <;> simp <;> grind

private theorem prop5_omega2_xi_sub_one (ξ : EInt) :
    omega2 * ξ - 1 = omega * (omega * (ξ - omega)) := by
  dsimp [omega, omega2]; apply ext <;> simp <;> grind

private theorem prop5_omega_xi_sub_one (ξ : EInt) :
    omega * ξ - 1 = omega2 * (omega2 * (ξ - omega2)) := by
  dsimp [omega, omega2]; apply ext <;> simp <;> grind

private theorem prop5_rho_pow_prod (e0 e1 e2 : Nat) (c0 c1 c2 : EInt) :
    ((rho ^ e0) * c0) * ((rho ^ e1) * c1) * ((rho ^ e2) * c2) =
      (rho ^ (e0 + e1 + e2)) * (c0 * c1 * c2) := by
  rw [pow_add, pow_add]; apply ext <;> simp <;> grind

private theorem prop5_rho2_split (m : Nat) (c : EInt) :
    (rho ^ (2 + m)) * c = (rho ^ (2 : Nat)) * ((rho ^ m) * c) := by
  rw [pow_add, mul_assoc]

private theorem prop5_G2_id (q0 : EInt) :
    (1 + (rho ^ (2 : Nat)) * q0) - omega2 = rho * (-omega + rho * q0) := by
  dsimp [rho, omega, omega2]; apply ext <;> simp <;> grind

private theorem prop5_G1_id (q0 : EInt) :
    (1 + (rho ^ (2 : Nat)) * q0) - omega = rho * (omega2 + rho * q0) := by
  dsimp [rho, omega, omega2]; apply ext <;> simp <;> grind

private theorem prop5_G0_id (q0 : EInt) :
    (1 + (rho ^ (2 : Nat)) * q0) - 1 = rho * (rho * q0) := by
  dsimp [rho]; apply ext <;> simp <;> grind

private theorem prop5_cop10_id (q0 : EInt) :
    omega * (omega2 + rho * q0) + (-omega) * (rho * q0) = 1 := by
  dsimp [rho, omega, omega2]; apply ext <;> simp <;> grind

private theorem prop5_cop20_id (q0 : EInt) :
    (-omega2) * (-omega + rho * q0) + omega2 * (rho * q0) = 1 := by
  dsimp [rho, omega, omega2]; apply ext <;> simp <;> grind

private theorem isCoprimeE_rho_of_not_dvd {x : EInt} (hx : ¬(rho ∣ₑ x)) :
    IsCoprimeE x rho := by
  rw [isCoprimeE_iff_no_common_nonunit]
  intro d hdx hdr
  by_cases hdu : IsUnitE d
  · exact hdu
  · exfalso
    have hd0 : d ≠ 0 := fun h0 => by
      rcases hdr with ⟨c, hc⟩; rw [h0, zero_mul] at hc; revert hc; decide
    obtain ⟨q, hq, c_d, rfl⟩ := exists_primeE_dvd hd0 hdu
    rcases hdr with ⟨c_r, hcr⟩
    rw [mul_assoc] at hcr
    have hn3 : 3 = norm q * norm (c_d * c_r) := by
      have := congrArg norm hcr; rw [norm_rho, norm_mul] at this; exact this
    have hnq3 : 3 ≤ norm q := norm_ge_three_of_nonunit hq.1 hq.2.1
    have hcr_nz : c_d * c_r ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hcr; revert hcr; decide
    have hnc_pos : 1 ≤ norm (c_d * c_r) := norm_pos hcr_nz
    have hnc1 : norm (c_d * c_r) = 1 := by
      by_cases h2 : 2 ≤ norm (c_d * c_r)
      · have := Int.mul_le_mul hnq3 h2 (by decide) (by omega); omega
      · omega
    rcases (isUnitE_iff_norm_eq_one _).mpr hnc1 with ⟨winv, hwinv⟩
    have hrho_dvd_q : rho ∣ₑ q := ⟨winv, by
      rw [hcr, mul_assoc, hwinv, mul_one]⟩
    exact hx (dvdE_trans hrho_dvd_q (dvdE_trans ⟨c_d, rfl⟩ hdx))

/-- **Proposition 5**: For any odd prime `p ≥ 5` and signs `ε, δ ∈ {+1, -1}`,
    `ε α³ + δ β^p = 1` has NO nonzero solutions in `Z[ζ₃]`. -/
theorem prop5_no_mixed_3_p {p : Nat} {ε δ : Int} {α β : EInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 := by
  intro heq
  have ⟨hp_odd, hp_not3⟩ := prime_ge_five_odd_and_not3 hp h5
  -- First rule out unit solutions by Lemma 1 (since 3 % 3 = 0!):
  by_cases huα : IsUnitE α
  · have ⟨_, hcond⟩ := lemma1_unit_isolation (by decide : 2 ≤ 3) (by omega : 2 ≤ p) hε hδ hα hβ heq
    have ht : ofInt ε * (α ^ (3 : Nat)) = -omega ∨ ofInt ε * (α ^ (3 : Nat)) = -omega2 := by
      rcases hcond huα with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact .inl h1
      · exact .inr h1
    have hnec := unit_power_eq_neg_omega_necessary hε huα ht
    exact hnec.1 rfl
  · have huβ : ¬IsUnitE β := fun hb =>
      huα ((lemma1_unit_isolation (by decide) (by omega) hε hδ hα hβ heq).1.mpr hb)
    -- Non-unit case: norm α ≥ 3, norm β ≥ 3!
    let ξ := ofInt ε * α
    let η := ofInt (-δ) * β
    have hξ_norm : norm ξ = norm α := by
      dsimp [ξ]; rw [norm_mul, norm_ofInt]; rcases hε with rfl | rfl <;> simp
    have hη_norm : norm η = norm β := by
      dsimp [η]; rw [norm_mul, norm_ofInt]; rcases hδ with rfl | rfl <;> simp
    have hξ_gt1 : 3 ≤ norm ξ := by rw [hξ_norm]; exact norm_ge_three_of_nonunit hα huα
    have hη_gt1 : 3 ≤ norm η := by rw [hη_norm]; exact norm_ge_three_of_nonunit hβ huβ
    have hξ3_m1 : ξ ^ (3 : Nat) - 1 = η ^ p := by
      have h1 : ξ ^ (3 : Nat) = ofInt ε * (α ^ (3 : Nat)) := sign_cube_mul hε α
      have h2 : η ^ p = -(ofInt δ * (β ^ p)) := by
        dsimp [η]
        obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
        rcases hδ with rfl | rfl
        · have : ofInt (-1) * β = -β := neg_one_mul β
          have hof1 : ofInt 1 = 1 := rfl
          rw [this, hof1, neg_pow_odd β m, one_mul]
        · have : ofInt (- -1) * β = β := one_mul β
          rw [this, neg_one_mul, neg_neg]
      rw [h1, h2]
      apply ext
      · have := congrArg EInt.re heq; simp at this ⊢; omega
      · have := congrArg EInt.im heq; simp at this ⊢; omega
    let F0 := ξ - 1
    let F1 := omega * (ξ - omega)
    let F2 := omega2 * (ξ - omega2)
    have hF_prod : F0 * F1 * F2 = η ^ p := by
      rw [cube_sub_one_factors ξ, hξ3_m1]
    have hlin01 : omega * F0 - F1 = -rho := prop5_lin01_id ξ
    have hlin02 : omega2 * F0 - F2 = rho := prop5_lin02_id ξ
    have hlin12 : omega * F1 - F2 = -(omega2 * rho) := prop5_lin12_id ξ
    -- Case split on whether ρ ∣ₑ η:
    by_cases hrho_η : rho ∣ₑ η
    · -- Case B: ρ ∣ₑ η ⇒ ρ^p ∣ F0 * F1 * F2 (p ≥ 5)!
      have hη0 : η ≠ 0 := fun h0 => by rw [h0] at hη_gt1; revert hη_gt1; decide
      have hF_nz : F0 ≠ 0 ∧ F1 ≠ 0 ∧ F2 ≠ 0 := by
        have hprod_nz : F0 * F1 * F2 ≠ 0 := by
          rw [hF_prod]; intro h0
          have : (norm η) ^ p = 0 := by rw [← norm_pow, h0]; rfl
          have := int_pow_pos (by omega : 0 < norm η) p; omega
        exact ⟨fun h => hprod_nz (by rw [h, zero_mul, zero_mul]),
               fun h => hprod_nz (by rw [h, mul_zero, zero_mul]),
               fun h => hprod_nz (by rw [h, mul_zero])⟩
      obtain ⟨v_η, η0, hη_fac, hη0_nd⟩ := extract_rho_pow hη0
      have hv_η1 : 1 ≤ v_η := by
        by_contra h0; have hz : v_η = 0 := by omega
        subst hz; rw [pow_zero, one_mul] at hη_fac; rw [hη_fac] at hrho_η; exact hη0_nd hrho_η
      obtain ⟨e0, c0, hF0_eq, hc0⟩ := extract_rho_pow hF_nz.1
      obtain ⟨e1, c1, hF1_eq, hc1⟩ := extract_rho_pow hF_nz.2.1
      obtain ⟨e2, c2, hF2_eq, hc2⟩ := extract_rho_pow hF_nz.2.2
      have hsum_e : e0 + e1 + e2 = p * v_η := by
        have h1 : (rho ^ (e0 + e1 + e2)) * (c0 * c1 * c2) =
            (rho ^ (p * v_η)) * (η0 ^ p) := by
          have hl : F0 * F1 * F2 = (rho ^ (e0 + e1 + e2)) * (c0 * c1 * c2) := by
            rw [hF0_eq, hF1_eq, hF2_eq]; exact prop5_rho_pow_prod e0 e1 e2 c0 c1 c2
          rw [← hl, hF_prod, hη_fac, mul_pow, ← pow_mul, Nat.mul_comm v_η p]
        have hnd1 : ¬(rho ∣ₑ (c0 * c1 * c2)) := by
          intro hd
          rcases primeE_rho.2.2 _ _ hd with h01 | h2
          · rcases primeE_rho.2.2 _ _ h01 with h0 | h1
            · exact hc0 h0
            · exact hc1 h1
          · exact hc2 h2
        have hnd2 : ¬(rho ∣ₑ (η0 ^ p)) := fun hd => hη0_nd (primeE_dvd_pow primeE_rho p hd)
        exact rho_adic_unique _ _ hnd1 hnd2 h1
      have h5_tot : 5 ≤ e0 + e1 + e2 := by
        have := Nat.mul_le_mul h5 hv_η1; omega
      have hex_rot : ∃ ξt : EInt,
          norm ξt = norm ξ ∧ ξt ^ (3 : Nat) - 1 = η ^ p ∧ ((rho ^ (2 : Nat)) ∣ₑ (ξt - 1)) := by
        have hge2 : 2 ≤ e0 ∨ 2 ≤ e1 ∨ 2 ≤ e2 := by omega
        rcases hge2 with he0 | he1 | he2
        · obtain ⟨m, rfl⟩ : ∃ m, e0 = 2 + m := ⟨e0 - 2, by omega⟩
          refine ⟨ξ, rfl, hξ3_m1, ⟨(rho ^ m) * c0, ?_⟩⟩
          have hF0u : ξ - 1 = (rho ^ (2 + m)) * c0 := hF0_eq
          rw [hF0u]; exact prop5_rho2_split m c0
        · obtain ⟨m, rfl⟩ : ∃ m, e1 = 2 + m := ⟨e1 - 2, by omega⟩
          refine ⟨omega2 * ξ, norm_omega2_mul ξ, by rw [omega2_mul_cube, hξ3_m1], ?_⟩
          refine ⟨omega * ((rho ^ m) * c1), ?_⟩
          rw [prop5_omega2_xi_sub_one ξ]
          change omega * F1 = (rho ^ (2 : Nat)) * (omega * ((rho ^ m) * c1))
          rw [hF1_eq, prop5_rho2_split m c1, ← mul_assoc, mul_comm omega (rho ^ (2 : Nat)), mul_assoc]
        · obtain ⟨m, rfl⟩ : ∃ m, e2 = 2 + m := ⟨e2 - 2, by omega⟩
          refine ⟨omega * ξ, norm_omega_mul ξ, by rw [omega_mul_cube, hξ3_m1], ?_⟩
          refine ⟨omega2 * ((rho ^ m) * c2), ?_⟩
          rw [prop5_omega_xi_sub_one ξ]
          change omega2 * F2 = (rho ^ (2 : Nat)) * (omega2 * ((rho ^ m) * c2))
          rw [hF2_eq, prop5_rho2_split m c2, ← mul_assoc, mul_comm omega2 (rho ^ (2 : Nat)), mul_assoc]
      obtain ⟨ξt, hξt_norm, hξt_eq, q0, hξt_m1⟩ := hex_rot
      have hξt_sub : ξt = 1 + (rho ^ (2 : Nat)) * q0 := eq_one_add_of_sub_one_eq hξt_m1
      let G2 := -omega + rho * q0
      let G1 := omega2 + rho * q0
      let G0 := rho * q0
      have hG2_eq : ξt - omega2 = rho * G2 := by rw [hξt_sub]; exact prop5_G2_id q0
      have hG1_eq : ξt - omega = rho * G1 := by rw [hξt_sub]; exact prop5_G1_id q0
      have hG0_eq : ξt - 1 = rho * G0 := by rw [hξt_sub]; exact prop5_G0_id q0
      have hG_diff : G2 - G1 = 1 := by
        dsimp [G2, G1, rho, omega, omega2]; apply ext <;> simp <;> omega
      have hG1_nd : ¬(rho ∣ₑ G1) := by
        intro hd
        have hr : rho ∣ₑ omega2 := by
          have := dvdE_sub hd ⟨q0, rfl⟩
          have heq_w : G1 - rho * q0 = omega2 := by dsimp [G1, rho]; apply ext <;> simp <;> omega
          rwa [heq_w] at this
        exact not_rho_dvd_unit ⟨omega, by decide⟩ hr
      have hG2_nd : ¬(rho ∣ₑ G2) := by
        intro hd
        have hr : rho ∣ₑ (-omega) := by
          have := dvdE_sub hd ⟨q0, rfl⟩
          have heq_w : G2 - rho * q0 = -omega := by dsimp [G2, rho]; apply ext <;> simp <;> omega
          rwa [heq_w] at this
        exact not_rho_dvd_unit ⟨-omega2, by decide⟩ hr
      have hcop12 : IsCoprimeE G1 G2 := ⟨-1, 1, by
        have : (-1 : EInt) * G1 + 1 * G2 = G2 - G1 := by apply ext <;> simp <;> omega
        rw [this, hG_diff]⟩
      have hcop10 : IsCoprimeE G1 G0 := ⟨omega, -omega, prop5_cop10_id q0⟩
      have hcop20 : IsCoprimeE G2 G0 := ⟨-omega2, omega2, prop5_cop20_id q0⟩
      have hcop_G1_rho : IsCoprimeE G1 rho := isCoprimeE_rho_of_not_dvd hG1_nd
      have hcop_G2_rho : IsCoprimeE G2 rho := isCoprimeE_rho_of_not_dvd hG2_nd
      let G0_full := (rho ^ (3 : Nat)) * G0
      have hcop1_full : IsCoprimeE G1 G0_full :=
        isCoprimeE_mul_right (isCoprimeE_pow_right hcop_G1_rho 3) hcop10
      have hcop2_full : IsCoprimeE G2 G0_full :=
        isCoprimeE_mul_right (isCoprimeE_pow_right hcop_G2_rho 3) hcop20
      have hfull_prod : G1 * G2 * G0_full = (1 : EInt) * (η ^ p) := by
        change G1 * G2 * ((rho ^ (3 : Nat)) * G0) = (1 : EInt) * (η ^ p)
        rw [rho_cube_reorder G0 G1 G2, ← hG0_eq, ← hG1_eq, ← hG2_eq,
            cube_sub_one_raw_factors ξt, hξt_eq, one_mul]
      obtain ⟨u1, a1, u2, b1, _, _, hu1, hu2, _, hG1_pow, hG2_pow, _⟩ :=
        coprimeE_mul3_eq_unit_mul_pow (by omega : 1 ≤ p) hcop12 hcop1_full hcop2_full ⟨1, one_mul 1⟩ hfull_prod
      obtain ⟨v1, hv1_u, rfl⟩ := unit_is_pth_power hu1 hp_odd hp_not3
      obtain ⟨v2, hv2_u, rfl⟩ := unit_is_pth_power hu2 hp_odd hp_not3
      rw [← mul_pow] at hG1_pow hG2_pow
      let γ1_b := v1 * a1
      let γ2_b := v2 * b1
      have hγ1_nz : γ1_b ≠ 0 := fun h0 => hG1_nd ⟨0, by
        change G1 = γ1_b ^ p at hG1_pow
        rw [hG1_pow, h0, mul_zero]
        cases p with | zero => omega | succ k => rw [pow_succ, mul_zero]⟩
      have hγ2_nz : γ2_b ≠ 0 := fun h0 => hG2_nd ⟨0, by
        change G2 = γ2_b ^ p at hG2_pow
        rw [hG2_pow, h0, mul_zero]
        cases p with | zero => omega | succ k => rw [pow_succ, mul_zero]⟩
      have hdiff1 : γ2_b ^ p - γ1_b ^ p = 1 := by
        change G1 = γ1_b ^ p at hG1_pow
        change G2 = γ2_b ^ p at hG2_pow
        rw [← hG1_pow, ← hG2_pow, hG_diff]
      have ⟨hu_γ1, hu_γ2⟩ := prop4_same_odd_prime_diff_one hp h5 hγ1_nz hγ2_nz hdiff1
      have hof1 : ofInt 1 = 1 := rfl
      have hsum_b : (ofInt 1) * (γ2_b ^ p) + (ofInt (-1)) * (γ1_b ^ p) = 1 := by
        rw [hof1, one_mul, neg_one_mul, ← sub_eq_add_neg, hdiff1]
      have ⟨_, hcases_b⟩ := lemma1_unit_isolation (by omega) (by omega) (.inl rfl) (.inr rfl) hγ2_nz hγ1_nz hsum_b
      have hξt_G2 : ξt = omega2 + rho * G2 := by
        apply ext
        · have := congrArg EInt.re hG2_eq; simp at this ⊢; omega
        · have := congrArg EInt.im hG2_eq; simp at this ⊢; omega
      rcases hcases_b hu_γ2 with ⟨hG2_val, _⟩ | ⟨hG2_val, _⟩
      · rw [hof1, one_mul] at hG2_val
        have hξt_1 : ξt = 1 := by
          rw [hξt_G2]; change G2 = γ2_b ^ p at hG2_pow; rw [hG2_pow, hG2_val]; decide
        rw [hξt_1] at hξt_norm
        have : norm (1 : EInt) = 1 := rfl
        omega
      · rw [hof1, one_mul] at hG2_val
        have hξt_m2 : ξt = ofInt (-2) := by
          rw [hξt_G2]; change G2 = γ2_b ^ p at hG2_pow; rw [hG2_pow, hG2_val]; decide
        -- Then ξt³ - 1 = (-2)³ - 1 = -9, norm = 81 = 3^4, CANNOT be (norm η)^p for p ≥ 5!
        have hn81 : (norm η) ^ p = 81 := by
          rw [← norm_pow, ← hξt_eq, hξt_m2]; decide
        have hge243 : (243 : Int) ≤ (norm η) ^ p := by
          obtain ⟨d, rfl⟩ : ∃ d, p = 5 + d := ⟨p - 5, by omega⟩
          rw [int_pow_add]
          have h1 := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 3) hη_gt1 5
          have h2 := int_pow_ge_one (by omega : 1 ≤ norm η) d
          have h35 : (3 : Int) ^ (5 : Nat) = 243 := by decide
          rw [h35] at h1
          have := Int.mul_le_mul h1 h2 (by decide) (by omega)
          omega
        omega
    · -- Case A: ¬(ρ ∣ₑ η) ⇒ F0, F1, F2 are pairwise coprime!
      have hF0_nd_rho : ¬(rho ∣ₑ F0) := by
        intro hrho_F0
        have hrho_ηp : rho ∣ₑ (η ^ p) := by
          rw [← hF_prod]; exact dvdE_mul_right F2 (dvdE_mul_right F1 hrho_F0)
        exact hrho_η (primeE_dvd_pow primeE_rho p hrho_ηp)
      have hcop_F0_rho : IsCoprimeE F0 rho := isCoprimeE_rho_of_not_dvd hF0_nd_rho
      have hcommon_unit : ∀ d : EInt, (d ∣ₑ F0) → (d ∣ₑ F1) → IsUnitE d := by
        intro d hd0 hd1
        have hd_rho : d ∣ₑ rho := by
          have hd_neg : d ∣ₑ (-rho) := by
            rw [← hlin01]; exact dvdE_sub (dvdE_mul_left omega hd0) hd1
          have := dvdE_neg hd_neg
          rwa [neg_neg] at this
        exact (isCoprimeE_iff_no_common_nonunit F0 rho).mp hcop_F0_rho d hd0 hd_rho
      have hcop01 : IsCoprimeE F0 F1 := (isCoprimeE_iff_no_common_nonunit F0 F1).mpr hcommon_unit
      have hFSum : F0 + F1 + F2 = 0 := prop5_F_sum_zero ξ
      have hcop02 : IsCoprimeE F0 F2 := by
        rw [isCoprimeE_iff_no_common_nonunit]
        intro d hd0 hd2
        have hd1 : d ∣ₑ F1 := by
          have : F1 = -(F0 + F2) := by
            apply ext
            · have := congrArg EInt.re hFSum; rw [add_re, add_re, zero_re] at this; simp; omega
            · have := congrArg EInt.im hFSum; rw [add_im, add_im, zero_im] at this; simp; omega
          rw [this]; exact dvdE_neg (dvdE_add hd0 hd2)
        exact hcommon_unit d hd0 hd1
      have hcop12 : IsCoprimeE F1 F2 := by
        rw [isCoprimeE_iff_no_common_nonunit]
        intro d hd1 hd2
        have hd0 : d ∣ₑ F0 := by
          have : F0 = -(F1 + F2) := by
            apply ext
            · have := congrArg EInt.re hFSum; rw [add_re, add_re, zero_re] at this; simp; omega
            · have := congrArg EInt.im hFSum; rw [add_im, add_im, zero_im] at this; simp; omega
          rw [this]; exact dvdE_neg (dvdE_add hd1 hd2)
        exact hcommon_unit d hd0 hd1
      obtain ⟨u0, a0, u1, a1, u2, a2, hu0, hu1, hu2, hF0_p, hF1_p, hF2_p⟩ :=
        coprimeE_mul3_eq_unit_mul_pow (by omega : 1 ≤ p) hcop01 hcop02 hcop12 ⟨1, one_mul 1⟩
          (by rw [one_mul]; exact hF_prod)
      obtain ⟨v0, _, rfl⟩ := unit_is_pth_power hu0 hp_odd hp_not3
      obtain ⟨v1, _, rfl⟩ := unit_is_pth_power hu1 hp_odd hp_not3
      obtain ⟨v2, _, rfl⟩ := unit_is_pth_power hu2 hp_odd hp_not3
      rw [← mul_pow] at hF0_p hF1_p hF2_p
      let γ0 := v0 * a0
      let γ1_a := v1 * a1
      let γ2_a := v2 * a2
      have hη0_nz : η ≠ 0 := fun h0 => by rw [h0] at hη_gt1; revert hη_gt1; decide
      have hF_nz : F0 ≠ 0 ∧ F1 ≠ 0 ∧ F2 ≠ 0 := by
        have hprod_nz : F0 * F1 * F2 ≠ 0 := by
          rw [hF_prod]; intro h0
          have : (norm η) ^ p = 0 := by rw [← norm_pow, h0]; rfl
          have := int_pow_pos (by omega : 0 < norm η) p; omega
        exact ⟨fun h => hprod_nz (by rw [h, zero_mul, zero_mul]),
               fun h => hprod_nz (by rw [h, mul_zero, zero_mul]),
               fun h => hprod_nz (by rw [h, mul_zero])⟩
      have hγ0_nu : ¬IsUnitE γ0 := by
        intro hu
        have hu_F0 : IsUnitE F0 := by change F0 = γ0 ^ p at hF0_p; rw [hF0_p]; exact isUnitE_pow hu p
        have hn_eq_η : norm (ξ ^ (3 : Nat) - 1) = (norm η) ^ p := by rw [hξ3_m1, norm_pow]
        exact prop5_unit_shift_norm_not_fifth_pow (by omega : 1 < norm ξ) hu_F0 hη_gt1 h5 hn_eq_η
      have hγ1_nu : ¬IsUnitE γ1_a := by
        intro hu
        have hu_F1 : IsUnitE F1 := by change F1 = γ1_a ^ p at hF1_p; rw [hF1_p]; exact isUnitE_pow hu p
        have hu_shift : IsUnitE (omega2 * ξ - 1) := by
          rw [prop5_omega2_xi_sub_one ξ]; exact isUnitE_mul ⟨omega2, by decide⟩ hu_F1
        have hnorm_rot : norm (omega2 * ξ) = norm ξ := norm_omega2_mul ξ
        have hcube_rot : (omega2 * ξ) ^ (3 : Nat) - 1 = η ^ p := by rw [omega2_mul_cube, hξ3_m1]
        have hn_eq_η : norm ((omega2 * ξ) ^ (3 : Nat) - 1) = (norm η) ^ p := by rw [hcube_rot, norm_pow]
        exact prop5_unit_shift_norm_not_fifth_pow (by omega : 1 < norm (omega2 * ξ)) hu_shift hη_gt1 h5 hn_eq_η
      have hγ2_nu : ¬IsUnitE γ2_a := by
        intro hu
        have hu_F2 : IsUnitE F2 := by change F2 = γ2_a ^ p at hF2_p; rw [hF2_p]; exact isUnitE_pow hu p
        have hu_shift : IsUnitE (omega * ξ - 1) := by
          rw [prop5_omega_xi_sub_one ξ]; exact isUnitE_mul ⟨omega, by decide⟩ hu_F2
        have hnorm_rot : norm (omega * ξ) = norm ξ := norm_omega_mul ξ
        have hcube_rot : (omega * ξ) ^ (3 : Nat) - 1 = η ^ p := by rw [omega_mul_cube, hξ3_m1]
        have hn_eq_η : norm ((omega * ξ) ^ (3 : Nat) - 1) = (norm η) ^ p := by rw [hcube_rot, norm_pow]
        exact prop5_unit_shift_norm_not_fifth_pow (by omega : 1 < norm (omega * ξ)) hu_shift hη_gt1 h5 hn_eq_η
      have hγ0_nz : γ0 ≠ 0 := fun h0 => hF_nz.1 (by change F0 = γ0 ^ p at hF0_p; rw [hF0_p, h0]; cases p with | zero => omega | succ k => rw [pow_succ, mul_zero])
      have hγ1_nz : γ1_a ≠ 0 := fun h0 => hF_nz.2.1 (by change F1 = γ1_a ^ p at hF1_p; rw [hF1_p, h0]; cases p with | zero => omega | succ k => rw [pow_succ, mul_zero])
      have hγ2_nz : γ2_a ≠ 0 := fun h0 => hF_nz.2.2 (by change F2 = γ2_a ^ p at hF2_p; rw [hF2_p, h0]; cases p with | zero => omega | succ k => rw [pow_succ, mul_zero])
      have hN0_ge : 1 ≤ norm γ0 := norm_pos hγ0_nz
      have hN1_ge : 1 ≤ norm γ1_a := norm_pos hγ1_nz
      have hN2_ge : 1 ≤ norm γ2_a := norm_pos hγ2_nz
      have hn01 : norm F0 = norm F1 := by
        have htri := norm_diff_sq_le (omega * F0) F1
        have hnw : norm (omega * F0) = norm F0 := norm_omega_mul F0
        have hndiff : norm (omega * F0 - F1) = 3 := by rw [hlin01]; decide
        rw [hnw, hndiff] at htri
        change F0 = γ0 ^ p at hF0_p
        change F1 = γ1_a ^ p at hF1_p
        rw [hF0_p, hF1_p, norm_pow, norm_pow] at htri ⊢
        have htri6 : ((norm γ0) ^ p - (norm γ1_a) ^ p) * ((norm γ0) ^ p - (norm γ1_a) ^ p) ≤
            8 * ((norm γ0) ^ p + (norm γ1_a) ^ p) := by
          have hp0 := int_pow_pos (by omega : 0 < norm γ0) p
          have hp1 := int_pow_pos (by omega : 0 < norm γ1_a) p
          omega
        have hn0_eq_n1 : norm γ0 = norm γ1_a := by
          by_contra hne
          by_cases hlt : norm γ1_a < norm γ0
          · have := pow_gap_gt_eight_sum hN1_ge hlt h5; omega
          · have hlt2 : norm γ0 < norm γ1_a := by omega
            have hgt := pow_gap_gt_eight_sum hN0_ge hlt2 h5
            have hs1 : ((norm γ1_a) ^ p - (norm γ0) ^ p) * ((norm γ1_a) ^ p - (norm γ0) ^ p) =
                ((norm γ0) ^ p - (norm γ1_a) ^ p) * ((norm γ0) ^ p - (norm γ1_a) ^ p) := by grind
            have hs2 : (norm γ1_a) ^ p + (norm γ0) ^ p = (norm γ0) ^ p + (norm γ1_a) ^ p := by omega
            rw [hs1, hs2] at hgt; omega
        rw [hn0_eq_n1]
      have hn12 : norm F1 = norm F2 := by
        have htri := norm_diff_sq_le (omega * F1) F2
        have hnw : norm (omega * F1) = norm F1 := norm_omega_mul F1
        have hndiff : norm (omega * F1 - F2) = 3 := by rw [hlin12]; decide
        rw [hnw, hndiff] at htri
        change F1 = γ1_a ^ p at hF1_p
        change F2 = γ2_a ^ p at hF2_p
        rw [hF1_p, hF2_p, norm_pow, norm_pow] at htri ⊢
        have htri6 : ((norm γ1_a) ^ p - (norm γ2_a) ^ p) * ((norm γ1_a) ^ p - (norm γ2_a) ^ p) ≤
            8 * ((norm γ1_a) ^ p + (norm γ2_a) ^ p) := by
          have hp1 := int_pow_pos (by omega : 0 < norm γ1_a) p
          have hp2 := int_pow_pos (by omega : 0 < norm γ2_a) p
          omega
        have hn1_eq_n2 : norm γ1_a = norm γ2_a := by
          by_contra hne
          by_cases hlt : norm γ2_a < norm γ1_a
          · have := pow_gap_gt_eight_sum hN2_ge hlt h5; omega
          · have hlt2 : norm γ1_a < norm γ2_a := by omega
            have hgt := pow_gap_gt_eight_sum hN1_ge hlt2 h5
            have hs1 : ((norm γ2_a) ^ p - (norm γ1_a) ^ p) * ((norm γ2_a) ^ p - (norm γ1_a) ^ p) =
                ((norm γ1_a) ^ p - (norm γ2_a) ^ p) * ((norm γ1_a) ^ p - (norm γ2_a) ^ p) := by grind
            have hs2 : (norm γ2_a) ^ p + (norm γ1_a) ^ p = (norm γ1_a) ^ p + (norm γ2_a) ^ p := by omega
            rw [hs1, hs2] at hgt; omega
        rw [hn1_eq_n2]
      have hnF1_eq : norm F1 = norm (ξ - omega) := norm_omega_mul (ξ - omega)
      have hnF2_eq : norm F2 = norm (ξ - omega2) := norm_omega2_mul (ξ - omega2)
      dsimp [F0] at hn01
      rw [hnF1_eq] at hn01 hn12
      rw [hnF2_eq] at hn12
      have hξ_zero : ξ = 0 := circumcenter_zero_of_equidistant hn01 hn12
      rw [hξ_zero] at hξ_gt1
      revert hξ_gt1; decide

end EisensteinCatalan
