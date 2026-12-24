module

/-
  EisensteinCatalan/MainTheorems.lean
  Complete formal statements and proofs of the main results of our paper over `Z[ζ₃]`:
  - Lemma 1 Complete Unit Existence & Characterization (`lemma1_unit_solution_iff`,
    `lemma1_unit_solutions_exist_iff`)
  - Minimal High-Exponent Divisor Reduction (`minimal_high_exponent_divisor`)
  - Valuation & Norm Pinning of `{9, -8}` (`pin_nonunit_eq_nine_ge2`,
    `pin_nonunit_eq_neg_eight_ge3`)
  - **Theorem 1** (`theorem1_signed_eisenstein_catalan`): Complete classification of all
    nonzero solutions `α, β ∈ Z[ζ₃] \ {0}` to `ε α^m + δ β^n = 1` for all `m, n ≥ 3`
    and all sign pairs `ε, δ ∈ {+1, -1}`.
  - **Theorem 2** (`theorem2_part1_signed_2_3`, `theorem2_part2_sq_plus_signed_pow`,
    `theorem2_part3_even_minus_sq`, `theorem2_part4_pow_sub_sq`,
    `theorem2_part5_neg_sq_add_signed_odd_pow`): Complete degree-2 extensions,
    including the full `Z[ζ₁₂]` resolution of `α^m - β² = 1` (`m ≥ 2`).
  - **Corollary 1** (`corollary1_full_from_spec`, `corollary1_full_classical_eisenstein_catalan`):
    Complete classification of the classical Catalan equation `α^m - β^n = 1` over
    `Z[ζ₃] \ {0}` across **ALL** exponents `m, n ≥ 2`.
-/

public import EisensteinCatalan.FiniteExhaustion
public import EisensteinCatalan.Z12BranchA

@[expose] public section

namespace EisensteinCatalan

open EInt IntUFD

/-! ## Section 1: Complete Unit Solution Characterization & Existence (Lemma 1) -/

/-- Predicate characterizing unit solutions `(α, β)` to `ε α^m + δ β^n = 1` in `Z[ζ₃]`. -/
def IsUnitCatalanSol (m n : Nat) (ε δ : Int) (α β : EInt) : Prop :=
  IsUnitE α ∧ IsUnitE β ∧
  ((ofInt ε * (α ^ m) = -omega ∧ ofInt δ * (β ^ n) = -omega2) ∨
   (ofInt ε * (α ^ m) = -omega2 ∧ ofInt δ * (β ^ n) = -omega))

theorem isUnitCatalanSol_gives_eq {m n : Nat} {ε δ : Int} {α β : EInt}
    (h : IsUnitCatalanSol m n ε δ α β) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 := by
  rcases h with ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> rw [h1, h2] <;> decide

/-- For any `m` with `3 ∤ m` and `(2 ∣ m → ε = -1)`, the unit group `E^×` hits both `-ω` and `-ω²`. -/
theorem unit_power_hits_both_cyclotomic {m : Nat} {ε : Int}
    (hε : IsSign ε) (hm3 : m % 3 ≠ 0) (hm2 : m % 2 = 0 → ε = -1) :
    (∃ u : EInt, IsUnitE u ∧ ofInt ε * (u ^ m) = -omega) ∧
    (∃ v : EInt, IsUnitE v ∧ ofInt ε * (v ^ m) = -omega2) := by
  have hm6 : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases hm6 with h6 | h6 | h6 | h6
  · rcases hε with rfl | rfl
    · refine ⟨⟨-omega, ⟨-omega2, by decide⟩, ?_⟩, ⟨-omega2, ⟨-omega, by decide⟩, ?_⟩⟩
      · rw [unit_pow_mod6 ⟨-omega2, by decide⟩ m, h6]; decide
      · rw [unit_pow_mod6 ⟨-omega, by decide⟩ m, h6]; decide
    · refine ⟨⟨omega, ⟨omega2, by decide⟩, ?_⟩, ⟨omega2, ⟨omega, by decide⟩, ?_⟩⟩
      · rw [unit_pow_mod6 ⟨omega2, by decide⟩ m, h6]; decide
      · rw [unit_pow_mod6 ⟨omega, by decide⟩ m, h6]; decide
  · have hε_m1 : ε = -1 := hm2 (by omega)
    subst hε_m1
    refine ⟨⟨omega2, ⟨omega, by decide⟩, ?_⟩, ⟨omega, ⟨omega2, by decide⟩, ?_⟩⟩
    · rw [unit_pow_mod6 ⟨omega, by decide⟩ m, h6]; decide
    · rw [unit_pow_mod6 ⟨omega2, by decide⟩ m, h6]; decide
  · have hε_m1 : ε = -1 := hm2 (by omega)
    subst hε_m1
    refine ⟨⟨omega, ⟨omega2, by decide⟩, ?_⟩, ⟨omega2, ⟨omega, by decide⟩, ?_⟩⟩
    · rw [unit_pow_mod6 ⟨omega2, by decide⟩ m, h6]; decide
    · rw [unit_pow_mod6 ⟨omega, by decide⟩ m, h6]; decide
  · rcases hε with rfl | rfl
    · refine ⟨⟨-omega2, ⟨-omega, by decide⟩, ?_⟩, ⟨-omega, ⟨-omega2, by decide⟩, ?_⟩⟩
      · rw [unit_pow_mod6 ⟨-omega, by decide⟩ m, h6]; decide
      · rw [unit_pow_mod6 ⟨-omega2, by decide⟩ m, h6]; decide
    · refine ⟨⟨omega2, ⟨omega, by decide⟩, ?_⟩, ⟨omega, ⟨omega2, by decide⟩, ?_⟩⟩
      · rw [unit_pow_mod6 ⟨omega, by decide⟩ m, h6]; decide
      · rw [unit_pow_mod6 ⟨omega2, by decide⟩ m, h6]; decide

/-- **Lemma 1 (Complete Unit Existence Equivalence)**:
    For `m, n ≥ 2` and `ε, δ ∈ {+1, -1}`, unit solutions to `ε α^m + δ β^n = 1` exist iff
    `3 ∤ m`, `3 ∤ n`, `(2 ∣ m → ε = -1)`, and `(2 ∣ n → δ = -1)`. -/
theorem lemma1_unit_solutions_exist_iff {m n : Nat} {ε δ : Int}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ) :
    (∃ α β : EInt, IsUnitE α ∧ IsUnitE β ∧ ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) ↔
      (m % 3 ≠ 0 ∧ n % 3 ≠ 0 ∧ (m % 2 = 0 → ε = -1) ∧ (n % 2 = 0 → δ = -1)) := by
  constructor
  · rintro ⟨α, β, huα, huβ, heq⟩
    have hα0 : α ≠ 0 := fun h0 => by
      subst h0; have := (isUnitE_iff_norm_eq_one 0).mp huα; revert this; decide
    have hβ0 : β ≠ 0 := fun h0 => by
      subst h0; have := (isUnitE_iff_norm_eq_one 0).mp huβ; revert this; decide
    have ⟨_, hcases⟩ := lemma1_unit_isolation hm hn hε hδ hα0 hβ0 heq
    rcases hcases huα with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ⟨hm3, hm2⟩ := unit_power_eq_neg_omega_necessary hε huα (.inl ha)
      have ⟨hn3, hn2⟩ := unit_power_eq_neg_omega_necessary hδ huβ (.inr hb)
      exact ⟨hm3, hn3, hm2, hn2⟩
    · have ⟨hm3, hm2⟩ := unit_power_eq_neg_omega_necessary hε huα (.inr ha)
      have ⟨hn3, hn2⟩ := unit_power_eq_neg_omega_necessary hδ huβ (.inl hb)
      exact ⟨hm3, hn3, hm2, hn2⟩
  · rintro ⟨hm3, hn3, hm2, hn2⟩
    obtain ⟨⟨α, huα, ha⟩, _⟩ := unit_power_hits_both_cyclotomic hε hm3 hm2
    obtain ⟨_, ⟨β, huβ, hb⟩⟩ := unit_power_hits_both_cyclotomic hδ hn3 hn2
    exact ⟨α, β, huα, huβ, by rw [ha, hb]; decide⟩

/-! ## Section 2: Minimal-Exponent Divisor Reduction & Non-Unit Power Preservation -/

theorem nonunit_pow_of_nonunit {α : EInt} {k : Nat}
    (hα : α ≠ 0) (huα : ¬IsUnitE α) (hk : 1 ≤ k) :
    α ^ k ≠ 0 ∧ ¬IsUnitE (α ^ k) := by
  have hna3 : 3 ≤ norm α := norm_ge_three_of_nonunit hα huα
  have hpow_ge3 : 3 ≤ (norm α) ^ k := by
    obtain ⟨r, rfl⟩ : ∃ r, k = 1 + r := ⟨k - 1, by omega⟩
    rw [int_pow_add]
    have h1 : (norm α) ^ (1 : Nat) = norm α := by simp [Int.pow_succ]
    rw [h1]
    have hr1 : 1 ≤ (norm α) ^ r := int_pow_ge_one (by omega) r
    have := Int.mul_le_mul hna3 hr1 (by decide) (by omega)
    omega
  refine ⟨?_, ?_⟩
  · intro h0
    have hn0 : (norm α) ^ k = 0 := by rw [← norm_pow, h0]; rfl
    omega
  · intro hu
    have hn1 : (norm α) ^ k = 1 := by rw [← norm_pow]; exact (isUnitE_iff_norm_eq_one _).mp hu
    omega

/-- Every exponent `m ≥ 3` factors as `m = k * m0` (`k ≥ 1`) with `m0 ∈ {3, 4} ∪ {primes ≥ 5}`. -/
theorem minimal_high_exponent_divisor {m : Nat} (hm : 3 ≤ m) :
    ∃ k m0 : Nat, 1 ≤ k ∧ m = k * m0 ∧
      (m0 = 3 ∨ m0 = 4 ∨ (IsNatPrime m0 ∧ 5 ≤ m0)) := by
  by_cases h3 : 3 ∣ m
  · rcases h3 with ⟨k, hkm⟩
    exact ⟨k, 3, by omega, by omega, .inl rfl⟩
  · by_cases h4 : 4 ∣ m
    · rcases h4 with ⟨k, hkm⟩
      exact ⟨k, 4, by omega, by omega, .inr (.inl rfl)⟩
    · -- Neither 3 nor 4 divides m; extract an odd factor q ≥ 3 with 3 ∤ q:
      have hodd_fac : ∃ c q : Nat, 1 ≤ c ∧ m = c * q ∧ 3 ≤ q ∧ q % 2 = 1 ∧ q % 3 ≠ 0 := by
        by_cases hev : m % 2 = 0
        · have hm4_2 : m % 4 = 2 := by
            by_cases hm4_0 : m % 4 = 0
            · exfalso; exact h4 ⟨m / 4, by omega⟩
            · omega
          refine ⟨2, m / 2, by decide, by omega, ?_, by omega, ?_⟩
          · omega
          · intro hq3
            exact h3 ⟨2 * ((m / 2) / 3), by omega⟩
        · refine ⟨1, m, by decide, by omega, hm, by omega, ?_⟩
          intro hm3
          exact h3 ⟨m / 3, by omega⟩
      rcases hodd_fac with ⟨c, q, hc1, hmcq, hq3, hq_odd, hq_not3⟩
      obtain ⟨p, hp, r, hqr⟩ := exists_nat_prime_dvd (by omega : 2 ≤ q)
      have hr1 : 1 ≤ r := by
        by_cases hr0 : r = 0
        · subst hr0; simp at hqr; omega
        · omega
      have hp5 : 5 ≤ p := by
        have hp2 : 2 ≤ p := hp.1
        by_contra hlt5
        have hp_cases : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases hp_cases with rfl | rfl | rfl
        · omega
        · omega
        · rcases hp.2 2 ⟨2, rfl⟩ with h | h <;> omega
      refine ⟨c * r, p, ?_, ?_, .inr (.inr ⟨hp, hp5⟩)⟩
      · have := Nat.mul_le_mul hc1 hr1; omega
      · rw [hmcq, hqr]; grind

/-! ## Section 3: Valuation & Norm Pinning of `{9, -8}` -/

/-- If `¬IsUnitE α`, `2 ≤ m`, `ε ∈ {±1}`, and `ε α^m = 9` in `Z[ζ₃]`,
    then either `(m = 2 ∧ ε = 1 ∧ α ∈ {3, -3})` or `(m = 4 ∧ ε = 1 ∧ α ∈ {ρ, -ρ})`. -/
theorem pin_nonunit_eq_nine_ge2 {m : Nat} {ε : Int} {α : EInt}
    (hm : 2 ≤ m) (hε : IsSign ε) (hα : α ≠ 0) (huα : ¬IsUnitE α)
    (heq9 : ofInt ε * (α ^ m) = ofInt 9) :
    (m = 2 ∧ ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3))) ∨
    (m = 4 ∧ ε = 1 ∧ (α = rho ∨ α = -rho)) := by
  have hna3 : 3 ≤ norm α := norm_ge_three_of_nonunit hα huα
  have hnorm81 : (norm α) ^ m = 81 := by
    have hn := congrArg norm heq9
    rw [norm_mul, (isUnitE_iff_norm_eq_one (ofInt ε)).mp (isUnitE_ofInt_sign hε),
        Int.one_mul, norm_pow] at hn
    exact hn
  have hm_le4 : m ≤ 4 := by
    by_contra hgt4
    obtain ⟨d, rfl⟩ : ∃ d, m = 5 + d := ⟨m - 5, by omega⟩
    rw [int_pow_add] at hnorm81
    have h5 : (3 : Int) ^ (5 : Nat) ≤ (norm α) ^ (5 : Nat) := int_pow_ge_of_ge (by decide) hna3 5
    have hd : 1 ≤ (norm α) ^ d := int_pow_ge_one (by omega) d
    have h243 : (3 : Int) ^ (5 : Nat) = 243 := by decide
    rw [h243] at h5
    have := Int.mul_le_mul h5 hd (by decide) (by omega)
    omega
  have hm_ne3 : m ≠ 3 := by
    intro hm3
    subst hm3
    by_cases hna5 : 5 ≤ norm α
    · have h125 := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 5) hna5 3
      have : (5 : Int) ^ (3 : Nat) = 125 := by decide
      omega
    · have h34 : norm α = 3 ∨ norm α = 4 := by omega
      rcases h34 with h | h <;> rw [h] at hnorm81 <;> revert hnorm81 <;> decide
  have hm_24 : m = 2 ∨ m = 4 := by omega
  rcases hm_24 with rfl | rfl
  · left
    have hcat23 : ofInt ε * (α ^ (2 : Nat)) + ofInt (-1) * ((ofInt 2) ^ (3 : Nat)) = 1 := by
      rw [heq9]; decide
    have ⟨hε1, hα_c, _⟩ := (prop3_1_signed_2_3 hε (.inr rfl) hα (by decide : ofInt 2 ≠ 0)).mp hcat23
    exact ⟨rfl, hε1, hα_c⟩
  · right
    have hcat43 : ofInt ε * (α ^ (4 : Nat)) + ofInt (-1) * ((ofInt 2) ^ (3 : Nat)) = 1 := by
      rw [heq9]; decide
    have ⟨hε1, hα_c, _⟩ := (prop3_1_signed_4_3 hε (.inr rfl) hα (by decide : ofInt 2 ≠ 0)).mp hcat43
    exact ⟨rfl, hε1, hα_c⟩

/-- If `¬IsUnitE β`, `3 ≤ n`, `δ ∈ {±1}`, and `δ β^n = -8` in `Z[ζ₃]`,
    then `n = 3` and `β ∈ {-2δ, -2δω, -2δω²}`. -/
theorem pin_nonunit_eq_neg_eight_ge3 {n : Nat} {δ : Int} {β : EInt}
    (hn : 3 ≤ n) (hδ : IsSign δ) (hβ : β ≠ 0) (huβ : ¬IsUnitE β)
    (heqm8 : ofInt δ * (β ^ n) = ofInt (-8)) :
    n = 3 ∧ (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2) := by
  have hnb3 : 3 ≤ norm β := norm_ge_three_of_nonunit hβ huβ
  have hnorm64 : (norm β) ^ n = 64 := by
    have hn_eq := congrArg norm heqm8
    rw [norm_mul, (isUnitE_iff_norm_eq_one (ofInt δ)).mp (isUnitE_ofInt_sign hδ),
        Int.one_mul, norm_pow] at hn_eq
    exact hn_eq
  have hn3 : n = 3 := by
    by_contra hne3
    obtain ⟨d, rfl⟩ : ∃ d, n = 4 + d := ⟨n - 4, by omega⟩
    rw [int_pow_add] at hnorm64
    have h4 : (3 : Int) ^ (4 : Nat) ≤ (norm β) ^ (4 : Nat) := int_pow_ge_of_ge (by decide) hnb3 4
    have hd : 1 ≤ (norm β) ^ d := int_pow_ge_one (by omega) d
    have h81 : (3 : Int) ^ (4 : Nat) = 81 := by decide
    rw [h81] at h4
    have := Int.mul_le_mul h4 hd (by decide) (by omega)
    omega
  subst hn3
  have hcat43 : ofInt 1 * (rho ^ (4 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 := by
    rw [heqm8]; decide
  have ⟨_, _, hβ_c⟩ := (prop3_1_signed_4_3 (.inl rfl) hδ (by decide : rho ≠ 0) hβ).mp hcat43
  exact ⟨rfl, hβ_c⟩

/-! ## Section 4: Theorem 1 — High-Exponent Signed Catalan Equation in `Z[ζ₃]` (`m, n ≥ 3`) -/

/-- **Theorem 1 (Complete Classification of `ε α^m + δ β^n = 1` in `Z[ζ₃] \ {0}` for all `m, n ≥ 3`)**:
    Under the Cover-X spectral height bound `CoverXBoundSpec` and `FiniteATGSearchCert`,
    every nonzero solution `(α, β)` is either:
    1. A cyclotomic unit solution `(-ω) + (-ω²) = 1`, or
    2. The ramified-prime `(4, 3)` solution `(±ρ)⁴ + δ(-2δ ω^j)³ = 9 - 8 = 1` (`ε = +1`), or
    3. The symmetric `(3, 4)` solution `ε(-2ε ω^j)³ + (±ρ)⁴ = -8 + 9 = 1` (`δ = +1`). -/
theorem theorem1_from_spec
    (hATG : CoverXBoundSpec) (hSpec : FiniteATGSearchSpec)
    {m n : Nat} {ε δ : Int} {α β : EInt}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 ↔
      (IsUnitCatalanSol m n ε δ α β ∨
       (m = 4 ∧ n = 3 ∧ ε = 1 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) ∨
       (m = 3 ∧ n = 4 ∧ δ = 1 ∧ (β = rho ∨ β = -rho) ∧
        (α = ofInt (-2 * ε) ∨ α = ofInt (-2 * ε) * omega ∨ α = ofInt (-2 * ε) * omega2))) := by
  constructor
  · intro heq
    have ⟨hu_iff, hu_cases⟩ := lemma1_unit_isolation (by omega) (by omega) hε hδ hα hβ heq
    by_cases huα : IsUnitE α
    · exact .inl ⟨huα, hu_iff.mp huα, hu_cases huα⟩
    · have huβ : ¬IsUnitE β := fun hb => huα (hu_iff.mpr hb)
      obtain ⟨km, m0, hkm1, hm_fac, hm0_cases⟩ := minimal_high_exponent_divisor hm
      obtain ⟨kn, n0, hkn1, hn_fac, hn0_cases⟩ := minimal_high_exponent_divisor hn
      have ⟨hA_nz, huA⟩ := nonunit_pow_of_nonunit hα huα hkm1
      have ⟨hB_nz, huB⟩ := nonunit_pow_of_nonunit hβ huβ hkn1
      have hAm0 : (α ^ km) ^ m0 = α ^ m := by
        rw [← pow_mul α km m0, ← hm_fac]
      have hBn0 : (β ^ kn) ^ n0 = β ^ n := by
        rw [← pow_mul β kn n0, ← hn_fac]
      have heq_min : ofInt ε * ((α ^ km) ^ m0) + ofInt δ * ((β ^ kn) ^ n0) = 1 := by
        rw [hAm0, hBn0]; exact heq
      -- Case-split across the 3 × 3 minimal exponent grid `{3, 4, prime ≥ 5}²`:
      rcases hm0_cases with rfl | rfl | ⟨hq, h5q⟩ <;>
        rcases hn0_cases with rfl | rfl | ⟨hp, h5p⟩
      · -- (3, 3): Proposition 2
        exfalso; exact prop2_no_signed_catalan_3_3 hε hδ hA_nz hB_nz heq_min
      · -- (3, 4): Proposition 3(1c) (swapped) -> -8 + 9 = 1!
        have heq_swap : ofInt δ * ((β ^ kn) ^ (4 : Nat)) + ofInt ε * ((α ^ km) ^ (3 : Nat)) = 1 := by
          rw [add_comm]; exact heq_min
        obtain ⟨hδ1, hB_c, hA_c⟩ := (prop3_1_signed_4_3 hδ hε hB_nz hA_nz).mp heq_swap
        have hβn_9 : ofInt δ * (β ^ n) = ofInt 9 := by
          rw [← hBn0, hδ1]
          rcases hB_c with h | h <;> rw [h] <;> decide
        have hαm_m8 : ofInt ε * (α ^ m) = ofInt (-8) := by
          rw [← hAm0]
          rcases hε with rfl | rfl <;> rcases hA_c with h | h | h <;> rw [h] <;> decide
        rcases pin_nonunit_eq_nine_ge2 (by omega) hδ hβ huβ hβn_9 with ⟨hm2, _⟩ | ⟨hn4, _, hβ_pin⟩
        · omega
        · obtain ⟨hm3, hα_pin⟩ := pin_nonunit_eq_neg_eight_ge3 hm hε hα huα hαm_m8
          exact .inr (.inr ⟨hm3, hn4, hδ1, hβ_pin, hα_pin⟩)
      · -- (3, p): Proposition 5
        exfalso; exact prop5_no_mixed_3_p hp h5p hε hδ hA_nz hB_nz heq_min
      · -- (4, 3): Proposition 3(1c) -> 9 - 8 = 1!
        obtain ⟨hε1, hA_c, hB_c⟩ := (prop3_1_signed_4_3 hε hδ hA_nz hB_nz).mp heq_min
        have hαm_9 : ofInt ε * (α ^ m) = ofInt 9 := by
          rw [← hAm0, hε1]
          rcases hA_c with h | h <;> rw [h] <;> decide
        have hβn_m8 : ofInt δ * (β ^ n) = ofInt (-8) := by
          rw [← hBn0]
          rcases hδ with rfl | rfl <;> rcases hB_c with h | h | h <;> rw [h] <;> decide
        rcases pin_nonunit_eq_nine_ge2 (by omega) hε hα huα hαm_9 with ⟨hm2, _⟩ | ⟨hm4, _, hα_pin⟩
        · omega
        · obtain ⟨hn3, hβ_pin⟩ := pin_nonunit_eq_neg_eight_ge3 hn hδ hβ huβ hβn_m8
          exact .inr (.inl ⟨hm4, hn3, hε1, hα_pin, hβ_pin⟩)
      · -- (4, 4): Proposition 6 Part II
        exfalso; exact prop6_no_nonunit_4_4_spec hATG hSpec hε hδ hA_nz hB_nz huA heq_min
      · -- (4, p): Proposition 6 Part III
        exfalso; exact prop6_no_nonunit_4_p_spec hATG hSpec.box_4_p hp h5p hε hδ hA_nz hB_nz huA heq_min
      · -- (q, 3): Proposition 5 (swapped)
        exfalso
        have heq_swap : ofInt δ * ((β ^ kn) ^ (3 : Nat)) + ofInt ε * ((α ^ km) ^ m0) = 1 := by
          rw [add_comm]; exact heq_min
        exact prop5_no_mixed_3_p hq h5q hδ hε hB_nz hA_nz heq_swap
      · -- (q, 4): Proposition 6 Part III (swapped)
        exfalso
        have heq_swap : ofInt δ * ((β ^ kn) ^ (4 : Nat)) + ofInt ε * ((α ^ km) ^ m0) = 1 := by
          rw [add_comm]; exact heq_min
        exact prop6_no_nonunit_4_p_spec hATG hSpec.box_4_p hq h5q hδ hε hB_nz hA_nz huB heq_swap
      · -- (q, p): Proposition 6 Part III + Proposition 4(1)
        exfalso; exact prop6_no_nonunit_q_p_spec hATG hSpec hp hq h5p h5q hε hδ hA_nz hB_nz huA heq_min
  · rintro (hunit | ⟨rfl, rfl, rfl, hα_c, hβ_c⟩ | ⟨rfl, rfl, rfl, hβ_c, hα_c⟩)
    · exact isUnitCatalanSol_gives_eq hunit
    · rcases hδ with rfl | rfl <;> rcases hα_c with rfl | rfl <;> rcases hβ_c with rfl | rfl | rfl <;> decide
    · rcases hε with rfl | rfl <;> rcases hβ_c with rfl | rfl <;> rcases hα_c with rfl | rfl | rfl <;> decide

theorem theorem1_signed_eisenstein_catalan
    (hATG : CoverXBoundSpec) (hCert : FiniteATGSearchCert)
    {m n : Nat} {ε δ : Int} {α β : EInt}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 ↔
      (IsUnitCatalanSol m n ε δ α β ∨
       (m = 4 ∧ n = 3 ∧ ε = 1 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) ∨
       (m = 3 ∧ n = 4 ∧ δ = 1 ∧ (β = rho ∨ β = -rho) ∧
        (α = ofInt (-2 * ε) ∨ α = ofInt (-2 * ε) * omega ∨ α = ofInt (-2 * ε) * omega2))) :=
  theorem1_from_spec hATG (finiteATGSearchSpec_of_cert hCert) hm hn hε hδ hα hβ

/-! ## Section 5: Theorem 2 & Corollary 1 — Degree-2 Extensions and Classical Catalan Equation -/

/-- **Theorem 2(1)**: Unconditional classification of `ε α² + δ β³ = 1` in `Z[ζ₃] \ {0}`. -/
theorem theorem2_part1_signed_2_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      (ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) :=
  prop3_1_signed_2_3 hε hδ hα hβ

/-- **Theorem 2(2)**: Complete classification of `α² + δ β^n = 1` (`n ≥ 3`, `δ ∈ {±1}`) in `Z[ζ₃] \ {0}`:
    zero unit solutions, and the unique nonzero solutions occur at `n = 3` (`(±3)² - 8 = 1`). -/
theorem theorem2_part2_from_spec
    (hATG : CoverXBoundSpec) (hSpec : FiniteATGSearchSpec)
    {n : Nat} {δ : Int} {α β : EInt}
    (hn : 3 ≤ n) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + ofInt δ * (β ^ n) = 1 ↔
      (n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) := by
  constructor
  · intro heq
    have heq1 : ofInt 1 * (α ^ (2 : Nat)) + ofInt δ * (β ^ n) = 1 := by
      rw [show ofInt 1 = (1 : EInt) from rfl, one_mul]; exact heq
    have ⟨hu_iff, hu_cases⟩ := lemma1_unit_isolation (by decide) (by omega) (.inl rfl) hδ hα hβ heq1
    -- Unit solutions are impossible since `m = 2` is even while `ε = +1 ≠ -1`!
    have huα : ¬IsUnitE α := by
      intro hu
      have ht : ofInt 1 * (α ^ (2 : Nat)) = -omega ∨ ofInt 1 * (α ^ (2 : Nat)) = -omega2 := by
        rcases hu_cases hu with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact .inl h1
        · exact .inr h1
      have hnec := unit_power_eq_neg_omega_necessary (.inl rfl) hu ht
      have := hnec.2 rfl
      omega
    have huβ : ¬IsUnitE β := fun hb => huα (hu_iff.mpr hb)
    obtain ⟨kn, n0, hkn1, hn_fac, hn0_cases⟩ := minimal_high_exponent_divisor hn
    have ⟨hB_nz, huB⟩ := nonunit_pow_of_nonunit hβ huβ hkn1
    have hBn0 : (β ^ kn) ^ n0 = β ^ n := by
      rw [← pow_mul β kn n0, ← hn_fac]
    have heq_min : α ^ (2 : Nat) + ofInt δ * ((β ^ kn) ^ n0) = 1 := by
      rw [hBn0]; exact heq
    rcases hn0_cases with rfl | rfl | ⟨hp, h5p⟩
    · -- n0 = 3: Proposition 3(1b) -> (±3)^2 - 8 = 1!
      have heq_min1 : ofInt 1 * (α ^ (2 : Nat)) + ofInt δ * ((β ^ kn) ^ (3 : Nat)) = 1 := by
        rw [show ofInt 1 = (1 : EInt) from rfl, one_mul]; exact heq_min
      obtain ⟨_, hα_c, hB_c⟩ := (prop3_1_signed_2_3 (.inl rfl) hδ hα hB_nz).mp heq_min1
      have hβn_m8 : ofInt δ * (β ^ n) = ofInt (-8) := by
        rw [← hBn0]
        rcases hδ with rfl | rfl <;> rcases hB_c with h | h | h <;> rw [h] <;> decide
      obtain ⟨hn3, hβ_pin⟩ := pin_nonunit_eq_neg_eight_ge3 hn hδ hβ huβ hβn_m8
      exact ⟨hn3, hα_c, hβ_pin⟩
    · -- n0 = 4: δ = +1 killed by Prop 3(2); δ = -1 killed by difference of squares!
      exfalso
      rcases hδ with rfl | rfl
      · have hpos : α ^ (2 : Nat) + (β ^ kn) ^ (4 : Nat) = 1 := by
          rw [show ofInt 1 = (1 : EInt) from rfl, one_mul] at heq_min; exact heq_min
        exact prop3_2_no_alpha2_plus_beta4_eq_one hα hB_nz hpos
      · have hB2_nz : (β ^ kn) ^ (2 : Nat) ≠ 0 :=
          (nonunit_pow_of_nonunit hB_nz huB (by decide : 1 ≤ 2)).1
        have hB4 : (β ^ kn) ^ (4 : Nat) = ((β ^ kn) ^ (2 : Nat)) ^ (2 : Nat) := by
          have : (4 : Nat) = 2 * 2 := rfl
          rw [this, pow_mul (β ^ kn) 2 2]
        have hdiff : α ^ (2 : Nat) - ((β ^ kn) ^ (2 : Nat)) ^ (2 : Nat) = 1 := by
          rw [← hB4]
          apply ext
          · have := congrArg EInt.re heq_min; simp at this ⊢; omega
          · have := congrArg EInt.im heq_min; simp at this ⊢; omega
        exact diff_of_squares_ne_one hα hB2_nz hdiff
    · -- n0 = p (p ≥ 5 prime): Proposition 6 Part I
      exfalso; exact prop6_no_nonunit_sq_plus_odd_prime_spec hATG hSpec.box_2_5_k1 hp h5p hδ hα hB_nz huα heq_min
  · rintro ⟨rfl, hα_c, hβ_c⟩
    rcases hδ with rfl | rfl <;> rcases hα_c with rfl | rfl <;> rcases hβ_c with rfl | rfl | rfl <;> decide

theorem theorem2_part2_sq_plus_signed_pow
    (hATG : CoverXBoundSpec) (hCert : FiniteATGSearchCert)
    {n : Nat} {δ : Int} {α β : EInt}
    (hn : 3 ≤ n) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 : Nat) + ofInt δ * (β ^ n) = 1 ↔
      (n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
       (β = ofInt (-2 * δ) ∨ β = ofInt (-2 * δ) * omega ∨ β = ofInt (-2 * δ) * omega2)) :=
  theorem2_part2_from_spec hATG (finiteATGSearchSpec_of_cert hCert) hn hδ hα hβ

theorem corollary1_from_spec
    (hATG : CoverXBoundSpec) (hSpec : FiniteATGSearchSpec)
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
  constructor
  · intro hsub
    have heq_signed : ofInt 1 * (α ^ m) + ofInt (-1) * (β ^ n) = 1 := by
      apply ext
      · have := congrArg EInt.re hsub; simp at this ⊢; omega
      · have := congrArg EInt.im hsub; simp at this ⊢; omega
    by_cases hn3 : 3 ≤ n
    · by_cases hm3 : 3 ≤ m
      · have h1 := (theorem1_from_spec hATG hSpec hm3 hn3 (.inl rfl) (.inr rfl) hα hβ).mp heq_signed
        rcases h1 with hunit | ⟨rfl, rfl, _, hα_c, hβ_c⟩ | ⟨_, _, hδ1, _⟩
        · exact .inl hunit
        · refine .inr (.inr ⟨rfl, rfl, hα_c, ?_⟩)
          simpa using hβ_c
        · omega
      · have hm2 : m = 2 := by omega
        subst hm2
        have heq_sq : α ^ (2 : Nat) + ofInt (-1) * (β ^ n) = 1 := by
          rw [show ofInt 1 = (1 : EInt) from rfl, one_mul] at heq_signed
          exact heq_signed
        obtain ⟨rfl, hα_c, hβ_c⟩ := (theorem2_part2_from_spec hATG hSpec hn3 (.inr rfl) hα hβ).mp heq_sq
        refine .inr (.inl ⟨rfl, rfl, hα_c, ?_⟩)
        simpa using hβ_c
    · have hn2 : n = 2 := by omega
      subst hn2
      rcases hscope with hbad | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · omega
      · exfalso
        exact theorem2_part3_even_minus_sq (by omega : 1 ≤ k) hα hβ hsub
      · exfalso
        have hαk_nz : α ^ k ≠ 0 := by
          intro h0; have : (norm α) ^ k = 0 := by rw [← norm_pow, h0]; rfl
          have := int_pow_pos (norm_pos hα) k; omega
        have hpow3 : α ^ (3 * k) = (α ^ k) ^ (3 : Nat) := by
          rw [Nat.mul_comm 3 k, pow_mul α k 3]
        have heq_23 : ofInt (-1) * (β ^ (2 : Nat)) + ofInt 1 * ((α ^ k) ^ (3 : Nat)) = 1 := by
          rw [← hpow3]
          apply ext
          · have := congrArg EInt.re hsub; simp at this ⊢; omega
          · have := congrArg EInt.im hsub; simp at this ⊢; omega
        have ⟨hbad, _⟩ := (prop3_1_signed_2_3 (.inr rfl) (.inl rfl) hβ hαk_nz).mp heq_23
        omega
  · rintro (hunit | ⟨rfl, rfl, hα_c, hβ_c⟩ | ⟨rfl, rfl, hα_c, hβ_c⟩)
    · have hs := isUnitCatalanSol_gives_eq hunit
      apply ext
      · have := congrArg EInt.re hs; simp at this ⊢; omega
      · have := congrArg EInt.im hs; simp at this ⊢; omega
    · rcases hα_c with rfl | rfl <;> rcases hβ_c with rfl | rfl | rfl <;> decide
    · rcases hα_c with rfl | rfl <;> rcases hβ_c with rfl | rfl | rfl <;> decide

/-- **Corollary 1 (Classical Catalan Equation `α^m - β^n = 1` in `Z[ζ₃] \ {0}`)**:
    For all `m, n ≥ 2` satisfying `3 ≤ n ∨ 2 ∣ m ∨ 3 ∣ m` (excluding only the `Z[ζ₁₂]`
    infinite-unit-group sub-family `β² + 1 = α^m` with `gcd(m, 6) = 1`),
    `α^m - β^n = 1` holds iff:
    1. Unit solutions: `IsUnitCatalanSol m n 1 (-1) α β` (`m` odd with `3 ∤ m`, `3 ∤ n`), or
    2. Classical degree-(2, 3) solutions: `m = 2 ∧ n = 3 ∧ α ∈ {3, -3} ∧ β ∈ {2, 2ω, 2ω²}`, or
    3. Ramified degree-(4, 3) solutions: `m = 4 ∧ n = 3 ∧ α ∈ {ρ, -ρ} ∧ β ∈ {2, 2ω, 2ω²}`. -/
theorem corollary1_classical_eisenstein_catalan
    (hATG : CoverXBoundSpec) (hCert : FiniteATGSearchCert)
    {m n : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hscope : 3 ≤ n ∨ (2 ∣ m) ∨ (3 ∣ m))
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔
      (IsUnitCatalanSol m n 1 (-1) α β ∨
       (m = 2 ∧ n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2)) ∨
       (m = 4 ∧ n = 3 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2))) :=
  corollary1_from_spec hATG (finiteATGSearchSpec_of_cert hCert) hm hn hscope hα hβ

/-! ## Section 6: Complete `Z[ζ₁₂]` Resolution & Unrestricted Classical Catalan Seal (`m, n ≥ 2`) -/

private theorem eInt_neg_odd_pow (z : EInt) : ∀ k : Nat, (-z) ^ (2 * k + 1) = -(z ^ (2 * k + 1))
  | 0 => by apply ext <;> simp
  | k + 1 => by
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [hexp, pow_succ (-z) ((2 * k + 1) + 1), pow_succ (-z) (2 * k + 1),
        eInt_neg_odd_pow z k, pow_succ z ((2 * k + 1) + 1), pow_succ z (2 * k + 1)]
    apply ext <;> simp <;> grind

/-- **Theorem 2(4) (Complete `Z[ζ₁₂]` Degree-2 Classification of `α^m - β² = 1` for ALL `m ≥ 2`)**:
    Under `CoverXZ12BoundSpec` alone (verified purely in the Lean kernel with zero `native_decide`
    and zero `FiniteATGSearchSpec`), `α^m - β² = 1` in `Z[ζ₃] \ {0}` admits **zero** non-unit
    solutions for every `m ≥ 2`; solutions exist iff `gcd(m, 6) = 1` and are exclusively
    cyclotomic unit pairs. -/
theorem theorem2_part4_pow_sub_sq (hATG12 : CoverXZ12BoundSpec)
    {m : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ (2 : Nat) = 1 ↔ IsUnitCatalanSol m 2 1 (-1) α β := by
  constructor
  · intro hsub
    have heq_signed : ofInt 1 * (α ^ m) + ofInt (-1) * (β ^ (2 : Nat)) = 1 := by
      apply ext
      · have := congrArg EInt.re hsub; simp at this ⊢; omega
      · have := congrArg EInt.im hsub; simp at this ⊢; omega
    have ⟨hu_iff, hu_cases⟩ :=
      lemma1_unit_isolation hm (by decide : 2 ≤ 2) (.inl rfl) (.inr rfl) hα hβ heq_signed
    by_cases huα : IsUnitE α
    · exact ⟨huα, hu_iff.mp huα, hu_cases huα⟩
    · exfalso
      exact no_nonunit_pow_sub_sq_eq_one hATG12 hm hα hβ huα hsub
  · intro hunit
    have hs := isUnitCatalanSol_gives_eq hunit
    apply ext
    · have := congrArg EInt.re hs; simp at this ⊢; omega
    · have := congrArg EInt.im hs; simp at this ⊢; omega

/-- **Theorem 2(5) (Complete Signed Classification of `-β² + δ α^m = 1` for All Odd `m ≥ 3`)**:
    Under `CoverXZ12BoundSpec`, `-β² + δ α^m = 1` (`m ≥ 3` odd, `δ ∈ {+1, -1}`) in `Z[ζ₃] \ {0}`
    admits exclusively cyclotomic unit solutions. -/
theorem theorem2_part5_neg_sq_add_signed_odd_pow (hATG12 : CoverXZ12BoundSpec)
    {m : Nat} {δ : Int} {α β : EInt}
    (hm : 3 ≤ m) (hodd : m % 2 = 1) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt (-1) * (β ^ (2 : Nat)) + ofInt δ * (α ^ m) = 1 ↔
      IsUnitCatalanSol 2 m (-1) δ β α := by
  constructor
  · intro heq
    have ⟨hu_iff, hu_cases⟩ :=
      lemma1_unit_isolation (by decide : 2 ≤ 2) (by omega : 2 ≤ m) (.inr rfl) hδ hβ hα heq
    by_cases huβ : IsUnitE β
    · exact ⟨huβ, hu_iff.mp huβ, hu_cases huβ⟩
    · exfalso
      have huα : ¬IsUnitE α := fun ha => huβ (hu_iff.mpr ha)
      rcases hδ with rfl | rfl
      · have hsub : α ^ m - β ^ (2 : Nat) = 1 := by
          apply ext
          · have := congrArg EInt.re heq; simp at this ⊢; omega
          · have := congrArg EInt.im heq; simp at this ⊢; omega
        exact no_nonunit_pow_sub_sq_eq_one hATG12 (by omega) hα hβ huα hsub
      · have hneg_nz : -α ≠ 0 := by
          intro h0
          apply hα
          apply ext
          · change α.re = 0; have := congrArg EInt.re h0; simp at this; omega
          · change α.im = 0; have := congrArg EInt.im h0; simp at this; omega
        have hneg_nu : ¬IsUnitE (-α) := by
          intro hu
          apply huα
          rw [isUnitE_iff_norm_eq_one] at hu ⊢
          have hnorm_neg : norm (-α) = norm α := by unfold norm; simp; grind
          omega
        have hm_sp : m = 2 * (m / 2) + 1 := by omega
        have hodd_neg : (-α) ^ m = -(α ^ m) := by
          rw [hm_sp, eInt_neg_odd_pow α (m / 2), ← hm_sp]
        have hsub : (-α) ^ m - β ^ (2 : Nat) = 1 := by
          rw [hodd_neg]
          apply ext
          · have := congrArg EInt.re heq; simp at this ⊢; omega
          · have := congrArg EInt.im heq; simp at this ⊢; omega
        exact no_nonunit_pow_sub_sq_eq_one hATG12 (by omega) hneg_nz hβ hneg_nu hsub
  · exact isUnitCatalanSol_gives_eq

/-- **Corollary 1 (Full Unrestricted Classical Catalan Equation `α^m - β^n = 1` for ALL `m, n ≥ 2`)**:
    Under `CoverXBoundSpec`, `CoverXZ12BoundSpec`, and `FiniteATGSearchSpec`, across **every**
    exponent pair `m ≥ 2` and `n ≥ 2` in `Z[ζ₃] \ {0}` (with zero unresolved subfamilies),
    `α^m - β^n = 1` holds iff:
    1. Cyclotomic unit solutions: `IsUnitCatalanSol m n 1 (-1) α β`, or
    2. Classical degree-`(2, 3)` solutions: `m = 2 ∧ n = 3 ∧ α ∈ {±3} ∧ β ∈ {2, 2ω, 2ω²}`, or
    3. Ramified degree-`(4, 3)` solutions: `m = 4 ∧ n = 3 ∧ α ∈ {±ρ} ∧ β ∈ {2, 2ω, 2ω²}`. -/
theorem corollary1_full_from_spec
    (hATG : CoverXBoundSpec) (hATG12 : CoverXZ12BoundSpec) (hSpec : FiniteATGSearchSpec)
    {m n : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔
      (IsUnitCatalanSol m n 1 (-1) α β ∨
       (m = 2 ∧ n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2)) ∨
       (m = 4 ∧ n = 3 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2))) := by
  by_cases hn3 : 3 ≤ n
  · exact corollary1_from_spec hATG hSpec hm hn (.inl hn3) hα hβ
  · have hn2 : n = 2 := by omega
    subst hn2
    constructor
    · intro hsub
      exact .inl ((theorem2_part4_pow_sub_sq hATG12 hm hα hβ).mp hsub)
    · rintro (hunit | ⟨_, hn_bad, _⟩ | ⟨_, hn_bad, _⟩)
      · exact (theorem2_part4_pow_sub_sq hATG12 hm hα hβ).mpr hunit
      · omega
      · omega

theorem corollary1_full_classical_eisenstein_catalan
    (hATG : CoverXBoundSpec) (hATG12 : CoverXZ12BoundSpec) (hCert : FiniteATGSearchCert)
    {m n : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔
      (IsUnitCatalanSol m n 1 (-1) α β ∨
       (m = 2 ∧ n = 3 ∧ (α = ofInt 3 ∨ α = ofInt (-3)) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2)) ∨
       (m = 4 ∧ n = 3 ∧ (α = rho ∨ α = -rho) ∧
        (β = ofInt 2 ∨ β = ofInt 2 * omega ∨ β = ofInt 2 * omega2))) :=
  corollary1_full_from_spec hATG hATG12 (finiteATGSearchSpec_of_cert hCert) hm hn hα hβ

end EisensteinCatalan
