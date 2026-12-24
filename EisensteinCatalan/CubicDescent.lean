module

/-
  EisensteinCatalan/CubicDescent.lean
  Proposition 2: Gauss's cyclotomic infinite descent mod ρ⁴ = 9 in E = Z[ζ₃].
  Proves unconditionally (zero custom axioms, zero sorry) that ξ³ + η³ + θ³ = 0 has
  NO nonzero solutions in Z[ζ₃], and hence ε α³ + δ β³ ≠ 1 for all nonzero α, β ∈ Z[ζ₃].
-/

public import EisensteinCatalan.UnitsAndATGBound

@[expose] public section

namespace EisensteinCatalan

open EInt

/-! ### Step 1: Cubes Modulo `ρ⁴ = 9` in `Z[ζ₃]` -/

theorem nine_dvd_iff (z : EInt) : (ofInt 9 ∣ₑ z) ↔ (z.re % 9 = 0 ∧ z.im % 9 = 0) := by
  constructor
  · rintro ⟨c, rfl⟩; simp
  · rintro ⟨h1, h2⟩
    refine ⟨⟨z.re / 9, z.im / 9⟩, ?_⟩
    apply ext <;> simp <;> omega

/-- Every `ρ`-unit `γ ∈ Z[ζ₃]` (`ρ ∤ γ`) satisfies `γ³ ≡ ±1 (mod ρ⁴ = 9E)`. -/
theorem cube_mod_rho4 {γ : EInt} (hγ : ¬(rho ∣ₑ γ)) :
    (ofInt 9 ∣ₑ (γ ^ (3 : Nat) - 1)) ∨ (ofInt 9 ∣ₑ (γ ^ (3 : Nat) + 1)) := by
  rw [rho_dvd_iff] at hγ
  let r : EInt := ⟨γ.re % 9, γ.im % 9⟩
  let q : EInt := ⟨γ.re / 9, γ.im / 9⟩
  have hdecomp : γ = r + ofInt 9 * q := by
    apply ext
    · have := Int.mul_ediv_add_emod γ.re 9; simp [r, q]; omega
    · have := Int.mul_ediv_add_emod γ.im 9; simp [r, q]; omega
  have hcube_diff : ofInt 9 ∣ₑ (γ ^ (3 : Nat) - r ^ (3 : Nat)) := by
    refine ⟨ofInt 3 * r * r * q + ofInt 27 * r * q * q + ofInt 81 * q * q * q, ?_⟩
    rw [hdecomp, pow_three, pow_three]
    apply ext <;> simp <;> grind
  have hr_re : 0 ≤ r.re ∧ r.re < 9 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hr_im : 0 ≤ r.im ∧ r.im < 9 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hr_not3 : (r.re + r.im) % 3 ≠ 0 := by
    intro h3
    apply hγ
    have h1 := Int.mul_ediv_add_emod γ.re 9
    have h2 := Int.mul_ediv_add_emod γ.im 9
    have : γ.re + γ.im = (r.re + r.im) + 9 * (q.re + q.im) := by simp [r, q]; omega
    omega
  have ha_cases : r.re = 0 ∨ r.re = 1 ∨ r.re = 2 ∨ r.re = 3 ∨ r.re = 4 ∨
                  r.re = 5 ∨ r.re = 6 ∨ r.re = 7 ∨ r.re = 8 := by omega
  have hb_cases : r.im = 0 ∨ r.im = 1 ∨ r.im = 2 ∨ r.im = 3 ∨ r.im = 4 ∨
                  r.im = 5 ∨ r.im = 6 ∨ r.im = 7 ∨ r.im = 8 := by omega
  have hr_cube : (ofInt 9 ∣ₑ (r ^ (3 : Nat) - 1)) ∨ (ofInt 9 ∣ₑ (r ^ (3 : Nat) + 1)) := by
    rw [nine_dvd_iff, nine_dvd_iff]
    rcases r with ⟨ra, rb⟩
    simp at ha_cases hb_cases hr_not3 ⊢
    rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try contradiction) <;> decide
  rcases hr_cube with hminus | hplus
  · left
    have hsum := dvdE_add hcube_diff hminus
    have heq : (γ ^ (3 : Nat) - r ^ (3 : Nat)) + (r ^ (3 : Nat) - 1) = γ ^ (3 : Nat) - 1 := by
      apply ext <;> simp <;> omega
    rwa [heq] at hsum
  · right
    have hsum := dvdE_add hcube_diff hplus
    have heq : (γ ^ (3 : Nat) - r ^ (3 : Nat)) + (r ^ (3 : Nat) + 1) = γ ^ (3 : Nat) + 1 := by
      apply ext <;> simp <;> omega
    rwa [heq] at hsum

/-- Among the 6 units of `Z[ζ₃]`, only `+1` and `-1` are congruent to `±1 (mod ρ³)`. -/
theorem unit_mod_rho3_is_pm1 {u : EInt} (hu : IsUnitE u)
    (hmod : ((rho ^ (3 : Nat)) ∣ₑ (u - 1)) ∨ ((rho ^ (3 : Nat)) ∣ₑ (u + 1))) :
    u = 1 ∨ u = -1 := by
  have h1 : norm (rho ^ (3 : Nat)) = 27 := by decide
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exfalso
    rcases hmod with h | h
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (omega - 1) = 3 := by decide
      rw [h2] at hn; omega
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (omega + 1) = 1 := by decide
      rw [h2] at hn; omega
  · exfalso
    rcases hmod with h | h
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (-omega - 1) = 1 := by decide
      rw [h2] at hn; omega
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (-omega + 1) = 3 := by decide
      rw [h2] at hn; omega
  · exfalso
    rcases hmod with h | h
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (omega2 - 1) = 3 := by decide
      rw [h2] at hn; omega
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (omega2 + 1) = 1 := by decide
      rw [h2] at hn; omega
  · exfalso
    rcases hmod with h | h
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (-omega2 - 1) = 1 := by decide
      rw [h2] at hn; omega
    · have hn := norm_dvd_of_dvdE h; rw [h1] at hn
      have h2 : norm (-omega2 + 1) = 3 := by decide
      rw [h2] at hn; omega

/-! ### Step 2: Exact `ρ`-Valuation Extraction and Gauss Cyclotomic Descent -/

theorem extract_rho_pow {z : EInt} (hz : z ≠ 0) :
    ∃ (k : Nat) (z0 : EInt), z = (rho ^ k) * z0 ∧ ¬(rho ∣ₑ z0) := by
  have wf : ∀ n : Nat, ∀ z : EInt, (norm z).toNat = n → z ≠ 0 →
      ∃ (k : Nat) (z0 : EInt), z = (rho ^ k) * z0 ∧ ¬(rho ∣ₑ z0) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hzn hz
      by_cases hdiv : rho ∣ₑ z
      · rcases hdiv with ⟨w, rfl⟩
        have hw0 : w ≠ 0 := fun h0 => hz (by rw [h0, mul_zero])
        have hnw_pos : 0 < norm w := norm_pos hw0
        have hlt_int : norm w < norm (rho * w) := by
          rw [norm_mul, norm_rho]; omega
        have hlt_nat : (norm w).toNat < n := by omega
        obtain ⟨k, z0, rfl, hndiv⟩ := ih (norm w).toNat hlt_nat w rfl hw0
        refine ⟨k + 1, z0, ?_, hndiv⟩
        rw [pow_succ]
        apply ext <;> simp <;> grind
      · exact ⟨0, z, (one_mul z).symm, hdiv⟩
  exact wf (norm z).toNat z rfl hz

theorem rho_adic_unique : ∀ (a b : Nat) {x y : EInt},
    ¬(rho ∣ₑ x) → ¬(rho ∣ₑ y) → (rho ^ a) * x = (rho ^ b) * y → a = b
  | 0, 0, _, _, _, _, _ => rfl
  | 0, b + 1, x, y, hx, _, heq => by
    exfalso
    rw [pow_zero, one_mul, pow_succ] at heq
    have : rho ∣ₑ x := ⟨(rho ^ b) * y, by rw [heq]; apply ext <;> simp <;> grind⟩
    exact hx this
  | a + 1, 0, x, y, _, hy, heq => by
    exfalso
    rw [pow_zero, one_mul, pow_succ] at heq
    have : rho ∣ₑ y := ⟨(rho ^ a) * x, by rw [← heq]; apply ext <;> simp <;> grind⟩
    exact hy this
  | a + 1, b + 1, x, y, hx, hy, heq => by
    have hrho0 : rho ≠ 0 := by decide
    have hcancel : (rho ^ a) * x = (rho ^ b) * y := by
      apply mul_left_cancel hrho0
      have h1 : rho * ((rho ^ a) * x) = ((rho ^ a) * rho) * x := by
        apply ext <;> simp <;> grind
      have h2 : rho * ((rho ^ b) * y) = ((rho ^ b) * rho) * y := by
        apply ext <;> simp <;> grind
      rw [h1, h2]
      exact heq
    exact congrArg Nat.succ (rho_adic_unique a b hx hy hcancel)

theorem not_rho_dvd_unit {u : EInt} (hu : IsUnitE u) : ¬(rho ∣ₑ u) := by
  intro hd
  rcases hu with ⟨v, huv⟩
  rcases hd with ⟨c, huc⟩
  exact primeE_rho.2.1 ⟨c * v, by rw [← mul_assoc, ← huc, huv]⟩

/-- Helper associativity lemma for 6-factor reordering (keeps `grind` clean). -/
private theorem mul_rearrange_prod (u0 r t u1 x u2 y : EInt) :
    (u0 * (r * t)) * (u1 * x) * (u2 * y) = r * ((u0 * u1 * u2) * t * x * y) := by
  apply ext <;> simp <;> grind

theorem isUnitE_neg {u : EInt} (hu : IsUnitE u) : IsUnitE (-u) := by
  rw [isUnitE_iff_norm_eq_one, norm_neg]
  exact (isUnitE_iff_norm_eq_one u).mp hu

/-- Core Gauss descent invariant (`★`): no pairwise coprime `ρ`-units `ξ, η, θ₀` satisfy
    `ξ³ + η³ + u · ρ^(3k) · θ₀³ = 0` for any `k ≥ 1` and unit `u ∈ E^×`. -/
theorem gauss_cubic_descent :
    ∀ (k : Nat), 1 ≤ k →
      ∀ (ξ η θ0 u : EInt),
        IsUnitE u →
        ¬(rho ∣ₑ ξ) → ¬(rho ∣ₑ η) → ¬(rho ∣ₑ θ0) →
        IsCoprimeE ξ η →
        ξ ^ (3 : Nat) + η ^ (3 : Nat) + u * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat)) ≠ 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1 ξ η θ0 u hu hξ hη hθ0 hcop heq
    have h_negu : IsUnitE (-u) := isUnitE_neg hu
    -- Step 2.1: Show k ≥ 2 by reducing modulo ρ⁴ = 9!
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hk_eq1 : k = 1 := by omega
      subst hk_eq1
      have h9_ξ := cube_mod_rho4 hξ
      have h9_η := cube_mod_rho4 hη
      have hrho3_dvd : (rho ^ (3 : Nat)) ∣ₑ (ξ ^ (3 : Nat) + η ^ (3 : Nat)) := by
        refine ⟨(-u) * (θ0 ^ (3 : Nat)), ?_⟩
        apply ext
        · have := congrArg EInt.re heq; simp at this ⊢; grind
        · have := congrArg EInt.im heq; simp at this ⊢; grind
      have hrho_dvd_sum : rho ∣ₑ (ξ ^ (3 : Nat) + η ^ (3 : Nat)) :=
        dvdE_trans ⟨rho ^ (2 : Nat), by decide⟩ hrho3_dvd
      have h9_to_rho : ∀ z : EInt, (ofInt 9 ∣ₑ z) → (rho ∣ₑ z) :=
        fun z hz => dvdE_trans ⟨rho ^ (3 : Nat), by decide⟩ hz
      have h9_sum : ofInt 9 ∣ₑ (ξ ^ (3 : Nat) + η ^ (3 : Nat)) := by
        rcases h9_ξ with hx1 | hx2 <;> rcases h9_η with hy1 | hy2
        · exfalso
          have hsub := dvdE_sub hrho_dvd_sum (dvdE_add (h9_to_rho _ hx1) (h9_to_rho _ hy1))
          have h2eq : (ξ ^ (3 : Nat) + η ^ (3 : Nat)) - ((ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) - 1)) = ofInt 2 := by
            apply ext <;> simp <;> omega
          rw [h2eq, rho_dvd_iff] at hsub; revert hsub; decide
        · have hadd := dvdE_add hx1 hy2
          have heq0 : (ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) + 1) = ξ ^ (3 : Nat) + η ^ (3 : Nat) := by
            apply ext <;> simp <;> omega
          rwa [heq0] at hadd
        · have hadd := dvdE_add hx2 hy1
          have heq0 : (ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) - 1) = ξ ^ (3 : Nat) + η ^ (3 : Nat) := by
            apply ext <;> simp <;> omega
          rwa [heq0] at hadd
        · exfalso
          have hsub := dvdE_sub hrho_dvd_sum (dvdE_add (h9_to_rho _ hx2) (h9_to_rho _ hy2))
          have h2eq : (ξ ^ (3 : Nat) + η ^ (3 : Nat)) - ((ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) + 1)) = ofInt (-2) := by
            apply ext <;> simp <;> omega
          rw [h2eq, rho_dvd_iff] at hsub; revert hsub; decide
      rcases h9_sum with ⟨c, hc⟩
      have hrho4 : ofInt 9 = (rho ^ (3 : Nat)) * rho := by decide
      rw [hrho4] at hc
      have hsum_eq : ξ ^ (3 : Nat) + η ^ (3 : Nat) = (rho ^ (3 : Nat)) * ((-u) * (θ0 ^ (3 : Nat))) := by
        apply ext
        · have := congrArg EInt.re heq; simp at this ⊢; grind
        · have := congrArg EInt.im heq; simp at this ⊢; grind
      rw [hsum_eq, mul_assoc] at hc
      have hdiv_theta : (-u) * (θ0 ^ (3 : Nat)) = rho * c :=
        mul_left_cancel (by decide : rho ^ (3 : Nat) ≠ 0) hc
      rcases primeE_rho.2.2 (-u) (θ0 ^ (3 : Nat)) ⟨c, hdiv_theta⟩ with hru | hrth
      · exact not_rho_dvd_unit h_negu hru
      · exact hθ0 (primeE_dvd_pow primeE_rho 3 hrth)
    -- Step 2.2: Rotate η by ω^j so ρ² ∣ (ξ + η')!
    have hexists_rot : ∃ η' : EInt,
        η' ^ (3 : Nat) = η ^ (3 : Nat) ∧ ¬(rho ∣ₑ η') ∧ IsCoprimeE ξ η' ∧
        ((rho ^ (2 : Nat)) ∣ₑ (ξ + η')) := by
      let B0 := ξ + η
      let B1 := omega * ξ + omega2 * η
      let B2 := omega2 * ξ + omega * η
      have hprod : B0 * B1 * B2 = (-u) * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat)) := by
        have hfac : B0 * B1 * B2 = ξ ^ (3 : Nat) + η ^ (3 : Nat) := by
          dsimp [B0, B1, B2, omega, omega2]; apply ext <;> simp <;> grind
        rw [hfac]
        apply ext
        · have := congrArg EInt.re heq; simp at this ⊢; grind
        · have := congrArg EInt.im heq; simp at this ⊢; grind
      have hθ0_nz : θ0 ≠ 0 := fun h0 => hθ0 ⟨0, by rw [h0, mul_zero]⟩
      have hprod_nz : B0 * B1 * B2 ≠ 0 := by
        rw [hprod]
        intro h0
        have hn0 : norm ((-u) * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat))) = 0 := by rw [h0]; rfl
        rw [norm_mul, norm_mul, (isUnitE_iff_norm_eq_one (-u)).mp h_negu,
            Int.one_mul, norm_pow, norm_rho, norm_pow] at hn0
        have hp1 := int_pow_pos (by decide : (0 : Int) < 3) (3 * k)
        have hp2 := int_pow_pos (norm_pos hθ0_nz) 3
        have hp12 := Int.mul_pos hp1 hp2
        omega
      have hB_nz : B0 ≠ 0 ∧ B1 ≠ 0 ∧ B2 ≠ 0 :=
        ⟨fun h => hprod_nz (by rw [h, zero_mul, zero_mul]),
         fun h => hprod_nz (by rw [h, mul_zero, zero_mul]),
         fun h => hprod_nz (by rw [h, mul_zero])⟩
      obtain ⟨e0, c0, hB0_eq, hc0⟩ := extract_rho_pow hB_nz.1
      obtain ⟨e1, c1, hB1_eq, hc1⟩ := extract_rho_pow hB_nz.2.1
      obtain ⟨e2, c2, hB2_eq, hc2⟩ := extract_rho_pow hB_nz.2.2
      have hsum_e : e0 + e1 + e2 = 3 * k := by
        have lhs_eq : (rho ^ (e0 + e1 + e2)) * (c0 * c1 * c2) =
            (rho ^ (3 * k)) * ((-u) * (θ0 ^ (3 : Nat))) := by
          have : B0 * B1 * B2 = (rho ^ (e0 + e1 + e2)) * (c0 * c1 * c2) := by
            rw [hB0_eq, hB1_eq, hB2_eq, pow_add, pow_add]
            apply ext <;> simp <;> grind
          rw [← this, hprod]
          apply ext <;> simp <;> grind
        have hc012 : ¬(rho ∣ₑ (c0 * c1 * c2)) := by
          intro hd
          rcases primeE_rho.2.2 (c0 * c1) c2 hd with h01 | h2
          · rcases primeE_rho.2.2 c0 c1 h01 with h0 | h1
            · exact hc0 h0
            · exact hc1 h1
          · exact hc2 h2
        have hrhs_nd : ¬(rho ∣ₑ ((-u) * (θ0 ^ (3 : Nat)))) := by
          intro hd
          rcases primeE_rho.2.2 (-u) (θ0 ^ (3 : Nat)) hd with hru | hrth
          · exact not_rho_dvd_unit h_negu hru
          · exact hθ0 (primeE_dvd_pow primeE_rho 3 hrth)
        exact rho_adic_unique (e0 + e1 + e2) (3 * k) hc012 hrhs_nd lhs_eq
      have hge2 : 2 ≤ e0 ∨ 2 ≤ e1 ∨ 2 ≤ e2 := by omega
      rcases hge2 with he0 | he1 | he2
      · refine ⟨η, rfl, hη, hcop, ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m, e0 = 2 + m := ⟨e0 - 2, by omega⟩
        have hB0_unfold : ξ + η = (rho ^ (2 + m)) * c0 := hB0_eq
        exact ⟨(rho ^ m) * c0, by rw [hB0_unfold, pow_add]; apply ext <;> simp <;> grind⟩
      · refine ⟨omega * η, ?_, ?_, ?_, ?_⟩
        · rw [mul_pow, omega_cube, one_mul]
        · intro hd; rcases primeE_rho.2.2 omega η hd with hw | hη'
          · exact not_rho_dvd_unit ⟨omega2, by decide⟩ hw
          · exact hη hη'
        · have hcop_w : IsCoprimeE ξ omega := ⟨0, omega2, by rw [zero_mul, zero_add]; decide⟩
          exact isCoprimeE_mul_right hcop_w hcop
        · obtain ⟨m, rfl⟩ : ∃ m, e1 = 2 + m := ⟨e1 - 2, by omega⟩
          refine ⟨omega2 * (rho ^ m) * c1, ?_⟩
          have hrel : ξ + omega * η = omega2 * B1 := by
            dsimp [B1, omega, omega2]; apply ext <;> simp <;> grind
          rw [hrel, hB1_eq, pow_add]
          apply ext <;> simp <;> grind
      · refine ⟨omega2 * η, ?_, ?_, ?_, ?_⟩
        · rw [mul_pow]
          have hw2_cube : omega2 ^ (3 : Nat) = 1 := by decide
          rw [hw2_cube, one_mul]
        · intro hd; rcases primeE_rho.2.2 omega2 η hd with hw | hη'
          · exact not_rho_dvd_unit ⟨omega, by decide⟩ hw
          · exact hη hη'
        · have hcop_w2 : IsCoprimeE ξ omega2 := ⟨0, omega, by rw [zero_mul, zero_add]; decide⟩
          exact isCoprimeE_mul_right hcop_w2 hcop
        · obtain ⟨m, rfl⟩ : ∃ m, e2 = 2 + m := ⟨e2 - 2, by omega⟩
          refine ⟨omega * (rho ^ m) * c2, ?_⟩
          have hrel : ξ + omega2 * η = omega * B2 := by
            dsimp [B2, omega, omega2]; apply ext <;> simp <;> grind
          rw [hrel, hB2_eq, pow_add]
          apply ext <;> simp <;> grind
    obtain ⟨η1_rot, hη_cube, hη_nd, hcop_rot, hB0_rho2⟩ := hexists_rot
    rw [← hη_cube] at heq
    let B0 := ξ + η1_rot
    let B1 := omega * ξ + omega2 * η1_rot
    let B2 := omega2 * ξ + omega * η1_rot
    rcases hB0_rho2 with ⟨q0, hB0_q0⟩
    have hξ_sub : ξ = (rho ^ (2 : Nat)) * q0 - η1_rot := by
      have : ξ + η1_rot = (rho ^ (2 : Nat)) * q0 := hB0_q0
      apply ext
      · have := congrArg EInt.re this; simp at this ⊢; omega
      · have := congrArg EInt.im this; simp at this ⊢; omega
    let Q0 := rho * q0
    let Q1 := rho * (1 - omega2 * rho) * q0 - η1_rot
    let Q2 := rho * (1 + omega * rho) * q0 + η1_rot
    have hB0_Q0 : B0 = rho * Q0 := by
      dsimp [B0, Q0]; rw [hB0_q0, pow_two]; apply ext <;> simp <;> grind
    have hB1_Q1 : B1 = rho * Q1 := by
      dsimp [B1, Q1, rho, omega, omega2]; rw [hξ_sub]; apply ext <;> simp [rho] <;> grind
    have hB2_Q2 : B2 = rho * Q2 := by
      dsimp [B2, Q2, rho, omega, omega2]; rw [hξ_sub]; apply ext <;> simp [rho] <;> grind
    have hQ1_nd : ¬(rho ∣ₑ Q1) := by
      intro hd
      apply hη_nd
      have h1 : rho ∣ₑ (rho * (1 - omega2 * rho) * q0) :=
        ⟨(1 - omega2 * rho) * q0, by apply ext <;> simp <;> grind⟩
      have hsub := dvdE_sub h1 hd
      have heq_η : rho * (1 - omega2 * rho) * q0 - Q1 = η1_rot := by
        dsimp [Q1]; apply ext <;> simp <;> omega
      rwa [heq_η] at hsub
    have hQ2_nd : ¬(rho ∣ₑ Q2) := by
      intro hd
      apply hη_nd
      have h1 : rho ∣ₑ (rho * (1 + omega * rho) * q0) :=
        ⟨(1 + omega * rho) * q0, by apply ext <;> simp <;> grind⟩
      have hsub := dvdE_sub hd h1
      have heq_η : Q2 - rho * (1 + omega * rho) * q0 = η1_rot := by
        dsimp [Q2]; apply ext <;> simp <;> omega
      rwa [heq_η] at hsub
    have hQ_sum : Q0 + Q1 + Q2 = 0 := by
      apply mul_left_cancel (by decide : rho ≠ 0)
      have h1 : rho * (Q0 + Q1 + Q2) = B0 + B1 + B2 := by
        rw [hB0_Q0, hB1_Q1, hB2_Q2]; apply ext <;> simp <;> grind
      have h2 : B0 + B1 + B2 = 0 := by
        dsimp [B0, B1, B2, omega, omega2]; apply ext <;> simp <;> grind
      rw [h1, h2, mul_zero]
    have hQ_prod : Q0 * Q1 * Q2 = (-u) * ((rho ^ (k - 1) * θ0) ^ (3 : Nat)) := by
      apply mul_left_cancel (by decide : rho ^ (3 : Nat) ≠ 0)
      have h1 : (rho ^ (3 : Nat)) * (Q0 * Q1 * Q2) = B0 * B1 * B2 := by
        rw [hB0_Q0, hB1_Q1, hB2_Q2, pow_three]; apply ext <;> simp <;> grind
      have h2 : B0 * B1 * B2 = (-u) * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat)) := by
        have hfac : B0 * B1 * B2 = ξ ^ (3 : Nat) + η1_rot ^ (3 : Nat) := by
          dsimp [B0, B1, B2, omega, omega2]; apply ext <;> simp <;> grind
        rw [hfac]
        apply ext
        · have := congrArg EInt.re heq; simp at this ⊢; grind
        · have := congrArg EInt.im heq; simp at this ⊢; grind
      have h3 : (rho ^ (3 : Nat)) * ((-u) * ((rho ^ (k - 1) * θ0) ^ (3 : Nat))) =
          (-u) * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat)) := by
        rw [mul_pow, ← pow_mul]
        have hk_exp : 3 + (k - 1) * 3 = 3 * k := by omega
        have : (rho ^ (3 : Nat)) * ((-u) * ((rho ^ ((k - 1) * 3)) * (θ0 ^ (3 : Nat)))) =
            (-u) * ((rho ^ (3 : Nat)) * (rho ^ ((k - 1) * 3))) * (θ0 ^ (3 : Nat)) := by
          apply ext <;> simp <;> grind
        rw [this, ← pow_add, hk_exp]
      rw [h1, h2, h3]
    have hlin1 : omega * Q0 - Q1 = η1_rot := by
      apply mul_left_cancel (by decide : rho ≠ 0)
      have : rho * (omega * Q0 - Q1) = omega * B0 - B1 := by
        rw [hB0_Q0, hB1_Q1]; apply ext <;> simp <;> grind
      rw [this]; dsimp [B0, B1, rho, omega, omega2]; apply ext <;> simp <;> grind
    have hlin2 : omega2 * Q0 - Q1 = -ξ := by
      apply mul_left_cancel (by decide : rho ≠ 0)
      have : rho * (omega2 * Q0 - Q1) = omega2 * B0 - B1 := by
        rw [hB0_Q0, hB1_Q1]; apply ext <;> simp <;> grind
      rw [this]; dsimp [B0, B1, rho, omega, omega2]; apply ext <;> simp <;> grind
    have hcop01 : IsCoprimeE Q0 Q1 := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d hd0 hd1
      have hd_η : d ∣ₑ η1_rot := by rw [← hlin1]; exact dvdE_sub (dvdE_mul_left omega hd0) hd1
      have hd_negξ : d ∣ₑ (-ξ) := by rw [← hlin2]; exact dvdE_sub (dvdE_mul_left omega2 hd0) hd1
      have hd_ξ : d ∣ₑ ξ := by rw [← neg_neg ξ]; exact dvdE_neg hd_negξ
      exact (isCoprimeE_iff_no_common_nonunit ξ η1_rot).mp hcop_rot d hd_ξ hd_η
    have hcop12 : IsCoprimeE Q1 Q2 := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d hd1 hd2
      have hd0 : d ∣ₑ Q0 := by
        have hsum_neg : Q0 = -(Q1 + Q2) := by
          apply ext
          · have := congrArg EInt.re hQ_sum; simp at this ⊢; omega
          · have := congrArg EInt.im hQ_sum; simp at this ⊢; omega
        rw [hsum_neg]; exact dvdE_neg (dvdE_add hd1 hd2)
      exact (isCoprimeE_iff_no_common_nonunit Q0 Q1).mp hcop01 d hd0 hd1
    have hcop02 : IsCoprimeE Q0 Q2 := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d hd0 hd2
      have hd1 : d ∣ₑ Q1 := by
        have hsum_neg : Q1 = -(Q0 + Q2) := by
          apply ext
          · have := congrArg EInt.re hQ_sum; simp at this ⊢; omega
          · have := congrArg EInt.im hQ_sum; simp at this ⊢; omega
        rw [hsum_neg]; exact dvdE_neg (dvdE_add hd0 hd2)
      exact (isCoprimeE_iff_no_common_nonunit Q0 Q1).mp hcop01 d hd0 hd1
    obtain ⟨u0, c0_root, u1, ξ1, u2, η1, hu0, hu1, hu2, hQ0_c, hQ1_c, hQ2_c⟩ :=
      coprimeE_mul3_eq_unit_mul_pow (by decide : 1 ≤ 3) hcop01 hcop02 hcop12 h_negu hQ_prod
    have hξ1_nd : ¬(rho ∣ₑ ξ1) := fun hd =>
      hQ1_nd (by rw [hQ1_c, pow_three]; exact dvdE_mul_left u1 (dvdE_mul_right _ (dvdE_mul_right _ hd)))
    have hη1_nd : ¬(rho ∣ₑ η1) := fun hd =>
      hQ2_nd (by rw [hQ2_c, pow_three]; exact dvdE_mul_left u2 (dvdE_mul_right _ (dvdE_mul_right _ hd)))
    have hθ0_nz : θ0 ≠ 0 := fun h0 => hθ0 ⟨0, by rw [h0, mul_zero]⟩
    have hc0_nz : c0_root ≠ 0 := by
      intro h0; subst h0
      have h03 : (0 : EInt) ^ (3 : Nat) = 0 := rfl
      have hQ0_z : Q0 = 0 := by rw [hQ0_c, h03, mul_zero]
      rw [hQ0_z, zero_mul, zero_mul] at hQ_prod
      have hn : norm ((-u) * ((rho ^ (k - 1) * θ0) ^ (3 : Nat))) = 0 := by rw [← hQ_prod]; rfl
      rw [norm_mul, (isUnitE_iff_norm_eq_one (-u)).mp h_negu, Int.one_mul,
          norm_pow, norm_mul, norm_pow, norm_rho] at hn
      have hp1 := int_pow_pos (by decide : (0 : Int) < 3) (k - 1)
      have hp2 := norm_pos hθ0_nz
      have hp3 := int_pow_pos (Int.mul_pos hp1 hp2) 3
      omega
    obtain ⟨m0, θ1, hc0_fac, hθ1_nd⟩ := extract_rho_pow hc0_nz
    have hm0_eq : 3 * m0 = 3 * (k - 1) := by
      have hprod_left : Q0 * Q1 * Q2 =
          (rho ^ (3 * m0)) * ((u0 * u1 * u2) * (θ1 ^ (3 : Nat)) * (ξ1 ^ (3 : Nat)) * (η1 ^ (3 : Nat))) := by
        rw [hQ0_c, hQ1_c, hQ2_c, hc0_fac, mul_pow, ← pow_mul, Nat.mul_comm m0 3]
        exact mul_rearrange_prod u0 (rho ^ (3 * m0)) (θ1 ^ 3) u1 (ξ1 ^ 3) u2 (η1 ^ 3)
      have hprod_right : Q0 * Q1 * Q2 =
          (rho ^ (3 * (k - 1))) * ((-u) * (θ0 ^ (3 : Nat))) := by
        rw [hQ_prod, mul_pow, ← pow_mul, Nat.mul_comm (k - 1) 3]
        rw [← mul_assoc (-u), mul_comm (-u), mul_assoc]
      rw [hprod_right] at hprod_left
      have hnd_l : ¬(rho ∣ₑ ((u0 * u1 * u2) * (θ1 ^ (3 : Nat)) * (ξ1 ^ (3 : Nat)) * (η1 ^ (3 : Nat)))) := by
        intro hd
        rcases primeE_rho.2.2 _ _ hd with h1 | h_eta1
        · rcases primeE_rho.2.2 _ _ h1 with h2 | h_xi1
          · rcases primeE_rho.2.2 _ _ h2 with h_units | h_th1
            · exact not_rho_dvd_unit (isUnitE_mul (isUnitE_mul hu0 hu1) hu2) h_units
            · exact hθ1_nd (primeE_dvd_pow primeE_rho 3 h_th1)
          · exact hξ1_nd (primeE_dvd_pow primeE_rho 3 h_xi1)
        · exact hη1_nd (primeE_dvd_pow primeE_rho 3 h_eta1)
      have hnd_r : ¬(rho ∣ₑ ((-u) * (θ0 ^ (3 : Nat)))) := by
        intro hd
        rcases primeE_rho.2.2 (-u) _ hd with hru | hrth
        · exact not_rho_dvd_unit h_negu hru
        · exact hθ0 (primeE_dvd_pow primeE_rho 3 hrth)
      exact rho_adic_unique (3 * m0) (3 * (k - 1)) hnd_l hnd_r hprod_left.symm
    have hm0 : m0 = k - 1 := by omega
    subst hm0
    rcases hu1 with ⟨u1_inv, hu1_inv⟩
    have hu1_inv_u : IsUnitE u1_inv := ⟨u1, by rw [mul_comm, hu1_inv]⟩
    let v_rel := u1_inv * u2
    let u_new := u1_inv * u0
    have hv_rel_u : IsUnitE v_rel := isUnitE_mul hu1_inv_u hu2
    have hu_new_u : IsUnitE u_new := isUnitE_mul hu1_inv_u hu0
    have hnew_sum : ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat)) +
        u_new * (rho ^ (3 * (k - 1))) * (θ1 ^ (3 : Nat)) = 0 := by
      have hmul : u1_inv * (Q1 + Q2 + Q0) = 0 := by
        have : Q1 + Q2 + Q0 = Q0 + Q1 + Q2 := by apply ext <;> simp <;> omega
        rw [this, hQ_sum, mul_zero]
      rw [hQ1_c, hQ2_c, hQ0_c, hc0_fac, mul_pow, ← pow_mul, Nat.mul_comm (k - 1) 3] at hmul
      have hrew : u1_inv * (u1 * (ξ1 ^ (3 : Nat)) + u2 * (η1 ^ (3 : Nat)) +
          u0 * ((rho ^ (3 * (k - 1))) * (θ1 ^ (3 : Nat)))) =
          (u1_inv * u1) * (ξ1 ^ (3 : Nat)) + v_rel * (η1 ^ (3 : Nat)) +
          u_new * (rho ^ (3 * (k - 1))) * (θ1 ^ (3 : Nat)) := by
        dsimp [v_rel, u_new]; apply ext <;> simp <;> grind
      have hinv1 : u1_inv * u1 = 1 := by rw [mul_comm, hu1_inv]
      rw [hrew, hinv1, one_mul] at hmul
      exact hmul
    have hrho3_rel : (rho ^ (3 : Nat)) ∣ₑ (ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat))) := by
      obtain ⟨r_rem, hr_rem⟩ : ∃ r_rem, 3 * (k - 1) = 3 + r_rem := ⟨3 * (k - 1) - 3, by omega⟩
      refine ⟨(-u_new) * (rho ^ r_rem) * (θ1 ^ (3 : Nat)), ?_⟩
      rw [hr_rem, pow_add] at hnew_sum
      apply ext
      · have := congrArg EInt.re hnew_sum; simp at this ⊢; grind
      · have := congrArg EInt.im hnew_sum; simp at this ⊢; grind
    have h9_to_rho3 : ∀ z : EInt, (ofInt 9 ∣ₑ z) → ((rho ^ (3 : Nat)) ∣ₑ z) :=
      fun z hz => dvdE_trans ⟨rho, by decide⟩ hz
    have hξ1_mod := cube_mod_rho4 hξ1_nd
    have hη1_mod := cube_mod_rho4 hη1_nd
    have hv_pm1 : v_rel = 1 ∨ v_rel = -1 := by
      apply unit_mod_rho3_is_pm1 hv_rel_u
      rcases hξ1_mod with hx1 | hx2 <;> rcases hη1_mod with hy1 | hy2
      · right
        have h1 := dvdE_sub hrho3_rel (dvdE_add (h9_to_rho3 _ hx1) (dvdE_mul_left v_rel (h9_to_rho3 _ hy1)))
        have heq_v : (ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat))) -
            ((ξ1 ^ (3 : Nat) - 1) + v_rel * (η1 ^ (3 : Nat) - 1)) = v_rel + 1 := by
          apply ext <;> simp <;> grind
        rwa [heq_v] at h1
      · left
        have h1 := dvdE_sub (dvdE_add (h9_to_rho3 _ hx1) (dvdE_mul_left v_rel (h9_to_rho3 _ hy2))) hrho3_rel
        have heq_v : ((ξ1 ^ (3 : Nat) - 1) + v_rel * (η1 ^ (3 : Nat) + 1)) -
            (ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat))) = v_rel - 1 := by
          apply ext <;> simp <;> grind
        rwa [heq_v] at h1
      · left
        have h2 := dvdE_sub (dvdE_sub hrho3_rel (h9_to_rho3 _ hx2)) (dvdE_mul_left v_rel (h9_to_rho3 _ hy1))
        have heq_v2 : ((ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat))) - (ξ1 ^ (3 : Nat) + 1)) -
            v_rel * (η1 ^ (3 : Nat) - 1) = v_rel - 1 := by
          apply ext <;> simp <;> grind
        rwa [heq_v2] at h2
      · right
        have h2 := dvdE_sub (dvdE_add (h9_to_rho3 _ hx2) (dvdE_mul_left v_rel (h9_to_rho3 _ hy2))) hrho3_rel
        have heq_v2 : ((ξ1 ^ (3 : Nat) + 1) + v_rel * (η1 ^ (3 : Nat) + 1)) -
            (ξ1 ^ (3 : Nat) + v_rel * (η1 ^ (3 : Nat))) = v_rel + 1 := by
          apply ext <;> simp <;> grind
        rwa [heq_v2] at h2
    -- Also show IsCoprimeE ξ1 η1 from IsCoprimeE Q1 Q2:
    have hcop_ξη1 : IsCoprimeE ξ1 η1 := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d hd1 hd2
      have hQ1_d : d ∣ₑ Q1 := by
        rw [hQ1_c, pow_three]; exact dvdE_mul_left u1 (dvdE_mul_right _ (dvdE_mul_right _ hd1))
      have hQ2_d : d ∣ₑ Q2 := by
        rw [hQ2_c, pow_three]; exact dvdE_mul_left u2 (dvdE_mul_right _ (dvdE_mul_right _ hd2))
      exact (isCoprimeE_iff_no_common_nonunit Q1 Q2).mp hcop12 d hQ1_d hQ2_d
    rcases hv_pm1 with hv1 | hvm1
    · rw [hv1, one_mul] at hnew_sum
      exact ih (k - 1) (by omega) (by omega) ξ1 η1 θ1 u_new hu_new_u hξ1_nd hη1_nd hθ1_nd hcop_ξη1 hnew_sum
    · -- v_rel = -1: absorb -1 into (-η1)³!
      have hneg_cube : (-1 : EInt) * (η1 ^ (3 : Nat)) = (-η1) ^ (3 : Nat) := by
        rw [pow_three, pow_three]; apply ext <;> simp <;> grind
      rw [hvm1, hneg_cube] at hnew_sum
      have hneg_η1_nd : ¬(rho ∣ₑ (-η1)) := fun hd =>
        hη1_nd (by rw [← neg_neg η1]; exact dvdE_neg hd)
      have hcop_neg : IsCoprimeE ξ1 (-η1) := by
        rcases hcop_ξη1 with ⟨a, b, hab⟩
        exact ⟨a, -b, by
          have : a * ξ1 + (-b) * (-η1) = a * ξ1 + b * η1 := by apply ext <;> simp <;> grind
          rw [this, hab]⟩
      exact ih (k - 1) (by omega) (by omega) ξ1 (-η1) θ1 u_new hu_new_u hξ1_nd hneg_η1_nd hθ1_nd hcop_neg hnew_sum

/-! ### Step 3: Proposition 2 — Full Fermat Cubic Exclusion over `Z[ζ₃]` -/

/-- No three `ρ`-units in `Z[ζ₃]` can have cubes summing to zero (modulo `ρ⁴ = 9E`). -/
theorem no_three_rho_unit_cubes {ξ η θ : EInt}
    (hξ : ¬(rho ∣ₑ ξ)) (hη : ¬(rho ∣ₑ η)) (hθ : ¬(rho ∣ₑ θ)) :
    ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat) ≠ 0 := by
  intro hsum
  have h1 := cube_mod_rho4 hξ
  have h2 := cube_mod_rho4 hη
  have h3 := cube_mod_rho4 hθ
  -- (±1) + (±1) + (±1) ∈ {±1, ±3}, none of which is divisible by 9!
  have h9_zero : ofInt 9 ∣ₑ (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) := by
    rw [hsum]; exact dvdE_zero (ofInt 9)
  rcases h1 with hx1 | hx2 <;> rcases h2 with hy1 | hy2 <;> rcases h3 with hz1 | hz2
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx1 hy1) hz1)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) - 1) + (θ ^ (3 : Nat) - 1)) = ofInt 3 := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx1 hy1) hz2)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) - 1) + (θ ^ (3 : Nat) + 1)) = ofInt 1 := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx1 hy2) hz1)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) + 1) + (θ ^ (3 : Nat) - 1)) = ofInt 1 := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx1 hy2) hz2)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) - 1) + (η ^ (3 : Nat) + 1) + (θ ^ (3 : Nat) + 1)) = ofInt (-1) := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx2 hy1) hz1)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) - 1) + (θ ^ (3 : Nat) - 1)) = ofInt 1 := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx2 hy1) hz2)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) - 1) + (θ ^ (3 : Nat) + 1)) = ofInt (-1) := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx2 hy2) hz1)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) + 1) + (θ ^ (3 : Nat) - 1)) = ofInt (-1) := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide
  · have hd := dvdE_sub h9_zero (dvdE_add (dvdE_add hx2 hy2) hz2)
    have heq : (ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat)) -
        ((ξ ^ (3 : Nat) + 1) + (η ^ (3 : Nat) + 1) + (θ ^ (3 : Nat) + 1)) = ofInt (-3) := by
      apply ext <;> simp <;> omega
    rw [heq, nine_dvd_iff] at hd; revert hd; decide

/-- **Proposition 2 (Fermat's Last Theorem for Exponent 3 over `Z[ζ₃]`)**:
    `ξ³ + η³ + θ³ = 0` has NO nonzero solutions in `Z[ζ₃]`. -/
theorem prop2_no_nonzero_three_cubes :
    ∀ ξ η θ : EInt, ξ ≠ 0 → η ≠ 0 → θ ≠ 0 →
      ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat) ≠ 0 := by
  -- Strong induction on (norm ξ).toNat to cancel any common GCD factor:
  have wf : ∀ n : Nat, ∀ ξ η θ : EInt, (norm ξ).toNat = n →
      ξ ≠ 0 → η ≠ 0 → θ ≠ 0 →
      ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat) ≠ 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ξ η θ hξn hξ0 hη0 hθ0 hsum
      by_cases hcop_ξη : IsCoprimeE ξ η
      · -- Pairwise coprime! Show IsCoprimeE ξ θ and IsCoprimeE η θ as well:
        have hcop_ξθ : IsCoprimeE ξ θ := by
          rw [isCoprimeE_iff_no_common_nonunit]
          intro d hdξ hdθ
          by_cases hdu : IsUnitE d
          · exact hdu
          · exfalso
            have hd0 : d ≠ 0 := fun h0 => hξ0 (by rcases hdξ with ⟨c, hc⟩; rw [hc, h0, zero_mul])
            obtain ⟨p, hp, hpd⟩ := exists_primeE_dvd hd0 hdu
            have hpξ := dvdE_trans hpd hdξ
            have hpθ := dvdE_trans hpd hdθ
            have hp_η3 : p ∣ₑ (η ^ (3 : Nat)) := by
              have hη3_eq : η ^ (3 : Nat) = -((ξ ^ (3 : Nat)) + (θ ^ (3 : Nat))) := by
                apply ext
                · have := congrArg EInt.re hsum; simp at this ⊢; omega
                · have := congrArg EInt.im hsum; simp at this ⊢; omega
              rw [hη3_eq, pow_three, pow_three]
              exact dvdE_neg (dvdE_add (dvdE_mul_right _ (dvdE_mul_right _ hpξ))
                                       (dvdE_mul_right _ (dvdE_mul_right _ hpθ)))
            have hpη := primeE_dvd_pow hp 3 hp_η3
            exact hp.2.1 ((isCoprimeE_iff_no_common_nonunit ξ η).mp hcop_ξη p hpξ hpη)
        have hcop_ηθ : IsCoprimeE η θ := by
          rw [isCoprimeE_iff_no_common_nonunit]
          intro d hdη hdθ
          by_cases hdu : IsUnitE d
          · exact hdu
          · exfalso
            have hd0 : d ≠ 0 := fun h0 => hη0 (by rcases hdη with ⟨c, hc⟩; rw [hc, h0, zero_mul])
            obtain ⟨p, hp, hpd⟩ := exists_primeE_dvd hd0 hdu
            have hpη := dvdE_trans hpd hdη
            have hpθ := dvdE_trans hpd hdθ
            have hp_ξ3 : p ∣ₑ (ξ ^ (3 : Nat)) := by
              have hξ3_eq : ξ ^ (3 : Nat) = -((η ^ (3 : Nat)) + (θ ^ (3 : Nat))) := by
                apply ext
                · have := congrArg EInt.re hsum; simp at this ⊢; omega
                · have := congrArg EInt.im hsum; simp at this ⊢; omega
              rw [hξ3_eq, pow_three, pow_three]
              exact dvdE_neg (dvdE_add (dvdE_mul_right _ (dvdE_mul_right _ hpη))
                                       (dvdE_mul_right _ (dvdE_mul_right _ hpθ)))
            have hpξ := primeE_dvd_pow hp 3 hp_ξ3
            exact hp.2.1 ((isCoprimeE_iff_no_common_nonunit ξ η).mp hcop_ξη p hpξ hpη)
        -- Exactly one of ξ, η, θ is divisible by ρ:
        by_cases hrξ : rho ∣ₑ ξ
        · have hrη : ¬(rho ∣ₑ η) := fun h =>
            primeE_rho.2.1 ((isCoprimeE_iff_no_common_nonunit ξ η).mp hcop_ξη rho hrξ h)
          have hrθ : ¬(rho ∣ₑ θ) := fun h =>
            primeE_rho.2.1 ((isCoprimeE_iff_no_common_nonunit ξ θ).mp hcop_ξθ rho hrξ h)
          obtain ⟨k, ξ0, rfl, hξ0_nd⟩ := extract_rho_pow hξ0
          have hk1 : 1 ≤ k := by
            by_contra hk0; have h0 : k = 0 := by omega
            subst h0; rw [pow_zero, one_mul] at hrξ; exact hξ0_nd hrξ
          have hrew : η ^ (3 : Nat) + θ ^ (3 : Nat) +
              (1 : EInt) * (rho ^ (3 * k)) * (ξ0 ^ (3 : Nat)) = 0 := by
            rw [one_mul]
            rw [mul_pow, ← pow_mul, Nat.mul_comm k 3] at hsum
            apply ext
            · have := congrArg EInt.re hsum; simp at this ⊢; omega
            · have := congrArg EInt.im hsum; simp at this ⊢; omega
          exact gauss_cubic_descent k hk1 η θ ξ0 1 ⟨1, one_mul 1⟩ hrη hrθ hξ0_nd hcop_ηθ hrew
        · by_cases hrη : rho ∣ₑ η
          · have hrθ : ¬(rho ∣ₑ θ) := fun h =>
              primeE_rho.2.1 ((isCoprimeE_iff_no_common_nonunit η θ).mp hcop_ηθ rho hrη h)
            obtain ⟨k, η0, rfl, hη0_nd⟩ := extract_rho_pow hη0
            have hk1 : 1 ≤ k := by
              by_contra hk0; have h0 : k = 0 := by omega
              subst h0; rw [pow_zero, one_mul] at hrη; exact hη0_nd hrη
            have hrew : ξ ^ (3 : Nat) + θ ^ (3 : Nat) +
                (1 : EInt) * (rho ^ (3 * k)) * (η0 ^ (3 : Nat)) = 0 := by
              rw [one_mul]
              rw [mul_pow, ← pow_mul, Nat.mul_comm k 3] at hsum
              apply ext
              · have := congrArg EInt.re hsum; simp at this ⊢; omega
              · have := congrArg EInt.im hsum; simp at this ⊢; omega
            exact gauss_cubic_descent k hk1 ξ θ η0 1 ⟨1, one_mul 1⟩ hrξ hrθ hη0_nd hcop_ξθ hrew
          · by_cases hrθ : rho ∣ₑ θ
            · obtain ⟨k, θ0, rfl, hθ0_nd⟩ := extract_rho_pow hθ0
              have hk1 : 1 ≤ k := by
                by_contra hk0; have h0 : k = 0 := by omega
                subst h0; rw [pow_zero, one_mul] at hrθ; exact hθ0_nd hrθ
              have hrew : ξ ^ (3 : Nat) + η ^ (3 : Nat) +
                  (1 : EInt) * (rho ^ (3 * k)) * (θ0 ^ (3 : Nat)) = 0 := by
                rw [one_mul]
                rw [mul_pow, ← pow_mul, Nat.mul_comm k 3] at hsum
                exact hsum
              exact gauss_cubic_descent k hk1 ξ η θ0 1 ⟨1, one_mul 1⟩ hrξ hrη hθ0_nd hcop_ξη hrew
            · exact no_three_rho_unit_cubes hrξ hrη hrθ hsum
      · -- Not coprime: extract common prime divisor p of ξ and η, so p ∣ θ too, and descend!
        rw [isCoprimeE_iff_no_common_nonunit] at hcop_ξη
        have hex_d : ∃ d : EInt, (d ∣ₑ ξ) ∧ (d ∣ₑ η) ∧ ¬IsUnitE d := by
          by_contra hall
          apply hcop_ξη
          intro d hdξ hdη
          by_contra hdnu
          exact hall ⟨d, hdξ, hdη, hdnu⟩
        rcases hex_d with ⟨d, hdξ, hdη, hdnu⟩
        have hd0 : d ≠ 0 := fun h0 => hξ0 (by rcases hdξ with ⟨c, hc⟩; rw [hc, h0, zero_mul])
        obtain ⟨p, hp, hpd⟩ := exists_primeE_dvd hd0 hdnu
        obtain ⟨ξ', rfl⟩ := dvdE_trans hpd hdξ
        obtain ⟨η', rfl⟩ := dvdE_trans hpd hdη
        have hp_θ3 : p ∣ₑ (θ ^ (3 : Nat)) := by
          have hθ3_eq : θ ^ (3 : Nat) = -(((p * ξ') ^ (3 : Nat)) + ((p * η') ^ (3 : Nat))) := by
            apply ext
            · have := congrArg EInt.re hsum; simp at this ⊢; omega
            · have := congrArg EInt.im hsum; simp at this ⊢; omega
          rw [hθ3_eq, mul_pow, mul_pow, pow_three p]
          have hp_p3 : p ∣ₑ (p * p * p) := ⟨p * p, by apply ext <;> simp <;> grind⟩
          exact dvdE_neg (dvdE_add (dvdE_mul_right _ hp_p3) (dvdE_mul_right _ hp_p3))
        obtain ⟨θ', rfl⟩ := primeE_dvd_pow hp 3 hp_θ3
        have hp3_nz : p ^ (3 : Nat) ≠ 0 := by
          intro h0
          have hn : norm (p ^ (3 : Nat)) = 0 := by rw [h0]; rfl
          rw [norm_pow] at hn
          have := int_pow_pos (norm_pos hp.1) 3
          omega
        have hsum' : ξ' ^ (3 : Nat) + η' ^ (3 : Nat) + θ' ^ (3 : Nat) = 0 := by
          apply mul_left_cancel hp3_nz
          have : (p ^ (3 : Nat)) * (ξ' ^ (3 : Nat) + η' ^ (3 : Nat) + θ' ^ (3 : Nat)) =
              (p * ξ') ^ (3 : Nat) + (p * η') ^ (3 : Nat) + (p * θ') ^ (3 : Nat) := by
            rw [mul_pow, mul_pow, mul_pow]; apply ext <;> simp <;> grind
          rw [this, hsum, mul_zero]
        have hξ'0 : ξ' ≠ 0 := fun h0 => hξ0 (by rw [h0, mul_zero])
        have hη'0 : η' ≠ 0 := fun h0 => hη0 (by rw [h0, mul_zero])
        have hθ'0 : θ' ≠ 0 := fun h0 => hθ0 (by rw [h0, mul_zero])
        have hnp : 3 ≤ norm p := norm_ge_three_of_nonunit hp.1 hp.2.1
        have hnξ' : 1 ≤ norm ξ' := norm_pos hξ'0
        have hlt_int : norm ξ' < norm (p * ξ') := by
          rw [norm_mul]
          have : 3 * norm ξ' ≤ norm p * norm ξ' :=
            Int.mul_le_mul_of_nonneg_right hnp (by omega)
          omega
        exact ih (norm ξ').toNat (by omega) ξ' η' θ' rfl hξ'0 hη'0 hθ'0 hsum'
  exact fun ξ η θ hξ hη hθ => wf (norm ξ).toNat ξ η θ rfl hξ hη hθ

/-- **Proposition 2 Corollary**: No nonzero solutions to `ε α³ + δ β³ = 1` in `Z[ζ₃]`. -/
theorem prop2_no_signed_catalan_3_3 {ε δ : Int} {α β : EInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ (3 : Nat)) ≠ 1 := by
  intro heq
  let ξ := ofInt ε * α
  let η := ofInt δ * β
  let θ : EInt := -1
  have hξ3 : ξ ^ (3 : Nat) = ofInt ε * (α ^ (3 : Nat)) := by
    change ((1 * ξ) * ξ) * ξ = ofInt ε * (((1 * α) * α) * α)
    dsimp [ξ]; rcases hε with rfl | rfl <;> (apply ext <;> simp <;> grind)
  have hη3 : η ^ (3 : Nat) = ofInt δ * (β ^ (3 : Nat)) := by
    change ((1 * η) * η) * η = ofInt δ * (((1 * β) * β) * β)
    dsimp [η]; rcases hδ with rfl | rfl <;> (apply ext <;> simp <;> grind)
  have hsum : ξ ^ (3 : Nat) + η ^ (3 : Nat) + θ ^ (3 : Nat) = 0 := by
    rw [hξ3, hη3]
    have hθ3 : θ ^ (3 : Nat) = -1 := by decide
    rw [hθ3]
    apply ext
    · have := congrArg EInt.re heq; simp at this ⊢; omega
    · have := congrArg EInt.im heq; simp at this ⊢; omega
  have hξ0 : ξ ≠ 0 := by
    intro h0; rcases mul_eq_zero h0 with h1 | h2
    · rcases hε with rfl | rfl <;> revert h1 <;> decide
    · exact hα h2
  have hη0 : η ≠ 0 := by
    intro h0; rcases mul_eq_zero h0 with h1 | h2
    · rcases hδ with rfl | rfl <;> revert h1 <;> decide
    · exact hβ h2
  exact prop2_no_nonzero_three_cubes ξ η θ hξ0 hη0 (by decide) hsum

end EisensteinCatalan
