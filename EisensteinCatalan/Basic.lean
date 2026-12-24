module

@[expose] public section

/-
  EisensteinCatalan/Basic.lean
  Exact arithmetic, Euclidean division, Bézout GCD, primality, and UFD coprime
  power splitting for the ring of Eisenstein integers E = Z[ζ₃] (ζ₃² + ζ₃ + 1 = 0)
  and for natural/rational integers.
  100% self-contained in core Lean 4 (v4.37.1), zero external dependencies, zero sorry.
-/

macro "by_contra " h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h => ?_))

namespace EisensteinCatalan

/-! ### Elementary Integer Order Helpers -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : (-x) * (-x) = x * x := by grind
    rw [← hm]; exact Int.mul_nonneg hn hn

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h0 | h0 <;> exact h0

theorem int_sq_ge_of_ge {a x : Int} (ha : 0 ≤ a) (hx : a ≤ x) : a * a ≤ x * x :=
  Int.mul_le_mul hx hx ha (by omega)

theorem int_sq_ge_of_le_neg {a x : Int} (ha : 0 ≤ a) (hx : x ≤ -a) : a * a ≤ x * x := by
  have h1 : a ≤ -x := by omega
  have h2 : a * a ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 ha (by omega)
  have hm : (-x) * (-x) = x * x := by grind
  rwa [hm] at h2

theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos hx k) hx

theorem int_pow_ge_of_ge {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have hpow_nn : 0 ≤ a ^ k := by
      induction k with
      | zero => simp
      | succ m ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha
    exact Int.mul_le_mul (int_pow_ge_of_ge ha hab k) hab ha (by
      have := int_pow_ge_of_ge ha hab k; omega)

/-- An Eisenstein integer `re + im * ω`, where `ω = ζ₃ = e^(2πi/3)` satisfies `ω² = -1 - ω`. -/
structure EInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace EInt

def ofInt (n : Int) : EInt := ⟨n, 0⟩

instance : OfNat EInt n := ⟨⟨Int.ofNat n, 0⟩⟩

def zero : EInt := ⟨0, 0⟩
def one  : EInt := ⟨1, 0⟩
def omega : EInt := ⟨0, 1⟩
def omega2 : EInt := ⟨-1, -1⟩
/-- The ramified prime `ρ = ω - ω² = 1 + 2ω = i√3`, satisfying `ρ² = -3` and `N(ρ) = 3`. -/
def rho : EInt := ⟨1, 2⟩

def add (x y : EInt) : EInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : EInt) : EInt := ⟨-x.re, -x.im⟩
def sub (x y : EInt) : EInt := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : EInt) : EInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩

/-- Complex conjugation `conj(a + bω) = a + bω² = (a - b) - bω`. -/
def conj (x : EInt) : EInt := ⟨x.re - x.im, -x.im⟩

/-- Algebraic norm `N(a + bω) = |a + bω|² = a² - ab + b²`. -/
def norm (x : EInt) : Int := x.re * x.re - x.re * x.im + x.im * x.im

def epow (x : EInt) : Nat → EInt
  | 0 => 1
  | k + 1 => mul (epow x k) x

instance : Add EInt := ⟨add⟩
instance : Neg EInt := ⟨neg⟩
instance : Sub EInt := ⟨sub⟩
instance : Mul EInt := ⟨mul⟩
instance : Pow EInt Nat := ⟨epow⟩

@[ext]
theorem ext {x y : EInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : EInt).re = Int.ofNat n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : EInt).im = 0 := rfl
@[simp] theorem zero_re : (0 : EInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : EInt).im = 0 := rfl
@[simp] theorem one_re  : (1 : EInt).re = 1 := rfl
@[simp] theorem one_im  : (1 : EInt).im = 0 := rfl
@[simp] theorem ofInt_re (n : Int) : (ofInt n).re = n := rfl
@[simp] theorem ofInt_im (n : Int) : (ofInt n).im = 0 := rfl
@[simp] theorem add_re (x y : EInt) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : EInt) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : EInt) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : EInt) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : EInt) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : EInt) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : EInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : EInt) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] theorem conj_re (x : EInt) : (conj x).re = x.re - x.im := rfl
@[simp] theorem conj_im (x : EInt) : (conj x).im = -x.im := rfl

@[simp] theorem pow_zero (x : EInt) : x ^ (0 : Nat) = 1 := rfl
@[simp] theorem pow_succ (x : EInt) (k : Nat) : x ^ (k + 1) = (x ^ k) * x := rfl

theorem one_mul (x : EInt) : 1 * x = x := by apply ext <;> simp
theorem mul_one (x : EInt) : x * 1 = x := by apply ext <;> simp <;> omega
theorem zero_mul (x : EInt) : 0 * x = 0 := by apply ext <;> simp
theorem mul_zero (x : EInt) : x * 0 = 0 := by apply ext <;> simp

theorem pow_one (x : EInt) : x ^ (1 : Nat) = x := by
  change (1 : EInt) * x = x
  exact one_mul x

theorem pow_two (x : EInt) : x ^ (2 : Nat) = x * x := by
  change ((1 : EInt) * x) * x = x * x
  rw [one_mul]

theorem pow_three (x : EInt) : x ^ (3 : Nat) = x * x * x := by
  change (((1 : EInt) * x) * x) * x = x * x * x
  rw [one_mul]

theorem pow_four (x : EInt) : x ^ (4 : Nat) = x * x * x * x := by
  change ((((1 : EInt) * x) * x) * x) * x = x * x * x * x
  rw [one_mul]

/-! ### Commutative Ring Identities -/

theorem add_comm (x y : EInt) : x + y = y + x := by apply ext <;> simp <;> omega
theorem add_assoc (x y z : EInt) : x + y + z = x + (y + z) := by apply ext <;> simp <;> omega
theorem zero_add (x : EInt) : 0 + x = x := by apply ext <;> simp
theorem add_zero (x : EInt) : x + 0 = x := by apply ext <;> simp
theorem add_neg_cancel (x : EInt) : x + (-x) = 0 := by apply ext <;> simp <;> omega
theorem neg_add_cancel (x : EInt) : (-x) + x = 0 := by apply ext <;> simp <;> omega
theorem sub_eq_add_neg (x y : EInt) : x - y = x + (-y) := by apply ext <;> simp <;> omega
theorem sub_self (x : EInt) : x - x = 0 := by apply ext <;> simp

theorem mul_comm (x y : EInt) : x * y = y * x := by apply ext <;> simp <;> grind
theorem mul_assoc (x y z : EInt) : x * y * z = x * (y * z) := by apply ext <;> simp <;> grind
theorem left_distrib (x y z : EInt) : x * (y + z) = x * y + x * z := by apply ext <;> simp <;> grind
theorem right_distrib (x y z : EInt) : (x + y) * z = x * z + y * z := by apply ext <;> simp <;> grind
theorem mul_sub (x y z : EInt) : x * (y - z) = x * y - x * z := by apply ext <;> simp <;> grind
theorem sub_mul (x y z : EInt) : (x - y) * z = x * z - y * z := by apply ext <;> simp <;> grind
theorem neg_mul (x y : EInt) : (-x) * y = -(x * y) := by apply ext <;> simp <;> grind
theorem mul_neg (x y : EInt) : x * (-y) = -(x * y) := by apply ext <;> simp <;> grind
theorem neg_neg (x : EInt) : -(-x) = x := by apply ext <;> simp

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by apply ext <;> simp
theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by apply ext <;> simp
theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by apply ext <;> simp
theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by apply ext <;> simp
theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := congrArg EInt.re h

theorem ofInt_pow (a : Int) : ∀ k : Nat, ofInt (a ^ k) = (ofInt a) ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by rw [Int.pow_succ, ofInt_mul, ofInt_pow a k, pow_succ]

theorem mul_pow (x y : EInt) : ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y k]
    apply ext <;> simp <;> grind

theorem pow_add (x : EInt) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp [mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, pow_add x m n, mul_assoc]

theorem pow_mul (x : EInt) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_succ, pow_mul x m n]

theorem neg_one_mul (x : EInt) : ofInt (-1) * x = -x := by apply ext <;> simp <;> grind

theorem neg_pow_even (x : EInt) : ∀ k : Nat, (-x) ^ (2 * k) = x ^ (2 * k)
  | 0 => rfl
  | k + 1 => by
    have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hstep, pow_add (-x) (2 * k) 2, pow_add x (2 * k) 2, neg_pow_even x k, pow_two, pow_two]
    apply ext <;> simp <;> grind

theorem neg_pow_odd (x : EInt) : ∀ k : Nat, (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  intro k
  rw [pow_succ, neg_pow_even x k, pow_succ, mul_neg]

/-! ### Conjugation and Norm -/

theorem conj_add (x y : EInt) : conj (x + y) = conj x + conj y := by apply ext <;> simp <;> omega
theorem conj_sub (x y : EInt) : conj (x - y) = conj x - conj y := by apply ext <;> simp <;> omega
theorem conj_neg (x : EInt) : conj (-x) = -conj x := by apply ext <;> simp <;> omega
theorem conj_mul (x y : EInt) : conj (x * y) = conj x * conj y := by apply ext <;> simp <;> grind
theorem conj_conj (x : EInt) : conj (conj x) = x := by apply ext <;> simp <;> omega
theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by apply ext <;> simp

theorem conj_pow (x : EInt) : ∀ k : Nat, conj (x ^ k) = (conj x) ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, conj_mul, conj_pow x k, pow_succ]

theorem mul_conj (x : EInt) : x * conj x = ofInt (norm x) := by
  apply ext <;> simp [norm] <;> grind

theorem conj_mul_self (x : EInt) : conj x * x = ofInt (norm x) := by
  rw [mul_comm, mul_conj]

theorem four_mul_norm (x : EInt) :
    4 * norm x = (2 * x.re - x.im) * (2 * x.re - x.im) + 3 * (x.im * x.im) := by
  unfold norm; grind

theorem norm_nonneg (x : EInt) : 0 ≤ norm x := by
  have h4 := four_mul_norm x
  have h1 := int_sq_nonneg (2 * x.re - x.im)
  have h2 := int_sq_nonneg x.im
  omega

theorem norm_eq_zero_iff (x : EInt) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm x
    have h1 := int_sq_nonneg (2 * x.re - x.im)
    have h2 := int_sq_nonneg x.im
    have him2 : x.im * x.im = 0 := by omega
    have him : x.im = 0 := int_sq_eq_zero him2
    have hre2 : (2 * x.re - x.im) * (2 * x.re - x.im) = 0 := by omega
    have h2re : 2 * x.re - x.im = 0 := int_sq_eq_zero hre2
    have hre : x.re = 0 := by omega
    exact ext hre him
  · rintro rfl; rfl

theorem norm_pos {x : EInt} (hx : x ≠ 0) : 0 < norm x := by
  have hnn := norm_nonneg x
  have hnz : norm x ≠ 0 := fun h0 => hx ((norm_eq_zero_iff x).mp h0)
  omega

theorem norm_mul (x y : EInt) : norm (x * y) = norm x * norm y := by
  unfold norm; simp; grind

theorem norm_neg (x : EInt) : norm (-x) = norm x := by
  unfold norm; simp; grind

theorem norm_conj (x : EInt) : norm (conj x) = norm x := by
  unfold norm; simp; grind

theorem norm_ofInt (n : Int) : norm (ofInt n) = n * n := by
  unfold norm; simp

theorem norm_pow (x : EInt) : ∀ k : Nat, norm (x ^ k) = (norm x) ^ k
  | 0 => by simp [norm]
  | k + 1 => by rw [pow_succ, norm_mul, norm_pow x k, Int.pow_succ]

theorem mul_eq_zero {x y : EInt} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : norm x * norm y = 0 := by rw [← norm_mul, h]; rfl
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · exact .inl ((norm_eq_zero_iff x).mp hx)
  · exact .inr ((norm_eq_zero_iff y).mp hy)

theorem mul_left_cancel {a x y : EInt} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have hsub : a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero hsub with h0 | h0
  · exact absurd h0 ha
  · apply ext
    · have : (x - y).re = 0 := congrArg EInt.re h0; simp at this; omega
    · have : (x - y).im = 0 := congrArg EInt.im h0; simp at this; omega

/-! ### Special Elements ω and ρ -/

theorem omega_sq : omega ^ (2 : Nat) = omega2 := by decide
theorem omega_cube : omega ^ (3 : Nat) = 1 := by decide
theorem cyclotomic_omega : 1 + omega + omega2 = 0 := by decide
theorem rho_eq : rho = omega - omega2 := by decide
theorem rho_sq : rho ^ (2 : Nat) = ofInt (-3) := by decide
theorem rho_pow_four : rho ^ (4 : Nat) = ofInt 9 := by decide
theorem norm_rho : norm rho = 3 := by decide
theorem conj_rho : conj rho = -rho := by decide

/-! ### Divisibility, Units, and Norm Gap (No Norm 2) -/

def DvdE (a b : EInt) : Prop := ∃ c : EInt, b = a * c

infix:50 " ∣ₑ " => DvdE

theorem dvdE_refl (a : EInt) : a ∣ₑ a := ⟨1, (mul_one a).symm⟩
theorem dvdE_zero (a : EInt) : a ∣ₑ 0 := ⟨0, (mul_zero a).symm⟩

theorem dvdE_trans {a b c : EInt} (h1 : a ∣ₑ b) (h2 : b ∣ₑ c) : a ∣ₑ c := by
  rcases h1 with ⟨u, rfl⟩
  rcases h2 with ⟨v, rfl⟩
  exact ⟨u * v, mul_assoc a u v⟩

theorem dvdE_add {a x y : EInt} (hx : a ∣ₑ x) (hy : a ∣ₑ y) : a ∣ₑ (x + y) := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  exact ⟨u + v, (left_distrib a u v).symm⟩

theorem dvdE_neg {a x : EInt} (hx : a ∣ₑ x) : a ∣ₑ (-x) := by
  rcases hx with ⟨u, rfl⟩
  exact ⟨-u, (mul_neg a u).symm⟩

theorem dvdE_sub {a x y : EInt} (hx : a ∣ₑ x) (hy : a ∣ₑ y) : a ∣ₑ (x - y) := by
  rw [sub_eq_add_neg]; exact dvdE_add hx (dvdE_neg hy)

theorem dvdE_mul_right {a b : EInt} (c : EInt) (h : a ∣ₑ b) : a ∣ₑ (b * c) := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u * c, mul_assoc a u c⟩

theorem dvdE_mul_left {a b : EInt} (c : EInt) (h : a ∣ₑ b) : a ∣ₑ (c * b) := by
  rw [mul_comm]; exact dvdE_mul_right c h

theorem norm_dvd_of_dvdE {a b : EInt} (h : a ∣ₑ b) : norm a ∣ norm b := by
  rcases h with ⟨c, rfl⟩
  exact ⟨norm c, norm_mul a c⟩

def IsUnitE (u : EInt) : Prop := ∃ v : EInt, u * v = 1

theorem isUnitE_iff_norm_eq_one (u : EInt) : IsUnitE u ↔ norm u = 1 := by
  constructor
  · rintro ⟨v, huv⟩
    have hn : norm u * norm v = 1 := by rw [← norm_mul, huv]; rfl
    have h1 := norm_nonneg u
    have h2 := norm_nonneg v
    have hle1 : norm u ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ norm u := by omega
      have hv1 : 1 ≤ norm v := by
        by_contra hv0
        have h0 : norm v = 0 := by omega
        rw [h0] at hn; omega
      have hprod : 2 * 1 ≤ norm u * norm v := Int.mul_le_mul hge2 hv1 (by decide) (by omega)
      omega
    have hne0 : norm u ≠ 0 := by
      intro h0; rw [h0] at hn; simp at hn
    omega
  · intro hn
    exact ⟨conj u, by rw [mul_conj, hn]; rfl⟩

theorem isUnitE_mul {u v : EInt} (hu : IsUnitE u) (hv : IsUnitE v) : IsUnitE (u * v) := by
  rw [isUnitE_iff_norm_eq_one] at *
  rw [norm_mul, hu, hv]; rfl

theorem isUnitE_of_mul_isUnitE_left {u v : EInt} (h : IsUnitE (u * v)) : IsUnitE u := by
  rcases h with ⟨w, hw⟩
  exact ⟨v * w, by rw [← mul_assoc, hw]⟩

theorem isUnitE_pow {u : EInt} (hu : IsUnitE u) : ∀ k : Nat, IsUnitE (u ^ k)
  | 0 => ⟨1, rfl⟩
  | k + 1 => isUnitE_mul (isUnitE_pow hu k) hu

private theorem int_sq_le_two_cases {y : Int} (h : y * y ≤ 2) :
    y = -1 ∨ y = 0 ∨ y = 1 := by
  by_contra hc
  have h2 : 2 ≤ y ∨ y ≤ -2 := by omega
  rcases h2 with hge | hle
  · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) hge; omega
  · have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) hle; omega

private theorem int_sq_ne_five_eight (s : Int) : s * s ≠ 5 ∧ s * s ≠ 8 := by
  by_cases h3 : 3 ≤ s
  · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 3) h3; omega
  · by_cases hm3 : s ≤ -3
    · have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 3) hm3; omega
    · have : s = -2 ∨ s = -1 ∨ s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exhaustive classification of the 6 units of `Z[ζ₃]`. -/
theorem unit_cases {u : EInt} (hu : IsUnitE u) :
    u = 1 ∨ u = -1 ∨ u = omega ∨ u = -omega ∨ u = omega2 ∨ u = -omega2 := by
  have hn : norm u = 1 := (isUnitE_iff_norm_eq_one u).mp hu
  have h4 := four_mul_norm u
  rw [hn] at h4
  have h1 := int_sq_nonneg (2 * u.re - u.im)
  have him_sq : u.im * u.im ≤ 2 := by omega
  have him_cases := int_sq_le_two_cases him_sq
  rcases u with ⟨a, b⟩
  simp at h4 him_cases
  rcases him_cases with rfl | rfl | rfl
  · have hs : (2 * a + 1) * (2 * a + 1) ≤ 2 := by
      have : (2 * a - -1) = 2 * a + 1 := by omega
      rw [this] at h4; omega
    rcases int_sq_le_two_cases hs with h | h | h
    · have : a = -1 := by omega
      subst this; exact .inr (.inr (.inr (.inr (.inl rfl))))
    · omega
    · have : a = 0 := by omega
      subst this; exact .inr (.inr (.inr (.inl rfl)))
  · have hs : a * a ≤ 2 := by
      have : (2 * a - 0) * (2 * a - 0) = 4 * (a * a) := by grind
      rw [this] at h4; omega
    rcases int_sq_le_two_cases hs with rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · omega
    · exact .inl rfl
  · have hs : (2 * a - 1) * (2 * a - 1) ≤ 2 := by omega
    rcases int_sq_le_two_cases hs with h | h | h
    · have : a = 0 := by omega
      subst this; exact .inr (.inr (.inl rfl))
    · omega
    · have : a = 1 := by omega
      subst this; exact .inr (.inr (.inr (.inr (.inr rfl))))

theorem norm_ne_two (z : EInt) : norm z ≠ 2 := by
  intro h
  have h4 := four_mul_norm z
  rw [h] at h4
  have h1 := int_sq_nonneg (2 * z.re - z.im)
  have him_sq : z.im * z.im ≤ 2 := by omega
  rcases int_sq_le_two_cases him_sq with hb | hb | hb
  · rw [hb] at h4
    have := (int_sq_ne_five_eight (2 * z.re - -1)).1
    omega
  · rw [hb] at h4
    have := (int_sq_ne_five_eight (2 * z.re - 0)).2
    omega
  · rw [hb] at h4
    have := (int_sq_ne_five_eight (2 * z.re - 1)).1
    omega

theorem norm_ge_three_of_nonunit {z : EInt} (hz : z ≠ 0) (hnu : ¬IsUnitE z) :
    3 ≤ norm z := by
  have hp := norm_pos hz
  have hne1 : norm z ≠ 1 := fun h1 => hnu ((isUnitE_iff_norm_eq_one z).mpr h1)
  have hne2 : norm z ≠ 2 := norm_ne_two z
  omega

/-! ### Euclidean Division and Extended GCD (Bézout) in Z[ζ₃] -/

def quo (a b : EInt) : EInt :=
  let n := norm b
  if n = 0 then 0
  else ⟨(a * conj b).re / n, (a * conj b).im / n⟩

def rem (a b : EInt) : EInt := a - b * quo a b

theorem quo_add_rem (a b : EInt) : b * quo a b + rem a b = a := by
  unfold rem; apply ext <;> simp <;> omega

theorem norm_rem_lt (a b : EInt) (hb : b ≠ 0) : norm (rem a b) < norm b := by
  have hn_pos : 0 < norm b := norm_pos hb
  have hn_ne : norm b ≠ 0 := by omega
  let N := norm b
  let u := a * conj b
  have hprod : rem a b * conj b = ⟨u.re % N, u.im % N⟩ := by
    have hrem_mul : rem a b * conj b = u - (b * conj b) * quo a b := by
      unfold rem
      have : (a - b * quo a b) * conj b = a * conj b - (b * conj b) * quo a b := by
        apply ext <;> simp <;> grind
      exact this
    rw [hrem_mul, mul_conj]
    unfold quo
    simp [hn_ne]
    have hN1 := Int.mul_ediv_add_emod (a * conj b).re (norm b)
    have hN2 := Int.mul_ediv_add_emod (a * conj b).im (norm b)
    apply ext <;> simp [u, N] at hN1 hN2 ⊢ <;> omega
  have hr1_lo : 0 ≤ u.re % N := Int.emod_nonneg u.re hn_ne
  have hr1_hi : u.re % N < N := Int.emod_lt_of_pos u.re hn_pos
  have hr2_lo : 0 ≤ u.im % N := Int.emod_nonneg u.im hn_ne
  have hr2_hi : u.im % N < N := Int.emod_lt_of_pos u.im hn_pos
  have hnorm_prod : norm (rem a b) * N < N * N := by
    have heq : norm (rem a b) * N = norm (rem a b * conj b) := by
      rw [norm_mul, norm_conj]
    rw [heq, hprod]
    unfold norm; simp
    by_cases hle : u.re % N ≤ u.im % N
    · have h1 : (u.re % N) * (u.re % N) ≤ (u.re % N) * (u.im % N) :=
        Int.mul_le_mul_of_nonneg_left hle hr1_lo
      have h2 : (u.im % N) * (u.im % N) ≤ (N - 1) * (N - 1) :=
        Int.mul_le_mul (by omega) (by omega) hr2_lo (by omega)
      have h3 : (N - 1) * (N - 1) < N * N := by
        have : N * N - (N - 1) * (N - 1) = 2 * N - 1 := by grind
        omega
      omega
    · have hle2 : u.im % N ≤ u.re % N := by omega
      have h1 : (u.im % N) * (u.im % N) ≤ (u.re % N) * (u.im % N) := by
        have := Int.mul_le_mul_of_nonneg_left hle2 hr2_lo
        have hc : (u.im % N) * (u.re % N) = (u.re % N) * (u.im % N) := by grind
        omega
      have h2 : (u.re % N) * (u.re % N) ≤ (N - 1) * (N - 1) :=
        Int.mul_le_mul (by omega) (by omega) hr1_lo (by omega)
      have h3 : (N - 1) * (N - 1) < N * N := by
        have : N * N - (N - 1) * (N - 1) = 2 * N - 1 := by grind
        omega
      omega
  by_contra hge
  have hge2 : norm b ≤ norm (rem a b) := by omega
  have hmul : N * N ≤ norm (rem a b) * N :=
    Int.mul_le_mul_of_nonneg_right hge2 (by omega)
  omega

/-- Existence of a Bézout GCD in `Z[ζ₃]`. -/
theorem exists_bezout_gcd (a b : EInt) :
    ∃ g u v : EInt, (g ∣ₑ a) ∧ (g ∣ₑ b) ∧ (u * a + v * b = g) := by
  have wf : ∀ n : Nat, ∀ a b : EInt, (norm b).toNat = n →
      ∃ g u v : EInt, (g ∣ₑ a) ∧ (g ∣ₑ b) ∧ (u * a + v * b = g) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hbn
      by_cases hb : b = 0
      · subst hb
        exact ⟨a, 1, 0, dvdE_refl a, dvdE_zero a, by rw [one_mul, zero_mul, add_zero]⟩
      · let r := rem a b
        let q := quo a b
        have hlt_int : norm r < norm b := norm_rem_lt a b hb
        have hr_nn := norm_nonneg r
        have hb_pos := norm_pos hb
        have hlt_nat : (norm r).toNat < n := by omega
        obtain ⟨g, u1, v1, hgb, hgr, hbez⟩ := ih (norm r).toNat hlt_nat b r rfl
        have hga : g ∣ₑ a := by
          rw [← quo_add_rem a b]
          exact dvdE_add (dvdE_mul_right q hgb) hgr
        refine ⟨g, v1, u1 - v1 * q, hga, hgb, ?_⟩
        rw [← hbez]
        have hrem_def : r = a - b * q := rfl
        rw [hrem_def]
        apply ext <;> simp <;> grind
  exact wf (norm b).toNat a b rfl

def IsCoprimeE (a b : EInt) : Prop := ∃ u v : EInt, u * a + v * b = 1

theorem isCoprimeE_symm {a b : EInt} (h : IsCoprimeE a b) : IsCoprimeE b a := by
  rcases h with ⟨u, v, huv⟩
  exact ⟨v, u, by rw [add_comm, huv]⟩

theorem isCoprimeE_iff_no_common_nonunit (a b : EInt) :
    IsCoprimeE a b ↔ ∀ d : EInt, (d ∣ₑ a) → (d ∣ₑ b) → IsUnitE d := by
  constructor
  · rintro ⟨u, v, huv⟩ d ⟨ca, rfl⟩ ⟨cb, rfl⟩
    refine ⟨u * ca + v * cb, ?_⟩
    have : d * (u * ca + v * cb) = u * (d * ca) + v * (d * cb) := by
      apply ext <;> simp <;> grind
    rw [this, huv]
  · intro hcommon
    obtain ⟨g, u, v, hga, hgb, hbez⟩ := exists_bezout_gcd a b
    obtain ⟨w, hgw⟩ := hcommon g hga hgb
    refine ⟨w * u, w * v, ?_⟩
    have : (w * u) * a + (w * v) * b = g * w := by
      rw [← hbez]; apply ext <;> simp <;> grind
    rw [this, hgw]

theorem euclid_dvdE {a b c : EInt} (hcop : IsCoprimeE a b) (hdvd : a ∣ₑ (b * c)) :
    a ∣ₑ c := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨k, hbc⟩
  refine ⟨u * c + v * k, ?_⟩
  have h1 : c = (u * a + v * b) * c := by rw [huv, one_mul]
  have h2 : (u * a + v * b) * c = a * (u * c) + (b * c) * v := by
    apply ext <;> simp <;> grind
  have h3 : a * (u * c) + (a * k) * v = a * (u * c + v * k) := by
    apply ext <;> simp <;> grind
  calc
    c = (u * a + v * b) * c := h1
    _ = a * (u * c) + (b * c) * v := h2
    _ = a * (u * c) + (a * k) * v := by rw [hbc]
    _ = a * (u * c + v * k) := h3

theorem isCoprimeE_mul_left {a b c : EInt} (hab : IsCoprimeE a c) (hbc : IsCoprimeE b c) :
    IsCoprimeE (a * b) c := by
  rcases hab with ⟨u1, v1, h1⟩
  rcases hbc with ⟨u2, v2, h2⟩
  refine ⟨u1 * u2, u1 * a * v2 + v1 * v2 * c + v1 * u2 * b, ?_⟩
  have : (u1 * u2) * (a * b) + (u1 * a * v2 + v1 * v2 * c + v1 * u2 * b) * c =
      (u1 * a + v1 * c) * (u2 * b + v2 * c) := by
    apply ext <;> simp <;> grind
  rw [this, h1, h2, one_mul]

theorem isCoprimeE_mul_right {a b c : EInt} (hab : IsCoprimeE a b) (hac : IsCoprimeE a c) :
    IsCoprimeE a (b * c) :=
  isCoprimeE_symm (isCoprimeE_mul_left (isCoprimeE_symm hab) (isCoprimeE_symm hac))

theorem isCoprimeE_pow_right {a b : EInt} (h : IsCoprimeE a b) : ∀ k : Nat, IsCoprimeE a (b ^ k)
  | 0 => ⟨0, 1, by change 0 * a + 1 * 1 = 1; rw [zero_mul, one_mul, zero_add]⟩
  | k + 1 => by
    rw [pow_succ]
    exact isCoprimeE_mul_right (isCoprimeE_pow_right h k) h

theorem isCoprimeE_pow_left {a b : EInt} (h : IsCoprimeE a b) : ∀ k : Nat, IsCoprimeE (a ^ k) b
  | 0 => ⟨1, 0, by change 1 * 1 + 0 * b = 1; rw [one_mul, zero_mul, add_zero]⟩
  | k + 1 => by
    rw [pow_succ]
    exact isCoprimeE_mul_left (isCoprimeE_pow_left h k) h

theorem isCoprimeE_pow {a b : EInt} (h : IsCoprimeE a b) (m n : Nat) :
    IsCoprimeE (a ^ m) (b ^ n) :=
  isCoprimeE_pow_left (isCoprimeE_pow_right h n) m

/-! ### Prime Elements in Z[ζ₃] and UFD Coprime Power Extraction -/

def IrreducibleE (p : EInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitE p ∧ ∀ x y : EInt, p = x * y → IsUnitE x ∨ IsUnitE y

def PrimeE (p : EInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitE p ∧ ∀ a b : EInt, (p ∣ₑ (a * b)) → (p ∣ₑ a) ∨ (p ∣ₑ b)

theorem primeE_of_irreducibleE {p : EInt} (hirr : IrreducibleE p) : PrimeE p := by
  rcases hirr with ⟨hp0, hpnu, hfac⟩
  refine ⟨hp0, hpnu, ?_⟩
  intro a b hab
  by_cases hpa : p ∣ₑ a
  · exact .inl hpa
  · right
    have hcop : IsCoprimeE p a := by
      rw [isCoprimeE_iff_no_common_nonunit]
      intro d ⟨k, hpk⟩ hda
      rcases hfac d k hpk with hdu | hku
      · exact hdu
      · exfalso
        rcases hku with ⟨kinv, hkinv⟩
        have hpd : p ∣ₑ d := ⟨kinv, by rw [hpk, mul_assoc, hkinv, mul_one]⟩
        exact hpa (dvdE_trans hpd hda)
    exact euclid_dvdE (isCoprimeE_symm (isCoprimeE_symm hcop)) hab

theorem primeE_dvd_pow {p a : EInt} (hp : PrimeE p) : ∀ k : Nat, (p ∣ₑ (a ^ k)) → (p ∣ₑ a)
  | 0 => fun h => by
    exfalso
    rcases h with ⟨c, hc⟩
    exact hp.2.1 ⟨c, hc.symm⟩
  | k + 1 => fun h => by
    rw [pow_succ] at h
    rcases hp.2.2 (a ^ k) a h with hk | ha
    · exact primeE_dvd_pow hp k hk
    · exact ha

theorem exists_primeE_dvd {c : EInt} (hc0 : c ≠ 0) (hcnu : ¬IsUnitE c) :
    ∃ p : EInt, PrimeE p ∧ (p ∣ₑ c) := by
  have wf : ∀ n : Nat, ∀ c : EInt, (norm c).toNat = n → c ≠ 0 → ¬IsUnitE c →
      ∃ p : EInt, PrimeE p ∧ (p ∣ₑ c) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c hcn hc0 hcnu
      by_cases hirr : IrreducibleE c
      · exact ⟨c, primeE_of_irreducibleE hirr, dvdE_refl c⟩
      · unfold IrreducibleE at hirr
        have hsplit : ∃ x y : EInt, c = x * y ∧ ¬IsUnitE x ∧ ¬IsUnitE y := by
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
        have hnx : 3 ≤ norm x := norm_ge_three_of_nonunit hx0 hxnu
        have hny : 3 ≤ norm y := norm_ge_three_of_nonunit hy0 hynu
        have hlt_int : norm x < norm (x * y) := by
          rw [norm_mul]
          have : norm x * 3 ≤ norm x * norm y :=
            Int.mul_le_mul_of_nonneg_left hny (by omega)
          omega
        have hlt_nat : (norm x).toNat < n := by omega
        obtain ⟨p, hp, hpx⟩ := ih (norm x).toNat hlt_nat x rfl hx0 hxnu
        exact ⟨p, hp, dvdE_mul_right y hpx⟩
  exact wf (norm c).toNat c rfl hc0 hcnu

private theorem one_pow_eint : ∀ k : Nat, (1 : EInt) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_pow_eint k, mul_one]

/-- UFD Coprime `k`-th Power Splitting Theorem in `Z[ζ₃]`. -/
theorem coprimeE_mul_eq_unit_mul_pow {a b u c : EInt} {k : Nat}
    (hk : 1 ≤ k) (hcop : IsCoprimeE a b) (hu : IsUnitE u) (heq : a * b = u * (c ^ k)) :
    ∃ u1 a1 u2 b1 : EInt,
      IsUnitE u1 ∧ IsUnitE u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0k : (0 : EInt) ^ k = 0 := by
      cases k with
      | zero => omega
      | succ m => rw [pow_succ, mul_zero]
    rw [h0k, mul_zero] at heq
    rcases mul_eq_zero heq with rfl | rfl
    · have hbu : IsUnitE b := by
        rcases hcop with ⟨x, y, hxy⟩
        rw [mul_zero, zero_add] at hxy
        exact ⟨y, by rw [mul_comm, hxy]⟩
      exact ⟨1, 0, b, 1, ⟨1, one_mul 1⟩, hbu,
             by rw [h0k, mul_zero], by rw [one_pow_eint, mul_one]⟩
    · have hau : IsUnitE a := by
        rcases hcop with ⟨x, y, hxy⟩
        rw [mul_zero, add_zero] at hxy
        exact ⟨x, by rw [mul_comm, hxy]⟩
      exact ⟨a, 1, 1, 0, hau, ⟨1, one_mul 1⟩,
             by rw [one_pow_eint, mul_one], by rw [h0k, mul_zero]⟩
  · have wf : ∀ n : Nat, ∀ a b u c : EInt, (norm c).toNat = n → c ≠ 0 →
        IsCoprimeE a b → IsUnitE u → a * b = u * (c ^ k) →
        ∃ u1 a1 u2 b1 : EInt,
          IsUnitE u1 ∧ IsUnitE u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro a b u c hcn hc0 hcop hu heq
        by_cases hc_unit : IsUnitE c
        · have hab_unit : IsUnitE (a * b) := by
            rw [heq]; exact isUnitE_mul hu (isUnitE_pow hc_unit k)
          have hau : IsUnitE a := isUnitE_of_mul_isUnitE_left hab_unit
          have hbu : IsUnitE b := isUnitE_of_mul_isUnitE_left (by rw [mul_comm]; exact hab_unit)
          exact ⟨a, 1, b, 1, hau, hbu,
                 by rw [one_pow_eint, mul_one], by rw [one_pow_eint, mul_one]⟩
        · obtain ⟨p, hp, c', rfl⟩ := exists_primeE_dvd hc0 hc_unit
          have hc'0 : c' ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
          have hnp : 3 ≤ norm p := norm_ge_three_of_nonunit hp.1 hp.2.1
          have hnc' : 1 ≤ norm c' := norm_pos hc'0
          have hlt_int : norm c' < norm (p * c') := by
            rw [norm_mul]
            have : 3 * norm c' ≤ norm p * norm c' :=
              Int.mul_le_mul_of_nonneg_right hnp (by omega)
            omega
          have hlt_nat : (norm c').toNat < n := by omega
          have hpk_dvd_ab : (p ^ k) ∣ₑ (a * b) := by
            refine ⟨u * (c' ^ k), ?_⟩
            rw [heq, mul_pow]
            apply ext <;> simp <;> grind
          have hp_dvd_ab : p ∣ₑ (a * b) := by
            have hp_dvd_pk : p ∣ₑ (p ^ k) := by
              cases k with
              | zero => omega
              | succ m => exact ⟨p ^ m, by rw [pow_succ, mul_comm]⟩
            exact dvdE_trans hp_dvd_pk hpk_dvd_ab
          have hpk0 : p ^ k ≠ 0 := by
            intro h0
            have hn0 : norm (p ^ k) = 0 := by rw [h0]; rfl
            rw [norm_pow] at hn0
            have hp_pos : 0 < (norm p) ^ k := int_pow_pos (by omega) k
            omega
          rcases hp.2.2 a b hp_dvd_ab with hpa | hpb
          · have hcop_pb : IsCoprimeE p b := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hdp hdb
              exact (isCoprimeE_iff_no_common_nonunit a b).mp hcop d (dvdE_trans hdp hpa) hdb
            have hcop_pkb : IsCoprimeE (p ^ k) b := isCoprimeE_pow_left hcop_pb k
            obtain ⟨a', rfl⟩ := euclid_dvdE hcop_pkb (by rw [mul_comm]; exact hpk_dvd_ab)
            have heq' : a' * b = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              have : (p ^ k) * (a' * b) = ((p ^ k) * a') * b := (mul_assoc _ _ _).symm
              rw [this, heq, mul_pow]
              apply ext <;> simp <;> grind
            have hcop' : IsCoprimeE a' b := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hda' hdb
              exact (isCoprimeE_iff_no_common_nonunit ((p ^ k) * a') b).mp hcop d
                (dvdE_mul_left (p ^ k) hda') hdb
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm c').toNat hlt_nat a' b u c' rfl hc'0 hcop' hu heq'
            refine ⟨u1, p * a1, u2, b1, hu1, hu2, ?_, rfl⟩
            rw [mul_pow]
            apply ext <;> simp <;> grind
          · have hcop_pa : IsCoprimeE p a := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hdp hda
              exact (isCoprimeE_iff_no_common_nonunit a b).mp hcop d hda (dvdE_trans hdp hpb)
            have hcop_pka : IsCoprimeE (p ^ k) a := isCoprimeE_pow_left hcop_pa k
            obtain ⟨b', rfl⟩ := euclid_dvdE hcop_pka hpk_dvd_ab
            have heq' : a * b' = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              have : (p ^ k) * (a * b') = a * ((p ^ k) * b') := by
                apply ext <;> simp <;> grind
              rw [this, heq, mul_pow]
              apply ext <;> simp <;> grind
            have hcop' : IsCoprimeE a b' := by
              rw [isCoprimeE_iff_no_common_nonunit]
              intro d hda hdb'
              exact (isCoprimeE_iff_no_common_nonunit a ((p ^ k) * b')).mp hcop d
                hda (dvdE_mul_left (p ^ k) hdb')
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm c').toNat hlt_nat a b' u c' rfl hc'0 hcop' hu heq'
            refine ⟨u1, a1, u2, p * b1, hu1, hu2, rfl, ?_⟩
            rw [mul_pow]
            apply ext <;> simp <;> grind
    exact wf (norm c).toNat a b u c rfl hc0 hcop hu heq

/-- Three-factor coprime `k`-th power splitting in `Z[ζ₃]`. -/
theorem coprimeE_mul3_eq_unit_mul_pow {a b c u d : EInt} {k : Nat}
    (hk : 1 ≤ k) (hab : IsCoprimeE a b) (hac : IsCoprimeE a c) (hbc : IsCoprimeE b c)
    (hu : IsUnitE u) (heq : a * b * c = u * (d ^ k)) :
    ∃ u1 a1 u2 b1 u3 c1 : EInt,
      IsUnitE u1 ∧ IsUnitE u2 ∧ IsUnitE u3 ∧
      a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) ∧ c = u3 * (c1 ^ k) := by
  have hab_c : IsCoprimeE (a * b) c := isCoprimeE_mul_left hac hbc
  obtain ⟨u12, ab1, u3, c1, hu12, hu3, hab_eq, hc_eq⟩ :=
    coprimeE_mul_eq_unit_mul_pow hk hab_c hu heq
  obtain ⟨u1, a1, u2, b1, hu1, hu2, ha_eq, hb_eq⟩ :=
    coprimeE_mul_eq_unit_mul_pow hk hab hu12 hab_eq
  exact ⟨u1, a1, u2, b1, u3, c1, hu1, hu2, hu3, ha_eq, hb_eq, hc_eq⟩

/-! ### Explicit Primality of ρ and 2 in Z[ζ₃] -/

theorem rho_dvd_iff (z : EInt) : (rho ∣ₑ z) ↔ (z.re + z.im) % 3 = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    simp [rho]; omega
  · intro h
    refine ⟨⟨(2 * z.im - z.re) / 3, (z.im - 2 * z.re) / 3⟩, ?_⟩
    apply ext <;> simp [rho] <;> omega

theorem primeE_rho : PrimeE rho := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hu
    have := (isUnitE_iff_norm_eq_one rho).mp hu
    rw [norm_rho] at this; omega
  · intro a b hab
    rw [rho_dvd_iff] at hab ⊢
    rw [rho_dvd_iff]
    simp at hab
    have hident : (a.re * b.re - a.im * b.im) + (a.re * b.im + a.im * b.re - a.im * b.im) =
        (a.re + a.im) * (b.re + b.im) - 3 * (a.im * b.im) := by grind
    rw [hident] at hab
    have hmod : ((a.re + a.im) * (b.re + b.im)) % 3 = 0 := by omega
    by_cases ha : (a.re + a.im) % 3 = 0
    · exact .inl ha
    · right
      by_contra hb
      have ha1 : (a.re + a.im) % 3 = 1 ∨ (a.re + a.im) % 3 = 2 := by omega
      have hb1 : (b.re + b.im) % 3 = 1 ∨ (b.re + b.im) % 3 = 2 := by omega
      have hmul := Int.mul_emod (a.re + a.im) (b.re + b.im) 3
      rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2 <;> rw [h1, h2] at hmul <;> omega

theorem two_dvd_iff (z : EInt) : (ofInt 2 ∣ₑ z) ↔ (z.re % 2 = 0 ∧ z.im % 2 = 0) := by
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨⟨z.re / 2, z.im / 2⟩, ?_⟩
    apply ext <;> simp <;> omega

theorem primeE_two : PrimeE (ofInt 2) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hu
    have : norm (ofInt 2) = 1 := (isUnitE_iff_norm_eq_one (ofInt 2)).mp hu
    nomatch this
  · intro a b hab
    rw [two_dvd_iff] at hab ⊢
    rw [two_dvd_iff]
    simp at hab
    by_cases ha : a.re % 2 = 0 ∧ a.im % 2 = 0
    · exact .inl ha
    · right
      by_cases hb : b.re % 2 = 0 ∧ b.im % 2 = 0
      · exact hb
      · exfalso
        have ar : a.re % 2 = 0 ∨ a.re % 2 = 1 := by omega
        have ai : a.im % 2 = 0 ∨ a.im % 2 = 1 := by omega
        have br : b.re % 2 = 0 ∨ b.re % 2 = 1 := by omega
        have bi : b.im % 2 = 0 ∨ b.im % 2 = 1 := by omega
        rcases hab with ⟨hr_ab, hi_ab⟩
        have h1 : (a.re * b.re - a.im * b.im) % 2 =
            ((a.re % 2) * (b.re % 2) - (a.im % 2) * (b.im % 2)) % 2 := by
          rw [Int.sub_emod, Int.mul_emod a.re, Int.mul_emod a.im, ← Int.sub_emod]
        have h2 : (a.re * b.im + a.im * b.re - a.im * b.im) % 2 =
            ((a.re % 2) * (b.im % 2) + (a.im % 2) * (b.re % 2) - (a.im % 2) * (b.im % 2)) % 2 := by
          rw [Int.sub_emod, Int.add_emod, Int.mul_emod a.re, Int.mul_emod a.im,
              Int.mul_emod a.im b.im, ← Int.add_emod, ← Int.sub_emod]
        rcases ar with har | har <;> rcases ai with hai | hai <;>
          rcases br with hbr | hbr <;> rcases bi with hbi | hbi <;>
          simp_all

end EInt

/-! ### Elementary Coprime Power Splitting in Nat -/

namespace IntUFD

def IsNatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem exists_nat_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsNatPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsNatPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsNatPrime at hp
      have hcomp : ∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n := by
        by_contra hnone
        apply hp
        refine ⟨hn, ?_⟩
        intro d hdn
        have hd_pos : 0 < d := by
          by_contra hd0
          have h0 : d = 0 := by omega
          subst h0
          rcases hdn with ⟨k, hk⟩
          omega
        have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
        by_cases hd1 : d = 1
        · exact .inl hd1
        · by_cases hdn_eq : d = n
          · exact .inr hdn_eq
          · exfalso; exact hnone ⟨d, hdn, by omega, by omega⟩
      rcases hcomp with ⟨d, hdn, hd2, hdlt⟩
      obtain ⟨p, hpp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

theorem nat_coprime_dvd_of_dvd_mul {a b c : Nat} (hcop : Nat.Coprime a b) (hd : a ∣ b * c) :
    a ∣ c :=
  Nat.Coprime.dvd_of_dvd_mul_left hcop hd

theorem nat_prime_dvd_mul {p a b : Nat} (hp : IsNatPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact .inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      have hgp_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hgp_dvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      rcases hp.2 (Nat.gcd p a) hgp_dvd_p with h1 | hpeq
      · exact h1
      · exfalso; rw [← hpeq] at hpa; exact hpa hgp_dvd_a
    exact nat_coprime_dvd_of_dvd_mul hcop hd

/-- Coprime `k`-th power splitting in `Nat`: if `gcd(a, b) = 1` and `a * b = c ^ k` (`k ≥ 1`),
    then `a = a1 ^ k` and `b = b1 ^ k`. -/
theorem nat_coprime_mul_eq_pow {a b c k : Nat} (hk : 1 ≤ k)
    (hcop : Nat.Coprime a b) (heq : a * b = c ^ k) :
    ∃ a1 b1 : Nat, a = a1 ^ k ∧ b = b1 ^ k := by
  have wf : ∀ m : Nat, ∀ a b : Nat, Nat.Coprime a b → a * b = m ^ k →
      ∃ a1 b1 : Nat, a = a1 ^ k ∧ b = b1 ^ k := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b hcop heq
      by_cases hm0 : m = 0
      · subst hm0
        have h0k : 0 ^ k = 0 := Nat.zero_pow (by omega)
        rw [h0k] at heq
        rcases Nat.mul_eq_zero.mp heq with rfl | rfl
        · have hb1 : b = 1 := by simpa [Nat.Coprime] using hcop
          subst hb1
          exact ⟨0, 1, h0k.symm, (Nat.one_pow k).symm⟩
        · have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
          subst ha1
          exact ⟨1, 0, (Nat.one_pow k).symm, h0k.symm⟩
      · by_cases hm1 : m = 1
        · subst hm1
          rw [Nat.one_pow] at heq
          have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right heq
          have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left heq
          subst ha1; subst hb1
          exact ⟨1, 1, (Nat.one_pow k).symm, (Nat.one_pow k).symm⟩
        · have hm2 : 2 ≤ m := by omega
          obtain ⟨p, hp, c', rfl⟩ := exists_nat_prime_dvd hm2
          have hp2 : 2 ≤ p := hp.1
          have hc'pos : 0 < c' := by
            by_contra h0
            have hz : c' = 0 := by omega
            subst hz; omega
          have hc'_lt : c' < p * c' := by
            have : 1 * c' < p * c' := Nat.mul_lt_mul_of_pos_right (by omega) hc'pos
            omega
          have hpk_dvd : p ^ k ∣ a * b := ⟨c' ^ k, by rw [heq, Nat.mul_pow]⟩
          have hp_dvd : p ∣ a * b := by
            have : p ∣ p ^ k := ⟨p ^ (k - 1), by
              cases k with
              | zero => omega
              | succ r => simp [Nat.pow_succ, Nat.mul_comm]⟩
            exact Nat.dvd_trans this hpk_dvd
          have hpk_pos : 0 < p ^ k := Nat.pow_pos (by omega)
          rcases nat_prime_dvd_mul hp hp_dvd with hpa | hpb
          · have hcop_pb : Nat.Coprime p b := by
              unfold Nat.Coprime
              have hg_p : Nat.gcd p b ∣ p := Nat.gcd_dvd_left p b
              have hg_b : Nat.gcd p b ∣ b := Nat.gcd_dvd_right p b
              rcases hp.2 _ hg_p with h1 | hpeq
              · exact h1
              · exfalso
                have hga : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa (by rwa [← hpeq])
                rw [hcop] at hga
                have := Nat.le_of_dvd (by decide) hga
                omega
            have hcop_pkb : Nat.Coprime (p ^ k) b := Nat.Coprime.pow_left k hcop_pb
            obtain ⟨a', rfl⟩ := nat_coprime_dvd_of_dvd_mul hcop_pkb (by rw [Nat.mul_comm]; exact hpk_dvd)
            have heq' : a' * b = c' ^ k := by
              apply Nat.eq_of_mul_eq_mul_left hpk_pos
              calc
                p ^ k * (a' * b) = (p ^ k * a') * b := (Nat.mul_assoc _ _ _).symm
                _ = (p * c') ^ k := heq
                _ = p ^ k * c' ^ k := Nat.mul_pow p c' k
            have hcop' : Nat.Coprime a' b :=
              Nat.Coprime.coprime_dvd_left (⟨p ^ k, Nat.mul_comm _ _⟩ : a' ∣ p ^ k * a') hcop
            obtain ⟨a1, b1, rfl, rfl⟩ := ih c' hc'_lt a' b hcop' heq'
            exact ⟨p * a1, b1, (Nat.mul_pow p a1 k).symm, rfl⟩
          · have hcop_pa : Nat.Coprime p a := by
              unfold Nat.Coprime
              have hg_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
              have hg_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
              rcases hp.2 _ hg_p with h1 | hpeq
              · exact h1
              · exfalso
                have hgb : p ∣ Nat.gcd a b := Nat.dvd_gcd (by rwa [← hpeq]) hpb
                rw [hcop] at hgb
                have := Nat.le_of_dvd (by decide) hgb
                omega
            have hcop_pka : Nat.Coprime (p ^ k) a := Nat.Coprime.pow_left k hcop_pa
            obtain ⟨b', rfl⟩ := nat_coprime_dvd_of_dvd_mul hcop_pka hpk_dvd
            have heq' : a * b' = c' ^ k := by
              apply Nat.eq_of_mul_eq_mul_left hpk_pos
              calc
                p ^ k * (a * b') = a * (p ^ k * b') := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (p ^ k) a, Nat.mul_assoc]
                _ = (p * c') ^ k := heq
                _ = p ^ k * c' ^ k := Nat.mul_pow p c' k
            have hcop' : Nat.Coprime a b' :=
              Nat.Coprime.coprime_dvd_right (⟨p ^ k, Nat.mul_comm _ _⟩ : b' ∣ p ^ k * b') hcop
            obtain ⟨a1, b1, rfl, rfl⟩ := ih c' hc'_lt a b' hcop' heq'
            exact ⟨a1, p * b1, rfl, (Nat.mul_pow p b1 k).symm⟩
  exact wf c a b hcop heq

end IntUFD

end EisensteinCatalan
