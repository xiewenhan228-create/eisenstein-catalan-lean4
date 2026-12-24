module

/-
  EisensteinCatalan/Z12BranchA.lean
  Part II (Stage 3): Complete pure-kernel exclusion of Branch A (`w.im ≠ 0`)
  via reflection-verified homogeneous polynomial cones, unimodular continued-fraction
  repulsion ladders (`p ∈ {5, 7, 11, 13, 17, 19}`), and balanced binary-tree small-norm
  exhaustion across all 16 primes `5 ≤ p ≤ 61`, followed by complete assembly of the
  previously open `Z[ζ₁₂]` classical Catalan subfamily `β² + 1 = α^m` (`gcd(m, 6) = 1`).

  100% self-contained on top of core Lean 4 Init + Basic + UnitsAndATGBound + Z12Int + Z12BranchB,
  zero Mathlib dependencies, zero sorry, zero native_decide, zero custom axioms.
-/

public import EisensteinCatalan.Basic
public import EisensteinCatalan.UnitsAndATGBound
public import EisensteinCatalan.PrimeExponents
public import EisensteinCatalan.EllipticIsogeny
public import EisensteinCatalan.Z12Int
public import EisensteinCatalan.Z12BranchB

@[expose] public section

namespace EisensteinCatalan

open EInt

/-! ## Section 1: `Int` Power Helpers, `GInt` Symmetries & Master Degree-`4p` Tube Inequality -/

private theorem z12a_int_pow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (z12a_int_pow_nonneg ha k) ha

private theorem z12a_int_pow_add (a : Int) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, z12a_int_pow_add a m n, Int.mul_assoc]

private theorem z12a_int_pow_mul (a : Int) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.mul_succ, z12a_int_pow_add, Int.pow_succ, z12a_int_pow_mul a m n]

private theorem z12a_int_mul_pow (a b : Int) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, z12a_int_mul_pow a b k]
    grind

private theorem z12a_int_pow_mono_exp {a : Int} (ha : 1 ≤ a) :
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

private theorem gInt_conj_mul (z w : GInt) :
    GInt.conj (z * w) = GInt.conj z * GInt.conj w := by
  apply GInt.ext <;> simp <;> grind

private theorem gInt_conj_pow (z : GInt) : ∀ k : Nat, GInt.conj (z ^ k) = (GInt.conj z) ^ k
  | 0 => by apply GInt.ext <;> simp
  | k + 1 => by rw [GInt.pow_succ, GInt.pow_succ, gInt_conj_mul, gInt_conj_pow z k]

private theorem gInt_neg_mul (z w : GInt) : (-z) * w = -(z * w) := by
  apply GInt.ext <;> simp <;> grind

private theorem gInt_mul_neg (z w : GInt) : z * (-w) = -(z * w) := by
  apply GInt.ext <;> simp <;> grind

private theorem gInt_neg_odd_pow (z : GInt) : ∀ m : Nat, (-z) ^ (2 * m + 1) = -(z ^ (2 * m + 1))
  | 0 => by apply GInt.ext <;> simp
  | m + 1 => by
    have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    have hnn : ∀ u : GInt, -(-u) = u := fun u => by apply GInt.ext <;> simp <;> omega
    rw [hexp, GInt.pow_succ (-z) ((2 * m + 1) + 1), GInt.pow_succ (-z) (2 * m + 1),
        gInt_neg_odd_pow z m, GInt.pow_succ z ((2 * m + 1) + 1), GInt.pow_succ z (2 * m + 1)]
    simp only [gInt_neg_mul, gInt_mul_neg, hnn]

private theorem gInt_pure_im_odd_pow_re_zero (v : Int) :
    ∀ m : Nat, ((⟨0, v⟩ : GInt) ^ (2 * m + 1)).re = 0
  | 0 => by simp
  | m + 1 => by
    have ih := gInt_pure_im_odd_pow_re_zero v m
    have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hexp, GInt.pow_succ _ ((2 * m + 1) + 1), GInt.pow_succ _ (2 * m + 1)]
    rw [GInt.mul_re, GInt.mul_re, GInt.mul_im, ih]
    simp

/-- Quadrant symmetry & degree-`4p` tube inequality:
    Any `w : GInt` with `w.im ≠ 0`, `13 ≤ N(w)` and `4 * ((w^p).re + 1) - (w^p).im² = 3 * b²`
    (`5 ≤ p` odd) has `w.re ≠ 0` and yields positive integers `1 ≤ x, 1 ≤ y` with
    `x² + y² = N(w)` and `((⟨x, y⟩^p).im)⁴ ≤ 64 * (x² + y²)^p`. -/
theorem branchA_quadrant_tube_reduction {w : GInt} {p : Nat} {b : Int}
    (hp5 : 5 ≤ p) (hodd : p % 2 = 1)
    (hge13 : 13 ≤ GInt.norm w) (him_ne : w.im ≠ 0)
    (hconic : 4 * ((w ^ p).re + 1) - (w ^ p).im * (w ^ p).im = 3 * (b * b)) :
    ∃ x y : Int,
      1 ≤ x ∧ 1 ≤ y ∧
      x * x + y * y = GInt.norm w ∧
      (((⟨x, y⟩ : GInt) ^ p).im) ^ (4 : Nat) ≤ 64 * ((x * x + y * y) ^ p) := by
  have hb2_nn : 0 ≤ b * b := int_sq_nonneg b
  have him2_le : (w ^ p).im * (w ^ p).im ≤ 4 * ((w ^ p).re + 1) := by omega
  have hnorm_ge : (13 : Int) ^ (5 : Nat) ≤ (GInt.norm w) ^ p := by
    have h1 : (13 : Int) ^ (5 : Nat) ≤ (13 : Int) ^ p :=
      z12a_int_pow_mono_exp (by decide) hp5
    have h2 : (13 : Int) ^ p ≤ (GInt.norm w) ^ p :=
      int_pow_ge_of_ge (by decide) hge13 p
    omega
  have h13_5 : (13 : Int) ^ (5 : Nat) = 371293 := by decide
  have hnorm_wp : (w ^ p).re * (w ^ p).re + (w ^ p).im * (w ^ p).im = (GInt.norm w) ^ p := by
    rw [← GInt.norm_pow]; rfl
  have hre_ne : w.re ≠ 0 := by
    intro hre0
    have hw_eq : w = ⟨0, w.im⟩ := GInt.ext hre0 rfl
    have hp_split : p = 2 * (p / 2) + 1 := by omega
    have hwp_re0 : (w ^ p).re = 0 := by
      rw [hw_eq, hp_split]
      exact gInt_pure_im_odd_pow_re_zero w.im (p / 2)
    rw [hwp_re0] at him2_le hnorm_wp
    omega
  have hwp_re_ge1 : 1 ≤ (w ^ p).re := by
    by_contra hle0
    have him2_nn : 0 ≤ (w ^ p).im * (w ^ p).im := int_sq_nonneg (w ^ p).im
    have hcases : (w ^ p).re = -1 ∨ (w ^ p).re = 0 := by omega
    rcases hcases with h | h <;> rw [h] at him2_le hnorm_wp <;> omega
  have him2_nn : 0 ≤ (w ^ p).im * (w ^ p).im := int_sq_nonneg (w ^ p).im
  have him2_le8 : (w ^ p).im * (w ^ p).im ≤ 8 * (w ^ p).re := by omega
  have hsq_le : ((w ^ p).im * (w ^ p).im) * ((w ^ p).im * (w ^ p).im) ≤
      (8 * (w ^ p).re) * (8 * (w ^ p).re) :=
    Int.mul_le_mul him2_le8 him2_le8 him2_nn (by omega)
  have hpow4_id : ((w ^ p).im) ^ (4 : Nat) =
      ((w ^ p).im * (w ^ p).im) * ((w ^ p).im * (w ^ p).im) := by
    simp [Int.pow_succ]; grind
  have h8_id : (8 * (w ^ p).re) * (8 * (w ^ p).re) = 64 * ((w ^ p).re * (w ^ p).re) := by grind
  have htube4 : ((w ^ p).im) ^ (4 : Nat) ≤ 64 * ((GInt.norm w) ^ p) := by omega
  let x : Int := if 0 ≤ w.re then w.re else -w.re
  let y : Int := if 0 ≤ w.im then w.im else -w.im
  have hx1 : 1 ≤ x := by dsimp [x]; omega
  have hy1 : 1 ≤ y := by dsimp [y]; omega
  have hnorm_xy : x * x + y * y = GInt.norm w := by
    unfold GInt.norm
    dsimp [x, y]
    by_cases hr : 0 ≤ w.re <;> by_cases hi : 0 ≤ w.im <;> simp [hr, hi] <;> grind
  have hp_split : p = 2 * (p / 2) + 1 := by omega
  have him_sq_eq : ((⟨x, y⟩ : GInt) ^ p).im * ((⟨x, y⟩ : GInt) ^ p).im =
      (w ^ p).im * (w ^ p).im := by
    dsimp [x, y]
    by_cases hr : 0 ≤ w.re
    · by_cases hi : 0 ≤ w.im
      · simp only [hr, hi, ↓reduceIte]
      · simp only [hr, hi, ↓reduceIte]
        have hxy : (⟨w.re, -w.im⟩ : GInt) = GInt.conj w := by cases w; rfl
        rw [hxy, ← gInt_conj_pow]; simp; grind
    · by_cases hi : 0 ≤ w.im
      · simp only [hr, hi, ↓reduceIte]
        have hxy : (⟨-w.re, w.im⟩ : GInt) = -(GInt.conj w) := by
          cases w; apply GInt.ext <;> simp
        rw [hxy, hp_split, gInt_neg_odd_pow, ← hp_split, ← gInt_conj_pow]; simp
      · simp only [hr, hi, ↓reduceIte]
        have hxy : (⟨-w.re, -w.im⟩ : GInt) = -w := by cases w; rfl
        rw [hxy, hp_split, gInt_neg_odd_pow, ← hp_split]; simp; grind
  have him_pow4_eq : (((⟨x, y⟩ : GInt) ^ p).im) ^ (4 : Nat) = ((w ^ p).im) ^ (4 : Nat) := by
    have e1 : (((⟨x, y⟩ : GInt) ^ p).im) ^ (4 : Nat) =
        (((⟨x, y⟩ : GInt) ^ p).im * ((⟨x, y⟩ : GInt) ^ p).im) *
        (((⟨x, y⟩ : GInt) ^ p).im * ((⟨x, y⟩ : GInt) ^ p).im) := by
      simp [Int.pow_succ]; grind
    rw [e1, him_sq_eq, ← hpow4_id]
  refine ⟨x, y, hx1, hy1, hnorm_xy, ?_⟩
  rw [him_pow4_eq, hnorm_xy]
  exact htube4

/-! ## Section 2: Reflection-Verified Homogeneous Polynomial Engine (`List Int`) -/

namespace BranchACert

/-- Evaluates `[c₀, c₁, ..., c_d]` as the homogeneous polynomial `∑_{k=0}^d c_k x^(d-k) y^k`. -/
def evalHom : List Int → Int → Int → Int
  | [], _, _ => 0
  | c :: cs, x, y => c * (x ^ cs.length) + y * evalHom cs x y

def polyScale (s : Int) (A : List Int) : List Int :=
  A.map (fun c => s * c)

theorem polyScale_length (s : Int) (A : List Int) : (polyScale s A).length = A.length :=
  List.length_map _

theorem evalHom_scale (s : Int) : ∀ (A : List Int) (x y : Int),
    evalHom (polyScale s A) x y = s * evalHom A x y
  | [], _, _ => by simp [polyScale, evalHom]
  | c :: cs, x, y => by
    have hcons : polyScale s (c :: cs) = (s * c) :: polyScale s cs := rfl
    rw [hcons]
    unfold evalHom
    rw [polyScale_length, evalHom_scale s cs x y]
    grind

def polyAdd : List Int → List Int → List Int
  | [], [] => []
  | a :: as, b :: bs => (a + b) :: polyAdd as bs
  | A, _ => A

theorem polyAdd_length : ∀ {A B : List Int}, A.length = B.length →
    (polyAdd A B).length = A.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [List.length_cons] at h
    simp [polyAdd, polyAdd_length (by omega : as.length = bs.length)]

theorem evalHom_add : ∀ {A B : List Int}, A.length = B.length →
    ∀ (x y : Int), evalHom (polyAdd A B) x y = evalHom A x y + evalHom B x y
  | [], [], _, _, _ => by simp [polyAdd, evalHom]
  | a :: as, b :: bs, h, x, y => by
    have hlen : as.length = bs.length := by simp at h; omega
    simp only [polyAdd, evalHom, polyAdd_length hlen, ← hlen]
    rw [evalHom_add hlen x y]
    grind

def polySub (A B : List Int) : List Int :=
  polyAdd A (polyScale (-1) B)

theorem polySub_length {A B : List Int} (h : A.length = B.length) :
    (polySub A B).length = A.length :=
  polyAdd_length (by rw [polyScale_length]; exact h)

theorem evalHom_sub {A B : List Int} (h : A.length = B.length) (x y : Int) :
    evalHom (polySub A B) x y = evalHom A x y - evalHom B x y := by
  unfold polySub
  rw [evalHom_add (by rw [polyScale_length]; exact h), evalHom_scale]
  omega

def checkAllNonneg : List Int → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && checkAllNonneg cs

theorem evalHom_nonneg : ∀ (A : List Int) {x y : Int},
    checkAllNonneg A = true → 0 ≤ x → 0 ≤ y → 0 ≤ evalHom A x y
  | [], _, _, _, _, _ => by simp [evalHom]
  | c :: cs, x, y, hall, hx, hy => by
    unfold checkAllNonneg at hall
    have hc : 0 ≤ c := by
      cases hd : decide (0 ≤ c) with
      | false => rw [hd] at hall; simp at hall
      | true => exact of_decide_eq_true hd
    have hcs : checkAllNonneg cs = true := by
      have hd : decide (0 ≤ c) = true := decide_eq_true hc
      rw [hd] at hall; simpa using hall
    unfold evalHom
    have h1 : 0 ≤ c * (x ^ cs.length) := Int.mul_nonneg hc (z12a_int_pow_nonneg hx cs.length)
    have h2 : 0 ≤ y * evalHom cs x y := Int.mul_nonneg hy (evalHom_nonneg cs hcs hx hy)
    omega

theorem evalHom_homog : ∀ (A : List Int), 1 ≤ A.length →
    ∀ (t x y : Int), evalHom A (t * x) (t * y) = (t ^ (A.length - 1)) * evalHom A x y
  | [], h, _, _, _ => by simp at h
  | [c], _, t, x, y => by simp [evalHom]
  | c :: a :: as, _, t, x, y => by
    have ih := evalHom_homog (a :: as) (by simp) t x y
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    unfold evalHom
    rw [ih]
    simp only [List.length_cons]
    rw [z12a_int_mul_pow t x (as.length + 1), Int.pow_succ t as.length]
    grind

def polyAppendZero (B : List Int) : List Int := B ++ [0]

theorem polyAppendZero_length (B : List Int) :
    (polyAppendZero B).length = B.length + 1 := by
  simp [polyAppendZero]

theorem evalHom_appendZero : ∀ (B : List Int) (x y : Int),
    evalHom (polyAppendZero B) x y = x * evalHom B x y
  | [], x, y => by simp [polyAppendZero, evalHom]
  | b :: bs, x, y => by
    have ih := evalHom_appendZero bs x y
    have hcons : polyAppendZero (b :: bs) = b :: polyAppendZero bs := rfl
    rw [hcons]
    unfold evalHom
    rw [polyAppendZero_length, Int.pow_succ x bs.length, ih]
    grind

/-- Single-pass spine-forcing multiplication of homogeneous `B` by `(p * x + q * y)`. -/
def mulLinearAux (p q prev : Int) : List Int → List Int
  | [] => [prev]
  | b :: bs => (prev + p * b) :: mulLinearAux p q (q * b) bs

theorem mulLinearAux_length (p q : Int) : ∀ (B : List Int) (prev : Int),
    (mulLinearAux p q prev B).length = B.length + 1
  | [], _ => rfl
  | _ :: bs, prev => by simp [mulLinearAux, mulLinearAux_length p q bs]

theorem evalHom_mulLinearAux (p q : Int) : ∀ (B : List Int) (prev x y : Int),
    evalHom (mulLinearAux p q prev B) x y =
      prev * (x ^ B.length) + (p * x + q * y) * evalHom B x y
  | [], prev, x, y => by simp [mulLinearAux, evalHom]
  | b :: bs, prev, x, y => by
    have ih := evalHom_mulLinearAux p q bs (q * b) x y
    simp only [mulLinearAux, evalHom, mulLinearAux_length, List.length_cons, Int.pow_succ, ih]
    grind

/-- Multiplies homogeneous `B` by `(p * x + q * y)`. -/
def mulLinear (p q : Int) (B : List Int) : List Int :=
  mulLinearAux p q 0 B

theorem mulLinear_length (p q : Int) (B : List Int) :
    (mulLinear p q B).length = B.length + 1 :=
  mulLinearAux_length p q B 0

theorem evalHom_mulLinear (p q : Int) (B : List Int) (x y : Int) :
    evalHom (mulLinear p q B) x y = (p * x + q * y) * evalHom B x y := by
  unfold mulLinear
  rw [evalHom_mulLinearAux, Int.zero_mul, Int.zero_add]

def powLinear (p q : Int) : Nat → List Int
  | 0 => [1]
  | d + 1 => mulLinear p q (powLinear p q d)

theorem powLinear_length (p q : Int) : ∀ d : Nat, (powLinear p q d).length = d + 1
  | 0 => rfl
  | d + 1 => by rw [powLinear, mulLinear_length, powLinear_length p q d]

theorem evalHom_powLinear (p q : Int) : ∀ (d : Nat) (u1 u2 : Int),
    evalHom (powLinear p q d) u1 u2 = (p * u1 + q * u2) ^ d
  | 0, _, _ => by simp [powLinear, evalHom]
  | d + 1, u1, u2 => by
    rw [powLinear, evalHom_mulLinear, evalHom_powLinear p q d u1 u2, Int.pow_succ]
    grind

def binomPoly (d : Nat) : List Int := powLinear 1 1 d

theorem binomPoly_length (d : Nat) : (binomPoly d).length = d + 1 :=
  powLinear_length 1 1 d

theorem evalHom_binomPoly (d : Nat) (u1 u2 : Int) :
    evalHom (binomPoly d) u1 u2 = (u1 + u2) ^ d := by
  unfold binomPoly
  rw [evalHom_powLinear]
  simp

/-- Composes homogeneous `A` with `(b1 * u1 + b2 * u2, a1 * u1 + a2 * u2)`. -/
def composeLinear : List Int → Int → Int → Int → Int → List Int
  | [], _, _, _, _ => []
  | [c], _, _, _, _ => [c]
  | c :: a :: as, b1, b2, a1, a2 =>
    polyAdd (polyScale c (powLinear b1 b2 (a :: as).length))
            (mulLinear a1 a2 (composeLinear (a :: as) b1 b2 a1 a2))

theorem composeLinear_length : ∀ (A : List Int) (b1 b2 a1 a2 : Int),
    (composeLinear A b1 b2 a1 a2).length = A.length
  | [], _, _, _, _ => rfl
  | [_], _, _, _, _ => rfl
  | c :: a :: as, b1, b2, a1, a2 => by
    have ih := composeLinear_length (a :: as) b1 b2 a1 a2
    unfold composeLinear
    rw [polyAdd_length]
    · rw [polyScale_length, powLinear_length]; rfl
    · rw [polyScale_length, powLinear_length, mulLinear_length, ih]

theorem evalHom_composeLinear : ∀ (A : List Int) (b1 b2 a1 a2 u1 u2 : Int),
    evalHom (composeLinear A b1 b2 a1 a2) u1 u2 =
      evalHom A (b1 * u1 + b2 * u2) (a1 * u1 + a2 * u2)
  | [], _, _, _, _, _, _ => rfl
  | [c], _, _, _, _, _, _ => by simp [composeLinear, evalHom]
  | c :: a :: as, b1, b2, a1, a2, u1, u2 => by
    have ih := evalHom_composeLinear (a :: as) b1 b2 a1 a2 u1 u2
    have hlen : (polyScale c (powLinear b1 b2 (a :: as).length)).length =
        (mulLinear a1 a2 (composeLinear (a :: as) b1 b2 a1 a2)).length := by
      rw [polyScale_length, powLinear_length, mulLinear_length, composeLinear_length]
    unfold composeLinear
    rw [evalHom_add hlen, evalHom_scale, evalHom_powLinear, evalHom_mulLinear, ih]
    rfl

def polyMonoX (c : Int) : Nat → List Int
  | 0 => [c]
  | d + 1 => polyAppendZero (polyMonoX c d)

theorem polyMonoX_length (c : Int) : ∀ d : Nat, (polyMonoX c d).length = d + 1
  | 0 => rfl
  | d + 1 => by rw [polyMonoX, polyAppendZero_length, polyMonoX_length c d]

theorem evalHom_polyMonoX (c : Int) : ∀ (d : Nat) (x y : Int),
    evalHom (polyMonoX c d) x y = c * (x ^ d)
  | 0, _, _ => by simp [polyMonoX, evalHom]
  | d + 1, x, y => by
    rw [polyMonoX, evalHom_appendZero, evalHom_polyMonoX c d x y, Int.pow_succ]
    grind

/-! ### Linear-Time Call-by-Name-Safe Single-Pass `GInt` Power Polynomials `reImPoly` -/

def stepReIm (prevR prevI : Int) : List Int → List Int → List Int × List Int
  | [], [] => ([-prevI], [prevR])
  | r :: rs, i :: is =>
    match stepReIm r i rs is with
    | (nextR, nextI) => ((r - prevI) :: nextR, (i + prevR) :: nextI)
  | _, _ => ([], [])

theorem stepReIm_length : ∀ {R I : List Int}, R.length = I.length →
    ∀ (prevR prevI : Int),
      (stepReIm prevR prevI R I).1.length = R.length + 1 ∧
      (stepReIm prevR prevI R I).2.length = R.length + 1
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | r :: rs, i :: is, h, prevR, prevI => by
    have hlen : rs.length = is.length := by simp at h; omega
    have ⟨h1, h2⟩ := stepReIm_length hlen r i
    unfold stepReIm
    cases hs : stepReIm r i rs is with
    | mk nextR nextI =>
      rw [hs] at h1 h2
      simp only [List.length_cons] at h1 h2 ⊢
      exact ⟨by omega, by omega⟩

theorem evalHom_stepReIm : ∀ {R I : List Int}, R.length = I.length →
    ∀ (prevR prevI x y : Int),
      evalHom (stepReIm prevR prevI R I).1 x y =
        (-prevI) * (x ^ R.length) + x * evalHom R x y - y * evalHom I x y ∧
      evalHom (stepReIm prevR prevI R I).2 x y =
        prevR * (x ^ R.length) + x * evalHom I x y + y * evalHom R x y
  | [], [], _, prevR, prevI, x, y => by
    simp [stepReIm, evalHom]
  | r :: rs, i :: is, h, prevR, prevI, x, y => by
    have hlen : rs.length = is.length := by simp at h; omega
    have ⟨hlen1, hlen2⟩ := stepReIm_length hlen r i
    have ⟨ih1, ih2⟩ := evalHom_stepReIm hlen r i x y
    unfold stepReIm
    cases hs : stepReIm r i rs is with
    | mk nextR nextI =>
      rw [hs] at hlen1 hlen2 ih1 ih2
      dsimp only at hlen1 hlen2 ih1 ih2 ⊢
      unfold evalHom
      rw [hlen1, hlen2, ← hlen, ih1, ih2]
      simp only [List.length_cons, Int.pow_succ]
      exact ⟨by grind, by grind⟩

def reImPoly : Nat → List Int × List Int
  | 0 => ([1], [0])
  | k + 1 =>
    match reImPoly k with
    | (R, I) => stepReIm 0 0 R I

def rePoly (k : Nat) : List Int := (reImPoly k).1
def imPoly (k : Nat) : List Int := (reImPoly k).2

theorem reImPoly_length : ∀ k : Nat, (rePoly k).length = k + 1 ∧ (imPoly k).length = k + 1
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    have ⟨hr, hi⟩ := reImPoly_length k
    unfold rePoly imPoly reImPoly
    cases hri : reImPoly k with
    | mk R I =>
      have hr' : R.length = k + 1 := by unfold rePoly at hr; rw [hri] at hr; exact hr
      have hi' : I.length = k + 1 := by unfold imPoly at hi; rw [hri] at hi; exact hi
      have hlen : R.length = I.length := by omega
      have ⟨h1, h2⟩ := stepReIm_length hlen 0 0
      dsimp only
      omega

theorem evalHom_reImPoly : ∀ (k : Nat) (x y : Int),
    evalHom (rePoly k) x y = ((⟨x, y⟩ : GInt) ^ k).re ∧
    evalHom (imPoly k) x y = ((⟨x, y⟩ : GInt) ^ k).im
  | 0, x, y => by simp [rePoly, imPoly, reImPoly, evalHom]
  | k + 1, x, y => by
    have ⟨hr_len, hi_len⟩ := reImPoly_length k
    have ⟨ihr, ihi⟩ := evalHom_reImPoly k x y
    unfold rePoly imPoly reImPoly
    cases hri : reImPoly k with
    | mk R I =>
      have hr' : R.length = k + 1 := by unfold rePoly at hr_len; rw [hri] at hr_len; exact hr_len
      have hi' : I.length = k + 1 := by unfold imPoly at hi_len; rw [hri] at hi_len; exact hi_len
      have ihr' : evalHom R x y = ((⟨x, y⟩ : GInt) ^ k).re := by
        unfold rePoly at ihr; rw [hri] at ihr; exact ihr
      have ihi' : evalHom I x y = ((⟨x, y⟩ : GInt) ^ k).im := by
        unfold imPoly at ihi; rw [hri] at ihi; exact ihi
      have ⟨e1, e2⟩ := evalHom_stepReIm (by omega : R.length = I.length) 0 0 x y
      dsimp only
      rw [e1, e2, ihr', ihi', GInt.pow_succ]
      simp; exact ⟨by grind, by grind⟩

/-! ## Section 3: Untrusted Witness Builders & Verified Sector / Ladder Soundness -/

@[inline] def forceInt (z : Int) (k : Int → α) : α :=
  match z with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

def zipMinDiv : List Int → List Int → Int
  | [c], [b] => c / b
  | c :: cs, b :: bs =>
    forceInt (c / b) fun q =>
    forceInt (zipMinDiv cs bs) fun m =>
    if q < m then q else m
  | _, _ => 0

def divByLinearAux (P Q prevH : Int) : List Int → List Int
  | [] => []
  | [_] => []
  | nk :: rest =>
    forceInt ((Q * prevH - nk) / P) fun hk =>
    hk :: divByLinearAux P Q hk rest

def computeRungPoly (gP : List Int) (P Q : Int) : Int × List Int :=
  let d := gP.length - 1
  let aPQ := evalHom gP Q P
  let num := polySub (polyScale (Q ^ d) gP) (polyMonoX aPQ d)
  (aPQ, divByLinearAux P Q 0 num)

structure RungCert where
  xLo : Int
  xHi : Int
  P   : Int
  Q   : Int
  U   : Int
  V   : Int
  sgn : Int
  deriving Repr

inductive SectorCert where
  | gap0   (a1 b1 a2 b2 sgn uCut : Int)
  | gapPos (a1 b1 a2 b2 sgn uCut : Int)
  | root   (a1 b1 : Int) (rungs : List RungCert)
  deriving Repr

structure PrimeCert where
  p       : Nat
  maxNw   : Int
  maxR    : Int
  smallNw : Int
  smallR  : Int
  sectors : List SectorCert
  deriving Repr

def sectorBounds : SectorCert → Int × Int × Int × Int
  | .gap0 a1 b1 a2 b2 _ _   => (a1, b1, a2, b2)
  | .gapPos a1 b1 a2 b2 _ _ => (a1, b1, a2, b2)
  | .root a1 b1 _           => (a1, b1, a1 + 1, b1)

/-- Convexity of norm on cone: `Δ² (x² + y²) ≤ max(b1²+a1², b2²+a2²) * (u1 + u2)²`. -/
private theorem cone_norm_upper {a1 b1 a2 b2 x y : Int}
    (h1 : a1 * x ≤ b1 * y) (h2 : b2 * y ≤ a2 * x) :
    ((a2 * b1 - a1 * b2) * (a2 * b1 - a1 * b2)) * (x * x + y * y) ≤
      (if b1 * b1 + a1 * a1 ≤ b2 * b2 + a2 * a2
       then b2 * b2 + a2 * a2 else b1 * b1 + a1 * a1) *
      (((a2 * x - b2 * y) + (b1 * y - a1 * x)) * ((a2 * x - b2 * y) + (b1 * y - a1 * x))) := by
  let Δ := a2 * b1 - a1 * b2
  let u1 := a2 * x - b2 * y
  let u2 := b1 * y - a1 * x
  let n1 := b1 * b1 + a1 * a1
  let n2 := b2 * b2 + a2 * a2
  let S2 := if n1 ≤ n2 then n2 else n1
  change (Δ * Δ) * (x * x + y * y) ≤ S2 * ((u1 + u2) * (u1 + u2))
  have hu1 : 0 ≤ u1 := by dsimp [u1]; omega
  have hu2 : 0 ≤ u2 := by dsimp [u2]; omega
  have hn1 : n1 ≤ S2 := by dsimp [S2]; split <;> omega
  have hn2 : n2 ≤ S2 := by dsimp [S2]; split <;> omega
  have hdx : Δ * x = b1 * u1 + b2 * u2 := by dsimp [Δ, u1, u2]; grind
  have hdy : Δ * y = a1 * u1 + a2 * u2 := by dsimp [Δ, u1, u2]; grind
  have hexp : (Δ * Δ) * (x * x + y * y) =
      n1 * (u1 * u1) + (n1 + n2 - ((b1 - b2) * (b1 - b2) + (a1 - a2) * (a1 - a2))) * (u1 * u2) +
      n2 * (u2 * u2) := by
    have hl : (Δ * Δ) * (x * x + y * y) = (Δ * x) * (Δ * x) + (Δ * y) * (Δ * y) := by grind
    rw [hl, hdx, hdy]
    dsimp [n1, n2]
    grind
  have hdiff_nn : 0 ≤ (b1 - b2) * (b1 - b2) + (a1 - a2) * (a1 - a2) := by
    have s1 := int_sq_nonneg (b1 - b2)
    have s2 := int_sq_nonneg (a1 - a2)
    omega
  have hcross_le : n1 + n2 - ((b1 - b2) * (b1 - b2) + (a1 - a2) * (a1 - a2)) ≤ 2 * S2 := by omega
  have t1 : n1 * (u1 * u1) ≤ S2 * (u1 * u1) :=
    Int.mul_le_mul_of_nonneg_right hn1 (int_sq_nonneg u1)
  have t2 : (n1 + n2 - ((b1 - b2) * (b1 - b2) + (a1 - a2) * (a1 - a2))) * (u1 * u2) ≤
      (2 * S2) * (u1 * u2) :=
    Int.mul_le_mul_of_nonneg_right hcross_le (Int.mul_nonneg hu1 hu2)
  have t3 : n2 * (u2 * u2) ≤ S2 * (u2 * u2) :=
    Int.mul_le_mul_of_nonneg_right hn2 (int_sq_nonneg u2)
  have hrhs : S2 * ((u1 + u2) * (u1 + u2)) =
      S2 * (u1 * u1) + (2 * S2) * (u1 * u2) + S2 * (u2 * u2) := by grind
  rw [hexp, hrhs]
  omega

private theorem int_pow4_ge_of_abs_ge {A B : Int} (hB : 0 ≤ B)
    (h : B ≤ A ∨ B ≤ -A) : B ^ (4 : Nat) ≤ A ^ (4 : Nat) := by
  rcases h with h1 | h1
  · exact int_pow_ge_of_ge hB h1 4
  · have hm : (-A) ^ (4 : Nat) = A ^ (4 : Nat) := by simp [Int.pow_succ]; grind
    rw [← hm]
    exact int_pow_ge_of_ge hB h1 4

def checkRung (p : Nat) (gP : List Int) (smallNw a1 B : Int) (r : RungCert) : Bool :=
  let a2 := a1 + 1
  let (aPQ, hPoly) := computeRungPoly gP r.P r.Q
  let hCone := composeLinear hPoly B B a1 a2
  let bPoly := binomPoly (p - 2)
  let M := zipMinDiv (polyScale r.sgn hCone) bPoly
  let mHalf := (M + 1) / 2
  let absA := if 0 ≤ aPQ then aPQ else -aPQ
  let ipQP := r.P * aPQ
  let normQP := r.Q * r.Q + r.P * r.P
  let d0Ok :=
    decide (64 * (normQP ^ p) < ipQP ^ (4 : Nat)) ||
    (decide (normQP ≤ smallNw) &&
     decide (64 * (normQP ^ p) < ((2 : Int) ^ (2 * p)) * (ipQP ^ (4 : Nat))))
  decide (1 ≤ r.xLo) && decide (r.xLo ≤ r.xHi) &&
  decide (1 ≤ r.P) && decide (1 ≤ r.Q) && decide (1 ≤ a1) && decide (1 ≤ B) &&
  decide (r.U * r.P + r.V * r.Q = 1) &&
  decide (r.sgn = 1 ∨ r.sgn = -1) &&
  decide (1 ≤ M) &&
  decide (hPoly.length + 1 = p) &&
  decide (polyScale (r.Q ^ (p - 1)) gP =
          polyAdd (polyMonoX aPQ (p - 1)) (mulLinear (-r.P) r.Q hPoly)) &&
  checkAllNonneg (polySub (polyScale r.sgn hCone) (polyScale M bPoly)) &&
  decide (2 * (B ^ (p - 2)) * absA * r.xHi ≤ M) &&
  decide ((B ^ (2 * p - 4)) * (r.Q ^ (4 * p - 4)) * 64 * ((B * B + a2 * a2) ^ p) <
          ((a1 * mHalf) ^ (4 : Nat)) * (r.xLo ^ (2 * p - 4))) &&
  d0Ok

private theorem and_true_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem or_true_split {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

theorem checkRung_sound {p : Nat} {gP : List Int} {smallNw a1 B : Int} {r : RungCert}
    (hp5 : 5 ≤ p) (hgP_len : gP.length = p)
    (hchk : checkRung p gP smallNw a1 B r = true)
    {x y : Int} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hc1 : a1 * x ≤ B * y) (hc2 : B * y ≤ (a1 + 1) * x)
    (hx_lo : r.xLo ≤ x) (hx_hi : x ≤ r.xHi)
    (htube : (y * evalHom gP x y) ^ (4 : Nat) ≤ 64 * ((x * x + y * y) ^ p)) :
    x * x + y * y ≤ smallNw := by
  unfold checkRung at hchk
  dsimp only at hchk
  let a2 := a1 + 1
  let aPQ := (computeRungPoly gP r.P r.Q).1
  let hPoly := (computeRungPoly gP r.P r.Q).2
  let hCone := composeLinear hPoly B B a1 a2
  let bPoly := binomPoly (p - 2)
  let M := zipMinDiv (polyScale r.sgn hCone) bPoly
  let mHalf := (M + 1) / 2
  let absA := if 0 ≤ aPQ then aPQ else -aPQ
  let ipQP := r.P * aPQ
  let normQP := r.Q * r.Q + r.P * r.P
  rcases and_true_split hchk with ⟨hchk, hd0Ok⟩
  rcases and_true_split hchk with ⟨hchk, hmain_ineq⟩
  rcases and_true_split hchk with ⟨hchk, hxHi_bound⟩
  rcases and_true_split hchk with ⟨hchk, hcone_nn⟩
  rcases and_true_split hchk with ⟨hchk, hdiv_eq⟩
  rcases and_true_split hchk with ⟨hchk, hh_len⟩
  rcases and_true_split hchk with ⟨hchk, hM1⟩
  rcases and_true_split hchk with ⟨hchk, hsgn⟩
  rcases and_true_split hchk with ⟨hchk, hbez⟩
  rcases and_true_split hchk with ⟨hchk, hB1⟩
  rcases and_true_split hchk with ⟨hchk, ha1_1⟩
  rcases and_true_split hchk with ⟨hchk, hQ1⟩
  rcases and_true_split hchk with ⟨hchk, hP1⟩
  rcases and_true_split hchk with ⟨hxLo1, hxLoHi⟩
  have hxLo1' : 1 ≤ r.xLo := of_decide_eq_true hxLo1
  have hP1'   : 1 ≤ r.P := of_decide_eq_true hP1
  have hQ1'   : 1 ≤ r.Q := of_decide_eq_true hQ1
  have ha1'   : 1 ≤ a1 := of_decide_eq_true ha1_1
  have hB1'   : 1 ≤ B := of_decide_eq_true hB1
  have hbez'  : r.U * r.P + r.V * r.Q = 1 := of_decide_eq_true hbez
  have hsgn'  : r.sgn = 1 ∨ r.sgn = -1 := of_decide_eq_true hsgn
  have hM1'   : 1 ≤ M := of_decide_eq_true hM1
  have hh_eq  : hPoly.length + 1 = p := of_decide_eq_true hh_len
  have hh_len' : hPoly.length = p - 1 := by omega
  have hdiv_eq' : polyScale (r.Q ^ (p - 1)) gP =
      polyAdd (polyMonoX aPQ (p - 1)) (mulLinear (-r.P) r.Q hPoly) :=
    of_decide_eq_true hdiv_eq
  have hxHi_b' : 2 * (B ^ (p - 2)) * absA * r.xHi ≤ M := of_decide_eq_true hxHi_bound
  have hmain' : (B ^ (2 * p - 4)) * (r.Q ^ (4 * p - 4)) * 64 * ((B * B + a2 * a2) ^ p) <
      ((a1 * mHalf) ^ (4 : Nat)) * (r.xLo ^ (2 * p - 4)) :=
    of_decide_eq_true hmain_ineq
  have hpoly_xy : (r.Q ^ (p - 1)) * evalHom gP x y =
      aPQ * (x ^ (p - 1)) + (r.Q * y - r.P * x) * evalHom hPoly x y := by
    have hev := congrArg (fun L => evalHom L x y) hdiv_eq'
    rw [evalHom_scale] at hev
    have hlen_add : (polyMonoX aPQ (p - 1)).length = (mulLinear (-r.P) r.Q hPoly).length := by
      rw [polyMonoX_length, mulLinear_length, hh_len']
    rw [evalHom_add hlen_add, evalHom_polyMonoX, evalHom_mulLinear] at hev
    have hlin : -r.P * x + r.Q * y = r.Q * y - r.P * x := by grind
    rwa [hlin] at hev
  let d := r.Q * y - r.P * x
  by_cases hd0 : d = 0
  · have hQy : r.Q * y = r.P * x := by dsimp [d] at hd0; omega
    let k := r.U * y + r.V * x
    have hxk : x = k * r.Q := by
      calc
        x = (r.U * r.P + r.V * r.Q) * x := by rw [hbez', Int.one_mul]
        _ = r.U * (r.P * x) + r.V * r.Q * x := by grind
        _ = r.U * (r.Q * y) + r.V * r.Q * x := by rw [hQy]
        _ = (r.U * y + r.V * x) * r.Q := by grind
    have hyk : y = k * r.P := by
      calc
        y = (r.U * r.P + r.V * r.Q) * y := by rw [hbez', Int.one_mul]
        _ = r.U * r.P * y + r.V * (r.Q * y) := by grind
        _ = r.U * r.P * y + r.V * (r.P * x) := by rw [hQy]
        _ = (r.U * y + r.V * x) * r.P := by grind
    have hk1 : 1 ≤ k := by
      by_contra hle0
      have hmul : k * r.Q ≤ 0 * r.Q := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hgP_QP : evalHom gP r.Q r.P = aPQ := rfl
    have hhom : y * evalHom gP x y = (k ^ p) * ipQP := by
      rw [hxk, hyk, evalHom_homog gP (by omega) k r.Q r.P, hgP_len, hgP_QP]
      have hexp : p = (p - 1) + 1 := by omega
      conv => rhs; rw [hexp, Int.pow_succ k (p - 1)]
      dsimp [ipQP]; grind
    have hnorm_k : x * x + y * y = (k * k) * normQP := by
      rw [hxk, hyk]; dsimp [normQP]; grind
    have htube_k : (k ^ (4 * p)) * (ipQP ^ (4 : Nat)) ≤
        64 * ((k ^ (2 * p)) * (normQP ^ p)) := by
      have hl : (y * evalHom gP x y) ^ (4 : Nat) = (k ^ (4 * p)) * (ipQP ^ (4 : Nat)) := by
        rw [hhom, z12a_int_mul_pow, ← z12a_int_pow_mul k p 4, Nat.mul_comm p 4]
      have hr : (x * x + y * y) ^ p = (k ^ (2 * p)) * (normQP ^ p) := by
        rw [hnorm_k, z12a_int_mul_pow]
        have hk2 : k * k = k ^ (2 : Nat) := by simp [Int.pow_succ]
        rw [hk2, ← z12a_int_pow_mul k 2 p]
      rw [hl, hr] at htube
      exact htube
    have hk2p_pos : 0 < k ^ (2 * p) := int_pow_pos (by omega) (2 * p)
    have hk4p_split : k ^ (4 * p) = (k ^ (2 * p)) * (k ^ (2 * p)) := by
      have : 4 * p = 2 * p + 2 * p := by omega
      rw [this, z12a_int_pow_add]
    rw [hk4p_split] at htube_k
    rcases or_true_split hd0Ok with hd0_all | hd0_two
    · exfalso
      have hall' : 64 * (normQP ^ p) < ipQP ^ (4 : Nat) := of_decide_eq_true hd0_all
      have hk2p_1 : 1 ≤ k ^ (2 * p) := by omega
      have hm1 : 1 * (ipQP ^ (4 : Nat)) ≤ (k ^ (2 * p)) * (ipQP ^ (4 : Nat)) :=
        Int.mul_le_mul_of_nonneg_right hk2p_1 (by
          have : ipQP ^ (4 : Nat) = (ipQP * ipQP) * (ipQP * ipQP) := by simp [Int.pow_succ]; grind
          rw [this]; exact int_sq_nonneg (ipQP * ipQP))
      have hm2 : (k ^ (2 * p)) * (ipQP ^ (4 : Nat)) ≤
          (k ^ (2 * p)) * ((k ^ (2 * p)) * (ipQP ^ (4 : Nat))) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hm3 : (k ^ (2 * p)) * (64 * (normQP ^ p) + 1) ≤
          (k ^ (2 * p)) * (ipQP ^ (4 : Nat)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hexp1 : (k ^ (2 * p)) * (64 * (normQP ^ p) + 1) =
          64 * ((k ^ (2 * p)) * (normQP ^ p)) + k ^ (2 * p) := by grind
      have hexp2 : (k ^ (2 * p)) * ((k ^ (2 * p)) * (ipQP ^ (4 : Nat))) =
          (k ^ (2 * p)) * (k ^ (2 * p)) * (ipQP ^ (4 : Nat)) := by grind
      omega
    · rcases and_true_split hd0_two with ⟨hsmall, hgt2⟩
      have hsmall' : normQP ≤ smallNw := of_decide_eq_true hsmall
      have hgt2' : 64 * (normQP ^ p) < ((2 : Int) ^ (2 * p)) * (ipQP ^ (4 : Nat)) :=
        of_decide_eq_true hgt2
      by_cases hk_eq1 : k = 1
      · rw [hnorm_k, hk_eq1]; simp; exact hsmall'
      · exfalso
        have hk2 : 2 ≤ k := by omega
        have h2pow : (2 : Int) ^ (2 * p) ≤ k ^ (2 * p) :=
          int_pow_ge_of_ge (by decide) hk2 (2 * p)
        have hip4_nn : 0 ≤ ipQP ^ (4 : Nat) := by
          have : ipQP ^ (4 : Nat) = (ipQP * ipQP) * (ipQP * ipQP) := by simp [Int.pow_succ]; grind
          rw [this]; exact int_sq_nonneg (ipQP * ipQP)
        have hm1 : ((2 : Int) ^ (2 * p)) * (ipQP ^ (4 : Nat)) ≤
            (k ^ (2 * p)) * (ipQP ^ (4 : Nat)) :=
          Int.mul_le_mul_of_nonneg_right h2pow hip4_nn
        have hm2 : (k ^ (2 * p)) * (64 * (normQP ^ p) + 1) ≤
            (k ^ (2 * p)) * ((k ^ (2 * p)) * (ipQP ^ (4 : Nat))) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hexp1 : (k ^ (2 * p)) * (64 * (normQP ^ p) + 1) =
            64 * ((k ^ (2 * p)) * (normQP ^ p)) + k ^ (2 * p) := by grind
        have hexp2 : (k ^ (2 * p)) * ((k ^ (2 * p)) * (ipQP ^ (4 : Nat))) =
            (k ^ (2 * p)) * (k ^ (2 * p)) * (ipQP ^ (4 : Nat)) := by grind
        omega
  · exfalso
    have hd_ne : d ≠ 0 := hd0
    let u1 := a2 * x - B * y
    let u2 := B * y - a1 * x
    have hu1 : 0 ≤ u1 := by dsimp [u1, a2]; omega
    have hu2 : 0 ≤ u2 := by dsimp [u2]; omega
    have hu_sum : u1 + u2 = x := by dsimp [u1, u2, a2]; grind
    have hBx : B * u1 + B * u2 = B * x := by dsimp [u1, u2, a2]; grind
    have hBy : a1 * u1 + a2 * u2 = B * y := by dsimp [u1, u2, a2]; grind
    have hsub_nn := evalHom_nonneg (polySub (polyScale r.sgn hCone) (polyScale M bPoly))
                      hcone_nn hu1 hu2
    have hlen_cb : (polyScale r.sgn hCone).length = (polyScale M bPoly).length := by
      rw [polyScale_length, polyScale_length]
      dsimp [hCone, bPoly]
      rw [composeLinear_length, binomPoly_length, hh_len']
      omega
    rw [evalHom_sub hlen_cb, evalHom_scale, evalHom_scale] at hsub_nn
    have hev_hCone : evalHom hCone u1 u2 = (B ^ (p - 2)) * evalHom hPoly x y := by
      dsimp [hCone]
      rw [evalHom_composeLinear, hBx, hBy, evalHom_homog hPoly (by omega) B x y, hh_len']
      have : p - 1 - 1 = p - 2 := by omega
      rw [this]
    have hev_bPoly : evalHom bPoly u1 u2 = x ^ (p - 2) := by
      dsimp [bPoly]; rw [evalHom_binomPoly, hu_sum]
    rw [hev_hCone, hev_bPoly] at hsub_nn
    let BH := (B ^ (p - 2)) * evalHom hPoly x y
    have hBH_ge : M * (x ^ (p - 2)) ≤ r.sgn * BH := by dsimp [BH]; omega
    have hdiv_B : (B ^ (p - 2)) * (r.Q ^ (p - 1)) * evalHom gP x y =
        (B ^ (p - 2)) * aPQ * (x ^ (p - 1)) + d * BH := by
      have hm := congrArg (fun z => (B ^ (p - 2)) * z) hpoly_xy
      dsimp [BH, d] at hm ⊢
      grind
    have hdBH_abs : M * (x ^ (p - 2)) ≤ d * BH ∨ M * (x ^ (p - 2)) ≤ -(d * BH) := by
      have hxp_nn : 0 ≤ x ^ (p - 2) := z12a_int_pow_nonneg (by omega) (p - 2)
      have hMx_nn : 0 ≤ M * (x ^ (p - 2)) := Int.mul_nonneg (by omega) hxp_nn
      rcases hsgn' with hs1 | hsm1
      · have hBH_pos : M * (x ^ (p - 2)) ≤ BH := by rw [hs1, Int.one_mul] at hBH_ge; exact hBH_ge
        by_cases hd_pos : 1 ≤ d
        · left
          have hm : 1 * BH ≤ d * BH := Int.mul_le_mul_of_nonneg_right hd_pos (by omega)
          omega
        · right
          have hmd : 1 ≤ -d := by omega
          have hm : 1 * BH ≤ (-d) * BH := Int.mul_le_mul_of_nonneg_right hmd (by omega)
          have hid : (-d) * BH = -(d * BH) := by grind
          omega
      · have hBH_neg : M * (x ^ (p - 2)) ≤ -BH := by
          rw [hsm1] at hBH_ge; have : (-1 : Int) * BH = -BH := by omega
          omega
        by_cases hd_pos : 1 ≤ d
        · right
          have hm : 1 * (-BH) ≤ d * (-BH) := Int.mul_le_mul_of_nonneg_right hd_pos (by omega)
          have hid : d * (-BH) = -(d * BH) := by grind
          omega
        · left
          have hmd : 1 ≤ -d := by omega
          have hm : 1 * (-BH) ≤ (-d) * (-BH) := Int.mul_le_mul_of_nonneg_right hmd (by omega)
          have hid : (-d) * (-BH) = d * BH := by grind
          omega
    have herr_bound : 2 * ((B ^ (p - 2)) * absA * x) ≤ M := by
      have hBp_nn : 0 ≤ B ^ (p - 2) := z12a_int_pow_nonneg (by omega) (p - 2)
      have habs_nn : 0 ≤ absA := by dsimp [absA]; split <;> omega
      have hcoeff_nn : 0 ≤ 2 * (B ^ (p - 2)) * absA :=
        Int.mul_nonneg (Int.mul_nonneg (by decide) hBp_nn) habs_nn
      have hm : (2 * (B ^ (p - 2)) * absA) * x ≤ (2 * (B ^ (p - 2)) * absA) * r.xHi :=
        Int.mul_le_mul_of_nonneg_left hx_hi hcoeff_nn
      have ha : 2 * ((B ^ (p - 2)) * absA * x) = (2 * (B ^ (p - 2)) * absA) * x := by grind
      omega
    have hmHalf_le : mHalf ≤ M - (B ^ (p - 2)) * absA * x := by
      dsimp [mHalf]; omega
    have hxpm1 : x ^ (p - 1) = x * (x ^ (p - 2)) := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this, Int.pow_succ]; grind
    have hxp2_nn : 0 ≤ x ^ (p - 2) := z12a_int_pow_nonneg (by omega) (p - 2)
    have hBp_nn : 0 ≤ B ^ (p - 2) := z12a_int_pow_nonneg (by omega) (p - 2)
    have herr_abs : -( (B ^ (p - 2)) * absA * x * (x ^ (p - 2)) ) ≤
                      (B ^ (p - 2)) * aPQ * (x ^ (p - 1)) ∧
                    (B ^ (p - 2)) * aPQ * (x ^ (p - 1)) ≤
                      (B ^ (p - 2)) * absA * x * (x ^ (p - 2)) := by
      rw [hxpm1]
      have ha_le : -absA ≤ aPQ ∧ aPQ ≤ absA := by dsimp [absA]; split <;> omega
      have c_nn : 0 ≤ (B ^ (p - 2)) * (x * (x ^ (p - 2))) :=
        Int.mul_nonneg hBp_nn (Int.mul_nonneg (by omega) hxp2_nn)
      have m1 := Int.mul_le_mul_of_nonneg_right ha_le.1 c_nn
      have m2 := Int.mul_le_mul_of_nonneg_right ha_le.2 c_nn
      refine ⟨by grind, by grind⟩
    let LHS_g := (B ^ (p - 2)) * (r.Q ^ (p - 1)) * evalHom gP x y
    have hLHS_g_abs : mHalf * (x ^ (p - 2)) ≤ LHS_g ∨ mHalf * (x ^ (p - 2)) ≤ -LHS_g := by
      have hm_mul : mHalf * (x ^ (p - 2)) ≤ (M - (B ^ (p - 2)) * absA * x) * (x ^ (p - 2)) :=
        Int.mul_le_mul_of_nonneg_right hmHalf_le hxp2_nn
      have hdist : (M - (B ^ (p - 2)) * absA * x) * (x ^ (p - 2)) =
          M * (x ^ (p - 2)) - (B ^ (p - 2)) * absA * x * (x ^ (p - 2)) := by grind
      rcases hdBH_abs with hpos | hneg
      · left; dsimp [LHS_g]; omega
      · right; dsimp [LHS_g]; omega
    let LHS_I := (B ^ (p - 1)) * (r.Q ^ (p - 1)) * (y * evalHom gP x y)
    have hLHS_I_eq : LHS_I = (B * y) * LHS_g := by
      dsimp [LHS_I, LHS_g]
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this, Int.pow_succ B (p - 2)]
      grind
    have hmHalf_nn : 0 ≤ mHalf := by dsimp [mHalf]; omega
    have hLHS_I_abs : (a1 * mHalf) * (x ^ (p - 1)) ≤ LHS_I ∨
                      (a1 * mHalf) * (x ^ (p - 1)) ≤ -LHS_I := by
      rw [hLHS_I_eq, hxpm1]
      have hBy_nn : 0 ≤ B * y := Int.mul_nonneg (by omega) (by omega)
      have h1_mul : (a1 * x) * (mHalf * (x ^ (p - 2))) ≤ (B * y) * (mHalf * (x ^ (p - 2))) :=
        Int.mul_le_mul_of_nonneg_right hc1 (Int.mul_nonneg hmHalf_nn hxp2_nn)
      have hid1 : (a1 * x) * (mHalf * (x ^ (p - 2))) = (a1 * mHalf) * (x * (x ^ (p - 2))) := by grind
      rcases hLHS_g_abs with hpos | hneg
      · left
        have h2 := Int.mul_le_mul_of_nonneg_left hpos hBy_nn
        omega
      · right
        have h2 := Int.mul_le_mul_of_nonneg_left hneg hBy_nn
        have hid2 : (B * y) * (-LHS_g) = -((B * y) * LHS_g) := by grind
        omega
    have hpow4_lo : ((a1 * mHalf) ^ (4 : Nat)) * (x ^ (4 * p - 4)) ≤ LHS_I ^ (4 : Nat) := by
      have hbase_nn : 0 ≤ (a1 * mHalf) * (x ^ (p - 1)) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) hmHalf_nn)
                       (z12a_int_pow_nonneg (by omega) (p - 1))
      have hp4 := int_pow4_ge_of_abs_ge hbase_nn hLHS_I_abs
      rw [z12a_int_mul_pow, ← z12a_int_pow_mul x (p - 1) 4] at hp4
      have hexp : (p - 1) * 4 = 4 * p - 4 := by omega
      rwa [hexp] at hp4
    have hnorm_cone : (B * B) * (x * x + y * y) ≤ (B * B + a2 * a2) * (x * x) := by
      have hBy_pos : 0 ≤ B * y := Int.mul_nonneg (by omega) (by omega)
      have hBy_sq : (B * y) * (B * y) ≤ (a2 * x) * (a2 * x) :=
        Int.mul_le_mul hc2 hc2 hBy_pos (by omega)
      have hid : (B * B) * (x * x + y * y) = (B * B) * (x * x) + (B * y) * (B * y) := by grind
      have hid2 : (B * B + a2 * a2) * (x * x) = (B * B) * (x * x) + (a2 * x) * (a2 * x) := by grind
      omega
    have hpow_norm : (B ^ (2 * p)) * ((x * x + y * y) ^ p) ≤
        ((B * B + a2 * a2) ^ p) * (x ^ (2 * p)) := by
      have h1 : ((B * B) * (x * x + y * y)) ^ p ≤ ((B * B + a2 * a2) * (x * x)) ^ p :=
        int_pow_ge_of_ge (Int.mul_nonneg (int_sq_nonneg B) (by
          have := int_sq_nonneg x; have := int_sq_nonneg y; omega)) hnorm_cone p
      have hb2 : (B * B) ^ p = B ^ (2 * p) := by
        have : B * B = B ^ (2 : Nat) := by simp [Int.pow_succ]
        rw [this, ← z12a_int_pow_mul B 2 p]
      have hx2 : (x * x) ^ p = x ^ (2 * p) := by
        have : x * x = x ^ (2 : Nat) := by simp [Int.pow_succ]
        rw [this, ← z12a_int_pow_mul x 2 p]
      rw [z12a_int_mul_pow (B * B) (x * x + y * y) p, hb2,
          z12a_int_mul_pow (B * B + a2 * a2) (x * x) p, hx2] at h1
      exact h1
    have hpow4_hi : LHS_I ^ (4 : Nat) ≤
        (B ^ (2 * p - 4)) * (r.Q ^ (4 * p - 4)) * 64 * ((B * B + a2 * a2) ^ p) * (x ^ (2 * p)) := by
      have hexp_I : LHS_I ^ (4 : Nat) =
          (B ^ (4 * p - 4)) * (r.Q ^ (4 * p - 4)) * ((y * evalHom gP x y) ^ (4 : Nat)) := by
        dsimp [LHS_I]
        rw [z12a_int_mul_pow, z12a_int_mul_pow,
            ← z12a_int_pow_mul B (p - 1) 4, ← z12a_int_pow_mul r.Q (p - 1) 4]
        have he : (p - 1) * 4 = 4 * p - 4 := by omega
        rw [he]
      rw [hexp_I]
      have hc_nn : 0 ≤ (B ^ (4 * p - 4)) * (r.Q ^ (4 * p - 4)) :=
        Int.mul_nonneg (z12a_int_pow_nonneg (by omega) _) (z12a_int_pow_nonneg (by omega) _)
      have hm1 := Int.mul_le_mul_of_nonneg_left htube hc_nn
      have hB_split : B ^ (4 * p - 4) = (B ^ (2 * p - 4)) * (B ^ (2 * p)) := by
        have : 4 * p - 4 = (2 * p - 4) + 2 * p := by omega
        rw [this, z12a_int_pow_add]
      have hmid : (B ^ (4 * p - 4)) * (r.Q ^ (4 * p - 4)) * (64 * ((x * x + y * y) ^ p)) =
          ((B ^ (2 * p - 4)) * (r.Q ^ (4 * p - 4)) * 64) * ((B ^ (2 * p)) * ((x * x + y * y) ^ p)) := by
        rw [hB_split]; grind
      rw [hmid] at hm1
      have hc2_nn : 0 ≤ (B ^ (2 * p - 4)) * (r.Q ^ (4 * p - 4)) * 64 :=
        Int.mul_nonneg (Int.mul_nonneg (z12a_int_pow_nonneg (by omega) _)
          (z12a_int_pow_nonneg (by omega) _)) (by decide)
      have hm2 := Int.mul_le_mul_of_nonneg_left hpow_norm hc2_nn
      have hr : ((B ^ (2 * p - 4)) * (r.Q ^ (4 * p - 4)) * 64) *
          (((B * B + a2 * a2) ^ p) * (x ^ (2 * p))) =
          (B ^ (2 * p - 4)) * (r.Q ^ (4 * p - 4)) * 64 * ((B * B + a2 * a2) ^ p) * (x ^ (2 * p)) := by
        grind
      omega
    have hx_split : x ^ (4 * p - 4) = (x ^ (2 * p - 4)) * (x ^ (2 * p)) := by
      have : 4 * p - 4 = (2 * p - 4) + 2 * p := by omega
      rw [this, z12a_int_pow_add]
    have hx_mono : r.xLo ^ (2 * p - 4) ≤ x ^ (2 * p - 4) :=
      int_pow_ge_of_ge (by omega) hx_lo (2 * p - 4)
    have haM4_nn : 0 ≤ (a1 * mHalf) ^ (4 : Nat) :=
      z12a_int_pow_nonneg (Int.mul_nonneg (by omega) hmHalf_nn) 4
    have hx2p_pos : 0 < x ^ (2 * p) := int_pow_pos (by omega) (2 * p)
    have hm_lo : ((a1 * mHalf) ^ (4 : Nat)) * (r.xLo ^ (2 * p - 4)) * (x ^ (2 * p)) ≤
        ((a1 * mHalf) ^ (4 : Nat)) * (x ^ (4 * p - 4)) := by
      rw [hx_split]
      have h1 : ((a1 * mHalf) ^ (4 : Nat)) * (r.xLo ^ (2 * p - 4)) ≤
          ((a1 * mHalf) ^ (4 : Nat)) * (x ^ (2 * p - 4)) :=
        Int.mul_le_mul_of_nonneg_left hx_mono haM4_nn
      have h2 : (((a1 * mHalf) ^ (4 : Nat)) * (r.xLo ^ (2 * p - 4))) * (x ^ (2 * p)) ≤
          (((a1 * mHalf) ^ (4 : Nat)) * (x ^ (2 * p - 4))) * (x ^ (2 * p)) :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ x ^ (2 * p))
      rwa [Int.mul_assoc ((a1 * mHalf) ^ (4 : Nat)) (x ^ (2 * p - 4)) (x ^ (2 * p))] at h2
    have hm_strict : ((B ^ (2 * p - 4)) * (r.Q ^ (4 * p - 4)) * 64 * ((B * B + a2 * a2) ^ p) + 1) *
        (x ^ (2 * p)) ≤
        ((a1 * mHalf) ^ (4 : Nat)) * (r.xLo ^ (2 * p - 4)) * (x ^ (2 * p)) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ x ^ (2 * p))
    have hexp_s : ((B ^ (2 * p - 4)) * (r.Q ^ (4 * p - 4)) * 64 * ((B * B + a2 * a2) ^ p) + 1) *
        (x ^ (2 * p)) =
        (B ^ (2 * p - 4)) * (r.Q ^ (4 * p - 4)) * 64 * ((B * B + a2 * a2) ^ p) * (x ^ (2 * p)) +
        x ^ (2 * p) := by grind
    omega

def checkRungChain (p : Nat) (gP : List Int) (smallNw a1 B curHi maxR : Int) :
    List RungCert → Bool
  | [] => decide (maxR ≤ curHi)
  | r :: rs =>
    decide (r.xLo ≤ curHi + 1) &&
    checkRung p gP smallNw a1 B r &&
    checkRungChain p gP smallNw a1 B r.xHi maxR rs

theorem checkRungChain_sound {p : Nat} {gP : List Int} {smallNw a1 B maxR : Int}
    (hp5 : 5 ≤ p) (hgP_len : gP.length = p) :
    ∀ (rs : List RungCert) (curHi : Int),
      checkRungChain p gP smallNw a1 B curHi maxR rs = true →
      ∀ {x y : Int}, 1 ≤ x → 1 ≤ y →
        a1 * x ≤ B * y → B * y ≤ (a1 + 1) * x →
        curHi + 1 ≤ x → x ≤ maxR →
        (y * evalHom gP x y) ^ (4 : Nat) ≤ 64 * ((x * x + y * y) ^ p) →
        x * x + y * y ≤ smallNw
  | [], curHi, h, x, _, _, _, _, _, hlo, hhi, _ => by
    unfold checkRungChain at h
    have := of_decide_eq_true h
    omega
  | r :: rs, curHi, h, x, y, hx1, hy1, hc1, hc2, hlo, hhi, htube => by
    unfold checkRungChain at h
    rcases and_true_split h with ⟨h12, hrest⟩
    rcases and_true_split h12 with ⟨hlink, hrung⟩
    have hlink' : r.xLo ≤ curHi + 1 := of_decide_eq_true hlink
    by_cases hx_le : x ≤ r.xHi
    · exact checkRung_sound hp5 hgP_len hrung hx1 hy1 hc1 hc2 (by omega) hx_le htube
    · exact checkRungChain_sound hp5 hgP_len rs r.xHi hrest hx1 hy1 hc1 hc2
        (by omega) hhi htube

def checkSector (p : Nat) (imP gP : List Int) (smallNw maxR : Int) : SectorCert → Bool
  | .gap0 a1 b1 a2 b2 sgn uCut =>
    let Δ := a2 * b1 - a1 * b2
    let S2 := if b1 * b1 + a1 * a1 ≤ b2 * b2 + a2 * a2
              then b2 * b2 + a2 * a2 else b1 * b1 + a1 * a1
    let cG := composeLinear gP b1 b2 a1 a2
    let bPoly := binomPoly (p - 1)
    let M := zipMinDiv (polyScale sgn cG) bPoly
    decide (0 ≤ a1) && decide (1 ≤ b1) && decide (1 ≤ a2) && decide (0 ≤ b2) &&
    decide (1 ≤ Δ) && decide (1 ≤ uCut) && decide (1 ≤ M) &&
    decide (sgn = 1 ∨ sgn = -1) &&
    checkAllNonneg (polySub (polyScale sgn cG) (polyScale M bPoly)) &&
    decide ((Δ ^ (2 * p - 4)) * 64 * (S2 ^ p) < (M ^ (4 : Nat)) * (uCut ^ (2 * p - 4))) &&
    decide (S2 * ((uCut - 1) * (uCut - 1)) < (Δ * Δ) * (smallNw + 1))
  | .gapPos a1 b1 a2 b2 sgn uCut =>
    let Δ := a2 * b1 - a1 * b2
    let S2 := if b1 * b1 + a1 * a1 ≤ b2 * b2 + a2 * a2
              then b2 * b2 + a2 * a2 else b1 * b1 + a1 * a1
    let cI := composeLinear imP b1 b2 a1 a2
    let bPoly := binomPoly p
    let M := zipMinDiv (polyScale sgn cI) bPoly
    decide (1 ≤ a1) && decide (1 ≤ b1) && decide (1 ≤ a2) && decide (0 ≤ b2) &&
    decide (1 ≤ Δ) && decide (1 ≤ uCut) && decide (1 ≤ M) &&
    decide (sgn = 1 ∨ sgn = -1) &&
    checkAllNonneg (polySub (polyScale sgn cI) (polyScale M bPoly)) &&
    decide ((Δ ^ (2 * p)) * 64 * (S2 ^ p) < (M ^ (4 : Nat)) * (uCut ^ (2 * p))) &&
    decide (S2 * ((uCut - 1) * (uCut - 1)) < (Δ * Δ) * (smallNw + 1))
  | .root a1 B rungs =>
    match rungs with
    | [] => false
    | r0 :: _ =>
      let a2 := a1 + 1
      let xSmall := r0.xLo - 1
      decide (1 ≤ a1) && decide (1 ≤ B) && decide (1 ≤ r0.xLo) &&
      decide ((B * B + a2 * a2) * (xSmall * xSmall) < (B * B) * (smallNw + 1)) &&
      checkRungChain p gP smallNw a1 B xSmall maxR rungs

theorem checkSector_sound {p : Nat} {imP gP : List Int} {smallNw maxR : Int} {s : SectorCert}
    (hp5 : 5 ≤ p) (him_eq : imP = 0 :: gP) (hgP_len : gP.length = p)
    (hchk : checkSector p imP gP smallNw maxR s = true)
    {x y : Int} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hx_max : x ≤ maxR)
    (hc1 : (sectorBounds s).1 * x ≤ (sectorBounds s).2.1 * y)
    (hc2 : (sectorBounds s).2.2.2 * y ≤ (sectorBounds s).2.2.1 * x)
    (htube : (evalHom imP x y) ^ (4 : Nat) ≤ 64 * ((x * x + y * y) ^ p)) :
    x * x + y * y ≤ smallNw := by
  have him_eval : evalHom imP x y = y * evalHom gP x y := by
    rw [him_eq]
    change 0 * (x ^ gP.length) + y * evalHom gP x y = y * evalHom gP x y
    simp
  cases s with
  | gap0 a1 b1 a2 b2 sgn uCut =>
    unfold sectorBounds at hc1 hc2
    dsimp only at hc1 hc2
    unfold checkSector at hchk
    dsimp only at hchk
    let Δ := a2 * b1 - a1 * b2
    let S2 := if b1 * b1 + a1 * a1 ≤ b2 * b2 + a2 * a2
              then b2 * b2 + a2 * a2 else b1 * b1 + a1 * a1
    let cG := composeLinear gP b1 b2 a1 a2
    let bPoly := binomPoly (p - 1)
    let M := zipMinDiv (polyScale sgn cG) bPoly
    rcases and_true_split hchk with ⟨hchk, hsmall_cut⟩
    rcases and_true_split hchk with ⟨hchk, hcut_ineq⟩
    rcases and_true_split hchk with ⟨hchk, hnn⟩
    rcases and_true_split hchk with ⟨hchk, hsgn⟩
    rcases and_true_split hchk with ⟨hchk, hM1⟩
    rcases and_true_split hchk with ⟨hchk, huCut1⟩
    rcases and_true_split hchk with ⟨hchk, hΔ1⟩
    rcases and_true_split hchk with ⟨hchk, hb2_0⟩
    rcases and_true_split hchk with ⟨hchk, ha2_1⟩
    rcases and_true_split hchk with ⟨ha1_0, hb1_1⟩
    have hΔ1' : 1 ≤ Δ := of_decide_eq_true hΔ1
    have huCut1' : 1 ≤ uCut := of_decide_eq_true huCut1
    have hM1' : 1 ≤ M := of_decide_eq_true hM1
    have hsgn' : sgn = 1 ∨ sgn = -1 := of_decide_eq_true hsgn
    have hcut' : (Δ ^ (2 * p - 4)) * 64 * (S2 ^ p) < (M ^ (4 : Nat)) * (uCut ^ (2 * p - 4)) :=
      of_decide_eq_true hcut_ineq
    have hsmall' : S2 * ((uCut - 1) * (uCut - 1)) < (Δ * Δ) * (smallNw + 1) :=
      of_decide_eq_true hsmall_cut
    let u1 := a2 * x - b2 * y
    let u2 := b1 * y - a1 * x
    have hu1 : 0 ≤ u1 := by dsimp [u1]; omega
    have hu2 : 0 ≤ u2 := by dsimp [u2]; omega
    have hdx : b1 * u1 + b2 * u2 = Δ * x := by dsimp [Δ, u1, u2]; grind
    have hdy : a1 * u1 + a2 * u2 = Δ * y := by dsimp [Δ, u1, u2]; grind
    have hcnorm : (Δ * Δ) * (x * x + y * y) ≤ S2 * ((u1 + u2) * (u1 + u2)) :=
      cone_norm_upper hc1 hc2
    by_cases hu_lt : u1 + u2 ≤ uCut - 1
    · have hS2_nn : 0 ≤ S2 := by
        dsimp [S2]; have := int_sq_nonneg b1; have := int_sq_nonneg a1
        have := int_sq_nonneg b2; have := int_sq_nonneg a2; split <;> omega
      have hsq_u : (u1 + u2) * (u1 + u2) ≤ (uCut - 1) * (uCut - 1) :=
        Int.mul_le_mul hu_lt hu_lt (by omega) (by omega)
      have hm1 : S2 * ((u1 + u2) * (u1 + u2)) ≤ S2 * ((uCut - 1) * (uCut - 1)) :=
        Int.mul_le_mul_of_nonneg_left hsq_u hS2_nn
      by_contra hgt
      have hm2 : (Δ * Δ) * (smallNw + 1) ≤ (Δ * Δ) * (x * x + y * y) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (int_sq_nonneg Δ)
      omega
    · exfalso
      have hu_ge : uCut ≤ u1 + u2 := by omega
      have hsub_nn := evalHom_nonneg (polySub (polyScale sgn cG) (polyScale M bPoly)) hnn hu1 hu2
      have hlen_cb : (polyScale sgn cG).length = (polyScale M bPoly).length := by
        rw [polyScale_length, polyScale_length]; dsimp [cG, bPoly]
        rw [composeLinear_length, binomPoly_length, hgP_len]; omega
      rw [evalHom_sub hlen_cb, evalHom_scale, evalHom_scale] at hsub_nn
      have hev_cG : evalHom cG u1 u2 = (Δ ^ (p - 1)) * evalHom gP x y := by
        dsimp [cG]
        rw [evalHom_composeLinear, hdx, hdy, evalHom_homog gP (by omega) Δ x y, hgP_len]
      have hev_bP : evalHom bPoly u1 u2 = (u1 + u2) ^ (p - 1) := evalHom_binomPoly (p - 1) u1 u2
      rw [hev_cG, hev_bP] at hsub_nn
      let Δg := (Δ ^ (p - 1)) * evalHom gP x y
      have habs : M * ((u1 + u2) ^ (p - 1)) ≤ Δg ∨ M * ((u1 + u2) ^ (p - 1)) ≤ -Δg := by
        rcases hsgn' with rfl | rfl
        · left; dsimp [Δg]; omega
        · right; dsimp [Δg]; omega
      have hp4_lo : (M ^ (4 : Nat)) * ((u1 + u2) ^ (4 * p - 4)) ≤ Δg ^ (4 : Nat) := by
        have hbase_nn : 0 ≤ M * ((u1 + u2) ^ (p - 1)) :=
          Int.mul_nonneg (by omega) (z12a_int_pow_nonneg (by omega) _)
        have h4 := int_pow4_ge_of_abs_ge hbase_nn habs
        rw [z12a_int_mul_pow, ← z12a_int_pow_mul (u1 + u2) (p - 1) 4] at h4
        have he : (p - 1) * 4 = 4 * p - 4 := by omega
        rwa [he] at h4
      have hy4_ge1 : 1 ≤ y ^ (4 : Nat) := int_pow_ge_of_ge (by decide) hy1 4
      have hI4_ge : (evalHom gP x y) ^ (4 : Nat) ≤ (evalHom imP x y) ^ (4 : Nat) := by
        rw [him_eval, z12a_int_mul_pow]
        have hg4_nn : 0 ≤ (evalHom gP x y) ^ (4 : Nat) := by
          have : (evalHom gP x y) ^ (4 : Nat) =
              (evalHom gP x y * evalHom gP x y) * (evalHom gP x y * evalHom gP x y) := by
            simp [Int.pow_succ]; grind
          rw [this]; exact int_sq_nonneg _
        have hm := Int.mul_le_mul_of_nonneg_right hy4_ge1 hg4_nn
        omega
      have hp4_hi : Δg ^ (4 : Nat) ≤
          (Δ ^ (2 * p - 4)) * 64 * (S2 ^ p) * ((u1 + u2) ^ (2 * p)) := by
        have hd4 : Δg ^ (4 : Nat) = (Δ ^ (4 * p - 4)) * ((evalHom gP x y) ^ (4 : Nat)) := by
          dsimp [Δg]; rw [z12a_int_mul_pow, ← z12a_int_pow_mul Δ (p - 1) 4]
          have he : (p - 1) * 4 = 4 * p - 4 := by omega
          rw [he]
        rw [hd4]
        have hΔ4_nn : 0 ≤ Δ ^ (4 * p - 4) := z12a_int_pow_nonneg (by omega) _
        have hm1 := Int.mul_le_mul_of_nonneg_left (Int.le_trans hI4_ge htube) hΔ4_nn
        have hΔ_sp : Δ ^ (4 * p - 4) = (Δ ^ (2 * p - 4)) * ((Δ * Δ) ^ p) := by
          have h2 : Δ * Δ = Δ ^ (2 : Nat) := by simp [Int.pow_succ]
          rw [h2, ← z12a_int_pow_mul Δ 2 p, ← z12a_int_pow_add]
          have : (2 * p - 4) + 2 * p = 4 * p - 4 := by omega
          rw [this]
        have hmid : (Δ ^ (4 * p - 4)) * (64 * ((x * x + y * y) ^ p)) =
            ((Δ ^ (2 * p - 4)) * 64) * (((Δ * Δ) * (x * x + y * y)) ^ p) := by
          rw [hΔ_sp, z12a_int_mul_pow (Δ * Δ) (x * x + y * y) p]; grind
        rw [hmid] at hm1
        have hp_norm : ((Δ * Δ) * (x * x + y * y)) ^ p ≤ (S2 ^ p) * ((u1 + u2) ^ (2 * p)) := by
          have h0 := int_pow_ge_of_ge
            (Int.mul_nonneg (int_sq_nonneg Δ) (by
              have := int_sq_nonneg x; have := int_sq_nonneg y; omega)) hcnorm p
          have hu2_sq : ((u1 + u2) * (u1 + u2)) ^ p = (u1 + u2) ^ (2 * p) := by
            have : (u1 + u2) * (u1 + u2) = (u1 + u2) ^ (2 : Nat) := by simp [Int.pow_succ]
            rw [this, ← z12a_int_pow_mul (u1 + u2) 2 p]
          rw [z12a_int_mul_pow S2 ((u1 + u2) * (u1 + u2)) p, hu2_sq] at h0
          exact h0
        have hm2 := Int.mul_le_mul_of_nonneg_left hp_norm
          (Int.mul_nonneg (z12a_int_pow_nonneg (by omega : 0 ≤ Δ) (2 * p - 4)) (by decide : (0 : Int) ≤ 64))
        have hr : ((Δ ^ (2 * p - 4)) * 64) * ((S2 ^ p) * ((u1 + u2) ^ (2 * p))) =
            (Δ ^ (2 * p - 4)) * 64 * (S2 ^ p) * ((u1 + u2) ^ (2 * p)) := by grind
        omega
      have hu_sp : (u1 + u2) ^ (4 * p - 4) = ((u1 + u2) ^ (2 * p - 4)) * ((u1 + u2) ^ (2 * p)) := by
        have : 4 * p - 4 = (2 * p - 4) + 2 * p := by omega
        rw [this, z12a_int_pow_add]
      have hu_mono : uCut ^ (2 * p - 4) ≤ (u1 + u2) ^ (2 * p - 4) :=
        int_pow_ge_of_ge (by omega) hu_ge (2 * p - 4)
      have hu2p_pos : 0 < (u1 + u2) ^ (2 * p) := int_pow_pos (by omega) (2 * p)
      have hM4_nn : 0 ≤ M ^ (4 : Nat) := z12a_int_pow_nonneg (by omega) 4
      have hm_lo : (M ^ (4 : Nat)) * (uCut ^ (2 * p - 4)) * ((u1 + u2) ^ (2 * p)) ≤
          (M ^ (4 : Nat)) * ((u1 + u2) ^ (4 * p - 4)) := by
        rw [hu_sp]
        have h1 : (M ^ (4 : Nat)) * (uCut ^ (2 * p - 4)) ≤
            (M ^ (4 : Nat)) * ((u1 + u2) ^ (2 * p - 4)) :=
          Int.mul_le_mul_of_nonneg_left hu_mono hM4_nn
        have h2 : ((M ^ (4 : Nat)) * (uCut ^ (2 * p - 4))) * ((u1 + u2) ^ (2 * p)) ≤
            ((M ^ (4 : Nat)) * ((u1 + u2) ^ (2 * p - 4))) * ((u1 + u2) ^ (2 * p)) :=
          Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ (u1 + u2) ^ (2 * p))
        rwa [Int.mul_assoc (M ^ (4 : Nat)) ((u1 + u2) ^ (2 * p - 4)) ((u1 + u2) ^ (2 * p))] at h2
      have hm_st := Int.mul_le_mul_of_nonneg_right
        (by omega : (Δ ^ (2 * p - 4)) * 64 * (S2 ^ p) + 1 ≤ (M ^ (4 : Nat)) * (uCut ^ (2 * p - 4)))
        (by omega : 0 ≤ (u1 + u2) ^ (2 * p))
      have hexp_s : ((Δ ^ (2 * p - 4)) * 64 * (S2 ^ p) + 1) * ((u1 + u2) ^ (2 * p)) =
          (Δ ^ (2 * p - 4)) * 64 * (S2 ^ p) * ((u1 + u2) ^ (2 * p)) + (u1 + u2) ^ (2 * p) := by grind
      omega
  | gapPos a1 b1 a2 b2 sgn uCut =>
    unfold sectorBounds at hc1 hc2
    dsimp only at hc1 hc2
    unfold checkSector at hchk
    dsimp only at hchk
    let Δ := a2 * b1 - a1 * b2
    let S2 := if b1 * b1 + a1 * a1 ≤ b2 * b2 + a2 * a2
              then b2 * b2 + a2 * a2 else b1 * b1 + a1 * a1
    let cI := composeLinear imP b1 b2 a1 a2
    let bPoly := binomPoly p
    let M := zipMinDiv (polyScale sgn cI) bPoly
    rcases and_true_split hchk with ⟨hchk, hsmall_cut⟩
    rcases and_true_split hchk with ⟨hchk, hcut_ineq⟩
    rcases and_true_split hchk with ⟨hchk, hnn⟩
    rcases and_true_split hchk with ⟨hchk, hsgn⟩
    rcases and_true_split hchk with ⟨hchk, hM1⟩
    rcases and_true_split hchk with ⟨hchk, huCut1⟩
    rcases and_true_split hchk with ⟨hchk, hΔ1⟩
    rcases and_true_split hchk with ⟨hchk, hb2_0⟩
    rcases and_true_split hchk with ⟨hchk, ha2_1⟩
    rcases and_true_split hchk with ⟨ha1_1, hb1_1⟩
    have hΔ1' : 1 ≤ Δ := of_decide_eq_true hΔ1
    have huCut1' : 1 ≤ uCut := of_decide_eq_true huCut1
    have hM1' : 1 ≤ M := of_decide_eq_true hM1
    have hsgn' : sgn = 1 ∨ sgn = -1 := of_decide_eq_true hsgn
    have hcut' : (Δ ^ (2 * p)) * 64 * (S2 ^ p) < (M ^ (4 : Nat)) * (uCut ^ (2 * p)) :=
      of_decide_eq_true hcut_ineq
    have hsmall' : S2 * ((uCut - 1) * (uCut - 1)) < (Δ * Δ) * (smallNw + 1) :=
      of_decide_eq_true hsmall_cut
    let u1 := a2 * x - b2 * y
    let u2 := b1 * y - a1 * x
    have hu1 : 0 ≤ u1 := by dsimp [u1]; omega
    have hu2 : 0 ≤ u2 := by dsimp [u2]; omega
    have hdx : b1 * u1 + b2 * u2 = Δ * x := by dsimp [Δ, u1, u2]; grind
    have hdy : a1 * u1 + a2 * u2 = Δ * y := by dsimp [Δ, u1, u2]; grind
    have hcnorm : (Δ * Δ) * (x * x + y * y) ≤ S2 * ((u1 + u2) * (u1 + u2)) :=
      cone_norm_upper hc1 hc2
    have him_len : imP.length = p + 1 := by rw [him_eq, List.length_cons, hgP_len]
    by_cases hu_lt : u1 + u2 ≤ uCut - 1
    · have hS2_nn : 0 ≤ S2 := by
        dsimp [S2]; have := int_sq_nonneg b1; have := int_sq_nonneg a1
        have := int_sq_nonneg b2; have := int_sq_nonneg a2; split <;> omega
      have hsq_u : (u1 + u2) * (u1 + u2) ≤ (uCut - 1) * (uCut - 1) :=
        Int.mul_le_mul hu_lt hu_lt (by omega) (by omega)
      have hm1 : S2 * ((u1 + u2) * (u1 + u2)) ≤ S2 * ((uCut - 1) * (uCut - 1)) :=
        Int.mul_le_mul_of_nonneg_left hsq_u hS2_nn
      by_contra hgt
      have hm2 : (Δ * Δ) * (smallNw + 1) ≤ (Δ * Δ) * (x * x + y * y) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (int_sq_nonneg Δ)
      omega
    · exfalso
      have hu_ge : uCut ≤ u1 + u2 := by omega
      have hsub_nn := evalHom_nonneg (polySub (polyScale sgn cI) (polyScale M bPoly)) hnn hu1 hu2
      have hlen_cb : (polyScale sgn cI).length = (polyScale M bPoly).length := by
        rw [polyScale_length, polyScale_length]; dsimp [cI, bPoly]
        rw [composeLinear_length, binomPoly_length, him_len]
      rw [evalHom_sub hlen_cb, evalHom_scale, evalHom_scale] at hsub_nn
      have hev_cI : evalHom cI u1 u2 = (Δ ^ p) * evalHom imP x y := by
        dsimp [cI]
        rw [evalHom_composeLinear, hdx, hdy, evalHom_homog imP (by omega) Δ x y, him_len]
        simp
      have hev_bP : evalHom bPoly u1 u2 = (u1 + u2) ^ p := evalHom_binomPoly p u1 u2
      rw [hev_cI, hev_bP] at hsub_nn
      let ΔI := (Δ ^ p) * evalHom imP x y
      have habs : M * ((u1 + u2) ^ p) ≤ ΔI ∨ M * ((u1 + u2) ^ p) ≤ -ΔI := by
        rcases hsgn' with rfl | rfl
        · left; dsimp [ΔI]; omega
        · right; dsimp [ΔI]; omega
      have hp4_lo : (M ^ (4 : Nat)) * ((u1 + u2) ^ (4 * p)) ≤ ΔI ^ (4 : Nat) := by
        have hbase_nn : 0 ≤ M * ((u1 + u2) ^ p) :=
          Int.mul_nonneg (by omega) (z12a_int_pow_nonneg (by omega) _)
        have h4 := int_pow4_ge_of_abs_ge hbase_nn habs
        rw [z12a_int_mul_pow, ← z12a_int_pow_mul (u1 + u2) p 4, Nat.mul_comm p 4] at h4
        exact h4
      have hp4_hi : ΔI ^ (4 : Nat) ≤
          (Δ ^ (2 * p)) * 64 * (S2 ^ p) * ((u1 + u2) ^ (2 * p)) := by
        have hd4 : ΔI ^ (4 : Nat) = (Δ ^ (4 * p)) * ((evalHom imP x y) ^ (4 : Nat)) := by
          dsimp [ΔI]; rw [z12a_int_mul_pow, ← z12a_int_pow_mul Δ p 4, Nat.mul_comm p 4]
        rw [hd4]
        have hm1 := Int.mul_le_mul_of_nonneg_left htube (z12a_int_pow_nonneg (by omega : 0 ≤ Δ) (4 * p))
        have hΔ_sp : Δ ^ (4 * p) = (Δ ^ (2 * p)) * ((Δ * Δ) ^ p) := by
          have h2 : Δ * Δ = Δ ^ (2 : Nat) := by simp [Int.pow_succ]
          rw [h2, ← z12a_int_pow_mul Δ 2 p, ← z12a_int_pow_add]
          have : 2 * p + 2 * p = 4 * p := by omega
          rw [this]
        have hmid : (Δ ^ (4 * p)) * (64 * ((x * x + y * y) ^ p)) =
            ((Δ ^ (2 * p)) * 64) * (((Δ * Δ) * (x * x + y * y)) ^ p) := by
          rw [hΔ_sp, z12a_int_mul_pow (Δ * Δ) (x * x + y * y) p]; grind
        rw [hmid] at hm1
        have hp_norm : ((Δ * Δ) * (x * x + y * y)) ^ p ≤ (S2 ^ p) * ((u1 + u2) ^ (2 * p)) := by
          have h0 := int_pow_ge_of_ge
            (Int.mul_nonneg (int_sq_nonneg Δ) (by
              have := int_sq_nonneg x; have := int_sq_nonneg y; omega)) hcnorm p
          have hu2_sq : ((u1 + u2) * (u1 + u2)) ^ p = (u1 + u2) ^ (2 * p) := by
            have : (u1 + u2) * (u1 + u2) = (u1 + u2) ^ (2 : Nat) := by simp [Int.pow_succ]
            rw [this, ← z12a_int_pow_mul (u1 + u2) 2 p]
          rw [z12a_int_mul_pow S2 ((u1 + u2) * (u1 + u2)) p, hu2_sq] at h0
          exact h0
        have hm2 := Int.mul_le_mul_of_nonneg_left hp_norm
          (Int.mul_nonneg (z12a_int_pow_nonneg (by omega : 0 ≤ Δ) (2 * p)) (by decide : (0 : Int) ≤ 64))
        have hr : ((Δ ^ (2 * p)) * 64) * ((S2 ^ p) * ((u1 + u2) ^ (2 * p))) =
            (Δ ^ (2 * p)) * 64 * (S2 ^ p) * ((u1 + u2) ^ (2 * p)) := by grind
        omega
      have hu_sp : (u1 + u2) ^ (4 * p) = ((u1 + u2) ^ (2 * p)) * ((u1 + u2) ^ (2 * p)) := by
        have : 4 * p = 2 * p + 2 * p := by omega
        rw [this, z12a_int_pow_add]
      have hu_mono : uCut ^ (2 * p) ≤ (u1 + u2) ^ (2 * p) :=
        int_pow_ge_of_ge (by omega) hu_ge (2 * p)
      have hu2p_pos : 0 < (u1 + u2) ^ (2 * p) := int_pow_pos (by omega) (2 * p)
      have hM4_nn : 0 ≤ M ^ (4 : Nat) := z12a_int_pow_nonneg (by omega) 4
      have hm_lo : (M ^ (4 : Nat)) * (uCut ^ (2 * p)) * ((u1 + u2) ^ (2 * p)) ≤
          (M ^ (4 : Nat)) * ((u1 + u2) ^ (4 * p)) := by
        rw [hu_sp]
        have h1 : (M ^ (4 : Nat)) * (uCut ^ (2 * p)) ≤
            (M ^ (4 : Nat)) * ((u1 + u2) ^ (2 * p)) :=
          Int.mul_le_mul_of_nonneg_left hu_mono hM4_nn
        have h2 : ((M ^ (4 : Nat)) * (uCut ^ (2 * p))) * ((u1 + u2) ^ (2 * p)) ≤
            ((M ^ (4 : Nat)) * ((u1 + u2) ^ (2 * p))) * ((u1 + u2) ^ (2 * p)) :=
          Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ (u1 + u2) ^ (2 * p))
        rwa [Int.mul_assoc (M ^ (4 : Nat)) ((u1 + u2) ^ (2 * p)) ((u1 + u2) ^ (2 * p))] at h2
      have hm_st := Int.mul_le_mul_of_nonneg_right
        (by omega : (Δ ^ (2 * p)) * 64 * (S2 ^ p) + 1 ≤ (M ^ (4 : Nat)) * (uCut ^ (2 * p)))
        (by omega : 0 ≤ (u1 + u2) ^ (2 * p))
      have hexp_s : ((Δ ^ (2 * p)) * 64 * (S2 ^ p) + 1) * ((u1 + u2) ^ (2 * p)) =
          (Δ ^ (2 * p)) * 64 * (S2 ^ p) * ((u1 + u2) ^ (2 * p)) + (u1 + u2) ^ (2 * p) := by grind
      omega
  | root a1 B rungs =>
    unfold sectorBounds at hc1 hc2
    dsimp only at hc1 hc2
    unfold checkSector at hchk
    cases rungs with
    | nil => simp at hchk
    | cons r0 rs =>
      dsimp only at hchk
      rcases and_true_split hchk with ⟨hchk, hchain⟩
      rcases and_true_split hchk with ⟨hchk, hsmall_box⟩
      rcases and_true_split hchk with ⟨hchk, hr0_1⟩
      rcases and_true_split hchk with ⟨ha1_1, hB1⟩
      have hB1' : 1 ≤ B := of_decide_eq_true hB1
      have hr0_1' : 1 ≤ r0.xLo := of_decide_eq_true hr0_1
      have hsmall' : (B * B + (a1 + 1) * (a1 + 1)) * ((r0.xLo - 1) * (r0.xLo - 1)) <
          (B * B) * (smallNw + 1) := of_decide_eq_true hsmall_box
      by_cases hx_small : x ≤ r0.xLo - 1
      · have hBy_nn : 0 ≤ B * y := Int.mul_nonneg (by omega) (by omega)
        have hBy_sq : (B * y) * (B * y) ≤ ((a1 + 1) * x) * ((a1 + 1) * x) :=
          Int.mul_le_mul hc2 hc2 hBy_nn (by omega)
        have hcn : (B * B) * (x * x + y * y) ≤ (B * B + (a1 + 1) * (a1 + 1)) * (x * x) := by
          have i1 : (B * B) * (x * x + y * y) = (B * B) * (x * x) + (B * y) * (B * y) := by grind
          have i2 : (B * B + (a1 + 1) * (a1 + 1)) * (x * x) =
              (B * B) * (x * x) + ((a1 + 1) * x) * ((a1 + 1) * x) := by grind
          omega
        have hx_sq : x * x ≤ (r0.xLo - 1) * (r0.xLo - 1) :=
          Int.mul_le_mul hx_small hx_small (by omega) (by omega)
        have hm1 : (B * B + (a1 + 1) * (a1 + 1)) * (x * x) ≤
            (B * B + (a1 + 1) * (a1 + 1)) * ((r0.xLo - 1) * (r0.xLo - 1)) :=
          Int.mul_le_mul_of_nonneg_left hx_sq (by
            have := int_sq_nonneg B; have := int_sq_nonneg (a1 + 1); omega)
        by_contra hgt
        have hm2 : (B * B) * (smallNw + 1) ≤ (B * B) * (x * x + y * y) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (int_sq_nonneg B)
        omega
      · rw [him_eval] at htube
        exact checkRungChain_sound hp5 hgP_len (r0 :: rs) (r0.xLo - 1) hchain
          hx1 hy1 hc1 hc2 (by omega) hx_max htube

def checkSectorChain (p : Nat) (imP gP : List Int) (smallNw maxR : Int) :
    List SectorCert → Bool
  | [] => false
  | [s] =>
    let (_, _, a2, b2) := sectorBounds s
    decide (b2 = 0) && decide (1 ≤ a2) && checkSector p imP gP smallNw maxR s
  | s1 :: s2 :: ss =>
    let (_, _, a2L, b2L) := sectorBounds s1
    let (a1R, b1R, _, _) := sectorBounds s2
    decide (1 ≤ b2L) && decide (1 ≤ b1R) && decide (a2L * b1R = b2L * a1R) &&
    checkSector p imP gP smallNw maxR s1 &&
    checkSectorChain p imP gP smallNw maxR (s2 :: ss)

theorem checkSectorChain_sound {p : Nat} {imP gP : List Int} {smallNw maxR : Int}
    (hp5 : 5 ≤ p) (him_eq : imP = 0 :: gP) (hgP_len : gP.length = p) :
    ∀ (ss : List SectorCert),
      checkSectorChain p imP gP smallNw maxR ss = true →
      ∀ (sHead : SectorCert), ss.head? = some sHead →
      ∀ {x y : Int}, 1 ≤ x → 1 ≤ y → x ≤ maxR →
        (sectorBounds sHead).1 * x ≤ (sectorBounds sHead).2.1 * y →
        (evalHom imP x y) ^ (4 : Nat) ≤ 64 * ((x * x + y * y) ^ p) →
        x * x + y * y ≤ smallNw
  | [], h, _, _, _, _, _, _, _, _, _ => by simp [checkSectorChain] at h
  | [s], h, sHead, hhead, x, y, hx1, hy1, hxmax, hc1, htube => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    unfold checkSectorChain at h
    rcases and_true_split h with ⟨h12, hsec⟩
    rcases and_true_split h12 with ⟨hb2_0, ha2_1⟩
    have hb2' : (sectorBounds s).2.2.2 = 0 := of_decide_eq_true hb2_0
    have ha2' : 1 ≤ (sectorBounds s).2.2.1 := of_decide_eq_true ha2_1
    have hc2 : (sectorBounds s).2.2.2 * y ≤ (sectorBounds s).2.2.1 * x := by
      rw [hb2', Int.zero_mul]
      exact Int.mul_nonneg (by omega) (by omega)
    exact checkSector_sound hp5 him_eq hgP_len hsec hx1 hy1 hxmax hc1 hc2 htube
  | s1 :: s2 :: ss, h, sHead, hhead, x, y, hx1, hy1, hxmax, hc1, htube => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    unfold checkSectorChain at h
    rcases and_true_split h with ⟨hchk, hrest⟩
    rcases and_true_split hchk with ⟨hchk, hsec1⟩
    rcases and_true_split hchk with ⟨hchk, hadj⟩
    rcases and_true_split hchk with ⟨hb2L, hb1R⟩
    have hb2L' : 1 ≤ (sectorBounds s1).2.2.2 := of_decide_eq_true hb2L
    have hb1R' : 1 ≤ (sectorBounds s2).2.1 := of_decide_eq_true hb1R
    have hadj' : (sectorBounds s1).2.2.1 * (sectorBounds s2).2.1 =
                 (sectorBounds s1).2.2.2 * (sectorBounds s2).1 := of_decide_eq_true hadj
    by_cases hc2 : (sectorBounds s1).2.2.2 * y ≤ (sectorBounds s1).2.2.1 * x
    · exact checkSector_sound hp5 him_eq hgP_len hsec1 hx1 hy1 hxmax hc1 hc2 htube
    · have hgt : (sectorBounds s1).2.2.1 * x < (sectorBounds s1).2.2.2 * y := by omega
      have hc1_next : (sectorBounds s2).1 * x ≤ (sectorBounds s2).2.1 * y := by
        by_contra hbad
        have hlt2 : (sectorBounds s2).2.1 * y ≤ (sectorBounds s2).1 * x - 1 := by omega
        have hm1 : (sectorBounds s1).2.2.2 * ((sectorBounds s2).2.1 * y) ≤
            (sectorBounds s1).2.2.2 * ((sectorBounds s2).1 * x - 1) :=
          Int.mul_le_mul_of_nonneg_left hlt2 (by omega)
        have hm2 : ((sectorBounds s1).2.2.1 * x + 1) * (sectorBounds s2).2.1 ≤
            ((sectorBounds s1).2.2.2 * y) * (sectorBounds s2).2.1 :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have e1 : (sectorBounds s1).2.2.2 * ((sectorBounds s2).1 * x - 1) =
            ((sectorBounds s1).2.2.2 * (sectorBounds s2).1) * x - (sectorBounds s1).2.2.2 := by
          grind
        have e2 : ((sectorBounds s1).2.2.1 * x + 1) * (sectorBounds s2).2.1 =
            ((sectorBounds s1).2.2.1 * (sectorBounds s2).2.1) * x + (sectorBounds s2).2.1 := by
          grind
        have e3 : (sectorBounds s1).2.2.2 * ((sectorBounds s2).2.1 * y) =
            ((sectorBounds s1).2.2.2 * y) * (sectorBounds s2).2.1 := by grind
        rw [← hadj'] at e1
        omega
      exact checkSectorChain_sound hp5 him_eq hgP_len (s2 :: ss) hrest s2 rfl
        hx1 hy1 hxmax hc1_next htube

/-! ## Section 4: Binary `GInt` Exponentiation & Residual Small-Norm Box Verifier -/

def fastPowGAux : Nat → GInt → GInt → Nat → GInt
  | 0, acc, base, exp => acc * (base ^ exp)
  | fuel + 1, acc, base, exp =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then acc * base else acc
      fastPowGAux fuel acc' (base * base) (exp / 2)

theorem fastPowGAux_eq : ∀ (fuel : Nat) (acc base : GInt) (exp : Nat),
    fastPowGAux fuel acc base exp = acc * (base ^ exp)
  | 0, _, _, _ => rfl
  | fuel + 1, acc, base, exp => by
    unfold fastPowGAux
    by_cases he0 : exp = 0
    · subst he0
      simp [GInt.mul_one]
    · have hb0 : (exp == 0) = false := by simp [he0]
      rw [hb0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [fastPowGAux_eq fuel _ (base * base) (exp / 2)]
      have hsq : base * base = base ^ (2 : Nat) := by
        change base * base = (1 * base) * base
        rw [GInt.one_mul]
      rw [hsq, ← GInt.pow_mul base 2 (exp / 2)]
      have hdiv : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
      by_cases hodd : exp % 2 = 1
      · have hb1 : (exp % 2 == 1) = true := by simp [hodd]
        rw [hb1]
        simp only [↓reduceIte]
        conv => rhs; rw [hdiv, hodd, GInt.pow_add]
        have hp1' : base ^ (1 : Nat) = base := by change 1 * base = base; rw [GInt.one_mul]
        rw [hp1', GInt.mul_comm (base ^ (2 * (exp / 2))) base, ← GInt.mul_assoc]
      · have hmod0 : exp % 2 = 0 := by omega
        have hb1 : (exp % 2 == 1) = false := by simp [hmod0]
        rw [hb1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        conv => rhs; rw [hdiv, hmod0, Nat.add_zero]

def fastPowG (w : GInt) (p : Nat) : GInt :=
  fastPowGAux 8 1 w p

theorem fastPowG_eq (w : GInt) (p : Nat) : fastPowG w p = w ^ p := by
  unfold fastPowG
  rw [fastPowGAux_eq, GInt.one_mul]

def checkSmallPoint (p : Nat) (smallNw : Int) (xNat yNat : Nat) : Bool :=
  let x : Int := xNat
  let y : Int := yNat
  let nw := x * x + y * y
  if 13 ≤ nw && nw ≤ smallNw && nw % 2 == 1 && nw % 3 == 1 && nw % 7 != 0 then
    let wp := fastPowG ⟨x, y⟩ p
    decide (64 * (nw ^ p) < (wp.im) ^ (4 : Nat))
  else
    true

def checkSmallBox (p : Nat) (smallNw : Int) (smallR : Nat) : Bool :=
  allRangeTree 8 1 smallR (fun x =>
    allRangeTree 8 1 smallR (fun y =>
      checkSmallPoint p smallNw x y))

private theorem allRangeTree_8_sound {K : Nat} {f : Nat → Bool}
    (h : allRangeTree 8 1 K f = true) {k : Nat} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    f k = true := by
  have gen : ∀ (fuel start count : Nat) (g : Nat → Bool),
      allRangeTree fuel start count g = true →
      ∀ j : Nat, start ≤ j → j < start + count → g j = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro start count g hg j hlo hhi
      unfold allRangeTree at hg
      by_cases c0 : count = 0
      · omega
      · by_cases c1 : count = 1
        · subst c1
          have hj : j = start := by omega
          subst hj
          have b0 : ((1 : Nat) == 0) = false := rfl
          have b1 : ((1 : Nat) == 1) = true := rfl
          rw [b0, b1] at hg
          simpa using hg
        · have b0 : (count == 0) = false := by simp [c0]
          have b1 : (count == 1) = false := by simp [c1]
          rw [b0, b1] at hg; simp at hg
    | succ fl ih =>
      intro start count g hg j hlo hhi
      unfold allRangeTree at hg
      by_cases c0 : count = 0
      · omega
      · by_cases c1 : count = 1
        · subst c1
          have hj : j = start := by omega
          subst hj
          have b0 : ((1 : Nat) == 0) = false := rfl
          have b1 : ((1 : Nat) == 1) = true := rfl
          rw [b0, b1] at hg
          simpa using hg
        · have b0 : (count == 0) = false := by simp [c0]
          have b1 : (count == 1) = false := by simp [c1]
          rw [b0, b1] at hg
          simp only [Bool.false_eq_true, ↓reduceIte] at hg
          rcases and_true_split hg with ⟨hL, hR⟩
          by_cases hj : j < start + count / 2
          · exact ih start (count / 2) g hL j hlo hj
          · exact ih (start + count / 2) (count - count / 2) g hR j (by omega) (by omega)
  exact gen 8 1 K f h k hk1 (by omega)

theorem checkSmallBox_sound {p : Nat} {smallNw : Int} {smallR : Nat}
    (hSR : smallNw < ((smallR : Int) + 1) * ((smallR : Int) + 1))
    (hchk : checkSmallBox p smallNw smallR = true)
    {x y : Int} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hlo13 : 13 ≤ x * x + y * y) (hhi : x * x + y * y ≤ smallNw)
    (hmod2 : (x * x + y * y) % 2 = 1)
    (hmod3 : (x * x + y * y) % 3 = 1)
    (hmod7 : (x * x + y * y) % 7 ≠ 0)
    (htube : (((⟨x, y⟩ : GInt) ^ p).im) ^ (4 : Nat) ≤ 64 * ((x * x + y * y) ^ p)) :
    False := by
  have hx_le : x ≤ smallR := by
    by_contra hgt
    have hx_ge : (smallR : Int) + 1 ≤ x := by omega
    have hsq := Int.mul_le_mul hx_ge hx_ge (by omega) (by omega)
    have hy2 := int_sq_nonneg y
    omega
  have hy_le : y ≤ smallR := by
    by_contra hgt
    have hy_ge : (smallR : Int) + 1 ≤ y := by omega
    have hsq := Int.mul_le_mul hy_ge hy_ge (by omega) (by omega)
    have hx2 := int_sq_nonneg x
    omega
  let xN := x.toNat
  let yN := y.toNat
  have hx_eq : (xN : Int) = x := by dsimp [xN]; omega
  have hy_eq : (yN : Int) = y := by dsimp [yN]; omega
  have hxN1 : 1 ≤ xN := by omega
  have hyN1 : 1 ≤ yN := by omega
  have hxNR : xN ≤ smallR := by omega
  have hyNR : yN ≤ smallR := by omega
  unfold checkSmallBox at hchk
  have hrow := allRangeTree_8_sound hchk hxN1 hxNR
  have hpt  := allRangeTree_8_sound hrow hyN1 hyNR
  unfold checkSmallPoint at hpt
  rw [hx_eq, hy_eq] at hpt
  dsimp only at hpt
  have hcond : (decide (13 ≤ x * x + y * y) && decide (x * x + y * y ≤ smallNw) &&
      ((x * x + y * y) % 2 == 1) && ((x * x + y * y) % 3 == 1) &&
      ((x * x + y * y) % 7 != 0)) = true := by
    simp [hlo13, hhi, hmod2, hmod3, hmod7]
  change (if (decide (13 ≤ x * x + y * y) && decide (x * x + y * y ≤ smallNw) &&
      ((x * x + y * y) % 2 == 1) && ((x * x + y * y) % 3 == 1) &&
      ((x * x + y * y) % 7 != 0)) = true then
      decide (64 * ((x * x + y * y) ^ p) < ((fastPowG ⟨x, y⟩ p).im) ^ (4 : Nat))
    else true) = true at hpt
  rw [hcond] at hpt
  simp only [↓reduceIte] at hpt
  have hstrict : 64 * ((x * x + y * y) ^ p) < ((fastPowG ⟨x, y⟩ p).im) ^ (4 : Nat) :=
    of_decide_eq_true hpt
  rw [fastPowG_eq] at hstrict
  omega

def checkPrimeCert (c : PrimeCert) : Bool :=
  let imP := imPoly c.p
  match imP with
  | 0 :: gP =>
    let sectorsOk :=
      match c.sectors with
      | [] => decide (c.maxNw ≤ c.smallNw)
      | s0 :: _ =>
        let (a1, b1, _, _) := sectorBounds s0
        decide (a1 = 0) && decide (1 ≤ b1) &&
        checkSectorChain c.p imP gP c.smallNw c.maxR c.sectors
    decide (5 ≤ c.p) &&
    decide (0 ≤ c.maxNw) &&
    decide (0 ≤ c.maxR) &&
    decide ((2 : Int) ^ (248 : Nat) ≤ (c.maxNw + 1) ^ c.p) &&
    decide (c.maxNw < (c.maxR + 1) * (c.maxR + 1)) &&
    decide (0 ≤ c.smallR) &&
    decide (c.smallNw < (c.smallR + 1) * (c.smallR + 1)) &&
    sectorsOk &&
    checkSmallBox c.p c.smallNw c.smallR.toNat
  | _ => false

theorem checkPrimeCert_sound {c : PrimeCert} (hchk : checkPrimeCert c = true)
    {x y : Int} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hlo13 : 13 ≤ x * x + y * y)
    (hbound248 : (x * x + y * y) ^ c.p < (2 : Int) ^ (248 : Nat))
    (hmod2 : (x * x + y * y) % 2 = 1)
    (hmod3 : (x * x + y * y) % 3 = 1)
    (hmod7 : (x * x + y * y) % 7 ≠ 0)
    (htube : (((⟨x, y⟩ : GInt) ^ c.p).im) ^ (4 : Nat) ≤ 64 * ((x * x + y * y) ^ c.p)) :
    False := by
  unfold checkPrimeCert at hchk
  dsimp only at hchk
  cases him_eq : imPoly c.p with
  | nil => rw [him_eq] at hchk; simp at hchk
  | cons lead gP =>
    rw [him_eq] at hchk
    cases lead with
    | negSucc m => exact Bool.noConfusion hchk
    | ofNat n =>
      cases n with
      | succ m => exact Bool.noConfusion hchk
      | zero =>
        change (decide (5 ≤ c.p) && decide (0 ≤ c.maxNw) && decide (0 ≤ c.maxR) &&
                decide ((2 : Int) ^ (248 : Nat) ≤ (c.maxNw + 1) ^ c.p) &&
                decide (c.maxNw < (c.maxR + 1) * (c.maxR + 1)) &&
                decide (0 ≤ c.smallR) &&
                decide (c.smallNw < (c.smallR + 1) * (c.smallR + 1)) &&
                (match c.sectors with
                 | [] => decide (c.maxNw ≤ c.smallNw)
                 | s0 :: _ =>
                   let (a1, b1, _, _) := sectorBounds s0
                   decide (a1 = 0) && decide (1 ≤ b1) &&
                   checkSectorChain c.p (0 :: gP) gP c.smallNw c.maxR c.sectors) &&
                checkSmallBox c.p c.smallNw c.smallR.toNat) = true at hchk
        rcases and_true_split hchk with ⟨hchk, hsmallBox⟩
        rcases and_true_split hchk with ⟨hchk, hsectorsOk⟩
        rcases and_true_split hchk with ⟨hchk, hSR_sq⟩
        rcases and_true_split hchk with ⟨hchk, hSR_0⟩
        rcases and_true_split hchk with ⟨hchk, hMR_sq⟩
        rcases and_true_split hchk with ⟨hchk, hmaxNw_b⟩
        rcases and_true_split hchk with ⟨hchk, hMR_0⟩
        rcases and_true_split hchk with ⟨hp5_b, hMNw_0⟩
        have hp5 : 5 ≤ c.p := of_decide_eq_true hp5_b
        have hMNw0 : 0 ≤ c.maxNw := of_decide_eq_true hMNw_0
        have hMR0  : 0 ≤ c.maxR := of_decide_eq_true hMR_0
        have hmaxNw_cut : (2 : Int) ^ (248 : Nat) ≤ (c.maxNw + 1) ^ c.p := of_decide_eq_true hmaxNw_b
        have hMR_cut : c.maxNw < (c.maxR + 1) * (c.maxR + 1) := of_decide_eq_true hMR_sq
        have hSR0 : 0 ≤ c.smallR := of_decide_eq_true hSR_0
        have hSR_cut : c.smallNw < (c.smallR + 1) * (c.smallR + 1) := of_decide_eq_true hSR_sq
        have hnw_le_max : x * x + y * y ≤ c.maxNw := by
          by_contra hgt
          have hge : c.maxNw + 1 ≤ x * x + y * y := by omega
          have hpow := int_pow_ge_of_ge (by omega) hge c.p
          omega
        have hx_le_maxR : x ≤ c.maxR := by
          by_contra hgt
          have hx_ge : c.maxR + 1 ≤ x := by omega
          have hsq := Int.mul_le_mul hx_ge hx_ge (by omega) (by omega)
          have hy2 := int_sq_nonneg y
          omega
        have hgP_len : gP.length = c.p := by
          have hlen := (reImPoly_length c.p).2
          have hz : (Int.ofNat 0) = (0 : Int) := rfl
          rw [him_eq, List.length_cons] at hlen
          omega
        have htube_poly : (evalHom (0 :: gP) x y) ^ (4 : Nat) ≤
            64 * ((x * x + y * y) ^ c.p) := by
          have hz : (Int.ofNat 0) = (0 : Int) := rfl
          rw [← hz, ← him_eq, (evalHom_reImPoly c.p x y).2]
          exact htube
        have hnw_le_small : x * x + y * y ≤ c.smallNw := by
          cases hsec_eq : c.sectors with
          | nil =>
            rw [hsec_eq] at hsectorsOk
            have := of_decide_eq_true hsectorsOk
            omega
          | cons s0 ss =>
            rw [hsec_eq] at hsectorsOk
            rcases and_true_split hsectorsOk with ⟨h01, hchain⟩
            rcases and_true_split h01 with ⟨ha1_0, hb1_1⟩
            have ha1' : (sectorBounds s0).1 = 0 := of_decide_eq_true ha1_0
            have hb1' : 1 ≤ (sectorBounds s0).2.1 := of_decide_eq_true hb1_1
            have hc1 : (sectorBounds s0).1 * x ≤ (sectorBounds s0).2.1 * y := by
              rw [ha1', Int.zero_mul]
              exact Int.mul_nonneg (by omega) (by omega)
            exact checkSectorChain_sound hp5 rfl hgP_len (s0 :: ss) hchain s0 rfl
              hx1 hy1 hx_le_maxR hc1 htube_poly
        have hSR_cast : ((c.smallR.toNat : Int) + 1) * ((c.smallR.toNat : Int) + 1) =
            (c.smallR + 1) * (c.smallR + 1) := by
          have : (c.smallR.toNat : Int) = c.smallR := by omega
          rw [this]
        exact checkSmallBox_sound (by rw [hSR_cast]; exact hSR_cut) hsmallBox
          hx1 hy1 hlo13 hnw_le_small hmod2 hmod3 hmod7 htube

/-! ### Complete Verified Certificate Table for All 16 Primes `5 ≤ p ≤ 61` -/

def primeCertTable : List PrimeCert := [
  { p := 5, maxNw := 853272570516939, maxR := 29210829, smallNw := 532, smallR := 23, sectors := [
    .gap0 0 100 72 100 (1) 1058,
    .root 72 100 [{ xLo := 6, xHi := 62, P := 8, Q := 11, U := (-4), V := (3), sgn := (-1) }, { xLo := 54, xHi := 1372, P := 271, Q := 373, U := (-128), V := (93), sgn := (-1) }, { xLo := 201, xHi := 31549, P := 1990, Q := 2739, U := (373), V := (-271), sgn := (-1) }, { xLo := 22930, xHi := 4099059, P := 2438183, Q := 3355871, U := (-63370), V := (46041), sgn := (-1) }, { xLo := 2082216, xHi := 7040386533, P := 2109843103, Q := 2903949902, U := (1382040305), V := (-1004111057), sgn := (-1) }],
    .gapPos 146 200 307 100 (-1) 2245,
    .root 307 100 [{ xLo := 5, xHi := 50, P := 40, Q := 13, U := (1), V := (-3), sgn := (1) }, { xLo := 17, xHi := 353, P := 317, Q := 103, U := (13), V := (-40), sgn := (1) }, { xLo := 59, xHi := 8921, P := 2179, Q := 708, U := (103), V := (-317), sgn := (1) }, { xLo := 2194, xHi := 1305440, P := 497486, Q := 161643, U := (-71920), V := (221347), sgn := (1) }, { xLo := 225276, xHi := 4392493505, P := 517646326, Q := 168193487, U := (-70959153), V := (218389817), sgn := (1) }],
    .gapPos 308 100 323 0 (1) 2303,
  ] },
  { p := 7, maxNw := 46244778488, maxR := 215045, smallNw := 148, smallR := 12, sectors := [
    .gap0 0 100 48 100 (1) 310,
    .root 48 100 [{ xLo := 4, xHi := 198, P := 13, Q := 27, U := (-2), V := (1), sgn := (-1) }, { xLo := 165, xHi := 3295229, P := 238613, Q := 495485, U := (-63228), V := (30449), sgn := (-1) }],
    .gapPos 49 100 125 100 (-1) 315,
    .root 125 100 [{ xLo := 2, xHi := 31, P := 5, Q := 4, U := (1), V := (-1), sgn := (1) }, { xLo := 26, xHi := 18334, P := 10053, Q := 8017, U := (-2020), V := (2533), sgn := (1) }, { xLo := 2284, xHi := 434310807, P := 768414176, Q := 612789857, U := (104985240), V := (-131647327), sgn := (1) }],
    .gapPos 252 200 438 100 (1) 1695,
    .root 438 100 [{ xLo := 2, xHi := 11, P := 57, Q := 13, U := (-5), V := (22), sgn := (-1) }, { xLo := 11, xHi := 197822, P := 18121, Q := 4136, U := (-855), V := (3746), sgn := (-1) }, { xLo := 968, xHi := 417464525, P := 1491078761, Q := 340328997, U := (30506795), V := (-133659002), sgn := (-1) }],
    .gapPos 439 100 450 0 (-1) 707,
  ] },
  { p := 11, maxNw := 6121503, maxR := 2474, smallNw := 99, smallR := 9, sectors := [
    .gap0 0 100 29 100 (1) 56,
    .root 29 100 [{ xLo := 2, xHi := 59, P := 5, Q := 17, U := (7), V := (-2), sgn := (-1) }, { xLo := 23, xHi := 1496459, P := 756149, Q := 2575207, U := (-92100), V := (27043), sgn := (-1) }],
    .gapPos 30 100 64 100 (-1) 74,
    .root 64 100 [{ xLo := 2, xHi := 180, P := 9, Q := 14, U := (-3), V := (2), sgn := (1) }, { xLo := 25, xHi := 9030308, P := 4259181, Q := 6627415, U := (-721329), V := (463570), sgn := (1) }],
    .gapPos 65 100 115 100 (1) 109,
    .root 115 100 [{ xLo := 2, xHi := 175, P := 15, Q := 13, U := (-6), V := (7), sgn := (-1) }, { xLo := 20, xHi := 8222967, P := 5464524, Q := 4735037, U := (-1910159), V := (2204441), sgn := (-1) }],
    .gapPos 116 100 218 100 (-1) 242,
    .root 218 100 [{ xLo := 1, xHi := 13, P := 35, Q := 16, U := (-5), V := (11), sgn := (1) }, { xLo := 12, xHi := 4556162, P := 4710714, Q := 2151311, U := (775610), V := (-1698349), sgn := (1) }],
    .gapPos 438 200 695 100 (1) 1351,
    .root 695 100 [{ xLo := 1, xHi := 37, P := 153, Q := 22, U := (-1), V := (7), sgn := (-1) }, { xLo := 9, xHi := 91479638, P := 169136817, Q := 24318203, U := (1917599), V := (-13337194), sgn := (-1) }],
    .gapPos 696 100 703 0 (-1) 419,
  ] },
  { p := 13, maxNw := 553001, maxR := 743, smallNw := 44, smallR := 6, sectors := [
    .gap0 0 100 24 100 (1) 35,
    .root 24 100 [{ xLo := 2, xHi := 35, P := 1, Q := 4, U := (1), V := (0), sgn := (-1) }, { xLo := 11, xHi := 2094530, P := 218214, Q := 885329, U := (230045), V := (-56701), sgn := (-1) }],
    .gapPos 25 100 52 100 (-1) 55,
    .root 52 100 [{ xLo := 2, xHi := 17, P := 10, Q := 19, U := (2), V := (-1), sgn := (1) }, { xLo := 11, xHi := 1676060, P := 967999, Q := 1844368, U := (119583), V := (-62762), sgn := (1) }],
    .gapPos 53 100 88 100 (1) 68,
    .root 88 100 [{ xLo := 2, xHi := 18, P := 8, Q := 9, U := (-1), V := (1), sgn := (-1) }, { xLo := 10, xHi := 2298207, P := 1378144, Q := 1555603, U := (200294), V := (-177445), sgn := (-1) }],
    .gapPos 89 100 144 100 (-1) 109,
    .root 144 100 [{ xLo := 1, xHi := 12, P := 13, Q := 9, U := (-2), V := (3), sgn := (1) }, { xLo := 9, xHi := 4537010, P := 4223024, Q := 2914943, U := (-742587), V := (1075823), sgn := (1) }],
    .gapPos 145 100 263 100 (1) 282,
    .root 263 100 [{ xLo := 1, xHi := 105, P := 29, Q := 11, U := (-3), V := (8), sgn := (-1) }, { xLo := 5, xHi := 1054343, P := 2541250, Q := 963769, U := (-358516), V := (945329), sgn := (-1) }],
    .gapPos 528 200 823 100 (-1) 766,
    .root 823 100 [{ xLo := 1, xHi := 65, P := 140, Q := 17, U := (-4), V := (33), sgn := (1) }, { xLo := 2, xHi := 1615106, P := 10281359, Q := 1248383, U := (155077), V := (-1277174), sgn := (1) }],
    .gapPos 824 100 830 0 (1) 352,
  ] },
  { p := 17, maxNw := 24631, maxR := 156, smallNw := 29, smallR := 5, sectors := [
    .gap0 0 100 18 100 (1) 22,
    .root 18 100 [{ xLo := 2, xHi := 8, P := 2, Q := 11, U := (-5), V := (1), sgn := (-1) }, { xLo := 6, xHi := 1049286, P := 261802, Q := 1400517, U := (-180584), V := (33757), sgn := (-1) }],
    .gapPos 19 100 38 100 (-1) 32,
    .root 38 100 [{ xLo := 2, xHi := 13, P := 5, Q := 13, U := (-5), V := (2), sgn := (1) }, { xLo := 5, xHi := 375593, P := 208315, Q := 537723, U := (183538), V := (-71103), sgn := (1) }],
    .gapPos 39 100 61 100 (1) 38,
    .root 61 100 [{ xLo := 2, xHi := 179, P := 13, Q := 21, U := (-8), V := (5), sgn := (-1) }],
    .gapPos 62 100 91 100 (-1) 55,
    .root 91 100 [{ xLo := 2, xHi := 100, P := 31, Q := 34, U := (11), V := (-10), sgn := (1) }, { xLo := 4, xHi := 177980, P := 254828, Q := 279533, U := (51788), V := (-47211), sgn := (1) }],
    .gapPos 92 100 132 100 (1) 55,
    .root 132 100 [{ xLo := 1, xHi := 20, P := 45, Q := 34, U := (-3), V := (4), sgn := (-1) }, { xLo := 4, xHi := 3371136, P := 3175493, Q := 2398021, U := (122743), V := (-162538), sgn := (-1) }],
    .gapPos 133 100 200 100 (-1) 91,
    .root 200 100 [{ xLo := 1, xHi := 57, P := 2, Q := 1, U := (0), V := (1), sgn := (1) }, { xLo := 3, xHi := 452469, P := 765844, Q := 381345, U := (-137231), V := (275597), sgn := (1) }],
    .gapPos 201 100 351 100 (1) 225,
    .root 351 100 [{ xLo := 1, xHi := 28, P := 116, Q := 33, U := (2), V := (-7), sgn := (-1) }, { xLo := 2, xHi := 1666880, P := 1319960, Q := 375561, U := (-94360), V := (331641), sgn := (-1) }],
    .gapPos 704 200 1079 100 (-1) 598,
    .root 1079 100 [{ xLo := 1, xHi := 12, P := 54, Q := 5, U := (-1), V := (11), sgn := (1) }, { xLo := 1, xHi := 5385650, P := 11018539, Q := 1021018, U := (82547), V := (-890824), sgn := (1) }],
    .gapPos 1080 100 1084 0 (1) 250,
  ] },
  { p := 19, maxNw := 8496, maxR := 92, smallNw := 40, smallR := 6, sectors := [
    .gap0 0 100 16 100 (1) 19,
    .root 16 100 [{ xLo := 2, xHi := 404, P := 1, Q := 6, U := (1), V := (0), sgn := (-1) }],
    .gapPos 17 100 34 100 (-1) 27,
    .root 34 100 [{ xLo := 2, xHi := 34, P := 11, Q := 32, U := (3), V := (-1), sgn := (1) }, { xLo := 5, xHi := 1785209, P := 286121, Q := 833442, U := (-161197), V := (55339), sgn := (1) }],
    .gapPos 35 100 54 100 (1) 29,
    .root 54 100 [{ xLo := 2, xHi := 10, P := 6, Q := 11, U := (2), V := (-1), sgn := (-1) }, { xLo := 4, xHi := 489115, P := 266670, Q := 492763, U := (-176463), V := (95497), sgn := (-1) }],
    .gapPos 55 100 77 100 (-1) 30,
    .root 77 100 [{ xLo := 1, xHi := 94, P := 7, Q := 9, U := (4), V := (-3), sgn := (1) }],
    .gapPos 78 100 108 100 (1) 47,
    .root 108 100 [{ xLo := 1, xHi := 13, P := 13, Q := 12, U := (1), V := (-1), sgn := (-1) }, { xLo := 3, xHi := 5614786, P := 687970, Q := 633321, U := (-74447), V := (80871), sgn := (-1) }],
    .gapPos 109 100 153 100 (-1) 59,
    .root 153 100 [{ xLo := 1, xHi := 12, P := 23, Q := 15, U := (2), V := (-3), sgn := (1) }, { xLo := 3, xHi := 874505, P := 349006, Q := 228017, U := (-48001), V := (73471), sgn := (1) }],
    .gapPos 154 100 227 100 (1) 82,
    .root 227 100 [{ xLo := 1, xHi := 13, P := 41, Q := 18, U := (-7), V := (16), sgn := (-1) }, { xLo := 2, xHi := 181529, P := 521021, Q := 228541, U := (18987), V := (-43286), sgn := (-1) }],
    .gapPos 228 100 394 100 (-1) 261,
    .root 394 100 [{ xLo := 1, xHi := 16, P := 75, Q := 19, U := (-1), V := (4), sgn := (1) }, { xLo := 2, xHi := 4434249, P := 25915611, Q := 6562724, U := (36583), V := (-144463), sgn := (1) }],
    .gapPos 790 200 1206 100 (1) 667,
    .root 1206 100 [{ xLo := 1, xHi := 21, P := 181, Q := 15, U := (1), V := (-12), sgn := (-1) }, { xLo := 1, xHi := 4299326, P := 21966680, Q := 1820211, U := (13562), V := (-163669), sgn := (-1) }],
    .gapPos 1207 100 1211 0 (-1) 270,
  ] },
  { p := 23, maxNw := 1761, maxR := 41, smallNw := 1761, smallR := 41, sectors := [] },
  { p := 29, maxNw := 375, maxR := 19, smallNw := 375, smallR := 19, sectors := [] },
  { p := 31, maxNw := 255, maxR := 15, smallNw := 255, smallR := 15, sectors := [] },
  { p := 37, maxNw := 104, maxR := 10, smallNw := 104, smallR := 10, sectors := [] },
  { p := 41, maxNw := 66, maxR := 8, smallNw := 66, smallR := 8, sectors := [] },
  { p := 43, maxNw := 54, maxR := 7, smallNw := 54, smallR := 7, sectors := [] },
  { p := 47, maxNw := 38, maxR := 6, smallNw := 38, smallR := 6, sectors := [] },
  { p := 53, maxNw := 25, maxR := 5, smallNw := 25, smallR := 5, sectors := [] },
  { p := 59, maxNw := 18, maxR := 4, smallNw := 18, smallR := 4, sectors := [] },
  { p := 61, maxNw := 16, maxR := 4, smallNw := 16, smallR := 4, sectors := [] }
]

def findAndCheckPrime (p : Nat) : List PrimeCert → Bool
  | [] => false
  | c :: cs => if c.p == p then checkPrimeCert c else findAndCheckPrime p cs

theorem findAndCheckPrime_sound {p : Nat} :
    ∀ (cs : List PrimeCert), findAndCheckPrime p cs = true →
      ∃ c : PrimeCert, c.p = p ∧ checkPrimeCert c = true
  | [], h => by simp [findAndCheckPrime] at h
  | c :: cs, h => by
    unfold findAndCheckPrime at h
    by_cases heq : c.p = p
    · have hb : (c.p == p) = true := by simp [heq]
      rw [hb] at h; simp only [↓reduceIte] at h
      exact ⟨c, heq, h⟩
    · have hb : (c.p == p) = false := by simp [heq]
      rw [hb] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact findAndCheckPrime_sound cs h

private theorem cert_branchA_p5  : findAndCheckPrime 5  primeCertTable = true := by decide
private theorem cert_branchA_p7  : findAndCheckPrime 7  primeCertTable = true := by decide
private theorem cert_branchA_p11 : findAndCheckPrime 11 primeCertTable = true := by decide
private theorem cert_branchA_p13 : findAndCheckPrime 13 primeCertTable = true := by decide
private theorem cert_branchA_p17 : findAndCheckPrime 17 primeCertTable = true := by decide
private theorem cert_branchA_p19 : findAndCheckPrime 19 primeCertTable = true := by decide
private theorem cert_branchA_p23_to_61 :
    ([23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List Nat).all
      (fun p => findAndCheckPrime p primeCertTable) = true := by decide

theorem findAndCheckPrime_all_5_to_61 {p : Nat}
    (hp : IntUFD.IsNatPrime p) (hp5 : 5 ≤ p) (hp61 : p ≤ 61) :
    ∃ c : PrimeCert, c.p = p ∧ checkPrimeCert c = true := by
  have hcases := prime_5_to_61_cases hp hp5 hp61
  have hbig := cert_branchA_p23_to_61
  simp only [List.all] at hbig
  rcases and_true_split hbig with ⟨h23, hbig⟩
  rcases and_true_split hbig with ⟨h29, hbig⟩
  rcases and_true_split hbig with ⟨h31, hbig⟩
  rcases and_true_split hbig with ⟨h37, hbig⟩
  rcases and_true_split hbig with ⟨h41, hbig⟩
  rcases and_true_split hbig with ⟨h43, hbig⟩
  rcases and_true_split hbig with ⟨h47, hbig⟩
  rcases and_true_split hbig with ⟨h53, hbig⟩
  rcases and_true_split hbig with ⟨h59, hbig⟩
  rcases and_true_split hbig with ⟨h61, _⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact findAndCheckPrime_sound primeCertTable cert_branchA_p5
  · exact findAndCheckPrime_sound primeCertTable cert_branchA_p7
  · exact findAndCheckPrime_sound primeCertTable cert_branchA_p11
  · exact findAndCheckPrime_sound primeCertTable cert_branchA_p13
  · exact findAndCheckPrime_sound primeCertTable cert_branchA_p17
  · exact findAndCheckPrime_sound primeCertTable cert_branchA_p19
  · exact findAndCheckPrime_sound primeCertTable h23
  · exact findAndCheckPrime_sound primeCertTable h29
  · exact findAndCheckPrime_sound primeCertTable h31
  · exact findAndCheckPrime_sound primeCertTable h37
  · exact findAndCheckPrime_sound primeCertTable h41
  · exact findAndCheckPrime_sound primeCertTable h43
  · exact findAndCheckPrime_sound primeCertTable h47
  · exact findAndCheckPrime_sound primeCertTable h53
  · exact findAndCheckPrime_sound primeCertTable h59
  · exact findAndCheckPrime_sound primeCertTable h61

end BranchACert

/-! ## Section 5: Stage 3 Master Theorem & Complete Resolution of the `Z[ζ₁₂]` Subfamily -/

private theorem z12a_diff_of_squares_ne_one {γ β : EInt}
    (_hγ : γ ≠ 0) (hβ : β ≠ 0) : γ ^ (2 : Nat) - β ^ (2 : Nat) ≠ 1 := by
  intro hsub
  have hfac : (γ - β) * (γ + β) = 1 := by
    rw [EInt.pow_two, EInt.pow_two] at hsub
    apply EInt.ext
    · have := congrArg EInt.re hsub; simp at this ⊢; grind
    · have := congrArg EInt.im hsub; simp at this ⊢; grind
  have hu1 : IsUnitE (γ - β) := ⟨γ + β, hfac⟩
  have hu2 : IsUnitE (γ + β) := ⟨γ - β, by rw [EInt.mul_comm]; exact hfac⟩
  have hsum : (γ - β) + (γ + β) = EInt.ofInt 2 * γ := by
    apply EInt.ext <;> simp <;> omega
  have hdiff : (γ + β) - (γ - β) = EInt.ofInt 2 * β := by
    apply EInt.ext <;> simp <;> omega
  rcases EInt.unit_cases hu1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases EInt.unit_cases hu2 with h2 | h2 | h2 | h2 | h2 | h2
  all_goals
    rw [h1, h2] at hfac hsum hdiff
    first
    | exact absurd hfac (by decide)
    | (have hrs := congrArg EInt.re hsum; simp [EInt.omega, EInt.omega2] at hrs; omega)
    | (have hβ0 : β = 0 := by
         have hrd := congrArg EInt.re hdiff; simp at hrd
         have hid := congrArg EInt.im hdiff; simp at hid
         apply EInt.ext
         · change β.re = 0; omega
         · change β.im = 0; omega
       exact hβ hβ0)

/-- **Stage 3 Main Theorem**: Under `CoverXZ12BoundSpec`, the non-real branch `w.im ≠ 0`
    of `β² + 1 = αᵖ` (`p ≥ 5` prime, `α ≠ 0` non-unit in `Z[ζ₃]`) has no solutions. -/
theorem branchA_impossible_of_coverXZ12 (hATG12 : CoverXZ12BoundSpec)
    {α β : EInt} {w : GInt} {p : Nat}
    (hp : IntUFD.IsNatPrime p) (hp5 : 5 ≤ p)
    (hα0 : α ≠ 0) (hαu : ¬IsUnitE α)
    (heq : β ^ (2 : Nat) + 1 = α ^ p)
    (hnorm_eq : GInt.norm w = EInt.norm α)
    (hge13 : 13 ≤ GInt.norm w)
    (hconic : 4 * ((w ^ p).re + 1) - (w ^ p).im * (w ^ p).im = 3 * (β.im * β.im))
    (him_ne : w.im ≠ 0) :
    False := by
  have hp61 : p ≤ 61 := prime_le_61_of_coverXZ12 hATG12 hp hp5 hα0 hαu heq
  have hodd : p % 2 = 1 := prime_odd_of_ge_five hp hp5
  obtain ⟨x, y, hx1, hy1, hxy_norm, htube⟩ :=
    branchA_quadrant_tube_reduction hp5 hodd hge13 him_ne hconic
  have hnw_α : x * x + y * y = EInt.norm α := hxy_norm.trans hnorm_eq
  have hbound248 : (x * x + y * y) ^ p < (2 : Int) ^ (248 : Nat) := by
    rw [hnw_α]
    exact (hATG12.bound_sq_add_one_eq_pow α β p hp hp5 hα0 hαu heq).2.1
  have hnot2 : EInt.norm α % 2 ≠ 0 := fun hev =>
    not_two_dvd_base_of_sq_add_one_eq_pow (by omega) heq ((norm_even_iff_two_dvd α).mp hev)
  have hnorm_b2 : EInt.norm (β ^ (2 : Nat) + 1) = (EInt.norm α) ^ p := by
    rw [heq, EInt.norm_pow]
  have hnot3 : EInt.norm α % 3 ≠ 0 := by
    intro hm3
    have hdiv : ∀ k : Nat, 1 ≤ k → ((EInt.norm α) ^ k) % 3 = 0
      | 0, hk => by omega
      | k + 1, _ => by rw [Int.pow_succ, Int.mul_emod, hm3]; simp
    have := hdiv p (by omega)
    rw [← hnorm_b2] at this
    exact norm_sq_add_one_mod3_ne_zero β this
  have hne2mod3 : EInt.norm α % 3 ≠ 2 := norm_mod3_ne_two α
  have hnot7 : EInt.norm α % 7 ≠ 0 := by
    intro hm7
    have hdiv : ∀ k : Nat, 1 ≤ k → ((EInt.norm α) ^ k) % 7 = 0
      | 0, hk => by omega
      | k + 1, _ => by rw [Int.pow_succ, Int.mul_emod, hm7]; simp
    have := hdiv p (by omega)
    rw [← hnorm_b2] at this
    exact norm_sq_add_one_mod7_ne_zero β this
  have hα_nn : 0 ≤ EInt.norm α := EInt.norm_nonneg α
  have hmod2 : (x * x + y * y) % 2 = 1 := by rw [hnw_α]; omega
  have hmod3 : (x * x + y * y) % 3 = 1 := by rw [hnw_α]; omega
  have hmod7 : (x * x + y * y) % 7 ≠ 0 := by rw [hnw_α]; exact hnot7
  obtain ⟨c, rfl, hc_ok⟩ := BranchACert.findAndCheckPrime_all_5_to_61 hp hp5 hp61
  exact BranchACert.checkPrimeCert_sound hc_ok hx1 hy1 (by omega) hbound248
    hmod2 hmod3 hmod7 htube

/-- **Complete Exclusion of Non-Unit Prime-Exponent Solutions to `β² + 1 = αᵖ` (`p ≥ 5`)**:
    Combines Stage 1 (`Z12Int`), Stage 2 (`Z12BranchB`, `w.im = 0`), and Stage 3
    (`Z12BranchA`, `w.im ≠ 0`) purely in the Lean kernel. -/
theorem no_nonunit_sq_add_one_eq_prime_pow (hATG12 : CoverXZ12BoundSpec)
    {p : Nat} {α β : EInt}
    (hp : IntUFD.IsNatPrime p) (hp5 : 5 ≤ p)
    (hα0 : α ≠ 0) (hαu : ¬IsUnitE α) :
    β ^ (2 : Nat) + 1 ≠ α ^ p := by
  intro heq
  have hodd : p % 2 = 1 := prime_odd_of_ge_five hp hp5
  obtain ⟨w, hwp, hnorm_eq, hge13, hconic⟩ :=
    sq_add_one_eq_odd_pow_gaussian_reduction (by omega) hodd hα0 hαu heq
  by_cases him0 : w.im = 0
  · exact branchB_impossible_of_coverXZ12 hATG12 hp hp5 hα0 hαu heq hwp hge13 him0
  · exact branchA_impossible_of_coverXZ12 hATG12 hp hp5 hα0 hαu heq hnorm_eq hge13 hconic him0

/-- **Complete Resolution of `α^m - β² = 1` over `Z[ζ₃] \ {0}` for ALL `m ≥ 2`**:
    Under `CoverXZ12BoundSpec`, `α^m - β² = 1` admits **zero** non-unit solutions for all
    `m ≥ 2`; every nonzero solution is a cyclotomic unit solution (`gcd(m, 6) = 1`). -/
theorem no_nonunit_pow_sub_sq_eq_one (hATG12 : CoverXZ12BoundSpec)
    {m : Nat} {α β : EInt}
    (hm : 2 ≤ m) (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hαu : ¬IsUnitE α) :
    α ^ m - β ^ (2 : Nat) ≠ 1 := by
  intro hsub
  by_cases h2 : 2 ∣ m
  · rcases h2 with ⟨k, rfl⟩
    exact z12a_diff_of_squares_ne_one (γ := α ^ k) (β := β) (by
      intro h0
      have : (EInt.norm α) ^ k = 0 := by rw [← EInt.norm_pow, h0]; rfl
      have := int_pow_pos (EInt.norm_pos hα0) k
      omega) hβ0 (by
        have hpow : α ^ (2 * k) = (α ^ k) ^ (2 : Nat) := by
          rw [Nat.mul_comm 2 k, EInt.pow_mul α k 2]
        rwa [hpow] at hsub)
  · by_cases h3 : 3 ∣ m
    · rcases h3 with ⟨k, rfl⟩
      have hαk_nz : α ^ k ≠ 0 := by
        intro h0
        have : (EInt.norm α) ^ k = 0 := by rw [← EInt.norm_pow, h0]; rfl
        have := int_pow_pos (EInt.norm_pos hα0) k
        omega
      have hpow3 : α ^ (3 * k) = (α ^ k) ^ (3 : Nat) := by
        rw [Nat.mul_comm 3 k, EInt.pow_mul α k 3]
      have heq_23 : EInt.ofInt (-1) * (β ^ (2 : Nat)) + EInt.ofInt 1 * ((α ^ k) ^ (3 : Nat)) = 1 := by
        rw [← hpow3]
        apply EInt.ext
        · have := congrArg EInt.re hsub; simp at this ⊢; omega
        · have := congrArg EInt.im hsub; simp at this ⊢; omega
      have ⟨hbad, _⟩ := (prop3_1_signed_2_3 (.inr rfl) (.inl rfl) hβ0 hαk_nz).mp heq_23
      omega
    · obtain ⟨p, hp, k, hmk⟩ := IntUFD.exists_nat_prime_dvd hm
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · subst hk0; simp at hmk; omega
        · omega
      have hp5 : 5 ≤ p := by
        have hp2 : 2 ≤ p := hp.1
        by_contra hlt5
        have hc : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases hc with rfl | rfl | rfl
        · exact h2 ⟨k, hmk⟩
        · exact h3 ⟨k, hmk⟩
        · rcases hp.2 2 ⟨2, rfl⟩ with h | h <;> omega
      have hna3 : 3 ≤ EInt.norm α := EInt.norm_ge_three_of_nonunit hα0 hαu
      have hpow_ge3 : 3 ≤ (EInt.norm α) ^ k := by
        have h1 : (3 : Int) ^ (1 : Nat) ≤ (3 : Int) ^ k :=
          z12a_int_pow_mono_exp (by decide) hk1
        have h2 : (3 : Int) ^ k ≤ (EInt.norm α) ^ k :=
          int_pow_ge_of_ge (by decide) hna3 k
        have h31 : (3 : Int) ^ (1 : Nat) = 3 := by decide
        omega
      have hαk_nz : α ^ k ≠ 0 := by
        intro h0
        have : (EInt.norm α) ^ k = 0 := by rw [← EInt.norm_pow, h0]; rfl
        omega
      have hαk_nu : ¬IsUnitE (α ^ k) := by
        intro hu
        have : (EInt.norm α) ^ k = 1 := by
          rw [← EInt.norm_pow]; exact (EInt.isUnitE_iff_norm_eq_one _).mp hu
        omega
      have hb2_add : β ^ (2 : Nat) + 1 = (α ^ k) ^ p := by
        have hpow : α ^ m = (α ^ k) ^ p := by
          rw [hmk, Nat.mul_comm p k, EInt.pow_mul α k p]
        rw [← hpow]
        apply EInt.ext
        · have := congrArg EInt.re hsub; simp at this ⊢; omega
        · have := congrArg EInt.im hsub; simp at this ⊢; omega
      exact no_nonunit_sq_add_one_eq_prime_pow hATG12 hp hp5 hαk_nz hαk_nu hb2_add

end EisensteinCatalan
