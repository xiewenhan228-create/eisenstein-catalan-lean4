module

public import EisensteinCatalan
public import Solution

@[expose] public section

/-!
  # Formal Axiom & Kernel Soundness Audit (`AuditAxioms.lean`)
  Prints the exact kernel axiom footprint of every major lemma, proposition,
  Part II `Z[ζ₁₂]` theorem, and main theorem in `EisensteinCatalan` and `Solution`
  (`Lean 4 v4.37.1`).
-/

-- 1. Pure-kernel Solution declarations verified by Palomar / Comparator (13 theorems):
#print axioms EisensteinCatalanChallenge.chal_lemma1_unit_solutions_exist_iff
#print axioms EisensteinCatalanChallenge.chal_prop2_no_signed_catalan_3_3
#print axioms EisensteinCatalanChallenge.chal_prop3_1_signed_2_3
#print axioms EisensteinCatalanChallenge.chal_prop3_1_signed_4_3
#print axioms EisensteinCatalanChallenge.chal_prop3_2_no_alpha2_plus_beta4_eq_one
#print axioms EisensteinCatalanChallenge.chal_prop4_same_odd_prime_diff_one
#print axioms EisensteinCatalanChallenge.chal_prop5_no_mixed_3_p
#print axioms EisensteinCatalanChallenge.chal_theorem2_part3_even_minus_sq
#print axioms EisensteinCatalanChallenge.chal_theorem1_signed_eisenstein_catalan
#print axioms EisensteinCatalanChallenge.chal_theorem2_part2_sq_plus_signed_pow
#print axioms EisensteinCatalanChallenge.chal_theorem2_part4_pow_sub_sq
#print axioms EisensteinCatalanChallenge.chal_theorem2_part5_neg_sq_add_signed_odd_pow
#print axioms EisensteinCatalanChallenge.chal_corollary1_classical_eisenstein_catalan

-- 2. Zero-axiom rational Cover-X interval audits (both Q(zeta_3) and Q(zeta_12)):
#print axioms EisensteinCatalan.QRat.prop1_rational_audit_verified
#print axioms EisensteinCatalan.QRat.propPart2_z12_rational_audit_verified

-- 3. Pure-kernel Part II Z[zeta_12] & full m, n >= 2 seal theorems:
#print axioms EisensteinCatalan.eint_sq_ne_three
#print axioms EisensteinCatalan.small_beta_bounds_unconditional
#print axioms EisensteinCatalan.no_nonunit_sq_add_one_eq_prime_pow
#print axioms EisensteinCatalan.no_nonunit_pow_sub_sq_eq_one
#print axioms EisensteinCatalan.theorem2_part4_pow_sub_sq
#print axioms EisensteinCatalan.theorem2_part5_neg_sq_add_signed_odd_pow
#print axioms EisensteinCatalan.theorem1_from_spec
#print axioms EisensteinCatalan.theorem2_part2_from_spec
#print axioms EisensteinCatalan.corollary1_full_from_spec

-- 4. Native-evaluated finite ATG box specializations (`by native_decide` in VerifiedCertificates.lean):
#print axioms EisensteinCatalan.finiteATGSearchCert_verified
#print axioms EisensteinCatalan.theorem1_from_ATG
#print axioms EisensteinCatalan.theorem2_part2_from_ATG
#print axioms EisensteinCatalan.corollary1_full_from_ATG
