import EisensteinCatalan

/-!
  # Formal Axiom & Kernel Soundness Audit (`AuditAxioms.lean`)
  Prints the exact kernel axiom footprint of every major lemma, proposition,
  and main theorem in `EisensteinCatalan` (`Lean 4 v4.34.1`).
-/

-- 1. Pure-kernel unconditional propositions & main theorems (parameterized by `CoverXBoundSpec` & `FiniteATGSearchCert`):
#print axioms EisensteinCatalan.lemma1_unit_isolation
#print axioms EisensteinCatalan.lemma1_unit_solutions_exist_iff
#print axioms EisensteinCatalan.QRat.prop1_rational_audit_verified
#print axioms EisensteinCatalan.prop2_no_signed_catalan_3_3
#print axioms EisensteinCatalan.prop3_1_signed_2_3
#print axioms EisensteinCatalan.prop3_1_signed_4_3
#print axioms EisensteinCatalan.prop3_2_no_alpha2_plus_beta4_eq_one
#print axioms EisensteinCatalan.prop4_same_odd_prime_diff_one
#print axioms EisensteinCatalan.prop4_same_odd_prime_diff_two_odd
#print axioms EisensteinCatalan.prop5_no_mixed_3_p
#print axioms EisensteinCatalan.theorem2_part1_signed_2_3
#print axioms EisensteinCatalan.theorem2_part3_even_minus_sq
#print axioms EisensteinCatalan.theorem1_signed_eisenstein_catalan
#print axioms EisensteinCatalan.theorem2_part2_sq_plus_signed_pow
#print axioms EisensteinCatalan.corollary1_classical_eisenstein_catalan

-- 2. Native-evaluated finite ATG box specializations (`by native_decide`):
#print axioms EisensteinCatalan.finiteATGSearchCert_verified
#print axioms EisensteinCatalan.theorem1_from_ATG
#print axioms EisensteinCatalan.theorem2_part2_from_ATG
#print axioms EisensteinCatalan.corollary1_from_ATG
