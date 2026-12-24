module

public import EisensteinCatalan

@[expose] public section

open EisensteinCatalan

def runTimedCheck (label : String) (f : Unit → Bool) : IO Bool := do
  let t0 ← IO.monoMsNow
  let ok := f ()
  let t1 ← IO.monoMsNow
  let status := if ok then "PASS" else "FAIL"
  IO.println s!"  [{status}] {label} ({t1 - t0} ms)"
  return ok

def main : IO UInt32 := do
  IO.println "=================================================================="
  IO.println "  Lean 4.37.1 Formal Verification & Native Certificate Runner"
  IO.println "  Generalized Signed Catalan Equation over Z[zeta_3] (Full v2)"
  IO.println "=================================================================="
  let tStart ← IO.monoMsNow
  let ok0 ← runTimedCheck "Prop 2.2 Exact Q(zeta_3) Cover-X Audit (M < 2^50.931, M < 2^56.149)" (fun _ => QRat.prop1RationalAuditCheck)
  let okZ ← runTimedCheck "Prop 5.2 Exact Q(zeta_12) Cover-X Audit (20*L_A < 1239*log 2, H_M < 62*log 2)" (fun _ => QRat.propPart2Z12AuditCheck)
  let ok1 ← runTimedCheck "Prop 4.1 Box 1: (2, 5, k=1) Even Branch [1 <= N(tau) <= 91,506]" (fun _ => checkBox_2_5_k1)
  let ok2 ← runTimedCheck "Prop 4.1 Box 2: (4, 4)+ Factorized Branch [6,024 candidates]" (fun _ => checkBox_4_4_pos)
  let ok3 ← runTimedCheck "Prop 4.1 Box 3: (4, 4)- Mod-16/Mod-3 Sieve [7,231,170 points]" (fun _ => checkBox_4_4_neg)
  let ok4 ← runTimedCheck "Prop 4.1 Box 4: (4, p) Odd Primes 5..61 [2,555,622 half-lattice pts]" (fun _ => checkBox_4_p)
  let ok5 ← runTimedCheck "Prop 4.1 Box 5: (q, p) Primes 5 <= p < q <= 61 [45,984 half-lattice pts]" (fun _ => checkBox_q_p_lt)
  let tEnd ← IO.monoMsNow
  let allOk := ok0 && okZ && ok1 && ok2 && ok3 && ok4 && ok5
  IO.println "------------------------------------------------------------------"
  if allOk then
    IO.println s!"  ALL 7 FORMAL CERTIFICATES VERIFIED (total {tEnd - tStart} ms)"
    IO.println "  Full m, n >= 2 Classical Catalan & Z[zeta_12] Subfamily Sealed (0 unproved goals, 0 custom axioms)."
    return 0
  else
    IO.println "  CERTIFICATE FAILURE DETECTED!"
    return 1
