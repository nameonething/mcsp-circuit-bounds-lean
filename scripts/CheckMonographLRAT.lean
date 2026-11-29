import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Tactic.BVDecide.LRAT.Checker

open Std.Sat
open Std.Tactic.BVDecide

/-- Parse the one-clause-per-line DIMACS format emitted by the companion writer. -/
private def readCNF (text : String) : Except String (CNF Nat) := do
  let mut dims : Option (Nat × Nat) := none
  let mut cnf : CNF Nat := .empty
  for line in text.splitOn "\n" do
    let fields := (line.trimAscii.toString.splitOn " ").filter (· != "")
    match fields with
    | [] | "c" :: _ => pure ()
    | ["p", "cnf", n, k] =>
      if dims.isSome then throw "duplicate DIMACS header"
      let some vars := n.toNat? | throw "invalid variable count"
      let some count := k.toNat? | throw "invalid clause count"
      dims := some (vars, count)
    | literals =>
      let some (vars, _) := dims | throw "clause before header"
      if literals.getLast? != some "0" then throw "missing final zero"
      let mut clause : CNF.Clause Nat := .empty
      for s in literals.dropLast do
        let some lit := s.toInt? | throw "invalid DIMACS literal"
        if lit == 0 || lit.natAbs > vars then throw "literal outside declared range"
        clause := clause.add (lit.natAbs - 1) (lit > 0)
      cnf := cnf.add clause
  let some (_, count) := dims | throw "missing DIMACS header"
  if cnf.clauses.size != count then throw "incorrect clause count"
  return cnf

def main (args : List String) : IO UInt32 := do
  let [formulaPath, proofPath] := args | throw (IO.userError "usage: CheckLRAT FORMULA PROOF")
  let cnf ← IO.ofExcept (readCNF (← IO.FS.readFile formulaPath))
  let proof ← LRAT.loadLRATProof proofPath
  if LRAT.check proof cnf then
    IO.println s!"UNSAT checked: {cnf.clauses.size} clauses, {proof.size} proof actions"
    return 0
  throw (IO.userError "invalid LRAT certificate")
