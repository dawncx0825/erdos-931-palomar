module
public meta import Lean
public meta import JSP773.DRank43Comp
public meta import JSP773.MakeWitness

public meta section
namespace JSP773.MakeWitness
open Lean Elab Term Comp43

private def matrix (key : Ident) : TermElabM (List (List Nat)) := do
  let name ← realizeGlobalConstNoOverloadWithInfo key
  let ci ← getConstInfo name
  let some (.lit (.strVal s)) := ci.value? | throwError "expected a matrix string at {name}"
  return (s.splitOn ";").map fun r => (r.splitOn " ").filterMap String.toNat?

elab "basisMatrix% " key:ident : term => do
  return toExpr (← matrix key)

elab "rankWitness% " args:str x:ident y:ident triples:str : term => do
  let [k,l,u,v,q,p,r,a,b] := (args.getString.splitOn " ").filterMap String.toNat?
    | throwError "expected nine parameters"
  let mut gs := #[]
  if !triples.getString.isEmpty then
    for line in triples.getString.splitOn ";" do
      let [d,i,j] := (line.splitOn " ").filterMap String.toNat?
        | throwError "expected a triple"
      gs := gs.push (d,i,j)
  let rows := projRows k l u v q p (slk k l q p r a b) (← matrix x) (← matrix y) gs.toList
  witness rows (Array.range gs.size) 48
end JSP773.MakeWitness
