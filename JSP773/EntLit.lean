module
public meta import Lean
public import JSP773.TriC0

/-!
The table has hundreds of thousands of entries. Expand the seven natural
numbers of each entry directly to a constructor term. Each resulting table
is checked independently against the expansion by the existing Lean proofs.
-/
public meta section
namespace JSP773.TriC0
open Lean Elab Term

private def listOf (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (Lean.mkConst ``List.cons [.zero]) ty x t)
    (mkApp (Lean.mkConst ``List.nil [.zero]) ty)

elab "expansionRows% " data:str : term => do
  let ty := Lean.mkConst ``Ent
  let mut rows := #[]
  for row in data.getString.splitOn ";" do
    let mut es := #[]
    unless row.isEmpty do
      for e in row.splitOn " " do
        let fields := e.splitOn ","
        unless fields.length == 7 do throwError "expected seven entry fields"
        let mut term := Lean.mkConst ``Ent.mk
        for field in fields do
          let some n := field.toNat? | throwError "expected a natural number"
          term := mkApp term (mkRawNatLit n)
        es := es.push term
    rows := rows.push (listOf ty es)
  return listOf (mkApp (Lean.mkConst ``List [.zero]) ty) rows

end JSP773.TriC0
