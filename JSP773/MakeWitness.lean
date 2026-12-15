module
public meta import Lean
public meta import JSP773.DRank43Comp

/-!
Reconstruct finite-field witnesses during elaboration. The result is a pair of literal lists.
The elimination algorithm has no role in the soundness argument. The consuming declarations
check these lists using the ordinary kernel and the original certificate predicates.
-/

public meta section
namespace JSP773.MakeWitness

open Lean Elab Term Comp

private def width : Nat := 72
private def pack (bits : Nat) (xs : List Nat) : Nat :=
  xs.reverse.foldl (fun a x => (a <<< bits) + x) 0

-- For x < P² the upward-rounded reciprocal gives floor(x/P) exactly.
-- Lanes are 72 bits apart. With a shift of 52, even P² times the reciprocal fits.
private def reduce (mask x : Nat) : Nat :=
  x - (((x * ((2^52 + P - 1) / P)) >>> 52) &&& mask) * P

private def inv (a : Nat) : Nat := Id.run do
  let mut b := a
  let mut z := 1
  let mut k := P - 2
  for _ in [:17] do
    if k % 2 == 1 then z := z*b%P
    b := b*b%P
    k := k/2
  return z

private def entry (x j : Nat) : Nat := (x >>> (width*j)) &&& 131071

private def inverse (rows : Array (Array Nat)) (cols : Array Nat) (bits : Nat) :
    Except String (Array Nat) := do
  let n := rows.size
  if cols.size != n then throw "wrong pivot count"
  let mask := pack width (List.replicate (2*n) 131071)
  let mut a := Array.emptyWithCapacity n
  for i in [:n] do
    let row := rows[i]!
    let left := pack width (cols.toList.map fun j => row[j]!)
    a := a.push (left + (1 <<< (width*(n+i))))
  for i in [:n] do
    let mut p := i
    while p < n && entry a[p]! i == 0 do
      p := p+1
    if p == n then throw "singular minor"
    a := a.swapIfInBounds i p
    let x := a[i]!
    let base := reduce mask (x * inv (entry x i))
    a := a.set! i base
    for j in [:n] do
      if j != i then
        let old := a[j]!
        let m := entry old i
        if m != 0 then
          a := a.set! j (reduce mask (old + (P-m)*base))
  let mut out := Array.replicate (rows[0]?.getD #[]).size 0
  for i in [:n] do
    let x := a[i]!
    let mut packed := 0
    for j in [:n] do
      packed := (packed <<< bits) + entry x (2*n-1-j)
    out := out.set! cols[i]! packed
  return out

def witness (rows : List (List Nat)) (cols : Array Nat) (bits : Nat) :
    TermElabM Expr := do
  let .ok vals := inverse (rows.map List.toArray).toArray cols bits
    | throwError "certificate pivot check failed"
  let np := vals.toList
  let mut qs := #[]
  for row in rows, i in [:rows.length] do
    let d := dot row np - (1 <<< (bits*i))
    if d%P != 0 then throwError "invalid quotient at row {i}"
    qs := qs.push (d/P)
  return toExpr (np, qs.toList)

private def ints (s : String) : List Int :=
  (s.splitOn " ").filterMap String.toInt?

elab "intervalWitness% " descr:str pivots:str bits:num : term => do
  let [k,l,ln,ld,op,hn,hd,w,x,y,u,v,i,j] := ints descr.getString
    | throwError "bad row description"
  let r : Rec := ⟨k.toNat,l.toNat,ln.toNat,ld.toNat,op != 0,hn.toNat,hd.toNat,
    w.toNat,x.toNat,y.toNat,u.toNat,v.toNat,i,j⟩
  witness (rowsFlat r) ((ints pivots.getString).map Int.toNat).toArray bits.getNat

end JSP773.MakeWitness
