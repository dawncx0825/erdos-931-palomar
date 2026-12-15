module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_42_0
public import JSP773.Cert.BasisY_24_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S43_25_4_7
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_42_0
open JSP773.R43.BasisY_24_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 0), (0, 0, 2), (3, 0, 2), (0, 0, 4), (3, 0, 4), (0, 0, 6), (3, 0, 6), (0, 0, 8), (3, 0, 8), (0, 0, 10), (3, 0, 10), (0, 0, 12), (3, 0, 12), (0, 0, 14), (3, 0, 14), (0, 0, 16), (3, 0, 16), (0, 0, 18), (3, 0, 18), (0, 0, 20), (3, 0, 20), (0, 0, 22), (3, 0, 22), (0, 2, 0), (3, 2, 0), (0, 2, 2), (3, 2, 2), (0, 2, 4), (3, 2, 4), (0, 2, 6), (3, 2, 6), (0, 2, 8), (3, 2, 8), (0, 2, 10), (3, 2, 10), (0, 2, 12), (3, 2, 12), (0, 2, 14), (3, 2, 14)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "42 24 0 0 4 7 0 32 4" entriesX entriesY "0 0 0;3 0 0;0 0 2;3 0 2;0 0 4;3 0 4;0 0 6;3 0 6;0 0 8;3 0 8;0 0 10;3 0 10;0 0 12;3 0 12;0 0 14;3 0 14;0 0 16;3 0 16;0 0 18;3 0 18;0 0 20;3 0 20;0 0 22;3 0 22;0 2 0;3 2 0;0 2 2;3 2 2;0 2 4;3 2 4;0 2 6;3 2 6;0 2 8;3 2 8;0 2 10;3 2 10;0 2 12;3 2 12;0 2 14;3 2 14"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 42 24 0 0 4 7 0 32 4 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 42 24 0 0 4 7 :=
  ⟨0, 32, 4, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (43-1) (25-1) u v 4 7 := ⟨_, _, cert⟩
end JSP773.R43.S43_25_4_7
