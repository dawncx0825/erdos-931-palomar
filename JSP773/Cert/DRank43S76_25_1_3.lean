module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_75_1
public import JSP773.Cert.BasisY_24_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S76_25_1_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_75_1
open JSP773.R43.BasisY_24_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 6), (0, 0, 8), (0, 0, 10), (0, 0, 12), (0, 0, 14), (0, 0, 16), (0, 0, 18), (0, 0, 20), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 1, 6), (3, 1, 8), (3, 1, 10), (3, 1, 12), (3, 1, 14), (3, 1, 16), (3, 1, 18), (3, 1, 20), (3, 1, 22), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (0, 2, 10), (0, 2, 12), (0, 2, 14), (0, 2, 16), (0, 2, 18), (0, 2, 20), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 3, 6), (3, 3, 8), (3, 3, 10), (3, 3, 12), (3, 3, 14), (3, 3, 16), (3, 3, 18), (3, 3, 20), (3, 3, 22), (0, 4, 0), (0, 4, 2), (0, 4, 4), (0, 4, 6), (0, 4, 8), (0, 4, 10), (0, 4, 12), (0, 4, 14), (0, 4, 16), (0, 4, 18), (3, 5, 0), (3, 5, 2), (3, 5, 4), (3, 5, 6), (3, 5, 8), (3, 5, 10), (3, 5, 12), (3, 5, 14), (3, 5, 16), (3, 5, 18), (3, 5, 20), (3, 5, 22), (0, 6, 0), (0, 6, 2), (0, 6, 4), (0, 6, 6), (0, 6, 8), (0, 6, 10)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "75 24 0 0 1 3 0 64 0" entriesX entriesY "0 0 0;0 0 2;0 0 4;0 0 6;0 0 8;0 0 10;0 0 12;0 0 14;0 0 16;0 0 18;0 0 20;3 1 0;3 1 2;3 1 4;3 1 6;3 1 8;3 1 10;3 1 12;3 1 14;3 1 16;3 1 18;3 1 20;3 1 22;0 2 0;0 2 2;0 2 4;0 2 6;0 2 8;0 2 10;0 2 12;0 2 14;0 2 16;0 2 18;0 2 20;3 3 0;3 3 2;3 3 4;3 3 6;3 3 8;3 3 10;3 3 12;3 3 14;3 3 16;3 3 18;3 3 20;3 3 22;0 4 0;0 4 2;0 4 4;0 4 6;0 4 8;0 4 10;0 4 12;0 4 14;0 4 16;0 4 18;3 5 0;3 5 2;3 5 4;3 5 6;3 5 8;3 5 10;3 5 12;3 5 14;3 5 16;3 5 18;3 5 20;3 5 22;0 6 0;0 6 2;0 6 4;0 6 6;0 6 8;0 6 10"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 75 24 0 0 1 3 0 64 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 75 24 0 0 1 3 :=
  ⟨0, 64, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (76-1) (25-1) u v 1 3 := ⟨_, _, cert⟩
end JSP773.R43.S76_25_1_3
