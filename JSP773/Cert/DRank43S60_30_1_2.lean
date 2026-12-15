module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_59_0
public import JSP773.Cert.BasisY_29_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S60_30_1_2
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_59_0
open JSP773.R43.BasisY_29_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 0, 8), (3, 0, 10), (3, 0, 12), (3, 0, 14), (3, 0, 16), (3, 0, 18), (3, 0, 20), (3, 0, 22), (3, 0, 24), (3, 0, 26), (0, 1, 1), (0, 1, 3), (0, 1, 5), (0, 1, 7), (0, 1, 9), (0, 1, 11), (0, 1, 13), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 23), (0, 1, 25), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 2, 8), (3, 2, 10), (3, 2, 12), (3, 2, 14), (3, 2, 16), (3, 2, 18), (3, 2, 20), (3, 2, 22), (3, 2, 24), (3, 2, 26), (0, 3, 1), (0, 3, 3), (0, 3, 5), (0, 3, 7), (0, 3, 9), (0, 3, 11), (0, 3, 13), (0, 3, 15), (0, 3, 17), (0, 3, 19), (0, 3, 21), (0, 3, 23), (3, 4, 0), (3, 4, 2), (3, 4, 4), (3, 4, 6), (3, 4, 8), (3, 4, 10), (3, 4, 12), (3, 4, 14), (3, 4, 16), (3, 4, 18), (3, 4, 20), (3, 4, 22), (3, 4, 24), (0, 5, 1), (0, 5, 3), (0, 5, 5), (0, 5, 7), (0, 5, 9), (0, 5, 11)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "59 29 1 0 1 2 0 51 1" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;3 0 8;3 0 10;3 0 12;3 0 14;3 0 16;3 0 18;3 0 20;3 0 22;3 0 24;3 0 26;0 1 1;0 1 3;0 1 5;0 1 7;0 1 9;0 1 11;0 1 13;0 1 15;0 1 17;0 1 19;0 1 21;0 1 23;0 1 25;3 2 0;3 2 2;3 2 4;3 2 6;3 2 8;3 2 10;3 2 12;3 2 14;3 2 16;3 2 18;3 2 20;3 2 22;3 2 24;3 2 26;0 3 1;0 3 3;0 3 5;0 3 7;0 3 9;0 3 11;0 3 13;0 3 15;0 3 17;0 3 19;0 3 21;0 3 23;3 4 0;3 4 2;3 4 4;3 4 6;3 4 8;3 4 10;3 4 12;3 4 14;3 4 16;3 4 18;3 4 20;3 4 22;3 4 24;0 5 1;0 5 3;0 5 5;0 5 7;0 5 9;0 5 11"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 59 29 1 0 1 2 0 51 1 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 59 29 1 0 1 2 :=
  ⟨0, 51, 1, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (60-1) (30-1) u v 1 2 := ⟨_, _, cert⟩
end JSP773.R43.S60_30_1_2
