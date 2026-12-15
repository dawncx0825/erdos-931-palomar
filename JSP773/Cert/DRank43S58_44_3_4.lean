module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_57_0
public import JSP773.Cert.BasisY_43_0

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S58_44_3_4
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_57_0
open JSP773.R43.BasisY_43_0
private noncomputable def g3 : List (Nat × Nat × Nat) := [(3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 0, 8), (3, 0, 10), (3, 0, 12), (3, 0, 14), (3, 0, 16), (3, 0, 18), (3, 0, 20), (3, 0, 22), (3, 0, 24), (3, 0, 26), (3, 0, 28), (3, 0, 30), (3, 0, 32), (3, 0, 34), (3, 0, 36), (3, 0, 38), (3, 0, 40), (0, 1, 1), (0, 1, 3), (0, 1, 5), (0, 1, 7), (0, 1, 9), (0, 1, 11), (0, 1, 13), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 1, 29), (0, 1, 31), (0, 1, 33), (0, 1, 35), (0, 1, 37), (0, 1, 39), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 2, 8), (3, 2, 10), (3, 2, 12), (3, 2, 14), (3, 2, 16), (3, 2, 18), (3, 2, 20), (3, 2, 22), (3, 2, 24), (3, 2, 26), (3, 2, 28), (3, 2, 30), (3, 2, 32), (3, 2, 34), (3, 2, 36), (3, 2, 38), (0, 3, 1), (0, 3, 3), (0, 3, 5)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "57 43 1 0 3 4 0 51 3" entriesX entriesY "3 0 0;3 0 2;3 0 4;3 0 6;3 0 8;3 0 10;3 0 12;3 0 14;3 0 16;3 0 18;3 0 20;3 0 22;3 0 24;3 0 26;3 0 28;3 0 30;3 0 32;3 0 34;3 0 36;3 0 38;3 0 40;0 1 1;0 1 3;0 1 5;0 1 7;0 1 9;0 1 11;0 1 13;0 1 15;0 1 17;0 1 19;0 1 21;0 1 23;0 1 25;0 1 27;0 1 29;0 1 31;0 1 33;0 1 35;0 1 37;0 1 39;3 2 0;3 2 2;3 2 4;3 2 6;3 2 8;3 2 10;3 2 12;3 2 14;3 2 16;3 2 18;3 2 20;3 2 22;3 2 24;3 2 26;3 2 28;3 2 30;3 2 32;3 2 34;3 2 36;3 2 38;0 3 1;0 3 3;0 3 5"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 57 43 1 0 3 4 0 51 3 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 57 43 1 0 3 4 :=
  ⟨0, 51, 3, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (58-1) (44-1) u v 3 4 := ⟨_, _, cert⟩
end JSP773.R43.S58_44_3_4
