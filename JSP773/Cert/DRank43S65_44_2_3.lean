module
public import JSP773.RankPredicate
import JSP773.RankWitness
public import JSP773.Cert.BasisX_64_0
public import JSP773.Cert.BasisY_43_1

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.S65_44_2_3
open JSP773.Comp43 JSP773.DRank43
open JSP773.R43.BasisX_64_0
open JSP773.R43.BasisY_43_1
private noncomputable def g3 : List (Nat × Nat × Nat) := [(0, 0, 0), (3, 0, 1), (0, 0, 2), (3, 0, 3), (0, 0, 4), (3, 0, 5), (0, 0, 6), (3, 0, 7), (0, 0, 8), (3, 0, 9), (0, 0, 10), (3, 0, 11), (0, 0, 12), (3, 0, 13), (0, 0, 14), (3, 0, 15), (0, 0, 16), (3, 0, 17), (0, 0, 18), (3, 0, 19), (0, 0, 20), (3, 0, 21), (0, 0, 22), (3, 0, 23), (0, 0, 24), (3, 0, 25), (0, 0, 26), (3, 0, 27), (0, 0, 28), (3, 0, 29), (0, 0, 30), (3, 0, 31), (0, 0, 32), (3, 0, 33), (0, 0, 34), (3, 0, 35), (0, 0, 36), (3, 0, 37), (0, 0, 38), (3, 0, 39), (0, 0, 40), (0, 2, 0), (3, 2, 1), (0, 2, 2), (3, 2, 3), (0, 2, 4), (3, 2, 5), (0, 2, 6), (3, 2, 7), (0, 2, 8), (3, 2, 9), (0, 2, 10), (3, 2, 11), (0, 2, 12), (3, 2, 13), (0, 2, 14), (3, 2, 15), (0, 2, 16), (3, 2, 17), (0, 2, 18), (3, 2, 19), (0, 2, 20), (3, 2, 21), (0, 2, 22), (3, 2, 23), (0, 2, 24), (3, 2, 25), (0, 2, 26), (3, 2, 27), (0, 2, 28), (3, 2, 29), (0, 2, 30), (3, 2, 31), (0, 2, 32), (3, 2, 33)]
private noncomputable def packed : List Nat × List Nat :=
  rankWitness% "64 43 0 1 2 3 0 62 0" entriesX entriesY "0 0 0;3 0 1;0 0 2;3 0 3;0 0 4;3 0 5;0 0 6;3 0 7;0 0 8;3 0 9;0 0 10;3 0 11;0 0 12;3 0 13;0 0 14;3 0 15;0 0 16;3 0 17;0 0 18;3 0 19;0 0 20;3 0 21;0 0 22;3 0 23;0 0 24;3 0 25;0 0 26;3 0 27;0 0 28;3 0 29;0 0 30;3 0 31;0 0 32;3 0 33;0 0 34;3 0 35;0 0 36;3 0 37;0 0 38;3 0 39;0 0 40;0 2 0;3 2 1;0 2 2;3 2 3;0 2 4;3 2 5;0 2 6;3 2 7;0 2 8;3 2 9;0 2 10;3 2 11;0 2 12;3 2 13;0 2 14;3 2 15;0 2 16;3 2 17;0 2 18;3 2 19;0 2 20;3 2 21;0 2 22;3 2 23;0 2 24;3 2 25;0 2 26;3 2 27;0 2 28;3 2 29;0 2 30;3 2 31;0 2 32;3 2 33"
private noncomputable def np := packed.1
private noncomputable def qp := packed.2
private theorem tup : tupleOk 64 43 0 1 2 3 0 62 0 PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert 64 43 0 1 2 3 :=
  ⟨0, 62, 0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert (65-1) (44-1) u v 2 3 := ⟨_, _, cert⟩
end JSP773.R43.S65_44_2_3
