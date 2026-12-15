module
public import JSP773.DRank43Comp

@[expose] public section
namespace JSP773.DRank43
open JSP773.Comp43

/-- Number of representative levels, and the parity offsets of the triangular families. -/
abbrev nX (K u : Nat) : Nat := (K + 2 - u % 2) / 2
abbrev πX (K u : Nat) : Nat := (u + K) % 2

/-- The certificate for one slope and parity class. -/
def RankCert (K L u v q pp : Nat) : Prop :=
  ∃ (r0 a0 b0 : Nat) (PhiX PhiX' PhiY PhiY' : List (List Nat)) (qX qY np qp : List Nat)
    (g3 : List (Nat × Nat × Nat)),
    sideOk K (πX K u) 1 2 (nX K u) PhiX PhiX' qX = true ∧
    sideOk L (v % 2) 2 1 (nX L v) PhiY PhiY' qY = true ∧
    tupleOk K L u v q pp r0 a0 b0 PhiX PhiY g3 np qp = true

end JSP773.DRank43
