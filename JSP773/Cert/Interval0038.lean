module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R38
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 16, l := 4, Ln := 15, Ld := 4, op := false, Hn := 4, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 8, J := -2 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "16 4 15 4 0 4 1 3 1 1 0 0 8 -2" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15" 40
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 40 N Q = true := by decide +kernel
private theorem ql : Q.length = 16 := by decide +kernel
private theorem dl : (descs row).length = 16 := by decide +kernel
private theorem b0 : blockChk2 row 40 23 16 N Q 0 16 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨40, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 16, rowChk row 40 23 16 N Q i = true
  have c0 : ∀ i < 0, rowChk row 40 23 16 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 16) (hi := 16) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  exact c1
end JSP773.Interval.R38
