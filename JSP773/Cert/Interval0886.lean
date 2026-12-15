module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R886
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 10, l := 6, Ln := 7, Ld := 4, op := false, Hn := 9, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 1, I := -5, J := 3 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "10 6 7 4 0 9 5 3 1 1 1 1 -5 3" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14" 39
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 39 N Q = true := by decide +kernel
private theorem ql : Q.length = 15 := by decide +kernel
private theorem dl : (descs row).length = 15 := by decide +kernel
private theorem b0 : blockChk2 row 39 22 15 N Q 0 15 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨39, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 15, rowChk row 39 22 15 N Q i = true
  have c0 : ∀ i < 0, rowChk row 39 22 15 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 15) (hi := 15) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  exact c1
end JSP773.Interval.R886
