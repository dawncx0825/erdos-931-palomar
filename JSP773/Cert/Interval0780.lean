module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R780
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 17, l := 5, Ln := 16, Ld := 5, op := false, Hn := 11, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -3, J := 1 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "17 5 16 5 0 11 3 3 1 1 0 0 -3 1" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26" 40
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 40 N Q = true := by decide +kernel
private theorem ql : Q.length = 27 := by decide +kernel
private theorem dl : (descs row).length = 27 := by decide +kernel
private theorem b0 : blockChk2 row 40 23 27 N Q 0 27 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨40, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 27, rowChk row 40 23 27 N Q i = true
  have c0 : ∀ i < 0, rowChk row 40 23 27 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 27) (hi := 27) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  exact c1
end JSP773.Interval.R780
