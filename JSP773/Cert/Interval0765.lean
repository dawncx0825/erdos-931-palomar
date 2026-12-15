module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R765
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 10, l := 5, Ln := 2, Ld := 1, op := false, Hn := 9, Hd := 4, w := 6, x := 2, y := 2, u := 1, v := 0, I := 5, J := -2 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "10 5 2 1 0 9 4 6 2 2 1 0 5 -2" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54" 41
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 41 N Q = true := by decide +kernel
private theorem ql : Q.length = 55 := by decide +kernel
private theorem dl : (descs row).length = 55 := by decide +kernel
private theorem b0 : blockChk2 row 41 24 55 N Q 0 55 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨41, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 55, rowChk row 41 24 55 N Q i = true
  have c0 : ∀ i < 0, rowChk row 41 24 55 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 55) (hi := 55) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  exact c1
end JSP773.Interval.R765
