module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R548
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 102, l := 4, Ln := 101, Ld := 4, op := false, Hn := 83, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -50, J := 2 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "102 4 101 4 0 83 3 3 1 1 0 0 -50 2" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66 67 68 69 70 71 72 73 74 75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101" 42
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 42 N Q = true := by decide +kernel
private theorem ql : Q.length = 102 := by decide +kernel
private theorem dl : (descs row).length = 102 := by decide +kernel
private theorem b0 : blockChk2 row 42 25 102 N Q 0 102 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨42, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 102, rowChk row 42 25 102 N Q i = true
  have c0 : ∀ i < 0, rowChk row 42 25 102 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 102) (hi := 102) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  exact c1
end JSP773.Interval.R548
