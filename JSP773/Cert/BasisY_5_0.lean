module
public import JSP773.RankPredicate
import JSP773.RankWitness

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.BasisY_5_0
open JSP773.Comp43
def entriesY : String := "2 2 2;88936 88904 88888;43407 22792 62870"
def PhiY : List (List Nat) := basisMatrix% entriesY
def PhiY' : List (List Nat) := [[82939, 33126, 31902],
  [73415, 31876, 4297],
  [93654, 35001, 63804]]
def qY : List Nat := [3921952500781123575879707398285613, 2458925251792716234118072222381575, 5643025875078490297247604471293384]
theorem sideY : sideOk 5 0 2 1 3 PhiY PhiY' qY = true := by decide +kernel
end JSP773.R43.BasisY_5_0
