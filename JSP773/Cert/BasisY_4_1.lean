module
public import JSP773.RankPredicate
import JSP773.RankWitness

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.BasisY_4_1
open JSP773.Comp43
def entriesY : String := "99995 99999;59925 80012"
def PhiY : List (List Nat) := basisMatrix% entriesY
def PhiY' : List (List Nat) := [[67502, 44793],
  [40001, 10417]]
def qY : List Nat := [29087061143325864066, 13604811524332893344]
theorem sideY : sideOk 4 1 2 1 2 PhiY PhiY' qY = true := by decide +kernel
end JSP773.R43.BasisY_4_1
