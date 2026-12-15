module
public import JSP773.RankPredicate
import JSP773.RankWitness

@[expose] public section
set_option maxRecDepth 100000
namespace JSP773.R43.BasisY_4_0
open JSP773.Comp43
def entriesY : String := "2 2 1;57172 57148 28570;80156 79964 40014"
def PhiY : List (List Nat) := basisMatrix% entriesY
def PhiY' : List (List Nat) := [[18572, 10417, 63804],
  [97146, 20834, 44793],
  [68574, 37501, 82815]]
def qY : List Nat := [2258478000631635243633937007828745, 1891651608190588757776718874327752, 3474234154413030139659154408691468]
theorem sideY : sideOk 4 0 2 1 3 PhiY PhiY' qY = true := by decide +kernel
end JSP773.R43.BasisY_4_0
