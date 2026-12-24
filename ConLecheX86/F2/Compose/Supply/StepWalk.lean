import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Compose.Bridge.RangeKnotW
import ConLecheX86.F2.Compose.Bridge.InstListIKnot
import ConLecheX86.F2.Compose.Bridge.Inst1MKnot
import ConLecheX86.F2.Prove.View.SFitM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Compose.Bridge.AbsKnot
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Prove.Walk.AbsGoMeets
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPiBehind
import ConLecheX86.F2.Prove.Store.MkPiTags
import ConLecheX86.F2.Prove.Store.MkPiNew
import ConLecheX86.F2.Prove.Store.MkPiTable
import ConLecheX86.F2.Prove.Store.MkLetBehind2
import ConLecheX86.F2.Prove.Store.MkLetTable2
import ConLecheX86.F2.Prove.Store.MkLetNode2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.Hand.Memo.Inst1Meets
import ConLecheX86.Prove.F5.InstList

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Supply.StepWalk

variable [XHost]

omit [XHost] in
/-- The room of the walks behind the doors of `inst_rev_range_m` and `inst_rev_range_c` (4,096 bytes that their look lets pass, 720 for a walk without a look), inside the knot's slack. -/
theorem dm16_slack : 4816 + 16 ≤ ConLecheX86.Prove.F7.cStackSlack := by
  unfold ConLecheX86.Prove.F7.cStackSlack; omega

omit [XHost] in
/-- The room of the walks behind `inst1_m`'s look, inside the knot's slack. -/
theorem dm16_slack1 : 720 + 16 ≤ ConLecheX86.Prove.F7.cStackSlack := by
  unfold ConLecheX86.Prove.F7.cStackSlack; omega

end ConLecheX86.F2.Compose.Supply.StepWalk
