import ConLecheX86.F2.Prove.F1.Gap.PsPick
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.Gap

/-- What stands behind the last jump: bytes that no run reaches. -/
def pickGap : Program := ⸨prog|
  retq
  retq
  retq
  retq
  retq
  retq
  retq⸩

/-- The listing, with what stands behind it, is the text's. -/
theorem pick_eq_text : pickCode ++ pickGap = ConLecheX86.Text.Version26.fn.ps_pick := by rfl

variable [XHost] {V : Tables2} {W : RestView}

/-- **`ps_pick` over the text**: `ps_lines`' contract, from `ps_lines` where the expressions have masks and `ps_plain` where they have none. -/
theorem ps_pick_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.ps_pick k) (room : Room) {dc : Nat} (hdc : dc + 8 < 2 ^ 64)
    (hl : (psLinesG V W room).Meets dc (Kraken.Labels.label! "ps_lines")) (hp : (atXl (· = 0) V W room).Meets dc (Kraken.Labels.label! "ps_plain")) :
    (psLinesG V W room).Meets dc (Kraken.Labels.label! "ps_pick") :=
  ps_pick_meets_code (XInfixAt.append_left (b := pickGap) (pick_eq_text ▸ hk)) room hdc (atXl_of hl) hp

end ConLecheX86.F2.Prove.F1.Gap
