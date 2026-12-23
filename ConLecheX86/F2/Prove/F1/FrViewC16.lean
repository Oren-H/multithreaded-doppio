import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.Lines
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.FrViewC16

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.FrViewC16
open_if_ns ConLecheX86.Prove.F1.FrViewC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-- The ghost values of `fr_parse`'s call: the parse state and its image, the stream's address and bytes, TAIL's
base and TAIL's size `pb` (the word `S_PBUF_BYTES`), which is below `2 ^ 32`. -/
structure FrArgs (V : Tables2) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  B : List (BitVec 8)
  tb : BitVec 64
  pb : Nat
  hpb : pb < 2 ^ 32

/-- TAIL's size fits a word. -/
theorem FrArgs.pb_lt {V : Tables2} {W : RestView} (x : FrArgs V W) : x.pb < 2 ^ 64 := by
  have := x.hpb; omega

variable {V : Tables2} {W : RestView} [XHost]

/-- **The contract of `fr_parse`** (`rdi` = the stream's first byte, `rsi` = its byte count `n`; `r14` = S,
`r15` = B): the stream's lines (`splitLines`) are applied in order, the first as the header (`streamM`): the call
returns with the result's image in memory, the store only grown, TAIL's bytes changed; or it ends at a give-up. The
stream's bytes and the 16 bytes at `pf_nat__nil` are lent read-only, the word `S_TAIL_BASE` (`S + 744`) holds
TAIL's base `tb`, the word `S_PBUF_BYTES` (`S + 2168`) holds TAIL's size `pb`, TAIL is `pb` owned bytes there. -/
def frParseC (V : Tables2) (W : RestView) (room : Room) : Contract (FrArgs V W) where
  pre x t := (x.base ↦ᵣ x.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗
    ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ memRegion x.tb x.pb ∗
    (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.B.length ∧
    x.B.length < 2 ^ 64 ∧ POK V W x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜ConLecheX86.F2.Prove.F1.Lines.streamM room x.p (splitLines (bytesU x.B)) = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi⌝ ∗
    ((x.base ↦ᵣ x.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗
      ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ memRegion x.tb x.pb ∗
      (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.B.length ∧ RdOK (t.regs.r14.toBitVec + 744#64) 8 ∧
    RdOK (t.regs.r14.toBitVec + 2168#64) 8 ∧ RdOK x.tb x.pb ∧ WrOK x.tb x.pb ∧ RdOK PfNat.nilAddr 16 ∧
    PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

end ConLecheX86.F2.Prove.F1.FrViewC16
