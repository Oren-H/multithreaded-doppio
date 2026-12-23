import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.PinsF2MSuppStack
import ConLecheX86.F2.Compose.PinsF2MFrPost2

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.F2.Walk.Support (Supp supp_memRegion)
open ConLecheX86.F2.Compose.PinsM.SuppStack (stack_in_block stack_off)

namespace ConLecheX86.F2.Compose.PinsM.StackK

/-- **The stack area at the call, supported in `RgK`** (`hst` of `Keep.fr_post2_rec2M`): the call's facts
`FrCallJ` and `rsp = ELM.top a - 8`. -/
theorem stack_rgK [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat) (a : CallArgs) (e : MachineData) :
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    Supp (ConLecheX86.F2.Compose.PinsM.Keep.RgK ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
      (ConLecheX86.Prove.F9.Decl.StackCells (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e) := by
  intro hc hsp
  obtain ⟨hok, hB, -, -, hS, -⟩ := hc
  unfold ConLecheX86.Prove.F9.Decl.StackCells
  rw [hsp]
  obtain ⟨_, h8, hlt, _⟩ := ConLecheX86.F2.Prove.F9.ClCheck.ELM.stack_facts hok
  have hp := ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work
  refine supp_memRegion _ _ fun x b hx => ⟨?_, ?_, ?_⟩
  · show InBlock a.work a.wlen x.toNat
    exact stack_in_block a.work (ConLecheX86.Prove.F9.ClCheck.padOf a.work) x a.wlen
      ConLecheX86.F2.Model.Layout.W_STACK_LO (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi
      hp hB hS h8 hlt hx
  · exact stack_off a.work (ConLecheX86.Prove.F9.ClCheck.padOf a.work) x a.wlen
      ConLecheX86.F2.Model.Layout.W_STACK_LO (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi 1408
      hp hB hS h8 hlt (by decide) hx
  · exact stack_off a.work (ConLecheX86.Prove.F9.ClCheck.padOf a.work) x a.wlen
      ConLecheX86.F2.Model.Layout.W_STACK_LO (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi 520
      hp hB hS h8 hlt (by decide) hx

end ConLecheX86.F2.Compose.PinsM.StackK

/-! ## The axioms of what this file adds -/
