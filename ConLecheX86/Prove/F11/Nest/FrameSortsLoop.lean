import ConLecheX86.Prove.F11.Nest.FrameSorts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest.FrameSorts

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section Proof

variable [XHost] (T : TierI)
/-- `xcallKX hc with y (frame := f)`: `xcallK` for a callee in the form `Leaf.xa (rmC ..) p`; the extra goal `?hxa` is the entry condition. -/
local syntax "xcallKX " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKX $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- The CS word read `movl 8(%a,%idx,8)` of a read-only word list at `a`, as a memory fact of the assertion
`P` that `hm` is about (`P` fixed by `hm`; the stepper takes it as an assumption, no search). -/
theorem rd_cs {P F : SepProp} {m : DataMem} (_hm : m ⊨ P) {a idx : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hj : idx.toNat + 1 = j) (hb : j < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) (a + idx * 8#64 + 8#64) .W32
      ((ws.getD j 0#64 >>> (8 * 0)).setWidth Width.W32.bits) :=
  MemRd.of_words64RO_ix_at rfl (IxForm.intro a idx 8 8) hj rfl h (by decide) hb

omit [XHost] in
/-- `ib_field_sorts`' mode-word register at the call. -/
theorem fsCallEntry_r8 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r8 = s.regs.r8 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

end Proof

end ConLecheX86.Prove.F11.Nest.FrameSorts
