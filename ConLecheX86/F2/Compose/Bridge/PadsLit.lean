import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Prove.Nat.NatNode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.B11

/-- **A number make keeps `PadsOK2`**: `internC2` of a number node, the pad at `litPad` (the returned handle for a
fixed number, the placement for a chunk number). -/
theorem padsOK_natLit {st st' : Store} {img img' : StoreImg2} {v : Nat} {s : MachineData}
    (hok : StoreImgOK2 st img) (hm : st.internC2 (.e (.natLit v)) = some (s.regs.rax.toBitVec.toNat, st'))
    (hg : Grow2 img img') (hpad : Pad02 img img' (ConLecheX86.F2.Prove.Nat.Node.litPad img v s)) :
    Store.PadsOK2 st img.us → Store.PadsOK2 st' img'.us := by
  refine Store.PadsOK2.internC2 hok hm hg (fun hc => ?_) (fun hf => ?_)
  · have hv : ¬ v < 2 ^ 64 := by
      rw [Store.genVar_eq_chunk2] at hc
      simp only [Node.chunk2, decide_eq_true_eq] at hc
      omega
    unfold ConLecheX86.F2.Prove.Nat.Node.litPad at hpad
    rw [if_neg hv] at hpad
    exact hpad
  · have hv : v < 2 ^ 64 := by
      rw [Store.genVar_eq_chunk2] at hf
      simp only [Node.chunk2, decide_eq_false_iff_not, Nat.not_le] at hf
      exact hf
    unfold ConLecheX86.F2.Prove.Nat.Node.litPad at hpad
    rw [if_pos hv] at hpad
    exact hpad

end ConLecheX86.F2.Compose.Bridge.B11
