import ConLecheX86.F2.Prove.F1.MaskMode
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.F1.Masks

theorem lmask_lo {xm : List (BitVec 32)} {n i : Nat} (hl : xm.length = n) (hi : i < n) : lmask xm i = xm.getD i 0#32 := by rw [lmask, ite_eq_left (by rw [hl]; exact hi)]

theorem lmask_hi {xm : List (BitVec 32)} {n i : Nat} (hl : xm.length = n) (hi : n ≤ i) : lmask xm i = 2147483648#32 := by
  rw [lmask, ite_eq_right (by rw [hl]; exact Nat.not_lt.mpr hi)]; rfl

variable [XHost] {asz w : Width} {l : String} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {a b : BitVec 64}

/-- **The mask of a child in `r9d`**: `c`, whichever way. -/
theorem wpS_jae_r9 (hs : s.status = Flags.sub a b) (c : BitVec 32) (ht : a.ult b = false → s.regs.r9.toBitVec = c.setWidth 64)
    (hf : ExitS E (Kraken.Labels.label! l) { s with regs := { s.regs with r9 := ⟨c.setWidth 64⟩ } } M → a.ult b = true → wpS rest Q E s M)
    (h : ExitS E (Kraken.Labels.label! l) { s with regs := { s.regs with r9 := ⟨c.setWidth 64⟩ } } M) :
    wpS (.instr (.regular asz w (.jcc .nc l)) :: rest) Q E s M := by
  refine wpS_jcc (fun hc m hm => ?_) (fun hc => hf h ?_)
  · rw [hs, X86WP.Cond.ae_sub (w := .W64)] at hc
    have e := ht (by simpa using hc)
    have e2 : s = { s with regs := { s.regs with r9 := ⟨c.setWidth 64⟩ } } := by rw [← e]
    rw [e2]; exact h m hm
  · rw [hs, X86WP.Cond.ae_sub (w := .W64)] at hc; simpa using hc

end ConLecheX86.F2.Prove.F1.Masks
