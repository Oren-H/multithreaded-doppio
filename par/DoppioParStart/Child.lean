import DoppioParStart.State
import Kraken.Tactics
import Kraken.X64.Sep

/-!
# A child, from the return of `os_clone` to its exit

`child_run` (271, `_start__child`): `os_prctl`, the call of `rg_cl_fold` with the range from `r14` to `r8`, the exit with its
answer. `kid_ends` (238): the same from where the child starts, behind its `os_clone` with the answer 0. The numbers are those
of the directives of `Text.Start.code`, labels and instructions, counted from 0.
-/

open Kraken.X64

namespace Doppio.Par.Fork

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Check ConLecheX86.Start
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Text.Start.code ++ rest)] (image : Nat → Prop)

/-- What the proofs about the forks take of the program: the six routines of the release have their own addresses
(`OsEntries`), the checker's text lies in the program's image, the text's read-only image is the heap `himg`, and
`rg_cl_fold` does what `WorkerStepAt` says. -/
structure Given (code ro : Program) (k0 k1 : Nat) (himg : X86WP.Heap.Heap)
    (P : Strong.CallArgs → List (BitVec 8) → Prop) (claim : ByteArray → Nat → Nat → Prop) : Prop where
  entries : @OsEntries (host rest)
  image : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x
  tables : (@textImage (host rest) code ro k0 k1).holds himg
  worker : @WorkerStepAt (host rest) P claim code ro k0 k1

variable {code ro : Program} {k0 k1 : Nat} {himg : X86WP.Heap.Heap} {P : Strong.CallArgs → List (BitVec 8) → Prop}
  {claim : ByteArray → Nat → Nat → Prop}

#guard_msgs (drop info) in
/-- 282: the answer of `rg_cl_fold`, which is below 4, becomes the exit status. -/
theorem child_exit (E : @OsEntries (host rest)) (C : Prop) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) (h4 : d.regs.rax.toNat < 4) (hC : d.regs.rax.toNat = 0 → C) :
    @KidEnds (host rest) image C ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 282⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply kid_runs rest image E
  sym =>
  kstep
  tactic =>
  rename_i v st
  have hv : v = d.regs.rax.toBitVec - 3#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [ja_cond]
  have hgt : ¬ (3#64 : BitVec 64).toNat < d.regs.rax.toBitVec.toNat := by
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    have : d.regs.rax.toBitVec.toNat < 4 := h4
    omega
  simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, h4, hC⟩)

#guard_msgs (drop info) in
/-- 275: the call of `rg_cl_fold` with the range from `r14` to `r8`, then the exit with its answer. -/
theorem child_fold (G : Given rest image code ro k0 k1 himg P claim) (d : MachineData) (inp : Option Input)
    (b : ByteArray) (w : List (BitVec 8)) {lo hi : Nat} (hlo : d.regs.r14.toNat = lo) (hhi : d.regs.r8.toNat = hi)
    (hP : P ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (hfo : Folding image himg b w d) :
    @KidEnds (host rest) image (claim b lo hi)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 275⟩, inp⟩ := by
  subst hlo hhi
  obtain ⟨bs, hl, hf⟩ := hfo.cell.focus
  apply kid_runs rest image G.entries
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  have hwo : d.regs.r13.toNat ≤ 2 ^ 64 := by have := hfo.workOk; omega
  refine kid_checked rest image G.entries
    (G.worker ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w X86WP.Heap.emp
      ((Text.Start.code ++ rest).toExecutable.addrOf 282) _ hP hfo.wlen ⟨?_, hfo.df, ?_⟩
      ⟨rfl, hfo.inLen, rfl, rfl, hfo.inOk, hfo.workOk, Nat.zero_le _⟩ ?_) ?_
  · show (d.regs.rsp.toBitVec - 8#64).toNat % 16 = 8
    have := hfo.aligned
    bv_omega
  · obtain ⟨h, hh, hkm, hcells⟩ := @satisfies_callPreFold (host rest) code ro k0 k1
      ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w himg d.dmem G.tables hfo.tablesIn hfo.work
      hfo.wlen hwo hfo.workTables
    refine call_mem _ hfo.cell (satisfies_without hh hkm fun x hx => ?_)
    apply Classical.byContradiction
    intro hne
    rcases hcells x hne with h2 | h3
    · exact hfo.workStack x h2 hx
    · exact h3 (hfo.tablesOff x hx)
  · intro x hx hcs
    have himg' := G.image x hcs
    rcases hx with hw | hs
    · exact not_image_of_inBlock image hwo hfo.workApart hw himg'
    · refine not_image_of_inBlock image (n := 8) (by omega) (fun y hy => hfo.cellApart y ?_) hs himg'
      have e : d.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 STACK_ROOM = d.regs.rsp.toBitVec - 8#64 := by
        simp [STACK_ROOM]
      rw [← e]
      exact hy
  · rintro ⟨s, pc⟩ ⟨hpc, hret, hkept, h4, hclaim⟩
    dsimp only at hpc
    subst hpc
    refine child_exit rest image G.entries _ s _ ?_ h4 fun h0 => hclaim (BitVec.eq_of_toNat_eq h0)
    rw [hret.1]
    show Cell s.dmem (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)
    rw [sub_add_sub]
    intro i hi
    exact (hkept _).mpr (mem_storeInt (hfo.cell i hi))

#guard_msgs (drop info) in
/-- 271 (`_start__child`): `os_prctl`, whatever it answers, then `child_fold`. -/
theorem child_run (G : Given rest image code ro k0 k1 himg P claim) (d : MachineData) (inp : Option Input)
    (b : ByteArray) (w : List (BitVec 8)) {lo hi : Nat} (hlo : d.regs.r14.toNat = lo) (hhi : d.regs.r8.toNat = hi)
    (hP : P ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (h : Shared image himg b w d) :
    @KidEnds (host rest) image (claim b lo hi)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 271⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := h.cell.focus
  apply kid_runs rest image G.entries
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @kid_prctl (host rest) image _ _ _ ⟨rfl, rfl, (Text.Start.code ++ rest).toExecutable.addrOf 275,
    retAddr_storeInt h.cell _, ?_⟩
  intro res rcx r11 fl z
  refine child_fold rest image G _ inp b w ?_ ?_ ?_ (Shared.toFolding ?_)
  · exact hlo
  · exact hhi
  · exact hP
  · exact h.called image rfl (BitVec.sub_add_cancel _ _) rfl rfl rfl rfl rfl

#guard_msgs (drop info) in
/-- 238: **where a child starts**, behind its `os_clone` with the answer 0: it checks the range from `r14` to `r8` and ends
with the answer. -/
theorem kid_ends (G : Given rest image code ro k0 k1 himg P claim) (d : MachineData) (inp : Option Input)
    (b : ByteArray) (w : List (BitVec 8)) {lo hi : Nat} (hlo : d.regs.r14.toNat = lo) (hhi : d.regs.r8.toNat = hi)
    (hP : P ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (h : Shared image himg b w d) (h0 : d.regs.rax.toBitVec = 0#64) :
    @KidEnds (host rest) image (claim b lo hi)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 238⟩, inp⟩ := by
  apply kid_runs rest image G.entries
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : (vt == BitVec.zero 64) = true := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
    rw [h0]
    rfl
  simp only [hvt, ↓reduceIte]
  exact .done _ (child_run rest image G _ inp b w hlo hhi hP (h.regs image rfl rfl rfl rfl rfl rfl rfl))

end Doppio.Par.Fork
