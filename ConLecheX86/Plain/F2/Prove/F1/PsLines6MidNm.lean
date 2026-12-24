import ConLecheX86.Plain.F2.Prove.F1.PsLines6KnOpen
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Read
import ConLecheX86.Plain.F2.Prove.F1.PsLines2TabMem

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)

open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_head win_join lineInv_in win_prefix win_ovl_ie win_lend win_app'
  bytesU_take_length nlf_bytesU nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat (entry_n)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
theorem tailW8 : tailW 8 = 3472328296227680304#64 := by decide

/-- The word with eight `0` as it is read. -/
theorem kn_zeros {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r S : BitVec 64} {w : BitVec 32} {v : BitVec 64} (hS : S = t.regs.r14.toBitVec) :
    X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)) (S + 2425232#64) .W64 3472328296227680304#64 := by
  subst hS
  have h := ConLecheX86.Prove.Store.MemRd.of_words64_in (P := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)
    (a := t.regs.r14.toBitVec + 2425184#64) (ea := t.regs.r14.toBitVec + 2425232#64) (ws := [tailW 2, tailW 3, tailW 4, tailW 5, tailW 6, tailW 7, tailW 8]) (off := 48)
    (by simp only [LoopMem, LpWords]; xent) (by
      rw [show t.regs.r14.toBitVec + 2425232#64 - (t.regs.r14.toBitVec + 2425184#64) = 48#64 by generalize t.regs.r14.toBitVec = y; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; rfl) (by decide) (by decide)
  have e : [tailW 2, tailW 3, tailW 4, tailW 5, tailW 6, tailW 7, tailW 8][48 / 8]'(by decide) = 3472328296227680304#64 := tailW8
  first
    | (rw [e] at h; exact h)
    | (rw [List.getD_eq_getElem?_getD] at h; exact h)

/-- The two words of the digits' test as they are read. -/
theorem kn_w76 {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r S : BitVec 64} {w : BitVec 32} {v : BitVec 64} (hS : S = t.regs.r14.toBitVec) :
    X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)) (S + 2425128#64) .W64 8536140394893047414#64 := by
  subst hS; exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)

theorem kn_w80 {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r S : BitVec 64} {w : BitVec 32} {v : BitVec 64} (hS : S = t.regs.r14.toBitVec) :
    X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)) (S + 2425136#64) .W64 9259542123273814144#64 := by
  subst hS; exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)

section
variable {dc : Nat} {x : LsArgs V (withTab W)} {A R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd} {r S idx : BitVec 64}
  {ks : List (BitVec 64)} {ns : List (BitVec 32)}

/-- A key put at its place. -/
theorem kn_key_wr (hS : S = t.regs.r14.toBitVec) (hi : idx.toNat < ks.length) (v : BitVec 64) :
    X86WP.MemWr (Satisfies (LoopKn dc x A R ra t q g r ks ns)) (S + idx * 8#64 + 2428928#64) .W64 v
      (Satisfies (LoopKn dc x A R ra t q g r (ks.set idx.toNat v) ns)) := by
  subst hS
  refine X86WP.Heap.MemWr.weaken (tab_wr64 (v := v) 2428928 rfl (IxForm.intro _ _ _ _) (by simp only [LoopKn, LoopMem, KnOpen]; xent) hi) fun m hm => ?_
  simp only [LoopKn, LoopMem, KnOpen]
  xsep hm

/-- Its length. -/
theorem kn_len_wr (hS : S = t.regs.r14.toBitVec) (hl : ns.length = 4096) (hi : idx.toNat < 4096) (v : BitVec 32) :
    X86WP.MemWr (Satisfies (LoopKn dc x A R ra t q g r ks ns)) (S + idx * 4#64 + 2461696#64) .W32 v
      (Satisfies (LoopKn dc x A R ra t q g r ks (ns.set idx.toNat v))) := by
  subst hS
  have h := MemWr.of_words32_in (P := LoopKn dc x A R ra t q g r ks ns) (v := v) (a := t.regs.r14.toBitVec + 2461696#64) (vs := ns)
    (by simp only [LoopKn, LoopMem, KnOpen]; xent) (kn_ix4 _ idx hi) (by lia) (by lia)
  refine X86WP.Heap.MemWr.weaken h fun m hm => ?_
  rw [show 4 * idx.toNat / 4 = idx.toNat by lia] at hm
  simp only [LoopKn, LoopMem, KnOpen]
  xsep hm
end

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
