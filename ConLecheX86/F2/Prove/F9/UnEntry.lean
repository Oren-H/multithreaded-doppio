import ConLecheX86.F2.Prove.F9.UnAsk
import ConLecheX86.Hand.F2.Prove.F9.R2.PartUcGo
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F9.Uc (UcSpec litAns)
open ConLecheX86.F2.Prove.F9.UwCode
open ConLecheX86.F2.Prove.F9.Uc
open ConLecheX86.F2.Prove.F9.Uc.R2.Part156 (setz_val beq32 const_name_lt)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells)

namespace ConLecheX86.F2.Prove.F9.Un
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

variable [XHost]

theorem un_exh2 {ans : Handle → Option Bool} {x : NArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {A B : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (B ∗ R)) : Out ans x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  un_exh (P := A ∗ B) h14 h15 hdf hkept (by rw [SepProp.sepConj_assoc]; exact hm)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem r_entry {k : Nat} (hk : XInfixAt code_go k) (ans : Handle → Option Bool) (x : NArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts ans x R ra t).Region (Out ans x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, haccT, hal16, hretT⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdiT : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hargs : (unGoC ans).args x s := by simp only [unGoC] at hargsT ⊢; rw [hregs]; exact hargsT
  have hacc : (unGoC ans).acc x s := by simp only [unGoC] at haccT ⊢; rw [hregs]; exact haccT
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  obtain ⟨h14, h15, hbp0, h13, hdi, hmd, hwf, har, ⟨ve, hv⟩, hspec, hmo, hlo⟩ := id hargs
  obtain ⟨hrB, hwS, hwN, hsa⟩ := id hacc
  have hrL : RdOK (x.S + 56#64) 8 := RdOK.of_wr (hwS.sub 56 8 (by decide))
  have hlive := rd_live2 hwf har hv
  have htag := rd_tag2 har hv
  have haok := aok_init (ans := ans) hmo
  have hcomp : ∀ j, BitVec.setWidth 8 (x.us.getD x.h 0#32) = BitVec.ofNat 8 j → j < 256 →
      (j = 2 ∨ j = 8 ∨ j = 11) → Compound2 (.e ve) :=
    fun j ht hj hjj => compound2_of_tag (tag_of har hv hj ht) hjj
  have hcomp3 : ∀ j, BitVec.setWidth 8 (x.us.getD x.h 0#32) = BitVec.ofNat 8 j → j < 256 →
      (j = 5 ∨ j = 6 ∨ j = 7) → Compound3 (.e ve) :=
    fun j ht hj hjj => compound3_of_tag (tag_of har hv hj ht) hjj
  have hleaf : ∀ j, BitVec.setWidth 8 (x.us.getD x.h 0#32) = BitVec.ofNat 8 j → j < 256 →
      (j = 1 ∨ j = 3 ∨ j = 9) → ans x.h = some true :=
    fun j ht hj hjj => leaf_one hspec hv (tag_of har hv hj ht) hjj
  rw [show (unGoC ans).pre x t.noMem = UnCells x x.nst t.regs.rsp.toBitVec from rfl]
  simp only [UnCells]
  rw [← h14, ← h15, ← hsp]
  rw [← h14] at hrL
  rw [← h15] at hrB
  have hh : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hmem0 : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      NumCells s.regs.r14.toBitVec x.nst ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R →
      m ⊨ Mem0 x R ra t x.nst := by
    intro m hm
    simp only [Mem0, UnCells]
    rw [← h14, ← h15, ← hsp, memRegion_zero]
    exact SepProp.Satisfies.mono (by xent) hm
  have hgf : s.regs.rsp.toBitVec.ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    intro h; rw [← hsp]; simpa [BitVec.ult] using h
  have hr13 : BitVec.setWidth 32 s.regs.r13.toBitVec = BitVec.ofNat 32 x.md := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h13]
  xrun hk
  all_goals try simp only [hdi] at *
  all_goals try (
    xcut (Cut.compound (.e ve)) <;>
    first
    | exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hv,
        hcomp _ ‹_› (by decide) (by decide), rfl⟩
    | exact hmem0 m hm)
  all_goals try (
    xcut (Cut.c3 (.e ve)) <;>
    first
    | exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hv,
        hcomp3 _ ‹_› (by decide) (by decide)⟩
    | exact hmem0 m hm)
  all_goals try (xend; exact un_exh2 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm)
  all_goals try (
    xend
    exact un_ret0 (c := x.nst) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
      hkept haok (hleaf _ ‹_› (by decide) (by decide)) rfl (hmem0 m hm))
  · obtain ⟨n, us, hvc⟩ := ConLecheX86.Prove.F9.Lp.tag4 (tag_of har hv (by decide) ‹_›)
    rw [hvc] at hv
    have hn : n < x.h := const_name_lt hwf.toWF hv
    have hus : us < x.h := (ConLecheX86.Prove.F9.Lp.kidE_const hwf.toWF hv).1
    have hf : u64At x.us (x.h + 2) = pack n us := rd_fields2 har hv
    have hlo32 : x.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 n :=
      (u64At_pack hf (by simp only [Handle] at hn hh32 ⊢; lia)
        (by simp only [Handle] at hus hh32 ⊢; lia)).1
    xend
    refine un_ret0 (c := x.nst) (b := (n != x.md))
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok
      (const_ans hspec hv) ?_ (hmem0 m hm)
    have hb : (x.us.getD (x.h + 2) 0#32 == BitVec.setWidth 32 s.regs.r13.toBitVec) = (n == x.md) := by
      rw [hlo32, hr13]
      exact beq32 (by simp only [Handle] at hn hh32 ⊢; lia) hmd
    show (0#64).replaceLow (BitVec.ofNat 8
      (!(x.us.getD (x.h + 2) 0#32 == BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat) = _
    rw [hb, setz_val]
    rfl
  · obtain ⟨w, hvs⟩ := ConLecheX86.Prove.F9.Lp.tag10 (tag_of har hv (by decide) ‹_›)
    rw [hvs] at hv hlive
    have hf : u64At x.us (x.h + 2) = pack w 0 := rd_fields2 har hv
    have hu : (Node.e (.strLit w)).units = 6 := rfl
    rw [hu] at hlive
    have hdi0 : s.regs.rdi.toBitVec.toNat = x.h := by rw [hregs]; exact hargsT.2.2.2.2.1
    have hkind : x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32 = (if w < byteMark then 0#32 else 1#32) := by
      rw [hdi0]
      exact ConLecheX86.F2.Store.lit_hi hf (hwf.toWF.strLit_lt (ConLecheX86.Link.viewE_of_node hv))
    have hh3 : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by
      rw [hdi0]; simp only [Handle] at hlive ⊢; lia
    have hans := strlit_ans hspec hv
    xrun hk
    ·
      rename_i hz _ _
      have hlt : w < byteMark := by
        by_cases hm : w < byteMark
        · exact hm
        · have hkind' : x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32 = 1#32 := by simpa [hm] using hkind
          rw [hkind'] at hz; exact absurd hz (by decide)
      xend
      refine un_ret0 (c := x.nst) (b := (x.md != 0))
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok
        (by rw [hans]; simp [litAns, hlt]) ?_ (hmem0 _ ‹_›)
      have hb : (BitVec.setWidth 32 s.regs.r13.toBitVec == 0#32) = (x.md == 0) := by
        rw [hr13]; exact beq32 hmd (by lia)
      show (0#64).replaceLow
        (BitVec.ofNat 8 (!(BitVec.setWidth 32 s.regs.r13.toBitVec == 0#32)).toNat) = _
      rw [hb, setz_val]
      rfl
    ·
      rename_i hz
      have hlt : ¬ w < byteMark := by
        intro hm
        have hkind' : x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32 = 0#32 := by simpa [hm] using hkind
        rw [hkind'] at hz; exact absurd hz (by decide)
      xend
      exact un_ret0 (c := x.nst) (b := true)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok
        (by rw [hans]; simp [litAns, hlt]) rfl (hmem0 _ ‹_›)

end ConLecheX86.F2.Prove.F9.Un
