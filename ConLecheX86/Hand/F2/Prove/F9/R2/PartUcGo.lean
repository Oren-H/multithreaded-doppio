import ConLecheX86.F2.Prove.F9.UcCuts
import ConLecheX86.F2.Prove.F9.UcOut
import ConLecheX86.Prove.F9.UcFacts
import ConLecheX86.Prove.F9.UcShape
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.Prove.F9.LpOut
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Store.LitView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.UcCode
open ConLecheX86.F2.Prove.F9.UcCodeR (code)
open ConLecheX86.Prove.F9.Lp (tag_of lo_hi_of_pack)
open ConLecheX86.Prove.F11 (slot_split SlotRest)
open ConLecheX86.Prove.Kit

namespace ConLecheX86.F2.Prove.F9.Uc.R2.Part156
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

variable [XHost]

/-- `setne %al` after `xorl %eax, %eax`: the byte written into a zeroed `rax` is `1` or `0`. -/
theorem setz_val (b : Bool) : (0#64).replaceLow (BitVec.ofNat 8 b.toNat) = if b = true then 1#64 else 0#64 := by
  cases b <;> rfl

theorem beq32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = (a == b) := by
  have key : BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have he := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he
  by_cases h : a = b
  · rw [key.mpr h, h, beq_self_eq_true, beq_self_eq_true]
  · rw [beq_eq_false_iff_ne.mpr (fun e => h (key.mp e)), beq_eq_false_iff_ne.mpr h]

omit [XHost] in
theorem const_name_lt {st : Store} (hwf : st.WF) {h n us : Handle}
    (hv : st.node? h = some (.e (.const n us))) : n < h := by
  have hve : st.viewE? h = some (.const n us) := ConLecheX86.Link.viewE_of_node hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hve)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hve] at hE'
  obtain ⟨N, US, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hE'
  obtain ⟨nh, ush, hv2, hn, -, -, -⟩ := ConLecheX86.Link.decodeE_const_inv hE
  rw [hve] at hv2
  cases hv2
  exact hn

/-! ## 1. `r_entry`: the stack guard and the tag dispatch (block `b9`) -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : UArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, haccT, hal16, hretT⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdiT : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hargs : (ucGoC ans).args x s := by simp only [ucGoC] at hargsT ⊢; rw [hregs]; exact hargsT
  have hacc : (ucGoC ans).acc x s := by simp only [ucGoC] at haccT ⊢; rw [hregs]; exact haccT
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  obtain ⟨h14, h15, hbx, h13, hdi, hmd, hwf, har, ⟨ve, hv⟩, hspec, hal, hmo, hst, hlo, hA⟩ := id hargs
  obtain ⟨hrB, hrL, hrG, hwA, hsa⟩ := id hacc
  have hlive := rd_live2 hwf har hv
  have htag := rd_tag2 har hv
  have haok := aok_init (ans := ans) hal hmo hst
  have hcomp : ∀ j, BitVec.setWidth 8 (x.us.getD x.h 0#32) = BitVec.ofNat 8 j → j < 256 →
      (j = 2 ∨ j = 8 ∨ j = 11) → Compound2 (.e ve) :=
    fun j ht hj hjj => compound2_of_tag (tag_of har hv hj ht) hjj
  have hcomp3 : ∀ j, BitVec.setWidth 8 (x.us.getD x.h 0#32) = BitVec.ofNat 8 j → j < 256 →
      (j = 5 ∨ j = 6 ∨ j = 7) → Compound3 (.e ve) :=
    fun j ht hj hjj => compound3_of_tag (tag_of har hv hj ht) hjj
  have hleaf : ∀ j, BitVec.setWidth 8 (x.us.getD x.h 0#32) = BitVec.ofNat 8 j → j < 256 →
      (j = 1 ∨ j = 3 ∨ j = 9) → ans x.h = some true :=
    fun j ht hj hjj => leaf_one hspec hv (tag_of har hv hj ht) hjj
  rw [show (ucGoC ans).pre x t.noMem = UcCells x x.aws t.regs.rsp.toBitVec from rfl]
  simp only [UcCells]
  rw [← h14, ← h15, ← hsp]
  rw [← h14] at hrL hrG
  rw [← h15] at hrB
  have hh : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by simp only [Handle] at *; omega
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; omega
  have hmem0 : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
      (x.A ↦₆₄* x.aws) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R →
      m ⊨ Mem0 x R ra t := by
    intro m hm
    simp only [Mem0, UcCells]
    rw [← h14, ← h15, ← hsp, memRegion_zero]
    exact SepProp.Satisfies.mono (by xent) hm
  have hgf : s.regs.rsp.toBitVec.ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    intro h; rw [← hsp]; simpa [BitVec.ult] using h
  have hr13 : BitVec.setWidth 32 s.regs.r13.toBitVec = BitVec.ofNat 32 x.md := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h13]
  xrun hk
  all_goals try simp only [hdi] at *
  · xend
    exact uc_exh2 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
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
  all_goals try (xend; exact uc_exh2 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm)
  all_goals try (
    xend
    exact uc_ret0 (aws := x.aws) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
      hkept haok (hleaf _ ‹_› (by decide) (by decide)) rfl (hmem0 m hm))
  · obtain ⟨n, us, hvc⟩ := ConLecheX86.Prove.F9.Lp.tag4 (tag_of har hv (by decide) ‹_›)
    rw [hvc] at hv
    have hn : n < x.h := const_name_lt hwf.toWF hv
    have hus : us < x.h := (ConLecheX86.Prove.F9.Lp.kidE_const hwf.toWF hv).1
    have hf : u64At x.us (x.h + 2) = pack n us := rd_fields2 har hv
    have hlo32 : x.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 n :=
      (u64At_pack hf (by simp only [Handle] at hn hh32 ⊢; omega)
        (by simp only [Handle] at hus hh32 ⊢; omega)).1
    xend
    refine uc_ret0 (aws := x.aws) (b := (n != x.md))
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok
      (const_ans hspec hv) ?_ (hmem0 m hm)
    have hb : (x.us.getD (x.h + 2) 0#32 == BitVec.setWidth 32 s.regs.r13.toBitVec) = (n == x.md) := by
      rw [hlo32, hr13]
      exact beq32 (by simp only [Handle] at hn hh32 ⊢; omega) hmd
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
      rw [hdi0]; simp only [Handle] at hlive ⊢; omega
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
      refine uc_ret0 (aws := x.aws) (b := (x.md != 0))
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok
        (by rw [hans]; simp [litAns, hlt]) ?_ (hmem0 _ ‹_›)
      have hb : (BitVec.setWidth 32 s.regs.r13.toBitVec == 0#32) = (x.md == 0) := by
        rw [hr13]; exact beq32 hmd (by omega)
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
      exact uc_ret0 (aws := x.aws) (b := true)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept haok
        (by rw [hans]; simp [litAns, hlt]) rfl (hmem0 _ ‹_›)

end ConLecheX86.F2.Prove.F9.Uc.R2.Part156
