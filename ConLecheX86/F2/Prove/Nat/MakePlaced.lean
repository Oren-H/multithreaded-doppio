import ConLecheX86.F2.Prove.Nat.MakeMeets
import ConLecheX86.F2.Prove.Nat.LimbsPlace

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Make

open ConLecheX86 ConLecheX86.Pilot
open ConLecheX86.F2.Prove.Store.BigPlace (limb0)

theorem off_place {B d : BitVec 64} {c : Nat} (hd : d = B + BitVec.ofNat 64 c * 4#64) (h : c < 2 ^ 60) :
    (d - B).toNat = 4 * c := by
  rw [hd, X86WP.bv_add_sub_cancel_left]
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

variable [XHost]

def cutsP (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_make"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ makePlacedC.args x s ∧ makePlacedC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 24) ∧ s.regs.rdi = t.regs.rdi
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ (makePlacedC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

theorem r_entryP {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Nat.Make.code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hbn : (ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatGC true).Meets dg (Kraken.Labels.label! "st_mk_bignat"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsP dg x R ra t).Region (makePlacedC.Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hlr, hsi, hin⟩, ⟨hsa, hga⟩, hW, hdi⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [makePlacedC, MachineData.noMem]
  rw [← h14, ← h15, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
  xrun hk
  ·
    xcallH hbn with (⟨x.st, x.img, x.g, x.ls, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkBigNat.Args)
    case hd => lia
    case hmem =>
      rw [ConLecheX86.F2.Prove.Store.MkBigNat.gc_true_pre]
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨⟨hok, hlr, hsi⟩, fun _ => hin⟩
    case hacc => exact ⟨hsa, hga, fun h => Bool.noConfusion h⟩
    case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base |
          refine ConLecheX86.Prove.Nat.Make.any_step ?_)) hm'⟩))
    case hret =>
      intro s1 _
      rw [ConLecheX86.F2.Prove.Store.MkBigNat.gc_true_post]
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
      · apply sysv_ret_mem (by lia)
        rw [← hsp, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
          (made_pad hok.1))))) ?_
        simp only [GenMadePost2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64] at hm ⊢
        rw [h14, h15] at hm
        xsep hm
  ·
    have h0 : s.regs.rsi.toBitVec = 0#64 := by assumption
    have hl0 : x.ls = [] := List.eq_nil_of_length_eq_zero (by rw [← hsi, h0]; rfl)
    xcallH hnl with (⟨x.st, x.img, x.g, 0, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨hok, hlr, rfl⟩
    case hacc => exact ⟨hsa, hga⟩
    case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base |
          refine ConLecheX86.Prove.Nat.Make.any_step ?_)) hm'⟩))
    case hret =>
      intro s1 _
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
      · apply sysv_ret_mem (by lia)
        rw [← hsp, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, GenMadePost2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64, hl0, natOfWords_nil, litPad_zero] at hm ⊢
        rw [h14, h15] at hm
        xsep hm
  ·
    have h1 : s.regs.rsi.toBitVec = 1#64 := by assumption
    have hl1 : x.ls.length = 1 := by rw [← hsi, h1]; rfl
    obtain ⟨w, hw⟩ : ∃ w, x.ls = [w] := by
      cases hls : x.ls with
      | nil => simp [hls] at hl1
      | cons w ws =>
        cases ws with
        | nil => exact ⟨w, rfl⟩
        | cons _ _ => simp [hls] at hl1
    obtain ⟨hda, hroom, hls⟩ := hin
    have hlim : x.img.limit = x.img.us.length := hok.1.limit.trans hok.1.arena.len.symm
    have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.1.arena.len]; exact hok.1.wf2.cap_le
    rw [hl1, hlim] at hroom
    have hoff : (s.regs.rdi.toBitVec - s.regs.r15.toBitVec).toNat = 4 * limb0 x.img := off_place hda (by lia)
    have hrd8 : RdOK s.regs.rdi.toBitVec 8 := RdOK.within hsa.2.1 (by rw [hoff]; lia)
    have hwv : u64At x.img.us (limb0 x.img) = w := by
      have h := hls 0 (by lia)
      rw [Nat.mul_zero, Nat.add_zero, hw] at h; exact h
    have hda' : s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * limb0 x.img) = s.regs.rdi.toBitVec := by
      rw [hda, View.unit_addr]
    obtain ⟨Rst, hRst⟩ : ∃ Q, StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img =
        (s.regs.rdi.toBitVec ↦₆₄ w) ∗ Q := by
      have e : ∀ A Z : SepProp, X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us = (s.regs.rdi.toBitVec ↦₆₄ w) ∗ A →
          X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ Z = (s.regs.rdi.toBitVec ↦₆₄ w) ∗ (A ∗ Z) :=
        fun A Z h => by rw [h, sepConj_assoc]
      exact ⟨_, e _ _ (by rw [WordsU.words32_pair _ _ (limb0 x.img) (by lia), hda', hwv])⟩
    rw [hRst]
    xrun hk
    rw [← hRst]
    xcallH hnl with (⟨x.st, x.img, x.g, w.toNat, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨hok, hlr, rfl⟩
    case hacc => exact ⟨hsa, hga⟩
    case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base |
          refine ConLecheX86.Prove.Nat.Make.any_step ?_)) hm'⟩))
    case hret =>
      intro s1 _
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
      · apply sysv_ret_mem (by lia)
        rw [← hsp, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, GenMadePost2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64, hw, natOfWords, Nat.mul_zero, Nat.add_zero, litPad_word,
          pointsToWords64RO_cons, pointsToWords64RO_nil] at hm ⊢
        rw [h14, h15] at hm
        xsep hm

/-- **`nat_make` (the blocks) for limbs in their place**, with the room of `make_meets_code`. -/
theorem make_placed_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Nat.Make.code k) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hbn : (ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatGC true).Meets dg (Kraken.Labels.label! "st_mk_bignat")) :
    makePlacedC.Meets (dg + 16) (Kraken.Labels.label! "nat_make") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsP dg x R ra t).runs_label (fun | .entry => r_entryP hk dg hdg hnl hbn x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.2, rfl⟩ hmem

end ConLecheX86.F2.Prove.Nat.Make
