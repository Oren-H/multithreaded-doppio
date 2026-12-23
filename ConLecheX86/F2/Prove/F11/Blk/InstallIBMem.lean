import ConLecheX86.F2.Prove.F11.Blk.InstallIBCuts
import ConLecheX86.F2.Prove.F11.Blk.InstallIBMeas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F11.Blk.InstallIBMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

/-! ## Helpers: one word of a record of the read-only chunks -/

/-! ## The region -/

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

set_option maxHeartbeats 8000000 in
theorem r_mem {k : Nat} (hk : XInfixAt code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd nc : Nat) (hnc : 64 + nc ≤ nd)
    (a : IArgs (envTier W K I hI hN) InA) (F : SepProp) (ra : Int64) (t : MachineData)
    (dl : BitVec 64) (isRec : Bool) (mi : Nat) (mg : Mid (envTier W K I hI hN)) :
    (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Region
      ((installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t) (.mem dl isRec mi mg) := by
  xenter hk
  obtain ⟨hregs, hok, hbnd, hr13, hmik, hr12, ⟨hdr0, hsh, hrbp, hSNC, hSNR⟩, hfs⟩ := hpre
  obtain ⟨htsp, hbx, h14, h15, hS, hB, hdf, hkept, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := hregs
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
  obtain ⟨hka, hrma, ⟨hroa, hbacc, hqacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  obtain ⟨hdr, hdrIn, hShape, hheq⟩ := hsh
  subst hheq
  have hdrlen : hdr.length = 9 := hShape.1
  have hNReq : (BitVec.setWidth 32 (hdr.getD 1 0#64)).toNat = a.a.p.recs.length := hSNR
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsw : WrOK a.lo (t.regs.rsp.toBitVec.toNat + 8 - a.lo.toNat) := harea.2.2
  have hlo2 : a.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := harea.1
  have hwrap : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64 := harea.2.1
  have hrsplt := s.regs.rsp.toBitVec.isLt
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    omega
  have hdrIn' : InRO a.a.R s.regs.rbx.toBitVec hdr := by rw [hbx]; exact hdrIn
  have hrdhdr : RdOK s.regs.rbx.toBitVec (8 * hdr.length) := ConLecheX86.Prove.F11.Blk.IIns.inRO_rdok hroa hdrIn'
  refine X86WP.wpS_conseq (M' := fun mm => ∃ c0 c1 c2 : BitVec 64,
      SepProp.Satisfies (MidMem (envTier W K I hI hN) a F ra t s.regs.rsp.toBitVec
        (ConLecheX86.Prove.F11.Blk.IIns.slotsInd isRec dl c0 c1 c2) dl mg) mm) (fun mm hmm => ConLecheX86.Prove.F11.Blk.IIns.sat_ex3 hmm) ?_
  refine X86WP.wpS_exists fun c0 => X86WP.wpS_exists fun c1 => X86WP.wpS_exists fun c2 => ?_
  rcases Nat.lt_or_ge mi a.a.p.k with hlt | hge
  · have hmlt : mi < a.a.p.members.length := hlt
    obtain ⟨e, hmsIn, helen, -, -, -, -, hnct, -, -⟩ := hShape.2.2.2.2.2.2 mi hmlt
    have hmsIn' : InRO a.a.R s.regs.rbp.toBitVec e := by rw [hrbp]; exact hmsIn
    have hrdms : RdOK s.regs.rbp.toBitVec (8 * e.length) := ConLecheX86.Prove.F11.Blk.IIns.inRO_rdok hroa hmsIn'
    have hnz : ¬ (s.regs.r13.toBitVec = 0#64) := fun h => by
      have h0 : (0 : Nat) = a.a.p.k - mi := by rw [← hr13, h]; simp
      omega
    have hc : ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi = a.a.p.members[mi].ctors.length := by
      simp [ConLecheX86.Prove.F11.Blk.IIns.ctorsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmlt]
    simp only [MidMem, ConLecheX86.Prove.F11.Blk.IIns.slotsInd, pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp]
    rw [ConLecheX86.Prove.F11.Blk.IIns.ro_cell hdrIn' (j := 7) (by omega), ConLecheX86.Prove.F11.Blk.IIns.ro_cell hmsIn' (j := 2) (by omega)]
    xrunH hk
    xcut (.ctor dl isRec mi 0 mg)
    · obtain ⟨fs, σ0, σf, hir, hft, hcs, hσf⟩ := hfs
      refine ⟨⟨htsp, hbx, h14, h15, hS, hB, ?_, hkept, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hok, hbnd, hr13,
        hlt, Nat.zero_le _, hr12, ⟨hdr, ⟨hdr, hdrIn, hShape, rfl⟩, hrbp, hSNC, hSNR⟩,
        ⟨fs, σ0, σf, hir, hft, ?_, hσf⟩⟩
      · first | rfl | exact hdf
      · rw [hcs]; simp [ConLecheX86.Prove.F11.Blk.IIns.groupTake]
    · refine SepProp.Satisfies.mono (X86WP.Heap.Entails.sepExists_right c2
        (X86WP.Heap.Entails.sepExists_right hdr (X86WP.Heap.Entails.sepExists_right e
          (X86WP.Heap.Entails.pure_right ⟨⟨hdr, hdrIn, hShape, rfl⟩, hmsIn, helen⟩
            (SepProp.entails_refl _))))) ?_
      have hnct' : (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32)).toNat
          = a.a.p.members[mi].ctors.length := hnct
      have hslot : BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32))
          = BitVec.ofNat 64 (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - 0) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.sub_zero, hc, ← hnct']
      have hcsa : hdr.getD 7 0#64 + BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64)) * 24#64
          = CsAddr hdr e 0 := by
        show _ = hdr.getD 7 0#64 + BitVec.ofNat 64 (24 * (BitVec.setWidth 32 (e.getD 2 0#64)).toNat)
          + BitVec.ofNat 64 (24 * 0)
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      rw [← hslot, ← hcsa]
      simp only [MidMem, ConLecheX86.Prove.F11.Blk.IIns.slotsInd, pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp]
      rw [ConLecheX86.Prove.F11.Blk.IIns.ro_cell hdrIn' (j := 7) (by omega), ConLecheX86.Prove.F11.Blk.IIns.ro_cell hmsIn' (j := 2) (by omega)]
      xnormt
      xsep hm
    · exact meas_mem_ctor (envTier W K I hI hN) hbnd hmlt
  · have hmeq : mi = a.a.p.k := Nat.le_antisymm hmik hge
    subst hmeq
    have hz : s.regs.r13.toBitVec = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [hr13]; simp
    simp only [MidMem, ConLecheX86.Prove.F11.Blk.IIns.slotsInd, pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp]
    rw [ConLecheX86.Prove.F11.Blk.IIns.ro_cell hdrIn' (j := 1) (by omega), ConLecheX86.Prove.F11.Blk.IIns.ro_cell hdrIn' (j := 8) (by omega)]
    xrun hk
    xcut (.recC dl isRec 0 mg)
    · obtain ⟨fs, σ0, σf, hir, hft, hcs, hσf⟩ := hfs
      refine ⟨⟨htsp, hbx, h14, h15, hS, hB, ?_, hkept, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hok, hbnd,
        Nat.zero_le _, hr12, ⟨hdr, ⟨hdr, hdrIn, hShape, rfl⟩, ?_, hSNC, hSNR⟩,
        ⟨fs, [], σ0, σf, σf, hir, hft, ?_, ?_, hσf⟩⟩
      · first | rfl | exact hdf
      · first | rfl | simp [shRecs] | (rw [shRecs]; simp)
      · first | rfl | simp [blockRecsF2]
      · rw [hcs, List.append_nil]
    · have hslot : BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64))
          = BitVec.ofNat 64 (a.a.p.recs.length - 0) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.sub_zero, ← hNReq]
      rw [← hslot]
      refine SepProp.Satisfies.mono (X86WP.Heap.Entails.sepExists_right c1
        (X86WP.Heap.Entails.sepExists_right c2 (SepProp.entails_refl _))) ?_
      simp only [MidMem, ConLecheX86.Prove.F11.Blk.IIns.slotsInd, pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp]
      rw [ConLecheX86.Prove.F11.Blk.IIns.ro_cell hdrIn' (j := 1) (by omega), ConLecheX86.Prove.F11.Blk.IIns.ro_cell hdrIn' (j := 8) (by omega)]
      xnormt
      xsep hm
    · exact meas_mem_rec (envTier W K I hI hN) hbnd 0

end ConLecheX86.F2.Prove.F11.Blk.IIns
