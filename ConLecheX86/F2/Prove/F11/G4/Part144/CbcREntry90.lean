import ConLecheX86.Prove.F11.G4.Part144.CbcREntry90Aux
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcCuts
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcEntryModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Cbc.Part90
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.Cbc ConLecheX86.Prove.F11.G4.Part144.Cbc.Part90

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11.G4.P4
open ConLecheX86.Prove.F11.G4T.MajorNfs (roomOK_alloc wpS_sat_ex wpS_sat_pure end_any' callEntry_r14'
  callEntry_r15' callEntry_rdi callEntry_rdi')

variable (T : TierI) [XHost]

/-- The contract's precondition, in `ibC`'s five parts with the argument records spelled out (`ibEC` keeps
`ibC`'s `pre`; the records are `cbcSig`'s `xcells`). -/
theorem cbcC_pre_noMem (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T CbA) (t : MachineData) :
    (cbcC T L nd).pre a t.noMem =
      (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        ((a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.mw) ∗ (shRecs a.a.hdr ↦₆₄ᵣ* a.a.rs) ∗
          HsRO a.a.L a.a.params) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) := rfl

set_option maxHeartbeats 1000000 in
theorem r_entry_w90_gen {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hread : (ConLecheX86.F2.Prove.F11.Dread.readC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read"))
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData)
    (P : Cut T → MachineData → Prop)
    (hdown : ∀ s, P .entry s → (cuts T L nd a R ra t).pre .entry s)
    (hup : ∀ g s, (cuts T L nd a R ra t).pre (.slot g) s → P (.slot g) s)
    (post : MachineState → Prop)
    (hend : ∀ {st : MachineData} {pc : Int64}, ConLecheX86.Prove.Exit.GiveUp pc →
      st.regs.r14 = t.regs.r14 → st.regs.r15 = t.regs.r15 → st.df = false → Kept t st →
      st.dmem ⊨ anyHeap ∗ R → post ⟨st, pc⟩)
    (hend_of : ∀ {t' st : MachineData} {pc : Int64}, ConLecheX86.Prove.Exit.GiveUpAt t' pc st →
      t'.regs.r14 = t.regs.r14 → t'.regs.r15 = t.regs.r15 → Kept t t' →
      st.dmem ⊨ anyHeap ∗ R → post ⟨st, pc⟩) :
    ({ cuts T L nd a R ra t with pre := P }).Region post .entry := by
  xenter hk
  replace hpre := hdown _ hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩, -, hrb⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 96 + 144) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h136 : a.lo.toNat + 136 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) h136
  simp only [cbcC_pre_noMem]
  rw [← hsp, frame17 h136]
  obtain ⟨hdi, hsi, hdx, ⟨hhl, hshk, hNP, hshrs, hshlv⟩, hshnr, hmsn, hmsi, hmsc, hrsr, hrecs, hnpl,
    hpl32, hpla, hplv, hrsort⟩ := id hregs
  have hrh : RdOK s.regs.rdi.toBitVec (8 * a.a.hdr.length) := by rw [hdi]; exact hxa.1
  have hhl8 : 8 < a.a.hdr.length := by rw [hhl]; decide
  rw [← hdi]
  xstep 30
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hr136 : (s.regs.rsp.toBitVec - 136#64).toNat = s.regs.rsp.toBitVec.toNat - 136 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hlo' : s.regs.rsp.toBitVec - 136#64 -
      BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 136#64).toNat - a.lo.toNat) = a.lo := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr136]; omega
  xcallRe halloc with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 136#64).toNat - a.lo.toNat
  case hroom => rw [hr136]; omega
  case hD => omega
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 136#64).toNat % 16 = 0; rw [hr136]; omega
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14']; rw [h14]; exact hra
  case hstk =>
    have := (harea.below (n := 144) (by omega)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 136#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 144 by rw [BitVec.sub_sub]; rfl]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (hend_of hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    simp only [ibAllocC]
    refine wpS_sat_pure pure_out_w90 (fun hal1 => ?_)
    simp only [Reg64s.get64, callEntry_rdi', callEntry_r14']
      at hal1 ⊢
    rw [hlo', h14, show round8 (32#64).toNat = 32 from rfl]
    have h32 : 32 ≤ a.rl.toNat - a.rt.toNat := by have := hal1.1; simpa using this
    have hroom1 := roomOK_alloc (n := 32) hroom (by omega) (by decide)
    have hrt32 := hroom1.2
    have hwr24 : WrOK a.rt 24 := by
      have := hra.2.2.2.sub 0 24 (by omega)
      rwa [BitVec.add_zero] at this
    have hrd24 : RdOK a.rt 24 := RdOK.of_wr hwr24
    xstep 10
    refine wpS_callIW T (F := ?F3) (by xtgt) hread
      (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt + BitVec.ofNat 64 32, a.rl,
        ⟨a.a.p, s.regs.rdi.toBitVec, a.a.hdr, a.a.mw, a.a.rs, a.rt⟩⟩ : IArgs T Dread.ReadArgs)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hwarg ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret
      ?hend
    case hmem =>
      rw [region32 a.rt]
      delta IAt Dread.readSig
      dsimp only
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨rfl, hrax', hhl, hshk, hshnr, hNP, hmsn, hrsr, hrecs⟩
    case hrep => exact hrep
    case htop => exact hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 136#64).toNat; omega
    case hroom => exact hroom1.1
    case hwarg => show 0 < a.rb.toNat; exact hrb
    case hacc => exact hka
    case hracc =>
      exact hra.mono (show a.rt.toNat ≤ (a.rt + BitVec.ofNat 64 32).toNat by omega) hroom1.1.le2
    case hxacc => exact ⟨hrh, hxa.2.1, hxa.2.2, hwr24⟩
    case harea =>
      have h144 := harea.below (n := 144) (by omega)
      show StackArea a.lo (s.regs.rsp.toBitVec - 136#64 - 8#64)
      rwa [show s.regs.rsp.toBitVec - 136#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 144 by
        rw [BitVec.sub_sub]; rfl]
    case hal => show (s.regs.rsp.toBitVec - 136#64).toNat % 16 = 0; rw [hr136]; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s2 hg hm'
      refine Runs.done (Or.inl (hend_of hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      · exact end_any' hm' (by xent)
    case hret =>
      intro s2 v σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      have hM2' : @classReadF2 RState T.I a.a.p a.fe a.a.p.nP a.a.p.recs a.σ = .ok (v, σ2) := hM2
      have hres2' : s2.regs.rax.toBitVec.toNat = if v.isSome then 1 else 0 := hres2
      have hrep2' : KRep T.V a.fe x2 σ2 := hrep2
      have hgeo2' : IGeom T a.x x2 := hgeo2
      have hka2' : KAcc T.V a.S a.B x2 := hka2
      have hext2' : a.σ.store.Ext σ2.store := hext2
      have hext2'_pk := hext2_pk
      have hφ2' : φ2 ≤ a.φ := hφ2
      have hrt2' : (a.rt + BitVec.ofNat 64 32).toNat ≤ rt2.toNat := hrt2
      have hroom2' : IbRoomOK a.rb rt2 a.rl := hroom2
      clear hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hrt2 hroom2
      delta IAt Dread.readSig
      dsimp only
      xstep 2
      case ht =>
        xend
        exact hend GiveUp.reject hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 (by first | rfl | exact hdf) hkept
          (end_any' hm (by xent))
      rename_i hnz
      obtain _ | rd := v
      · exfalso
        have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hres2')
        rw [h0] at hnz
        exact absurd hnz (by decide)
      simp only [Dread.readOut, sepExists_sepConj, sepConj_sepExists]
      refine wpS_exists_front_w90 (fun SA => ?_)
      refine wpS_exists_front_w90 (fun M => ?_)
      refine wpS_exists_front_w90 (fun RC => ?_)
      refine wpS_sat_pure pure_out_read_w90 (fun hRead => ?_)
      obtain ⟨hSA, hRCq, hmp32, hrc32⟩ := hRead
      refine wpS_fact_front_w90 (φ := rd.slots.length < 2 ^ 32) (fun hp hh => ?_) (fun hsl32 => ?_)
      · obtain ⟨_, hh⟩ := holds_right_w90 hh
        obtain ⟨_, hh⟩ := holds_right_w90 hh
        obtain ⟨_, hh⟩ := holds_right_w90 hh
        obtain ⟨_, hh⟩ := holds_left_w90 hh
        obtain ⟨_, hh⟩ := holds_right_w90 hh
        obtain ⟨_, hh⟩ := holds_right_w90 hh
        obtain ⟨_, hh⟩ := holds_right_w90 hh
        obtain ⟨_, hh⟩ := holds_left_w90 hh
        exact slotsReg_len_w90 hh
      rw [hrax']
      unfold Dread.RdCells
      xstep 5
      have hsz := keyArr_size_w90 hmp32
      have hr8k : round8 (24 * (Dread.motPosOf rd.slots).length) = 24 * (Dread.motPosOf rd.slots).length := by
        unfold round8; omega
      xcallRe halloc with (⟨a.rb, rt2, a.rl⟩ : AllocArgs)
      case room => exact (s.regs.rsp.toBitVec - 136#64).toNat - a.lo.toNat
      case hroom => rw [hr136]; omega
      case hD => omega
      case hmem =>
        simp only [Reg64s.get64, ibAllocC, callEntry_r14']
        rw [hlo', h14]
        xent
      case hal => show (s.regs.rsp.toBitVec - 136#64).toNat % 16 = 0; rw [hr136]; omega
      case hdf => first | rfl | exact hdf
      case hargs => exact hroom2'
      case hacc =>
        show IbRoomAcc _ rt2 a.rl; rw [callEntry_r14', h14]
        exact hra.mono (by omega) hroom2'.le2
      case hstk =>
        have := (harea.below (n := 144) (by omega)).guard (slack := 0) (by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
        simp only [Reg64s.get64]
        rwa [show s.regs.rsp.toBitVec - 136#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 144 by
          rw [BitVec.sub_sub]; rfl]
      case hend =>
        intro ra' a' s3 hg hm'
        refine Runs.done (Or.inl (hend_of hg ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
        · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
        · exact end_any' hm' (by xent)
      case hret =>
        intro s3 hres3
        obtain ⟨hrax3, -⟩ := hres3
        have hrax3' : s3.regs.rax.toBitVec = rt2 := hrax3
        simp only [ibAllocC]
        refine wpS_sat_pure pure_out_w90 (fun hal3 => ?_)
        simp only [Reg64s.get64, callEntry_rdi', callEntry_r14']
          at hal3 ⊢
        rw [hlo', h14, hsz, hr8k]
        have h24 : 24 * (Dread.motPosOf rd.slots).length ≤ a.rl.toNat - rt2.toNat := by
          have := hal3.1; rw [hsz] at this; exact this
        have hroom3 := roomOK_alloc (n := 24 * (Dread.motPosOf rd.slots).length) hroom2' h24 (by omega)
        have hrt3 := hroom3.2
        xstep 6
        xrun hk
        obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
        have hk32 : a.a.p.k < 2 ^ 32 := by
          have hk' := hshk
          unfold ShK at hk'
          rw [← hk']; exact BitVec.isLt _
        have hlen := motPos_length_eq rd.slots
        xcut (.slot ⟨rd, a.rt, SA, M, RC, rt2, rt2, [], [], 0, σ2, σ2, x2, φ2,
          rt2 + BitVec.ofNat 64 (24 * (Dread.motPosOf rd.slots).length)⟩)
        ·
          refine hup _ _ ?_
          dsimp only [cuts]
          unfold SlotRegs Base
          dsimp only
          refine ⟨⟨⟨?_, h14', h15', ?_, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, ?_, hrep2', hgeo2', hka2', hext2',
            hφ2', hext2'_pk, ?_, hroom3.1⟩, Nat.zero_le _, ?_, rfl, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, ?_, ?_,
            hM2', CbcM.MDone.zero _ _ _, Nat.le_refl _, ?_, Nat.le_refl _, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩, ?_⟩
          · rw [← hsp]; try exact (BitVec.sub_add_cancel _ _).symm
          · first | rfl | exact hdf
          · rw [← h14']; exact h14
          · rw [← h15']; exact h15
          · rw [hr136]; omega
          · omega
          · rfl
          · have := u32_toNat_w90 hsl32; omega
          · rw [hrax3']; simp
          · omega
          · show rt2.toNat + 24 * (ClassRead.classes rd.slots).length ≤ _
            rw [← hlen]; omega
          · exact fun ky hky => EntryModel.classRead_keyLive_w90 T hrep.1.wf hrecs hM2' ky hky
          · intro ky hky; exact absurd hky (List.not_mem_nil)
          · omega
          · omega
          · exact ⟨rfl, rfl, rfl⟩
          · simp
        ·
          rw [hdi, hsi, word_of_toNat_w90 hdx, hrax3'] at hm
          simp only [CMem, SavedW, FrameW, SMade, cbcSig]
          rw [show ReadMadeAt a.rt SA M RC rt2 rd = (Dread.RdCells a.rt rd.slots.length
              (Dread.motPosOf rd.slots).length SA RC ∗ memRegion (a.rt + 32#64) (SA.toNat - (a.rt + 32#64).toNat) ∗
              Dread.SlotsReg rd.slots SA M RC ∗ IbList RC (G4T.MinorSlot.u32s rd.recCls) ∗
              memRegion (RC + BitVec.ofNat 64 (4 * rd.recCls.length)) (rt2.toNat - RC.toNat - 4 * rd.recCls.length))
            from pure_sepConj_of_true ⟨hSA, hRCq, hmp32, hrc32⟩ _]
          rw [← word_u32_w90 hNP, ← h13, ← h12, ← hbp, ← hbx]
          simp only [nCls, ← hlen, keyArr, keySegs_nil_self_w90, List.length_nil, Nat.mul_zero, Nat.sub_zero,
            Nat.sub_self, memRegion_zero, pointsToWords64_cons, pointsToWords64_nil, BitVec.add_zero, Dread.RdCells,
            hi32, emp_sepConj, sepConj_emp]
          xnormt
          xsep hm
        ·
          try simp only [BIG]
          omega

end ConLecheX86.F2.Prove.F11.G4.Part144.Cbc.Part90
