import ConLecheX86.F2.Prove.F11.Blk.InstallIBMeas
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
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
import ConLecheX86.Prove.F11.Blk.InstallIBEntry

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

/-! ## Helpers -/

section Helpers

variable [XHost]

end Helpers

/-! ## The region of the entry -/

section Region

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd nc : Nat) (hnc : 112 + nc ≤ nd)
    (hA : (allocIC (envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hIR : (isRecC (envTier W K I hI hN)).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (a : IArgs (envTier W K I hI hN) InA) (F : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Region
      ((installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, hshape, hslive⟩, hsi, hTQ, hFA, hhdrA, hrlive, hdecl⟩,
    hrep, hphi, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hROacc, hbacc, hqacc⟩, harea⟩ := id hacc
  obtain ⟨hdr, hdrIn, hdrOK, hNCr, hNRr, hRs⟩ := hhdrA
  obtain ⟨hlen9, hKr, hNP, hRS, hLg, hLps, hMs⟩ := hdrOK
  obtain ⟨esF2, hesl, hests, hqlen, hqnw, hq0, hesE⟩ := hTQ
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := id hsaved
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hrspLt := s.regs.rsp.toBitVec.isLt
  have hlo112 : a.lo.toNat + 112 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 112) hlo112
  have h72n : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hrdp : RdOK s.regs.rdi.toBitVec 72 := by
    have h := ConLecheX86.Prove.F11.Blk.IIns.roRd hdrIn hROacc
    rw [hlen9, ← hdi] at h
    exact h
  have hEnd : ∀ (t' st : MachineData) (pc : Int64),
      ConLecheX86.Prove.Exit.GiveUpAt t' pc st → t'.regs.r14 = t.regs.r14 →
      t'.regs.r15 = t.regs.r15 → Kept t t' → (st.dmem ⊨ anyHeap ∗ F) →
      (installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t ⟨st, pc⟩ :=
    fun _ _ _ h h4 h5 hkk hmm => installIC.out_end_of _ h h4 h5 hkk hmm
  simp only [installIC, inSig]
  delta ConLecheX86.F2.Prove.F11.G2.ibXC ConLecheX86.F2.Prove.F11.ibC MachineData.noMem
  dsimp only
  rw [← hsp, ConLecheX86.Prove.F11.Blk.IIns.frame72 h72, ConLecheX86.Prove.F11.Blk.IIns.slots40]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine ConLecheX86.Prove.F11.Blk.IIns.wpS_sepEx fun c4 => ConLecheX86.Prove.F11.Blk.IIns.wpS_sepEx fun c3 => ConLecheX86.Prove.F11.Blk.IIns.wpS_sepEx fun c2 => ConLecheX86.Prove.F11.Blk.IIns.wpS_sepEx fun c1 =>
    ConLecheX86.Prove.F11.Blk.IIns.wpS_sepEx fun c0 => ?_
  xnormt
  xrunH hk
  have harea1 : StackArea a.lo (s.regs.rsp.toBitVec - 72#64 - 8#64) := by
    have h := harea.below (n := 80) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  xcallI hIR with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl, a.a.toShA⟩ :
      IArgs (envTier W K I hI hN) ShA) (frame := F1)
  case hmem =>
    simp only [IAt, isRecSig]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdi, hshape, hslive⟩
  case hrep => exact hrep
  case htop => exact hphi
  case hlo => exact hlim
  case hneed => show a.lo.toNat + 32 + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; rw [h72n]; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => exact hROacc
  case harea => exact harea1
  case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [h72n]; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    repeat (first
      | exact Runs.done (Or.inl (hEnd _ _ _ hg' (by rw [F7.callEntry_r14]; exact h140)
          (by rw [F7.callEntry_r15]; exact h150) hkept hm'))
      | replace hm' := ConLecheX86.Prove.F11.Blk.IIns.any_absorb hm')
  case hret =>
    intro s1 isRec sg1 x1 phi1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hphi1 hext1_pk hrt1 hroom1
    simp only [IAt, isRecSig]
    rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm,
      sepConj_pure_left_comm]
    refine ConLecheX86.Prove.F11.Blk.IIns.wpS_pureL fun hrteq => ?_
    subst hrteq
    rw [ConLecheX86.Prove.F11.Blk.IIns.ro_eq1 hdrIn, ← hdi]
    xrunH hk
    have bK : (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)).toNat = a.a.p.k := by
      rw [ConLecheX86.Prove.F11.Blk.IIns.shr0]; exact hKr
    have bNC : (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 32)).toNat = a.a.p.numCtors := hNCr
    have bNR : (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 0)).toNat = a.a.p.recs.length := by
      rw [ConLecheX86.Prove.F11.Blk.IIns.shr0]; exact hNRr
    have hrdiN : ((BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 0)) +
          (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 32)) +
            BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)))) * 64#64 + 8#64).toNat =
        8 + 64 * (a.a.p.k + a.a.p.numCtors + a.a.p.recs.length) := by
      rw [← bK, ← bNC, ← bNR]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    refine F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) hA
      (⟨a.S, a.B, a.fe, x1, sg1, phi1, a.lo, a.lim, a.rb, a.rt, a.rl,
        ⟨8 + 64 * (a.a.p.k + a.a.p.numCtors + a.a.p.recs.length)⟩⟩ :
      IArgs (envTier W K I hI hN) AlA) ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom
      ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem => simp only [IAt]; xent
    case hxargs => trivial
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      dsimp only
      rw [ConLecheX86.Prove.F11.Blk.IIns.callEntry_rdi]
      exact hrdiN
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hphi1 hphi
    case hlo => exact hlim
    case hneed =>
      show a.lo.toNat + nc + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat
      rw [h72n]; lia
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra
    case hxacc => trivial
    case harea => exact harea1
    case hal =>
      show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0
      rw [h72n]; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra2 a2 s2 hg2 hm2
      repeat (first
        | exact Runs.done (Or.inl (hEnd _ _ _ hg2 (by rw [F7.callEntry_r14]; exact h140)
            (by rw [F7.callEntry_r15]; exact h150) hkept hm2))
        | replace hm2 := ConLecheX86.Prove.F11.Blk.IIns.any_absorb hm2)
    case hret =>
      intro s2 v2 sg2 x2 phi2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hphi2 hext2_pk hrt2 hroom2 _henv2
      simp only [IAt]
      rw [sepConj_assoc, sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm,
        sepConj_pure_left_comm, sepConj_pure_left_comm]
      refine ConLecheX86.Prove.F11.Blk.IIns.wpS_pureL fun hout => ?_
      obtain ⟨hrax, hrt2e⟩ := hout
      have hrax' : s2.regs.rax.toBitVec = a.rt := hrax
      have uK : a.a.p.k < 2 ^ 32 := by rw [← bK]; exact BitVec.isLt _
      have uNC : a.a.p.numCtors < 2 ^ 32 := by rw [← bNC]; exact BitVec.isLt _
      have uNR : a.a.p.recs.length < 2 ^ 32 := by rw [← bNR]; exact BitVec.isLt _
      have hr8 : round8 (8 + 64 * (a.a.p.k + a.a.p.numCtors + a.a.p.recs.length)) =
          8 + 64 * (a.a.p.k + a.a.p.numCtors + a.a.p.recs.length) := ConLecheX86.Prove.F11.Blk.IIns.round8_self (by lia)
      rw [hr8, ← hrax', ConLecheX86.Prove.F11.Blk.IIns.dlSplit _ _ (by lia)]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine ConLecheX86.Prove.F11.Blk.IIns.wpS_sepEx fun ws => ConLecheX86.Prove.F11.Blk.IIns.wpS_sepEx fun dv => ?_
      rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm,
        sepConj_pure_left_comm]
      refine ConLecheX86.Prove.F11.Blk.IIns.wpS_pureL fun hwsl => ?_
      rw [emp_sepConj]
      rw [hr8] at hrt2e
      have hrt2n : rt2.toNat = a.rt.toNat + (8 + 64 * (a.a.p.k + a.a.p.numCtors + a.a.p.recs.length)) := hrt2e
      have hle2 : rt2.toNat ≤ a.rl.toNat := hroom2.le2
      have hrtl : a.rt.toNat + (8 + 64 * (a.a.p.k + a.a.p.numCtors + a.a.p.recs.length)) ≤ a.rl.toNat := by
        lia
      have hdlw : WrOK s2.regs.rax.toBitVec (a.rl.toNat - a.rt.toNat) := by
        rw [hrax']; exact hra.2.2.2
      xnormt
      xrunH hk
      have hsg : sg2 = sg1 := by
        have h' : (Except.ok ((), sg1) : Except Stop (Unit × RState)) = Except.ok (v2, sg2) := hM2
        injection h' with h''
        exact (Prod.mk.inj h'').2.symm
      subst hsg
      have hnvN : (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 0)) +
          (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 32)) +
            BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)))).toNat =
          a.a.p.k + a.a.p.numCtors + a.a.p.recs.length := by
        rw [← bK, ← bNC, ← bNR]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      generalize hnv : BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 0)) +
          (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 32)) +
            BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))) = nv
      rw [hnv] at hnvN
      have hmr : midRt (envTier W K I hI hN) s2.regs.rax.toBitVec
          ⟨sg2, x2, phi2, [], esF2, nv :: ws, [], []⟩ = rt2 := by
        delta midRt
        dsimp only
        rw [hrax']
        apply BitVec.eq_of_toNat_eq
        have h3 := a.rl.isLt
        have h4 := rt2.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons, List.length_nil, hwsl]
        lia
      have hisr : BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec) =
          BitVec.ofNat 64 isRec.toNat := by
        have h1 : s1.regs.rax.toBitVec.toNat = isRec.toNat := hres1
        have h2 : isRec.toNat ≤ 1 := by cases isRec <;> simp
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
      have h80 : (s.regs.rsp.toBitVec - 80#64).toNat = s.regs.rsp.toBitVec.toNat - 80 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      have hsplit : memRegion a.lo ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat) =
          memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗
            memRegion a.lo ((s.regs.rsp.toBitVec - 80#64).toNat - a.lo.toNat) := by
        rw [memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec - 72#64) (n := 8) (by lia),
          show s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show (s.regs.rsp.toBitVec - 72#64).toNat - 8 = (s.regs.rsp.toBitVec - 80#64).toNat by lia]
      xcut (.ind s2.regs.rax.toBitVec isRec 0 ⟨sg2, x2, phi2, [], esF2, nv :: ws, [], []⟩)
      case pre =>
        have hM1' : blockIsRec a.a.p a.σ = Except.ok (isRec, sg2) := hM1
        refine ⟨⟨?_, hdi, h140, h150, ?_, ?_, (by first | rfl | exact hdf), hkept,
            ⟨s, hsp, hargs, hacc⟩, ?_⟩, ?_,
          ConLecheX86.Prove.F11.Blk.IIns.midBnd_of_u32 uK uNC uNR, hsi, trivial, rfl, Nat.zero_le _, rfl, ⟨sg2, sg2, hM1', rfl, rfl⟩⟩
        · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
        · rw [← h140]; exact h14
        · rw [← h150]; exact h15
        · rw [← hsp]; exact hal
        · refine ⟨by simp only [List.length_cons, hwsl]; lia, hnvN, hesl, hests, hesE,
            Nat.zero_le _, hrep2,
            ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo1 hgeo2, hka2, hext1, Nat.le_trans hphi2 hphi1,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hrax', ?_, ?_, ?_,
            ⟨[], rfl, by intro j hj _; simp at hj⟩, rfl, by intro j hj _; simp at hj,
            ⟨[], rfl, by intro j hj _; simp at hj, by intro fv hfv; simp at hfv⟩⟩
          · rw [hmr, hrax']
            simp only [List.length_cons, List.length_nil, hwsl]
            lia
          · rw [hmr]; exact hrt2
          · rw [hmr]; exact hroom2
      case mem =>
        refine Satisfies.mono (Entails.sepExists_right c2 (Entails.sepExists_right c3
          (Entails.sepExists_right c4 (entails_refl _)))) ?_
        delta MidMem ConLecheX86.Prove.F11.Blk.IIns.Saved ConLecheX86.Prove.F11.Blk.IIns.slotsInd
        dsimp only
        rw [hmr, ← hisr, ← hbx0, ← hbp0, ← h120, ← h130]
        simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
        xnormt
        rw [hdi, ← ConLecheX86.Prove.F11.Blk.IIns.ro_eq1 hdrIn, hsplit] at hm
        xsep hm
      case meas => exact meas_entry_ind _ (ConLecheX86.Prove.F11.Blk.IIns.midBnd_of_u32 uK uNC uNR) 0

end Region

end ConLecheX86.F2.Prove.F11.Blk.IIns
