import ConLecheX86.F2.Prove.F11.DgenREdB
import ConLecheX86.F2.Prove.F11.DgenREdC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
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
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.REd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits RdCellsRO slotArrRO)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

variable (T : TierI) [XHost]

theorem wpS_memImp' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B : SepProp} (hAB : MemImp A B) (h : wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies A) := by
  refine wpS_memImp (F := SepProp.emp) hAB (by rw [sepConj_emp]; exact entails_refl _) ?_
  rw [sepConj_emp]; exact h

/-- An existential of the memory assertion opened (`wpS_exists` at `Satisfies`). -/
theorem wpS_sat_exists {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (Satisfies (P x))) :
    wpS p Q E s (Satisfies (∃∗ x, P x)) :=
  wpS_conseq (by rintro m ⟨hh, ⟨x, hx⟩, hk⟩; exact ⟨x, hh, hx, hk⟩) (wpS_exists h)

/-- **The cut's memory opened** (`made_in`, `xcells_open`): the records made as their owned part and the read-only
frame `edXR`. -/
theorem mem_open (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) {nd : Nds}
    (L : LawsEd T P a nd) (hG : EdG T a g) :
    MemImp (Mem T P a R ra t .ed s g)
      (∃∗ z : List (List (BitVec 64)), KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ L.MO g z ∗ edXR T L g z ∗
        L.X ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ (s.regs.rsp.toBitVec ↦₆₄* g.w) ∗
        edSaved s.regs.rsp.toBitVec ra t ∗ R) := by
  intro m F hm
  have h1 : Mem T P a R ra t .ed s g ∗ F ⊢ P.made .ed a g ∗ (P.sig.xcells a.a ∗
      ((edSaved s.regs.rsp.toBitVec ra t ∗ (s.regs.rsp.toBitVec ↦₆₄* g.w) ∗ KCells T.V a.S a.B g.x ∗
        KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R) ∗ F)) := by
    delta Mem; simp only [edSaved]; xent
  have h2 := L.made_in g hG m _ (Satisfies.mono h1 hm)
  refine Satisfies.mono ?_ h2
  refine entails_trans (Entails.of_eq (sepExists_sepConj _ _)) (sepExists_elim fun z => ?_)
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro z))
  refine entails_trans (sepConj_mono_right (sepConj_mono_left L.xcells_open)) ?_
  simp only [edXR, edXO, edSaved]
  xent

set_option maxHeartbeats 4000000 in
/-- **Region `ed` from segment D on**: segments A [111-134], B, C here, D..F by `hD`. -/
theorem r_ed_of_D {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) (nd : Nds) (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hpb : (ConLecheX86.F2.Prove.F11.G4.P6.pbC T nd.pb).Meets 0 (Kraken.Labels.label! "ib_class_prefix_binders"))
    (hrto : (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T a.a.mode nd.rto).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok"))
    (LF : EntOK T P a → LawsEd T P a nd)
    (hD : ∀ (L : LawsEd T P a nd) (sp : BitVec 64), EdInv T P a t g nd L sp → ∀ (z : List (List (BitVec 64))) (Q : MachineData → Prop),
      StageD T P a R ra t g z nd L sp Q) :
    (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.ed g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2, hw3,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hrax, hms2l, hftcl, hctl, hglive⟩, hprog⟩ := hpre
  have L : LawsEd T P a nd := LF ⟨s0, hargs, hacc⟩
  have hlen2 : 2 ≤ L.hdr.length := by rw [L.hdr_len]; decide
  have hG : EdG T a g := ⟨hprog, hms2l, hftcl, hctl⟩
  obtain ⟨-, -, -, hrep0, hφtop, hlolim, hneed, -⟩ := id hargs
  obtain ⟨-, hracc, hxacc, harea⟩ := id hacc
  obtain ⟨hpaok, hrsok, hbok, hRok, hrdok, hsaok⟩ := L.xacc hxacc
  have hneed' : a.lo.toNat + P.sig.need ≤ s0.regs.rsp.toBitVec.toNat := hneed
  rw [hs0] at hneed' harea
  have hN := L.need_pb
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 128) (by lia)
  have e8 : t.regs.rsp.toBitVec - 128#64 = s.regs.rsp.toBitVec - 8#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8] at hsr hsw
  have e8' : s.regs.rsp.toBitVec - 8#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfr : RdOK s.regs.rsp.toBitVec 128 := by have := hsr.sub 8 128 (by lia); rwa [e8'] at this
  have hfw : WrOK s.regs.rsp.toBitVec 128 := by have := hsw.sub 8 128 (by lia); rwa [e8'] at this
  have hrbp24 : RdOK s.regs.rbp.toBitVec 24 := by rw [hrbp]; exact hrdok
  have hrbx72 : RdOK s.regs.rbx.toBitVec 72 := by rw [hrbx]; have := hpaok; rw [L.hdr_len] at this; exact this
  have htn : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 120 := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have I : EdInv T P a t g nd L s.regs.rsp.toBitVec :=
    { tsp := htsp, tn := htn, al := by lia, hS := hS, hB := hB, need := hneed', sr := hsr, sw := hsw,
      fr := hfr, fw := hfw, area := harea, racc := hracc, paok := hpaok, rsok := hrsok, bok := hbok,
      Rok := hRok, rdok := hrdok, saok := hsaok, φtop := hφtop, lolim := hlolim, geo := hgeo, ext := hext,
      φle := hφ, ext_pk := hext_pk, rtle := hrt, room := hroom, edg := hG, glive := hglive, rep0 := hrep0 }
  clear hmem hargs hacc hprog
  refine wpS_memImp' (mem_open T P a R ra t s g L hG) ?_
  refine wpS_sat_exists fun z => ?_
  simp only [edXR, edXO, RdRO, RdCellsRO, edSaved]
  rw [← hrbp]
  have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [memRegion_split_below (n := 8) hlo8]
  xrun hk
  xcallHe ha with (⟨a.rb, g.rt, a.rl⟩ : AllocArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, h14, hS]
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, hS]
    obtain ⟨h1, h2, h3, h4⟩ := hracc
    refine ⟨h1, h2, h3, h4.within ?_⟩
    have := hroom.le2
    rw [BitVec.toNat_sub]
    have := a.rt.isLt; have := g.rt.isLt; lia
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> simp
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · simp only [callEntry, Reg64s.set64]; exact h14
    · simp only [callEntry, Reg64s.set64]; exact h15
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
    intro s' hres
    simp only [ibAllocC, afterCall, MachineData.noMem] at hres
    obtain ⟨hrax', hrdi'⟩ := hres
    simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc,
      sepConj_pure_left_comm]
    apply wpS_pure_front'
    intro ⟨hle, _⟩
    have hr64 : round8 (64#64).toNat = 64 := by decide
    rw [hr64, show memRegion g.rt 64 = memRegion s'.regs.rax.toBitVec 64 by rw [hrax']]
    rw [region64_split]
    have hle' : 64 ≤ a.rl.toNat - g.rt.toNat := hle
    have hGw : WrOK s'.regs.rax.toBitVec 64 := by
      rw [hrax']
      have h4 := hracc.2.2.2
      refine h4.within ?_
      have := hroom.le2
      rw [BitVec.toNat_sub]
      have := a.rt.isLt; have := g.rt.isLt; lia
    have hGr : RdOK s'.regs.rax.toBitVec 64 := RdOK.of_wr hGw
    rw [← hrbx, hdr_open _ _ hlen2]
    xrun hk
    have hv8 : (g.w.set 8 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec))).getD 8 0#64 =
        BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (show 8 < g.w.length by lia), Option.getD_some]
    have hgi : ∀ i, i ≠ 8 → (g.w.set 8 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec))).getD i 0#64 =
        g.w.getD i 0#64 := by
      intro i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun h => hi h.symm), ← List.getD_eq_getElem?_getD]
    simp only [hv8, hgi 1 (by decide), hgi 5 (by decide), hgi 6 (by decide), hgi 7 (by decide), hw1]
    try simp only [sw3264]
    have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
    rw [hS']
    have hroom1 := roomOK_alloc hroom (n := 64) hle' (by decide)
    xcallIL (pbOut_noRO nd.pb) hpb with
      (pbY T a g s'.regs.rax.toBitVec
        (gWords (BitVec.setWidth 32 (L.hdr.getD 1 0#64 >>> 32)) (BitVec.ofNat 32 (nCls T a)) a.a.pL
          (g.w.getD 5 0#64) (g.w.getD 7 0#64) s.regs.rbp.toBitVec (g.w.getD 6 0#64)
          (BitVec.setWidth 32 s.regs.rax.toBitVec) 0#32 0#64)
        L.SA L.RC L.Ps)
      (Gcells s'.regs.rax.toBitVec (BitVec.setWidth 32 (L.hdr.getD 1 0#64 >>> 32)) (BitVec.ofNat 32 (nCls T a))
          a.a.pL (g.w.getD 5 0#64) (g.w.getD 7 0#64) s.regs.rbp.toBitVec (g.w.getD 6 0#64)
          (BitVec.setWidth 32 s.regs.rax.toBitVec) 0#32 0#64 ∗
        L.MO g z)
      ((s'.regs.rax.toBitVec ↦₆₄ᵣ* gWords (BitVec.setWidth 32 (L.hdr.getD 1 0#64 >>> 32))
          (BitVec.ofNat 32 (nCls T a)) a.a.pL (g.w.getD 5 0#64) (g.w.getD 7 0#64) s.regs.rbp.toBitVec
          (g.w.getD 6 0#64) (BitVec.setWidth 32 s.regs.rax.toBitVec)
          0#32 0#64) ∗ L.MV g z)
      ((HsRO a.a.pL a.a.params ∗ (s.regs.rbp.toBitVec ↦₃₂ᵣ BitVec.ofNat 32 a.a.rd.slots.length) ∗
        ((s.regs.rbp.toBitVec + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 (nCls T a)) ∗ ((s.regs.rbp.toBitVec + 8#64) ↦₆₄ᵣ L.SA) ∗
        ((s.regs.rbp.toBitVec + 16#64) ↦₆₄ᵣ L.RC) ∗ slotArrRO L.SA a.a.rd.slots L.Ps) ∗ L.MR g z) (frame := F2)
    case hl => exact Lends.sepConj (lends_Gcells _ _ _ _ _ _ _ _ _ _ _) (L.mo_lends g z hG)
    case hx =>
      have hGOK : GOK (g0Of a.a g.ms2 g.ctors g.ftc g.elim)
          (gWords (BitVec.setWidth 32 (L.hdr.getD 1 0#64 >>> 32)) (BitVec.ofNat 32 (nCls T a)) a.a.pL
            (g.w.getD 5 0#64) (g.w.getD 7 0#64) s.regs.rbp.toBitVec (g.w.getD 6 0#64)
            (BitVec.setWidth 32 s.regs.rax.toBitVec) 0#32 0#64) := by
        refine ⟨rfl, ?_, ?_, ?_, ?_, L.nparams, hftcl.trans hms2l.symm, hctl.trans hms2l.symm⟩
        · rw [gWords_lo0]; exact L.shnp
        · rw [gWords_hi0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt L.ncls32]; exact hms2l.symm
        · rw [gWords_lo6]; exact hrax
        · rw [gWords_hi6]; rfl
      refine views_ent (L.m_views g z hG) ?_
      simp only [G4.P6.pbSig, pbY, GRO, GROw]
      rw [pure_sepConj_of_true ⟨hGOK, hGr, rfl, L.fits, hrbp24, hsaok⟩]
      simp only [gWords, gParams, gMS, gFormers, gRD, gCtors, gPre, g0Of, List.getD_cons_succ,
        List.getD_cons_zero, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, RdRO, RdCellsRO]
      try rw [hms2l]
      refine ent_add_right (hsRO_nil 0#64) ?_
      xent
    case hdup =>
      exact Lend.dup (((roPlain_HsRO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj
        ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
          ((ROPlain.pointsTo64RO _ _).sepConj (roPlain_slotArrRO _ _ _)))))).sepConj (L.mr_ro g z hG))
    case hmem =>
      simp only [IAt, pbY, Gcells]
      rw [memRegion_split_below (n := 8) hlo8]
      xent
    case h14 => first | exact hS' | exact hS
    case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, hglive, fun xs hxs x hx => ?_,
        pbSz_of_cls (x := a.a.toGenA) (g := g0Of a.a g.ms2 g.ctors g.ftc g.elim) rfl rfl L.npre32 (EdG.link T hG)
          L.hPbSzCls⟩
      have h := hglive.ctors xs hxs x hx
      exact ⟨h.name, h.tyD, h.tyN⟩
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφtop
    case hlo => exact hlolim
    case hneed => show a.lo.toNat + (48 + nd.pb) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom1.1
    case hacc => exact hka
    case hracc =>
      simp only [pbY]
      obtain ⟨h1, h2, h3, h4⟩ := hracc
      refine ⟨h1, h2, h3, h4.within ?_⟩
      have := hroom.le2
      rw [BitVec.toNat_sub, hroom1.2]
      have := a.rt.isLt; have := g.rt.isLt; lia
    case hxacc => trivial
    case harea => exact I.below
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => rfl
    case hend =>
      intro ra' a' s'' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · first | exact h14 | (rw [F7.callEntry_r14]; exact h14) | rw [F7.callEntry_r14]
      · first | exact h15 | (rw [F7.callEntry_r15]; exact h15) | rw [F7.callEntry_r15]
      · exact end_any' hm' (by xent)
    case hret =>
      intro s'' v σ4 x1 φ1 rt1 hm hres hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1'
      refine wpS_mono_mem ?_ (stage_B T hk P a R ra t g z nd ha L s.regs.rsp.toBitVec I _
        (stage_C T hk P a R ra t g z nd hrto L s.regs.rsp.toBitVec I _ (hD L s.regs.rsp.toBitVec I z _)) _
        (g.w.set 8 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec))) (by rw [List.length_set]; exact hwl)
        (BitVec.setWidth 32 s.regs.rax.toBitVec) hrax
        (pbY T a g s'.regs.rax.toBitVec
          (gWords (BitVec.setWidth 32 (L.hdr.getD 1 0#64 >>> 32)) (BitVec.ofNat 32 (nCls T a)) a.a.pL
            (g.w.getD 5 0#64) (g.w.getD 7 0#64) s.regs.rbp.toBitVec (g.w.getD 6 0#64)
            (BitVec.setWidth 32 s.regs.rax.toBitVec) 0#32 0#64) L.SA L.RC L.Ps).a
        v σ4 x1 φ1 rt1 rfl hrbx hrbp hrax' h14 h15 rfl hkept hres hm hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1'
        hroom1.2)
      simp only [IAt, pbY, edGc, edXR, edXO, RdRO, RdCellsRO, edSaved, Gcells, G4.P6.pbSig, hrax', hrbp, hrbx]
      rw [hdr_open _ _ hlen2]
      simp only [lo32, hi32]
      try simp only [memRegion_zero]
      xent

end ConLecheX86.F2.Prove.F11.Dgen.REd
