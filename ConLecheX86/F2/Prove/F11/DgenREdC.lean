import ConLecheX86.F2.Prove.F11.DgenREdSeams
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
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

omit [XHost] in
/-- The G with its prefix: G0's facts and the prefix's handles live. -/
theorem glive_pre {st : Store} {g0 : ClassGen} (h : G4.P2.GLive st g0) {pre : List Handle}
    (hp : ∀ x ∈ pre, LiveE st x) : G4.P2.GLive st { g0 with pre := pre } :=
  ⟨h.params, h.formers, hp, h.cls, h.elim, h.ctors⟩

omit [XHost] in
theorem cvLiveN_ext {st st' : Store} (hx : st.Ext st') {cv : CValH} (h : G2.CVLiveN st cv) : G2.CVLiveN st' cv :=
  ⟨CVLive.ext hx h.1, Leaf.LiveNm.ext hx h.2.1, fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩

/-- The ghost of the call of `ib_class_rec_tys_ok`: the G at `A` with the words `gw` (its prefix `pre`), at the
state after the prefix (`σ4`, image `x1`, fuel `φ1`), the room's top `A + 64`. -/
def rtoY {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (pre : List Handle)
    (σ4 : RState) (x1 : KImg T.V) (φ1 : Nat) (A : BitVec 64) (gw : List (BitVec 64)) : IArgs T G4.P5.RtoA :=
  ⟨a.S, a.B, a.fe, x1, σ4, φ1, a.lo, a.lim, a.rb, A + 64#64, a.rl,
    ⟨A, gOf a.a g.ms2 g.ctors g.ftc g.elim pre, ⟨gw, a.a.rd, L.SA, L.RC, L.Ps⟩, a.a.p, a.a.pa, L.hdr, L.rs, L.b⟩⟩

/-- The read-only records `ib_class_rec_tys_ok` reads beside G: the SHAPE, the RS array, BLOCK, the RD, recCls and
params (all of `edXO` but `ROCells L.R`), with the read-only part of the records made. -/
def edXC {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (z : List (List (BitVec 64))) : SepProp :=
  ((a.a.pa ↦₆₄ᵣ* L.hdr) ∗ (shRecs L.hdr ↦₆₄ᵣ* L.rs) ∗ L.b.cells ∗
    RdRO a.a.rdA a.a.rd (nCls T a) L.SA L.RC L.Ps ∗ HsRO L.RC a.a.rd.recCls ∗ HsRO a.a.pL a.a.params) ∗ L.MR g z

theorem edXC_ro {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (z : List (List (BitVec 64))) (hg : EdG T a g) :
    ROPlain (edXC T L g z) :=
  ((ROPlain.pointsToWords64RO _ _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj ((roPlain_RdRO _ _ _ _ _ _).sepConj
      ((roPlain_HsRO _ _).sepConj (roPlain_HsRO _ _)))))).sepConj (L.mr_ro g z hg)

set_option maxHeartbeats 4000000 in
theorem stage_C {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) (z : List (List (BitVec 64))) (nd : Nds)
    (hrto : (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T a.a.mode nd.rto).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok"))
    (L : LawsEd T P a nd) (sp : BitVec 64) (I : EdInv T P a t g nd L sp) (Q : MachineData → Prop)
    (hD : StageD T P a R ra t g z nd L sp Q) : StageC T P a R ra t g z nd L sp Q := by
  intro st fw e32 pre σ4 x1 φ1 rt1 S
  have hsp := S.rsp
  have hbx := S.rbx
  have h12 := S.r12
  have h13 := S.r13
  have hax := S.rax
  have hroom2 := S.room
  have hg64 := S.g64
  have hpre4 := S.pre4
  have hr64 := S.r64
  have hfw9 := S.fw9
  have hfwl := S.fwl
  have hp32 := S.p32
  have hplen := S.plen
  have hG := I.edg
  have hrtle := I.rtle
  have hroomA := I.racc.2.2.2
  have hGw : WrOK rt1 64 := by
    refine hroomA.within ?_
    have := hroom2.le2
    rw [BitVec.toNat_sub]
    have := a.rt.isLt; have := rt1.isLt; omega
  have hGr : RdOK rt1 64 := RdOK.of_wr hGw
  have hGrV := hGr
  have hG0r : RdOK g.rt 64 := by
    refine RdOK.of_wr (hroomA.within ?_)
    have := hroom2.le2
    rw [BitVec.toNat_sub]
    have := a.rt.isLt; have := g.rt.isLt; omega
  have hpreRd : RdOK (g.rt + 64#64) (4 * pre.length) := by
    refine RdOK.of_wr (hroomA.within ?_)
    have := hroom2.le2
    rw [BitVec.toNat_sub]
    have := a.rt.isLt; have := g.rt.isLt; omega
  have hpl : pre.length < 2 ^ 32 := by have := L.npre32; omega
  have hx13 : BitVec.setWidth 32 (fw.getD 9 0#64) = BitVec.ofNat 32 pre.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hfw9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpl]
  have hfr := I.fr
  have hfw := I.fw
  have hrbx72 : RdOK a.a.pa 72 := by have := I.paok; rw [L.hdr_len] at this; exact this
  simp only [Code.IbGenRecCheck.b15, List.drop_succ_cons, List.drop_zero]
  simp only [memC, edGc, edXR, edXO, Gcells]
  rw [region64_split rt1]
  rw [← h12, ← hax, ← hsp]
  rw [← hsp] at hfr hfw
  rw [← hax] at hGw hGr
  rw [← h12] at hG0r
  rw [← hbx] at hrbx72
  xrun hk
  simp only [hx13, h13, h12, hax, hsp, hbx]
  xcallIL (rtoOut_noRO nd.rto) hrto with
    (rtoY T L g pre σ4 x1 φ1 rt1 (edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64)))
    ((edGc T L g rt1 e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64) ∗
        X86WP.Heap.pointsToWords32 (g.rt + 64#64) (pre.map (BitVec.ofNat 32))) ∗ L.MO g z)
    (((rt1 ↦₆₄ᵣ* edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64)) ∗
        pointsToWords32RO (g.rt + 64#64) (pre.map (BitVec.ofNat 32))) ∗ L.MV g z)
    (edXC T L g z) (frame := F)
  case hl =>
    exact Lends.sepConj (Lends.sepConj (lends_Gcells _ _ _ _ _ _ _ _ _ _ _) (lends_words32 _ _)) (L.mo_lends g z hG)
  case hx =>
    refine views_ent (L.m_views g z hG) ?_
    have hGOK : GOK (gOf a.a g.ms2 g.ctors g.ftc g.elim pre)
        (edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64)) := by
      refine ⟨rfl, ?_, ?_, ?_, ?_, L.nparams, hG.2.2.1.trans hG.2.1.symm, hG.2.2.2.trans hG.2.1.symm⟩
      · rw [edGw, gWords_lo0]; exact L.shnp
      · rw [edGw, gWords_hi0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt L.ncls32]; exact hG.2.1.symm
      · rw [edGw, gWords_lo6]; exact S.e32
      · rw [edGw, gWords_hi6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpl]; rfl
    refine entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right
      (hsRO_of_words _ pre hp32 hpreRd)))) ?_
    simp only [G4.P5.rtoSig, rtoY, GRO, GROw]
    rw [pure_sepConj_of_true ⟨hGOK, hGrV, rfl, L.fits, I.rdok, I.saok⟩]
    simp only [edGw, gWords, gParams, gMS, gFormers, gRD, gCtors, gPre, gOf, g0Of, List.getD_cons_succ,
      List.getD_cons_zero, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some]
    try rw [hG.2.1]
    xent
  case hdup => exact Lend.dup (edXC_ro T L g z hG)
  case hmem =>
    simp only [IAt, rtoY, edGc, edXC, Gcells, hsp]
    xent
  case h14 => show st.regs.r14.toBitVec = a.S; rw [S.r14]; exact I.hS
  case h15 => show st.regs.r15.toBitVec = a.B; rw [S.r15]; exact I.hB
  case hregs =>
    refine ⟨?_, ?_, L.hdr_len, L.shk, L.shnr, L.rscv, L.rstgt, L.rsmirp, L.c3, ?_, ?_, ?_, L.btop, ?_⟩
    · first
        | exact hax
        | rfl
        | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; first | exact hax | rfl)
    · first
        | exact hbx
        | rfl
        | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; first | exact hbx | rfl)
    · intro c hc
      show c < g.ms2.length
      rw [hG.2.1]; exact L.c1 c hc
    · exact glive_pre (I.glive.ext S.ext) S.plive
    · intro rc hrc
      exact cvLiveN_ext (ConLecheX86.Model.Store.Ext.trans I.ext S.ext) (L.recs_live rc hrc)
    ·
      intro c hc M hM
      obtain ⟨M0, hM0, hMe, -⟩ := (EdG.link T hG).cls (show g.ms2[c]? = some M from hM)
      have hn : M.nIdx = M0.nIdx := by have h := congrArg TargetMajor.nIdx hMe; exact h
      show pre.length + M.nIdx + 1 < 2 ^ 32
      rw [hplen, hn]
      exact L.nidx32 c hc M0 hM0
  case hrep => exact S.rep
  case htop =>
    show φ1 ≤ fuelTop
    have := S.φ; have := I.φle; have := I.φtop; omega
  case hlo => exact I.lolim
  case hneed =>
    show a.lo.toNat + (nd.rto + 144) + 8 ≤ st.regs.rsp.toBitVec.toNat
    rw [hsp]
    have := L.need_rto; have := I.need; have := I.tn; omega
  case hroom => exact S.room
  case hacc => exact S.acc
  case hracc =>
    show IbRoomAcc a.S (rt1 + 64#64) a.rl
    obtain ⟨h1, h2, h3, h4⟩ := I.racc
    refine ⟨h1, h2, h3, h4.within ?_⟩
    have := hroom2.le2
    rw [BitVec.toNat_sub]
    have := a.rt.isLt; have := rt1.isLt; omega
  case hxacc => exact ⟨I.paok, I.rsok, I.bok⟩
  case harea =>
    show StackArea a.lo (st.regs.rsp.toBitVec - 8#64)
    rw [hsp]; exact I.below
  case hal =>
    show st.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; exact I.al
  case hdf => first | exact S.df | rfl
  case hend =>
    intro ra' a' s'' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ S.kept ?_))
    · first | exact S.r14 | (rw [F7.callEntry_r14]; exact S.r14) | rw [F7.callEntry_r14]
    · first | exact S.r15 | (rw [F7.callEntry_r15]; exact S.r15) | rw [F7.callEntry_r15]
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' v σ5 x2 φ2 rt' hm hres hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom3
    dsimp only [rtoY] at hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom3
    simp only [IAt, G4.P5.rtoSig, rtoY, sepConj_sepExists, sepExists_sepConj]
    refine wpS_sepExists fun cw => ?_
    simp only [sepConj_assoc, sepConj_pure_left_comm]
    refine wpS_pure_front' fun ⟨hrax2, hcvg, hcw8⟩ => ?_
    refine wpS_mono_mem ?_ (hD _ (fw.set 9 rt1) e32 pre σ4 v σ5 cw x2 φ2 rt1 rt' ?_)
    · simp only [memD, edGc, edXR, edXO, edXC, Gcells, hsp]
      xent
    · exact {
        fwl := by rw [List.length_set]; exact hfwl
        fw9 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (show 9 < fw.length by omega), Option.getD_some]
        e32 := S.e32
        rsp := S.rsp
        rbx := S.rbx
        rax := hrax2
        r14 := S.r14
        r15 := S.r15
        df := rfl
        kept := S.kept
        pb := S.pb
        plen := S.plen
        p32 := S.p32
        rto := hm
        live := hres
        glive := (glive_pre (I.glive.ext S.ext) S.plive).ext hext2
        cvg := hcvg
        rep := hrep2
        geo := ConLecheX86.F2.Prove.F11.IGeom.trans T S.geo hgeo2
        acc := hacc2
        ext := ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans I.ext S.ext) hext2
        φ := by have := S.φ; have := I.φle; omega
        ext_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans
          (ConLecheX86.Model.Store.Ext.trans I.ext S.ext) hext2
          (ConLecheX86.F2.Prove.F7.KPadsKept.trans I.ext S.ext I.ext_pk S.ext_pk) hext2_pk
        g64 := S.g64
        pre4 := S.pre4
        r64 := S.r64
        cw8 := hcw8
        room := hroom3 }

end ConLecheX86.F2.Prove.F11.Dgen.REd
