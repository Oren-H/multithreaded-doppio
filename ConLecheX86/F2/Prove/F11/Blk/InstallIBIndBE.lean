import ConLecheX86.F2.Prove.F11.Blk.InstallIBCtorB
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
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.Prove.F11.Blk.InstallIBCtorB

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

/-! ## The ghost after one former -/

/-- **The mid state after former `i`**: `σ1` is `blockCapsAt`'s state (`ib_crec_make` and `ovl_push` make no
model step), `x'`, `φ'` the image and the fuel `ovl_push` hands back, `CC` the constant pushed, `NW` the
descriptor's eight words, `aw` and `cw` the two lists `ib_caps_at` made at the room's top `midRt T dl g` (in that
order, `capsOut`). -/
def indNext (T : TierI) (dl : BitVec 64) (g : Mid T) (σ1 : RState) (x' : KImg T.V) (φ' : Nat) (CC : CInfoH)
    (NW aw cw : List (BitVec 64)) : Mid T :=
  ⟨σ1, x', φ', g.cs ++ [CC], g.tbs,
    g.dws.take (1 + 8 * g.cs.length) ++ NW ++ g.dws.drop (9 + 8 * g.cs.length),
    g.rws ++ aw ++ cw,
    g.wrs ++ [(midRt T dl g, aw)] ++ [(midRt T dl g + BitVec.ofNat 64 (8 * aw.length), cw)]⟩

/-- **The memory the three calls leave behind**, relative to the cut's `rsp` (`sp`): `MidMem` of the incoming
ghost `g`, with the image, fuel and room top after `ovl_push`, the descriptor `i` written (`NW` at
`dl + 8 + 64 i`, the DL words before and after it as their own runs) and the two new lists at the old room top. -/
def indAfterMem (T : TierI) (a : IArgs T InA) (F : SepProp) (ra : Int64) (t : MachineData) (sp : BitVec 64)
    (sl : List (BitVec 64)) (dl : BitVec 64) (g : Mid T) (i : Nat) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (NW aw cw : List (BitVec 64)) : SepProp :=
  ConLecheX86.Prove.F11.Blk.IIns.Saved ra t sp ∗ (sp ↦₆₄* sl) ∗ memRegion (sp - 8#64) 8 ∗
    (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
      (ROCells a.a.R ∗ a.a.b.cells ∗ (a.a.q ↦₆₄* a.a.qws)) ∗
      (((dl ↦₆₄* g.dws.take (1 + 8 * i)) ∗ ((dl + BitVec.ofNat 64 (8 + 64 * i)) ↦₆₄* NW) ∗
          ((dl + BitVec.ofNat 64 (72 + 64 * i)) ↦₆₄* g.dws.drop (9 + 8 * i))) ∗
        ((dl + BitVec.ofNat 64 (8 * g.dws.length)) ↦₆₄* g.rws) ∗ (midRt T dl g ↦₆₄* aw) ∗
        ((midRt T dl g + BitVec.ofNat 64 (8 * aw.length)) ↦₆₄* cw)) ∗
      memRegion a.lo ((sp - 8#64).toNat - a.lo.toNat) ∗ F)

/-! ## Small facts -/

private theorem ibe_ofs (o : BitVec 64) (c d : Nat) :
    o + BitVec.ofNat 64 c + BitVec.ofNat 64 d = o + BitVec.ofNat 64 (c + d) := ConLecheX86.Prove.F11.Blk.IIns.wr_ofs_add o c d

/-- The room's top after the iteration is the top the calls hand back. -/
theorem indNext_midRt {T : TierI} {dl : BitVec 64} {g : Mid T} {σ1 : RState} {x' : KImg T.V} {φ' : Nat}
    {CC : CInfoH} {NW aw cw : List (BitVec 64)} {rt' : BitVec 64}
    (hn8 : NW.length = 8) (hlen9 : 9 + 8 * g.cs.length ≤ g.dws.length)
    (hmrt : (midRt T dl g).toNat = dl.toNat + 8 * g.dws.length + 8 * g.rws.length)
    (hrt : rt'.toNat = (midRt T dl g).toNat + 8 * aw.length + 8 * cw.length) :
    midRt T dl (indNext T dl g σ1 x' φ' CC NW aw cw) = rt' := by
  have hdl := ConLecheX86.Prove.F11.Blk.IIns.splice_length g.dws NW g.cs.length hn8 hlen9
  apply BitVec.eq_of_toNat_eq
  have hlt := rt'.isLt
  show (dl + BitVec.ofNat 64 (8 * (g.dws.take (1 + 8 * g.cs.length) ++ NW ++
      g.dws.drop (9 + 8 * g.cs.length)).length + 8 * (g.rws ++ aw ++ cw).length)).toNat = _
  rw [hdl, List.length_append, List.length_append, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8 * g.dws.length + 8 * (g.rws.length + aw.length + cw.length) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show dl.toNat + (8 * g.dws.length + 8 * (g.rws.length + aw.length + cw.length)) < 2 ^ 64 by
      omega)]
  omega

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

/-! ## `MidOK` of the next ghost -/

/-- **`MidOK` after one former.** From the incoming cut's `MidOK` and the three calls' posts: the view after
`ovl_push` (`hrep`), the image's growth and access facts, `blockCapsAt`'s store extension, the fuel, the room top
`ib_caps_at` hands back (`hrt`, `capsOut`'s pure fact; `ib_crec_make` and `ovl_push` keep it) with the room's
invariant there, and the new descriptor in `DescAtE` form over the next ghost's word record (`midWR`, which holds
the two new lists' entries and the caller's table record). -/
theorem indBE_ok {a : IArgs (envTier W K I hI hN) InA} {dl : BitVec 64} {g : Mid (envTier W K I hI hN)} {i : Nat}
    (hok : MidOK (envTier W K I hI hN) a CR0 dl g) (hik : i < a.a.p.k) (hcsl : g.cs.length = i)
    {CC : CInfoH} {σ1 : RState} {x' : KImg (envTier W K I hI hN).V} {φ' : Nat} {NW aw cw : List (BitVec 64)}
    {rt' : BitVec 64} (hn8 : NW.length = 8)
    (hrep : KRep (envTier W K I hI hN).V ((EnvV.pushAll g.cs a.fe).push CC) x' σ1)
    (hgeo : IGeom (envTier W K I hI hN) g.x x') (hka : KAcc (envTier W K I hI hN).V a.S a.B x')
    (hext1 : g.σ.store.Ext σ1.store) (hφ : φ' ≤ g.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ1.store g.x.img x'.img)
    (hrt : rt'.toNat = (midRt (envTier W K I hI hN) dl g).toNat + 8 * aw.length + 8 * cw.length)
    (hroom : IbRoomOK a.rb rt' a.rl)
    (hnew : DescAtE a.a.b a.a.R (midWR (envTier W K I hI hN) a dl
      (indNext (envTier W K I hI hN) dl g σ1 x' φ' CC NW aw cw)) NW (g.tbs.getD i none) CC)
    (hfeP : ∀ (W : WR) (dw : List (BitVec 64)), FireE a.a.b a.a.R W dw .plain CC) :
    MidOK (envTier W K I hI hN) a CR0 dl (indNext (envTier W K I hI hN) dl g σ1 x' φ' CC NW aw cw) := by
  obtain ⟨hd0, hd1, htl, hts, hTQ, hcsle, hrep0, hgeo0, hka0, hext, hφ0, hext_pk, hdlrt, hmrt, hrtle, hroom0, hrecs,
    hwr, hdesc, hfire⟩ := hok
  have hkm : a.a.p.k = a.a.p.members.length := rfl
  have hlen9 : 9 + 8 * g.cs.length ≤ g.dws.length := by rw [hd0]; omega
  have hmid := indNext_midRt (σ1 := σ1) (x' := x') (φ' := φ') (CC := CC) hn8 hlen9 hmrt hrt
  have hdl := ConLecheX86.Prove.F11.Blk.IIns.splice_length g.dws NW g.cs.length hn8 hlen9
  generalize hG : indNext (envTier W K I hI hN) dl g σ1 x' φ' CC NW aw cw = G at hmid hnew ⊢
  have hGσ : G.σ = σ1 := by rw [← hG]; rfl
  have hGx : G.x = x' := by rw [← hG]; rfl
  have hGφ : G.φ = φ' := by rw [← hG]; rfl
  have hGcs : G.cs = g.cs ++ [CC] := by rw [← hG]; rfl
  have hGtbs : G.tbs = g.tbs := by rw [← hG]; rfl
  have hGdws : G.dws = g.dws.take (1 + 8 * g.cs.length) ++ NW ++ g.dws.drop (9 + 8 * g.cs.length) := by
    rw [← hG]; rfl
  have hGrws : G.rws = g.rws ++ aw ++ cw := by rw [← hG]; rfl
  have hGwrs : G.wrs = g.wrs ++ [(midRt (envTier W K I hI hN) dl g, aw)] ++
      [(midRt (envTier W K I hI hN) dl g + BitVec.ofNat 64 (8 * aw.length), cw)] := by rw [← hG]; rfl
  have hGdl : G.dws.length = g.dws.length := by rw [hGdws]; exact hdl
  have hGrl : G.rws.length = g.rws.length + aw.length + cw.length := by
    rw [hGrws, List.length_append, List.length_append]
  have hW : ∀ e ∈ midWR (envTier W K I hI hN) a dl g, e ∈ midWR (envTier W K I hI hN) a dl G := by
    intro e he
    unfold midWR at he ⊢
    rw [hGwrs]
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he
    · exact Or.inl (Or.inl (Or.inl he))
    · exact Or.inr he
  have hti : g.cs.length < g.tbs.length := by rw [htl]; omega
  have hnew' : DescAtE a.a.b a.a.R (midWR (envTier W K I hI hN) a dl G) NW
      ((ConLecheX86.Prove.F11.Blk.IIns.dlTbs g.tbs (g.cs.length + 1))[g.cs.length]'(by simp)) CC := by
    rw [ConLecheX86.Prove.F11.Blk.IIns.dlTbs_getElem g.tbs (g.cs.length + 1) g.cs.length (by omega) hti, ← ConLecheX86.Prove.F11.Blk.IIns.getD_eq _ _ hti none, hcsl]
    exact hnew
  have hwr' : WRLay (dl + BitVec.ofNat 64 (8 * g.dws.length)) G.wrs G.rws := by
    rw [hGwrs, hGrws]
    have h1 := ConLecheX86.Prove.F11.Blk.IIns.WRLay_append (new := aw) hwr
    have e1 : dl + BitVec.ofNat 64 (8 * g.dws.length) + BitVec.ofNat 64 (8 * g.rws.length)
        = midRt (envTier W K I hI hN) dl g := by
      unfold midRt; rw [ibe_ofs]
    rw [e1] at h1
    have h2 := ConLecheX86.Prove.F11.Blk.IIns.WRLay_append (new := cw) h1
    have e2 : dl + BitVec.ofNat 64 (8 * g.dws.length) + BitVec.ofNat 64 (8 * (g.rws ++ aw).length)
        = midRt (envTier W K I hI hN) dl g + BitVec.ofNat 64 (8 * aw.length) := by
      unfold midRt
      rw [ibe_ofs, ibe_ofs, List.length_append]
      congr 2
      omega
    rw [e2] at h2
    exact h2
  refine ⟨by rw [hGdl]; exact hd0, by rw [hGdws, ConLecheX86.Prove.F11.Blk.IIns.cgb_splice_getD0 _ _ _ hn8 hlen9]; exact hd1,
    by rw [hGtbs]; exact htl, by rw [hGtbs]; exact hts, by rw [hGtbs]; exact hTQ,
    by rw [hGcs, List.length_append, List.length_singleton]; omega,
    by rw [hGcs, hGx, hGσ, ConLecheX86.Prove.F11.Blk.IIns.pushAll_snoc]; exact hrep,
    by rw [hGx]; exact ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo0 hgeo,
    by rw [hGx]; exact hka, by rw [hGσ]; exact ConLecheX86.Model.Store.Ext.trans hext hext1,
    by rw [hGφ]; exact Nat.le_trans hφ hφ0,
    by rw [hGσ, hGx]; exact ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, hdlrt,
    by rw [hmid, hrt, hmrt, hGdl, hGrl]; omega,
    by rw [hmid, hrt]; omega,
    by rw [hmid]; exact hroom,
    ?_, by rw [hGdl]; exact hwr', ?_, ?_⟩
  · rw [hGcs, hGx]
    refine cgb_recs_of_rep (fe := a.fe) (σ := σ1) ?_
    rw [ConLecheX86.Prove.F11.Blk.IIns.pushAll_snoc]; exact hrep
  · rw [hGcs, hGtbs, hGdws]
    exact ConLecheX86.Prove.F11.Blk.IIns.desc_step (W := midWR (envTier W K I hI hN) a dl g) hW hn8 hlen9 hdesc hnew'
  ·
    exact MidFire.step (fv := .plain) hfire hGcs hGdws hn8 hlen9 hW (by rw [hGσ]; exact hext1) (hfeP _ _)
      trivial

/-! ## The three obligations of the `xcut` -/

/-- **The cut's `pre` at the back edge.** `s'` is the state at `jmp ib_install__ind`: its registers are the
incoming cut's (`MidRegs`, `rbp`), but `r12` and `r13` are one descriptor and one member further
(`addq $64, %r12; incq %r13`; `r12`, `r13` name the incoming values). The model goes one `blockCapsAt` step
further (`hCA`, `formersTake_succ`). -/
theorem indBE_pre {FA : RO → BitVec 64 → BlockShape → Prop} {nd : Nat}
    {a : IArgs (envTier W K I hI hN) InA} {F : SepProp} {ra : Int64} {t : MachineData}
    {dl : BitVec 64} {isRec : Bool} {i : Nat} {g : Mid (envTier W K I hI hN)}
    (hok : MidOK (envTier W K I hI hN) a CR0 dl g) (hbnd : MidBnd (envTier W K I hI hN) a)
    (hik : i < a.a.p.k) (hcsl : g.cs.length = i)
    {σ0 σf : RState} (hIR : @blockIsRec RState (envTier W K I hI hN).I a.a.p a.σ = .ok (isRec, σ0))
    (hFT : @ConLecheX86.Prove.F11.Blk.IIns.formersTake RState (envTier W K I hI hN).I a.a.p isRec i σ0 = .ok (g.cs, σf))
    (hσf : g.σ = Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I) g.cs.length σf)
    {caps : IndCapsH} {σ1 : RState}
    (hCA : @blockCapsAt RState (envTier W K I hI hN).I a.a.p i isRec σf = .ok (caps, σf))
    (hσ1 : σ1 = @IndCtx.bumpGen RState (envTier W K I hI hN).I g.σ)
    {x' : KImg (envTier W K I hI hN).V} {φ' : Nat} {NW aw cw : List (BitVec 64)} {rt' : BitVec 64}
    (hn8 : NW.length = 8)
    (hrep : KRep (envTier W K I hI hN).V
      ((EnvV.pushAll g.cs a.fe).push (.indInfo ((ConLecheX86.Prove.F11.Blk.IIns.fmList a.a.p).getD i default).1 caps)) x' σ1)
    (hgeo : IGeom (envTier W K I hI hN) g.x x') (hka : KAcc (envTier W K I hI hN).V a.S a.B x')
    (hext1 : g.σ.store.Ext σ1.store) (hφ : φ' ≤ g.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ1.store g.x.img x'.img)
    (hrt : rt'.toNat = (midRt (envTier W K I hI hN) dl g).toNat + 8 * aw.length + 8 * cw.length)
    (hroom : IbRoomOK a.rb rt' a.rl)
    (hnew : DescAtE a.a.b a.a.R (midWR (envTier W K I hI hN) a dl
      (indNext (envTier W K I hI hN) dl g σ1 x' φ' (.indInfo ((ConLecheX86.Prove.F11.Blk.IIns.fmList a.a.p).getD i default).1 caps) NW aw cw))
      NW (g.tbs.getD i none) (.indInfo ((ConLecheX86.Prove.F11.Blk.IIns.fmList a.a.p).getD i default).1 caps))
    {s' : MachineData} (hregs : MidRegs (envTier W K I hI hN) a CR0 FA nd t s')
    (hrbp : s'.regs.rbp.toBitVec = a.a.q)
    {r12 r13 : BitVec 64} (hr13 : r13.toNat = i) (hr12 : r12 = dl + BitVec.ofNat 64 (8 + 64 * i))
    (hr13' : s'.regs.r13.toBitVec = r13 + 1#64) (hr12' : s'.regs.r12.toBitVec = r12 + 64#64) :
    (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).pre
      (.ind dl isRec (i + 1)
        (indNext (envTier W K I hI hN) dl g σ1 x' φ' (.indInfo ((ConLecheX86.Prove.F11.Blk.IIns.fmList a.a.p).getD i default).1 caps) NW aw cw))
      s' := by
  have hkb : a.a.p.k ≤ ConLecheX86.Prove.F11.Blk.IIns.remSteps a.a.p.members := by
    simpa [BlockShape.k] using ConLecheX86.Prove.F11.Blk.IIns.length_le_remSteps a.a.p.members
  have hb : ConLecheX86.Prove.F11.Blk.IIns.remSteps a.a.p.members + a.a.p.recs.length < 2 ^ 40 := hbnd
  refine ⟨hregs, indBE_ok hok hik hcsl hn8 hrep hgeo hka hext1 hφ hext1_pk hrt hroom hnew (fun _ _ => trivial), hbnd,
    hrbp, ?_, ?_, by omega, ?_, ⟨σ0, σf, hIR, ?_, ?_⟩⟩
  · rw [hr13', BitVec.toNat_add, hr13]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [hr12', hr12, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ibe_ofs]
    congr 2
    all_goals omega
  · show (g.cs ++ _).length = i + 1
    rw [List.length_append, List.length_singleton, hcsl]
  · show @ConLecheX86.Prove.F11.Blk.IIns.formersTake RState (envTier W K I hI hN).I a.a.p isRec (i + 1) σ0 = .ok (g.cs ++ _, σf)
    rw [ConLecheX86.Prove.F11.Blk.IIns.formersTake_succ hik hFT hCA]
  · show (indNext (envTier W K I hI hN) dl g σ1 x' φ'
      (.indInfo ((ConLecheX86.Prove.F11.Blk.IIns.fmList a.a.p).getD i default).1 caps) NW aw cw).σ =
        Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I) (g.cs ++ _ : List CInfoH).length σf
    rw [List.length_append, List.length_singleton, hcsl, hσ1, hσf, hcsl]
    rfl

/-- **The cut's `mem` at the back edge**: the memory the three calls leave behind is the cut's `MidMem` at the
next ghost (any slot words `sl`; the cut's existentials take the incoming ones). -/
theorem indBE_mem {T : TierI} {a : IArgs T InA} {F : SepProp} {ra : Int64} {t : MachineData}
    {sp : BitVec 64} {sl : List (BitVec 64)} {dl : BitVec 64} {g : Mid T} {i : Nat}
    {σ1 : RState} {x' : KImg T.V} {φ' : Nat} {CC : CInfoH} {NW aw cw : List (BitVec 64)} {rt' : BitVec 64}
    (hcsl : g.cs.length = i) (hn8 : NW.length = 8) (hlen9 : 9 + 8 * g.cs.length ≤ g.dws.length)
    (hmrt : (midRt T dl g).toNat = dl.toNat + 8 * g.dws.length + 8 * g.rws.length)
    (hrt : rt'.toNat = (midRt T dl g).toNat + 8 * aw.length + 8 * cw.length) :
    indAfterMem T a F ra t sp sl dl g i x' φ' rt' NW aw cw ⊢
      MidMem T a F ra t sp sl dl (indNext T dl g σ1 x' φ' CC NW aw cw) := by
  have hmid := indNext_midRt (σ1 := σ1) (x' := x') (φ' := φ') (CC := CC) hn8 hlen9 hmrt hrt
  have hdl := ConLecheX86.Prove.F11.Blk.IIns.splice_length g.dws NW g.cs.length hn8 hlen9
  have htk : (g.dws.take (1 + 8 * g.cs.length)).length = 1 + 8 * g.cs.length := by
    rw [List.length_take]; omega
  unfold MidMem
  rw [hmid]
  show _ ⊢ _ ∗ _ ∗ _ ∗ (_ ∗ _ ∗ _ ∗ _ ∗
    ((dl ↦₆₄* (g.dws.take (1 + 8 * g.cs.length) ++ NW ++ g.dws.drop (9 + 8 * g.cs.length))) ∗
      ((dl + BitVec.ofNat 64 (8 * (g.dws.take (1 + 8 * g.cs.length) ++ NW ++
        g.dws.drop (9 + 8 * g.cs.length)).length)) ↦₆₄* (g.rws ++ aw ++ cw))) ∗ _ ∗ _)
  rw [hdl, ConLecheX86.Prove.F11.Blk.IIns.words64_append, ConLecheX86.Prove.F11.Blk.IIns.words64_append, ConLecheX86.Prove.F11.Blk.IIns.words64_append, ConLecheX86.Prove.F11.Blk.IIns.words64_append, htk, List.length_append, htk, hn8]
  have e1 : dl + BitVec.ofNat 64 (8 * (1 + 8 * g.cs.length)) = dl + BitVec.ofNat 64 (8 + 64 * i) := by
    rw [hcsl]; congr 2; omega
  have e2 : dl + BitVec.ofNat 64 (8 * (1 + 8 * g.cs.length + 8)) = dl + BitVec.ofNat 64 (72 + 64 * i) := by
    rw [hcsl]; congr 2; omega
  have e3 : dl + BitVec.ofNat 64 (8 * g.dws.length) + BitVec.ofNat 64 (8 * g.rws.length) = midRt T dl g := by
    unfold midRt; rw [ibe_ofs]
  have e4 : dl + BitVec.ofNat 64 (8 * g.dws.length) + BitVec.ofNat 64 (8 * (g.rws ++ aw).length)
      = midRt T dl g + BitVec.ofNat 64 (8 * aw.length) := by
    unfold midRt
    rw [ibe_ofs, ibe_ofs, List.length_append]
    congr 2
    omega
  rw [e1, e2, e3, e4, hcsl]
  unfold indAfterMem
  simp only [sepConj_assoc]
  exact SepProp.entails_refl _

/-- **The cut's `meas` at the back edge**. -/
theorem indBE_meas {T : TierI} {a : IArgs T InA} (hbnd : MidBnd T a) {i : Nat} (hik : i < a.a.p.k) :
    2 ^ 150 + (a.a.p.k - (i + 1)) < 2 ^ 150 + (a.a.p.k - i) :=
  meas_ind_ind T hbnd hik

/-- **The back edge as the exit `xrun` leaves at `jmp ib_install__ind`**: the three obligations of
`exit_cut` at the cut `.ind dl isRec (i + 1) (indNext ..)`, for a state `s` whose registers are the incoming
cut's with `r12` and `r13` one step further, and a memory assertion `M` every memory of which has the form
`indAfterMem` for some slot words. -/
theorem indBE_exit {FA : RO → BitVec 64 → BlockShape → Prop} {nd : Nat}
    {a : IArgs (envTier W K I hI hN) InA} {F : SepProp} {ra : Int64} {t : MachineData}
    {dl : BitVec 64} {isRec : Bool} {i : Nat} {g : Mid (envTier W K I hI hN)}
    (hok : MidOK (envTier W K I hI hN) a CR0 dl g) (hbnd : MidBnd (envTier W K I hI hN) a)
    (hik : i < a.a.p.k) (hcsl : g.cs.length = i)
    {σ0 σf : RState} (hIR : @blockIsRec RState (envTier W K I hI hN).I a.a.p a.σ = .ok (isRec, σ0))
    (hFT : @ConLecheX86.Prove.F11.Blk.IIns.formersTake RState (envTier W K I hI hN).I a.a.p isRec i σ0 = .ok (g.cs, σf))
    (hσf : g.σ = Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I) g.cs.length σf)
    {caps : IndCapsH} {σ1 : RState}
    (hCA : @blockCapsAt RState (envTier W K I hI hN).I a.a.p i isRec σf = .ok (caps, σf))
    (hσ1 : σ1 = @IndCtx.bumpGen RState (envTier W K I hI hN).I g.σ)
    {x' : KImg (envTier W K I hI hN).V} {φ' : Nat} {NW aw cw : List (BitVec 64)} {rt' : BitVec 64}
    (hn8 : NW.length = 8)
    (hrep : KRep (envTier W K I hI hN).V
      ((EnvV.pushAll g.cs a.fe).push (.indInfo ((ConLecheX86.Prove.F11.Blk.IIns.fmList a.a.p).getD i default).1 caps)) x' σ1)
    (hgeo : IGeom (envTier W K I hI hN) g.x x') (hka : KAcc (envTier W K I hI hN).V a.S a.B x')
    (hext1 : g.σ.store.Ext σ1.store) (hφ : φ' ≤ g.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ1.store g.x.img x'.img)
    (hrt : rt'.toNat = (midRt (envTier W K I hI hN) dl g).toNat + 8 * aw.length + 8 * cw.length)
    (hroom : IbRoomOK a.rb rt' a.rl)
    (hnew : DescAtE a.a.b a.a.R (midWR (envTier W K I hI hN) a dl
      (indNext (envTier W K I hI hN) dl g σ1 x' φ' (.indInfo ((ConLecheX86.Prove.F11.Blk.IIns.fmList a.a.p).getD i default).1 caps) NW aw cw))
      NW (g.tbs.getD i none) (.indInfo ((ConLecheX86.Prove.F11.Blk.IIns.fmList a.a.p).getD i default).1 caps))
    {post : MachineState → Prop} {s : MachineData} {M : DataMem → Prop}
    (hregs : MidRegs (envTier W K I hI hN) a CR0 FA nd t s)
    (hrbp : s.regs.rbp.toBitVec = a.a.q)
    {r12 r13 : BitVec 64} (hr13 : r13.toNat = i) (hr12 : r12 = dl + BitVec.ofNat 64 (8 + 64 * i))
    (hr13' : s.regs.r13.toBitVec = r13 + 1#64) (hr12' : s.regs.r12.toBitVec = r12 + 64#64)
    (hM : ∀ m, M m → ∃ c0 c1 c2 : BitVec 64, SepProp.Satisfies (indAfterMem (envTier W K I hI hN) a F ra t
      s.regs.rsp.toBitVec (ConLecheX86.Prove.F11.Blk.IIns.slotsInd isRec dl c0 c1 c2) dl g i x' φ' rt' NW aw cw) m) :
    ExitS (fun a' s' => Runs a' s'
        ((cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Tgt post (2 ^ 150 + (a.a.p.k - i))))
      (Kraken.Labels.label! "ib_install__ind") s M := by
  have hlen9 : 9 + 8 * g.cs.length ≤ g.dws.length := by
    obtain ⟨hd0, -⟩ := hok
    rw [hd0]; omega
  refine exit_cut (C := cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t)
    (.ind dl isRec (i + 1)
      (indNext (envTier W K I hI hN) dl g σ1 x' φ' (.indInfo ((ConLecheX86.Prove.F11.Blk.IIns.fmList a.a.p).getD i default).1 caps) NW aw cw))
    rfl (fun m hm => ⟨?_, ?_, ?_⟩)
  · exact indBE_pre (s' := { s with dmem := m }) hok hbnd hik hcsl hIR hFT hσf hCA hσ1 hn8 hrep hgeo hka
      hext1 hφ hext1_pk hrt hroom hnew hregs hrbp hr13 hr12 hr13' hr12'
  · obtain ⟨c0, c1, c2, hm'⟩ := hM m hm
    show SepProp.Satisfies (∃∗ c0 : BitVec 64, ∃∗ c1 : BitVec 64, ∃∗ c2 : BitVec 64,
      MidMem (envTier W K I hI hN) a F ra t s.regs.rsp.toBitVec (ConLecheX86.Prove.F11.Blk.IIns.slotsInd isRec dl c0 c1 c2) dl _) m
    refine SepProp.Satisfies.mono (X86WP.Heap.Entails.sepExists_right c0
      (X86WP.Heap.Entails.sepExists_right c1 (X86WP.Heap.Entails.sepExists_right c2
        (indBE_mem hcsl hn8 hlen9 hok.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrt)))) hm'
  · exact indBE_meas hbnd hik

end ConLecheX86.F2.Prove.F11.Blk.IIns
