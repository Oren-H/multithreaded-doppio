import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.TierLendW
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.Prove.F11.Blk.ArmBridge
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Prove.F11.Drv.IndGlueFresh202
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.G4T.NCallees
import ConLecheX86.Hand.F2.Prove.F11.Blk.ArmBridgeR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2

variable [XHost]

/-- `G2.CVLiveN` is kept by store growth. -/
theorem cvLiveN_ext {st st' : Store} {cv : CValH} (hx : st.Ext st') (h : CVLiveN st cv) :
    CVLiveN st' cv :=
  ⟨CVLive.ext hx h.1, Leaf.LiveNm.ext hx h.2.1, fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩

/-- **`RbLive` is kept by store growth**: a handle that decodes in `st` decodes in a store that only grew. -/
theorem RbLive.ext {st st' : Store} {x : RbA} (hx : st.Ext st') (h : RbLive st x) : RbLive st' x where
  cv c hc := cvLiveN_ext hx (h.cv c hc)
  rhs c hc ru hru := h.rhs c hc ru hru
  rhsLive c hc ru hru := LiveE.ext hx (h.rhsLive c hc ru hru)
  ctor c hc ru hru := Leaf.LiveNm.ext hx (h.ctor c hc ru hru)

/-- **`rbOut` owns no read-only chunk**: it is an existential over pure facts, four word lists and two regions. -/
theorem rbOut_noRO {T : TierI} (x : RbA) (v : Except Ind.CheckError Ind.BlockShape) (s : MachineData)
    (rt rt' : BitVec 64) : SepProp.NoRO (rbOut T x v s rt rt') := by
  refine SepProp.NoRO.sepExists fun p => SepProp.NoRO.sepExists fun hdr =>
    SepProp.NoRO.sepExists fun mw => SepProp.NoRO.sepExists fun cw =>
      SepProp.NoRO.sepExists fun rw => ?_
  repeat (first
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact SepProp.NoRO.memRegion _ _
    | refine SepProp.NoRO.sepConj (SepProp.NoRO.pure _) ?_
    | refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _) ?_
    | refine SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _) ?_)

/-! ## The call rule of a room-base callee with lending -/

/-- **THE SAME CALL RULE WITH THE ROOM-KEEPING `hout`**.  `NoRO (sig.out …)` is FALSE for `ib_check_block` and cannot be mended by a
change of the out (`CbOutNoRO` above says why), so the lending rule's one hypothesis is now that the callee's
out leaves read-only cells only INSIDE the room it was given -- `ROInside a.rt (a.rl.toNat - a.rt.toNat)`.  The
lent cells need no address fact at all: `ibWC_lendR` reads their disjointness from the room out of the caller's
own precondition, where the free room is owned beside `Own`.  This wrapper is `wpS_callICP` with that `hout`;
everything else, the room's entry facts `wargs` included, is unchanged. -/
theorem wpS_callICPR (T : TierI) {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {f : Int64} {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ}
    {wargs : IArgs T β → Prop}
    (hout : ∀ (a : IArgs T β) v s' rt', a.rt.toNat ≤ rt'.toNat → IbRoomOK a.rb rt' a.rl →
      ROInside a.rt (a.rl.toNat - a.rt.toNat) (sig.out a.a v s' a.rt rt'))
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ibWC T sig (fun _ => SepProp.emp) m wargs).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ X ⊢ sig.xcells y.a) (hdup : X ⊢ X ∗ X)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (Own ∗ X) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl) (hrb : wargs y)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      m y.a y.fe y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      KRep T.V (sig.view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' →
      y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt'
          ((Own ∗ X) ∗ sig.out y.a v (afterCall s s').noMem y.rt rt') s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine ConLecheX86.F2.Prove.F11.wpS_callIW_lendR T hout htgt hc y Own Lent X hl hx hdup ?_ h14 h15
    hregs hrep htop hlo hneed hroom hrb hacc hracc hxacc harea hal hdf hret hend
  simp only [SepProp.sepConj_emp]
  exact hmem

/-! ## The glue between the callees -/

/-- **What one callee's answer gives the next one's `regs`** (see the module doc: the view predicates are
parameters, so these steps cannot be proved here). `T` is the tier, the predicates are those of the three
contracts in the chain. -/
structure IndGlue (T : TierI) (QV : Drv.TablesView) (BK : Drv.BlockRel) (FA : Drv.FlagsView)
    (PS : Drv.PassShapeB) (CR : T.V.Env → BitVec 64 → CInfoH → Prop) : Prop where
  cb : ∀ (x : RbA) (σ : RState) (t : MachineData) (rt rt' : BitVec 64) (p : Ind.BlockShape)
      (hdr mw cw rw : List (BitVec 64)) (mode : ConLeche.CheckMode),
    RbLayout x rt rt' hdr mw cw rw → G2.ShapeIn (rbR x.b rt hdr mw cw rw) x.b rt p →
    Drv.ShapeIn (rbR x.b rt hdr mw cw rw) rt p hdr mw cw → RsTgt p rw →
    G2.ShapeLive σ.store p → Drv.ShapeLive σ.store p → (∀ rc ∈ p.recs, RcLive σ.store rc) →
    t.regs.rdi.toBitVec = rt →
    x.b.top ≤ x.b.bw.length → x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64 →
    (∃ lv, Dgen.GShape (rbR x.b rt hdr mw cw rw) x.b rt p lv x.block hdr mw cw rw ∧
      G4T.ParamLvlsAt σ.store p.lps lv) →
    Drv.ShNIdxRoom p → Drv.PassNames σ.store p →
    Drv.CbA.regs BK FA PS σ
      ⟨mode, x.block, rbR x.b rt hdr mw cw rw, x.b, rt, p, hdr, mw⟩ t
  /-- The tables' view owns no read-only chunk (it is a word record): the lending call rule's `hout` for
  `ib_check_block`. Discharged where `QV` is made concrete. -/
  qv_noRO : ∀ (pa qa r1 r2 : BitVec 64) (pp : Ind.BlockShape) (Q : List ProjTableH),
    SepProp.NoRO (QV pa pp qa Q r1 r2)
  qv_cells : ∀ (pa qa q1 q2 : BitVec 64) (p : Ind.BlockShape) (Q : List ProjTableH),
    QV pa p qa Q q1 q2 ⊢ (∃∗ qws : List (BitVec 64),
      ⌜Tbl.TQAt pa p Q qa qws ∧ q1 = qa ∧ qa.toNat + 8 * qws.length = q2.toNat⌝ ∗
        (qa ↦₆₄* qws))
  inst : ∀ (R : RO) (b : Blk) (σ : RState) (t : MachineData) (pa qa : BitVec 64) (p : Ind.BlockShape)
      (Q : List ProjTableH) (qws hdr mw cw rw : List (BitVec 64)) (mode : ConLeche.CheckMode)
      (lv : Handle) (block : List CInfoH),
    Dgen.GShape R b pa p lv block hdr mw cw rw →
    RsFields b p rw → RsTgt p rw →
    b.top ≤ b.bw.length →
    (∀ rc ∈ p.recs, G2.CVLiveN σ.store rc.cvR) →
    Tbl.TQAt pa p Q qa qws → G2.ShapeLive σ.store p →
    FA R pa p →
    (∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, IsNameN σ.store rl.ctor) →
    (∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) →
    (∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, LiveE σ.store rl.rhs) →
    t.regs.rdi.toBitVec = pa → t.regs.rsi.toBitVec = qa →
    InA.regs FA σ ⟨⟨mode, R, b, pa, p⟩, qa, qws, Q⟩ t
  csLive : ∀ (st : Store) (p : Ind.BlockShape) (cs : List CInfoH) (c0 c1 : RState),
    st.WF2 → G2.ShapeLive st p → Drv.DeclAgree p →
    (∀ rc ∈ p.recs, G2.CVLiveN st rc.cvR) →
    (∀ rc ∈ p.recs, RcLive st rc) →
    (∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, IsNameN st rl.ctor) →
    @blockConstantsF2 RState T.I p c0 = .ok (cs, c1) →
      (∀ c ∈ cs, CInfoLive st c) ∧
        (∀ c ∈ cs, ∀ rl ∈ recRules c, IsNameN st rl.ctor) ∧
        ∀ c ∈ cs, RhsLive st c

/-! ## The arm's hypotheses as one bundle -/

structure IndOut (W : ConLecheX86.F2.Prove.F7.KView) (Kn : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK Kn I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR)
    (QV : Drv.TablesView) (BK : Drv.BlockRel) (FA : Drv.FlagsView) (PS : Drv.PassShapeB)
    (CR : (Drv.tierE W Kn I hI hN).V.Env → BitVec 64 → CInfoH → Prop)
    (CV : Iota.CrecV (Drv.tierE W Kn I hI hN)) : Type where
  /-- the bridge from the arms' view to the tier the callees are stated at -/
  br : ArmBridgeR A (Drv.tierE W Kn I hI hN) (Drv.envLinkE W)
  /-- the glue between the callees' answers -/
  glue : IndGlue (Drv.tierE W Kn I hI hN) QV BK FA PS CR
  /-- the callees' stack needs -/
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  /-- each need fits in the 4096 bytes the arm is handed, beside its own 32-byte frame -/
  b1 : n1 + 32 ≤ 4096
  b2 : 80 + n2 + 32 ≤ 4096
  b3 : 64 + n3 + 32 ≤ 4096
  b4 : n4 + 32 ≤ 4096
  b5 : 64 + n5 + 32 ≤ 4096
  b6 : n6 + 32 ≤ 4096
  /-- `ib_params_ok` -/
  po : (ConLecheX86.F2.Prove.F11.Iota.ParamsOkI.paramsOkIC32 (Drv.tierE W Kn I hI hN) n1).Meets 0
    (Kraken.Labels.label! "ib_params_ok")
  /-- `ib_read_block` -/
  rb : (readBlockIC (Drv.tierE W Kn I hI hN) n2).Meets 0 (Kraken.Labels.label! "ib_read_block")
  /-- `ib_check_block` -/
  cb : (Drv.cbIC W Kn I hI hN QV BK FA PS n3).Meets 0 (Kraken.Labels.label! "ib_check_block")
  /-- `ib_install` -/
  inst : (installIC (Drv.tierE W Kn I hI hN) CR FA n4).Meets 0 (Kraken.Labels.label! "ib_install")
  /-- `ib_block_reads` -/
  brd : (Iota.blockReadsC (Drv.tierE W Kn I hI hN) CV n5).Meets 0
    (Kraken.Labels.label! "ib_block_reads")
  /-- `ib_install_prefix` -/
  ip : (installPrefixIC W Kn I hI hN n6).Meets 0 (Kraken.Labels.label! "ib_install_prefix")
  /-- M4a's `CoreSpec.store_with` -/
  sw : ∀ (c : A.C.CS) (st : Store), A.C.store (A.C.withStore c st) = st
  /-- M4a's `CoreSpec.with_with` -/
  ww : ∀ (c : A.C.CS) (a b : Store), A.C.withStore (A.C.withStore c a) b = A.C.withStore c b
  ws : ∀ (c : A.C.CS), A.C.withStore c (A.C.store c) = c
  /-- the install's overlay segment is the block's constants -/
  ovl : ∀ (fe : EnvV) (cs : List CInfoH) (im im' : KImg (Drv.tierE W Kn I hI hN).V)
    (σ σ' : RState) (j0 : Nat),
    KRep (Drv.tierE W Kn I hI hN).V fe im σ →
    KRep (Drv.tierE W Kn I hI hN).V (EnvV.pushAll cs fe) im' σ' →
    fe.ovl.length = j0 → CV.ovl im'.env j0 cs
  fresh : ConLecheX86.F2.Prove.F11.Drv.FreshPremise (Drv.tierE W Kn I hI hN)
  ews : ∀ (fe : EnvV) (im : KImg (Drv.tierE W Kn I hI hN).V) (σ : RState),
    KRep (Drv.tierE W Kn I hI hN).V fe im σ →
    (im.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32
  pal : ∀ (fe : EnvV) (im : KImg (Drv.tierE W Kn I hI hN).V) (σ : RState) (cc : BitVec 64)
    (cij c : CInfoH) (cs : List CInfoH) (rl : RecRuleH),
    KRep (Drv.tierE W Kn I hI hN).V fe im σ → (∀ c ∈ cs, G2.CInfoLive σ.store c) →
    (∀ c ∈ cs, ∃ n, fe.findV σ.store n = some c) →
    fe.findV σ.store rl.ctor = some cij →
    c ∈ cs → rl ∈ ConLecheX86.Prove.F11.Iota.recRules c → CV.crec im.env cc cij →
    ConLecheX86.Prove.F11.Iota.PALive σ.store cij rl
  rbl : ∀ (x : ConLecheX86.Prove.F9.Decl.KArgs A.toIface) (b : List CInfoH) (nP : Nat),
    x.r = .indDecl b nP →
    ConLecheX86.Prove.F9.Decl.DeclShape x.d →
    A.toIface.DeclAt x.d x.k x.r →
    A.toIface.Live x.σ x.r →
    A.toIface.Inv x.σ x.g →
    RbLive (br.toR x.σ.core).store
      ⟨x.S, ⟨x.d.bb, x.d.bw, x.d.top⟩, (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, b, nP, br.toR x.σ.core⟩

end ConLecheX86.F2.Prove.F11.Blk
