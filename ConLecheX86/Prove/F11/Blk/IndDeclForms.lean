import ConLecheX86.Prove.F11.RoomLend
import ConLecheX86.Prove.F11.TierLendW
import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.Prove.F11.Blk.ArmBridge
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.Drv.IndGlueFresh202
import ConLecheX86.Prove.F11.Iota.Contracts
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.G4T.NCallees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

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

/-! ## The call rule of a room-base callee with lending -/

/-! ## The glue between the callees -/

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
    st.WF → G2.ShapeLive st p → Drv.DeclAgree p →
    (∀ rc ∈ p.recs, G2.CVLiveN st rc.cvR) →
    (∀ rc ∈ p.recs, RcLive st rc) →
    (∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, IsNameN st rl.ctor) →
    @blockConstants RState T.I p c0 = .ok (cs, c1) →
      (∀ c ∈ cs, CInfoLive st c) ∧
        (∀ c ∈ cs, ∀ rl ∈ recRules c, IsNameN st rl.ctor) ∧
        ∀ c ∈ cs, RhsLive st c

/-! ## The arm's hypotheses as one bundle -/

structure IndOut (W : KView) (Kn : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK Kn I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x))
    (A : ConLecheX86.Prove.F9.Arms.ArmsI)
    (QV : Drv.TablesView) (BK : Drv.BlockRel) (FA : Drv.FlagsView) (PS : Drv.PassShapeB)
    (CR : (Drv.tierE W Kn I hI hN).V.Env → BitVec 64 → CInfoH → Prop)
    (CV : Iota.CrecV (Drv.tierE W Kn I hI hN)) : Type where
  /-- the bridge from the arms' view to the tier the callees are stated at -/
  br : ArmBridge A (Drv.tierE W Kn I hI hN) (Drv.envLinkE W)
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
  po : (ConLecheX86.Prove.F11.Iota.ParamsOkI.paramsOkIC32 (Drv.tierE W Kn I hI hN) n1).Meets 0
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
  /-- M4a's `CoreSpec.with_store` -/
  ws : ∀ (c : A.C.CS), A.C.withStore c (A.C.store c) = c
  /-- the install's overlay segment is the block's constants -/
  ovl : ∀ (fe : EnvV) (cs : List CInfoH) (im im' : KImg (Drv.tierE W Kn I hI hN).V)
    (σ σ' : RState) (j0 : Nat),
    KRep (Drv.tierE W Kn I hI hN).V fe im σ →
    KRep (Drv.tierE W Kn I hI hN).V (EnvV.pushAll cs fe) im' σ' →
    fe.ovl.length = j0 → CV.ovl im'.env j0 cs
  fresh : Drv.FreshPremise (Drv.tierE W Kn I hI hN)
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
    A.toIface.Live x.σ x.g x.r →
    A.toIface.Inv x.σ x.g →
    RbLive (br.toR x.σ.core).store
      ⟨x.S, ⟨x.d.bb, x.d.bw, x.d.top⟩, (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, b, nP, br.toR x.σ.core⟩

end ConLecheX86.Prove.F11.Blk
