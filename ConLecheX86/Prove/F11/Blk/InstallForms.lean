import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Prove.Env.InstallBlockV
import ConLecheX86Text.F11Inst1
import ConLecheX86.Prove.F11.Blk.CrecMakeForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

/-! ## The descriptor list DL that `ib_install` makes -/

/-- Descriptor `j` of the DL words `dws` (words `1 + 8j .. 8 + 8j`). -/
def dlDesc (dws : List (BitVec 64)) (j : Nat) : List (BitVec 64) := (dws.drop (1 + 8 * j)).take 8

def DLAt (b : Blk) (R : RO) (W : WR) (cs : List CInfoH) (tbs : List (Option ProjTableH))
    (fvs : List RecRuleFireH) (dws : List (BitVec 64)) : Prop :=
  dws.length = 1 + 8 * cs.length ∧ (dws.getD 0 0#64).toNat = cs.length ∧ tbs.length = cs.length ∧
    (∀ j (hj : j < cs.length) (hj' : j < tbs.length), DescAtE b R W (dlDesc dws j) tbs[j] cs[j]) ∧
    fvs.length = cs.length ∧
    ∀ j (hj : j < cs.length) (hj' : j < fvs.length), FireE b R W (dlDesc dws j) fvs[j] cs[j]

/-! ## `ib_install(rdi p0, rsi Q) → rax DL` -/

/-- The ghost of `ib_install(rdi p0, rsi Q)`: the SHAPE and the table record `Q`. -/
structure InA extends ShA where
  q : BitVec 64
  qws : List (BitVec 64)
  ts : List ProjTableH

def RsInst (b : Blk) (R : RO) (a : BitVec 64) (rc : RecShape) : Prop :=
  ∃ e, InRO R a e ∧ e.length = rsWords ∧
    RsIsK rc e ∧ (lo32 e 0).toNat = rc.cvR.name ∧ RsType rc e ∧
    ListIn b R [] (e.getD 3 0#64) rc.cvR.lps ∧
    RsNRules rc e ∧ (0 < rc.rules.length → RulesIn b R [] (rsRules e) rc.rules) ∧
    RsMI rc e ∧ RsRP rc e ∧ rc.mI < 2 ^ 32 ∧ rc.rP < 2 ^ 32

def InA.regs (FA : RO → BitVec 64 → BlockShape → Prop) (σ : RState) (x : InA) (t : MachineData) : Prop :=
  x.toShA.regs σ t ∧ t.regs.rsi.toBitVec = x.q ∧ Tbl.TQAt x.pa x.p x.ts x.q x.qws ∧ FA x.R x.pa x.p ∧
    ShapeAt x.R x.b x.pa x.p (fun hdr => ShNC x.p hdr ∧ ShNR x.p hdr ∧ ∀ j (hj : j < x.p.recs.length),
      Tbl.RsFire x.R (shRecs hdr + BitVec.ofNat 64 (48 * j)) x.p.recs[j] ∧
        RsInst x.b x.R (shRecs hdr + BitVec.ofNat 64 (48 * j)) x.p.recs[j]) ∧
    (∀ rc ∈ x.p.recs, CVLiveN σ.store rc.cvR) ∧ Drv.DeclAgree x.p ∧ x.b.top ≤ x.b.bw.length ∧
    (∀ rc ∈ x.p.recs, ∀ rl ∈ rc.rules, IsNameN σ.store rl.ctor) ∧
    (∀ ms ∈ x.p.members, ms.cvT.levelParams = x.p.lps) ∧
    ∀ rc ∈ x.p.recs, ∀ rl ∈ rc.rules, LiveE σ.store rl.rhs

/-- **The entries of a word record tile a run of words**: the entries of `W` start at `base` and sit
one after another in `ws`, which they cover exactly. A descriptor's list is found in `W` by its base AND its exact
length (`ListIn`, `LpsAt`), so the room's words are read as one entry per list made (the two counted lists of every
IND descriptor, `ib_caps_at`'s `aw` and `cw`; the FIRE records), not as one entry. -/
def WRLay : BitVec 64 → WR → List (BitVec 64) → Prop
  | _, [], ws => ws = []
  | base, (a, es) :: rest, ws => a = base ∧ ∃ tl, ws = es ++ tl ∧ WRLay (base + BitVec.ofNat 64 (8 * es.length)) rest tl

def inOut (x : InA) (cs : List CInfoH) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ dws : List (BitVec 64), ∃∗ rws : List (BitVec 64), ∃∗ W : WR,
    ⌜s.regs.rax.toBitVec = rt ∧
      (∃ tbs fvs, x.ts = tbs.filterMap id ∧ DLAt x.b x.R (W ++ [(x.q, x.qws)]) cs tbs fvs dws) ∧
      WRLay (rt + BitVec.ofNat 64 (8 * dws.length)) W rws ∧
      rt.toNat + 8 * dws.length + 8 * rws.length = rt'.toNat⌝ ∗
    ((rt ↦₆₄* dws) ∗ ((rt + BitVec.ofNat 64 (8 * dws.length)) ↦₆₄* rws))

def inOutF (x : InA) (cs : List CInfoH) (fvs : List RecRuleFireH) (s : MachineData) (rt rt' : BitVec 64) :
    SepProp :=
  ∃∗ dws : List (BitVec 64), ∃∗ rws : List (BitVec 64), ∃∗ W : WR,
    ⌜s.regs.rax.toBitVec = rt ∧
      (∃ tbs, x.ts = tbs.filterMap id ∧ DLAt x.b x.R (W ++ [(x.q, x.qws)]) cs tbs fvs dws) ∧
      WRLay (rt + BitVec.ofNat 64 (8 * dws.length)) W rws ∧
      rt.toNat + 8 * dws.length + 8 * rws.length = rt'.toNat⌝ ∗
    ((rt ↦₆₄* dws) ∗ ((rt + BitVec.ofNat 64 (8 * dws.length)) ↦₆₄* rws))

variable [XHost] (T : TierI)

def inSig (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : ISig InA (List CInfoH) where
  regs := InA.regs FA
  res _ _ _ := True
  xcells x := ROCells x.R ∗ x.b.cells ∗ (x.q ↦₆₄* x.qws)
  xacc x := ROAcc x.R ∧ x.b.acc ∧ RdOK x.q (8 * x.qws.length)
  out := inOut
  view _ fe cs := EnvV.pushAll cs fe
  need := nd

def installIC (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) :
    Contract (IArgs T InA) :=
  { ibC T (inSig FA nd) (fun x _ => do
        let cs ← @blockConstants RState T.I x.p
        @bumpLGenN RState T.I cs.length
        pure cs) with
    post := fun a t s => ∃∗ v : List CInfoH, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
      ∃∗ fvs : List RecRuleFireH,
      ⌜(((do
            let cs ← @blockConstants RState T.I a.a.p
            @bumpLGenN RState T.I cs.length
            pure cs) : AM RState (List CInfoH)) a.σ = .ok (v, σ') ∧ (inSig FA nd).res v σ' s ∧
          KRep T.V ((inSig FA nd).view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
          KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ a.rt.toNat ≤ rt'.toNat ∧
          IbRoomOK a.rb rt' a.rl) ∧
        (∃ recs : List (BitVec 64), recs.length = v.length ∧
          ∀ j (h1 : j < recs.length) (h2 : j < v.length), CR x'.env recs[j] v[j]) ∧
        ∀ fv ∈ fvs, ConLecheX86.Prove.F7.FireLive σ'.store fv⌝ ∗
      (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ (inSig FA nd).xcells a.a ∗
        inOutF a.a v fvs s a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

structure InstBridge (W : KView) where
  lit : W.Kept → BitVec 64
  rest : BitVec 64 → BitVec 64 → W.Kept → SepProp
  upd : W.Kept → BitVec 64 → W.Kept
  cells : ∀ S B k, W.keptCells S B k = ((S + 704#64) ↦₆₄ lit k) ∗ rest S B k
  rest_upd : ∀ S B k l, rest S B (upd k l) = rest S B k
  lit_upd : ∀ k l, lit (upd k l) = l
  geom_upd : ∀ k l, W.keptGeom k (upd k l)
  lit_ok : ∀ fe img k σ, W.keptOK fe img k σ → ConLecheX86.Prove.Env.Block.LitView σ.store (lit k)
  h_wk : ∀ fe st hs, W.hOK fe st hs → ConLecheX86.Prove.Env.Block.WkSlots hs fe.wk ∧
    ConLecheX86.Prove.Env.Block.WkLitNames st fe.wk ∧ 101 ≤ hs.length
  inst : ∀ (wk : Wk) (E : EnvT) (L : List CInfoH) (Q : List ProjTableH) (σ : RState) (img : StoreImg)
    (tv : W.T.Img) (hs : List (BitVec 32)) (k : W.Kept) (ews : List (BitVec 64)) (offs : List Nat)
    (lr : BitVec 64) (e' : ConLecheX86.Prove.Env.EnvImg),
    W.T.ok σ.store img tv → W.hOK (EnvV.ofT E wk) σ.store hs → W.keptOK (EnvV.ofT E wk) img k σ →
    NamesOK σ.store (EnvV.ofT E wk) →
    (∀ o ∈ offs, ∃ vn, σ.store.node? (ConLecheX86.Prove.Env.Block.nameAt ews o) = some (.n vn)) →
    (∀ h k, σ.store.declOf h = k + 1 → k < E.consts.size) →
    σ.store.WF →
    ConLecheX86.Prove.Env.Block.Fresh σ.store L →
    (∀ c ∈ L, (σ.store.decCI c).isSome = true) →
    (∀ t ∈ Q, (σ.store.decPT t).isSome = true) →
    StoreImgOK (ConLecheX86.Prove.Env.Block.instAll wk L (σ.store, E)).1
      { img with ws := ConLecheX86.Prove.Env.Block.nwFold ews img.ws offs } →
    ConLecheX86.Prove.Env.EnvRep (ConLecheX86.Prove.Env.Block.instAll wk L (σ.store, E)).1
      (EnvV.ofT (ConLecheX86.Prove.Env.Block.envAfter wk σ.store E L Q) wk)
      { img with ws := ConLecheX86.Prove.Env.Block.nwFold ews img.ws offs } e' →
    ConLecheX86.Prove.Env.Block.LitView (ConLecheX86.Prove.Env.Block.instAll wk L (σ.store, E)).1 lr →
    let st' := (ConLecheX86.Prove.Env.Block.instAll wk L (σ.store, E)).1
    let img' := { img with ws := ConLecheX86.Prove.Env.Block.nwFold ews img.ws offs }
    let fe' := EnvV.ofT (ConLecheX86.Prove.Env.Block.envAfter wk σ.store E L Q) wk
    W.T.ok st' img' tv ∧ W.hOK fe' st' hs ∧ W.keptOK fe' img' (upd k lr) { σ with store := st' }

/-- The ghost of `ib_install_prefix(rdi p0, rsi Q, rdx DL)`: the SHAPE, the DL record (`ib_install`'s answer, the
words `dws` at `dl`, the word record `W` its lists lie in), the block's constants `cs` and the descriptors' tables
`tbs`, the view's base table `E` and name words `wk` (the view at the call is `(ofT E wk).pushAll cs`). -/
structure IpA extends ShA where
  dl : BitVec 64
  dws : List (BitVec 64)
  W : WR
  cs : List CInfoH
  tbs : List (Option ProjTableH)
  fvs : List RecRuleFireH
  E : EnvT
  wk : Wk

def TabLive (st : Store) (tb : ProjTableH) : Prop :=
  IsNameN st tb.ctor ∧ ∀ b ∈ tb.bodies.toList, (st.decodeE b).isSome = true

def RhsLive (st : Store) (c : CInfoH) : Prop :=
  ∀ cv mI rP isK rules, c = .recInfo cv mI rP isK rules → ∀ rl ∈ rules, (st.decodeE rl.rhs).isSome = true

def IpA.regs (σ : RState) (x : IpA) (t : MachineData) : Prop :=
  t.regs.rdx.toBitVec = x.dl ∧ DLAt x.b x.R x.W x.cs x.tbs x.fvs x.dws ∧ x.b.top ≤ x.b.bw.length ∧
    (∀ c ∈ x.cs, CInfoLive σ.store c) ∧ (∀ tb ∈ x.tbs.filterMap id, TabLive σ.store tb) ∧
      (∀ c ∈ x.cs, RhsLive σ.store c) ∧
      ∀ fv ∈ x.fvs, ConLecheX86.Prove.F7.FireLive σ.store fv

/-- **The model of `ib_install_prefix`**: M4a's `installH` folded over the constants, then the tables appended, the tables those of the IND descriptors in order. The answer is the new table. -/
def ipModel (x : IpA) (_ : EnvV) : RM EnvT := fun σ =>
  .ok (ConLecheX86.Prove.Env.Block.envAfter x.wk σ.store x.E x.cs (x.tbs.filterMap id),
    { σ with store := (ConLecheX86.Prove.Env.Block.instAll x.wk x.cs (σ.store, x.E)).1 })

/-- **The model step of `ib_install_prefix`**: the routine's
`ovl_pop_to(0)` first (`ib_install_prefix.s:53-54`), which adds 1 to `S_OVL_GEN` exactly when it pops, i.e. when
the call view's overlay is not empty - the route's own count, one bind -
then `ipModel`, unchanged. -/
def ipStep (I : IndCtx RState) (x : IpA) (fe : EnvV) : RM EnvT := do
  @bumpLGenN RState I (if fe.ovl.isEmpty then 0 else 1)
  ipModel x fe

omit [XHost] in
/-- `ipStep`'s run is `ipModel`'s at the bumped state: the form a reader of the post states. -/
theorem ipStep_run (I : IndCtx RState) (x : IpA) (fe : EnvV) (σ : RState) :
    ipStep I x fe σ = ipModel x fe (Nat.repeat (@IndCtx.bumpGen RState I) (if fe.ovl.isEmpty then 0 else 1) σ) :=
  rfl

def ipSig (nd : Nat) : ISig IpA EnvT where
  regs := IpA.regs
  res _ _ _ := True
  xcells x := ROCells x.R ∗ x.b.cells ∗ (x.dl ↦₆₄* x.dws) ∗ WRCells x.W
  xacc x := ROAcc x.R ∧ x.b.acc ∧ RdOK x.dl (8 * x.dws.length) ∧ WRAcc x.W
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  view x _ E' := EnvV.ofT E' x.wk
  need := nd

def ipFireOut (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x))
    (a : IArgs (envTier W K I hI hN) IpA) (x' : KImg (envTier W K I hI hN).V) : Prop :=
  (x'.env : ConLecheX86.Prove.Env.EnvImg).off = (a.x.env : ConLecheX86.Prove.Env.EnvImg).off ++
      ConLecheX86.Prove.Env.Block.chainOffs (x'.env : ConLecheX86.Prove.Env.EnvImg).ews
        (a.x.env : ConLecheX86.Prove.Env.EnvImg).et a.a.cs.length ∧
    ∀ (i o : Nat), (ConLecheX86.Prove.Env.Block.chainOffs (x'.env : ConLecheX86.Prove.Env.EnvImg).ews
        (a.x.env : ConLecheX86.Prove.Env.EnvImg).et a.a.cs.length)[i]? = some o →
      ∀ (ws : List (BitVec 64)) (st' : Store),
        (∀ j, j < (x'.env : ConLecheX86.Prove.Env.EnvImg).et →
          ws.getD j 0 = (x'.env : ConLecheX86.Prove.Env.EnvImg).ews.getD j 0) →
        a.σ.store.top ≤ st'.top → (∀ x, (a.σ.store.node? x).isSome → (st'.node? x).isSome) →
        ConLecheX86.Prove.Env.Laid.FireDead ws st' o

/-- See `ipFireOut`'s doc above: the contract of `ib_install_prefix`. -/
def installPrefixIC (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)) (nd : Nat) :
    Contract (IArgs (envTier W K I hI hN) IpA) :=
  { ibWC (envTier W K I hI hN) (ipSig nd) (fun _ => emp)
      (ipStep (envTier W K I hI hN).I)
      (fun a => a.fe = EnvV.pushAll a.a.cs (EnvV.ofT a.a.E a.a.wk) ∧
        ConLecheX86.Prove.Env.Block.Fresh a.σ.store a.a.cs ∧
        (a.x.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32) with
    post := fun a t s => ∃∗ v : EnvT, ∃∗ σ' : RState, ∃∗ x' : KImg (envTier W K I hI hN).V, ∃∗ φ' : Nat,
      ∃∗ rt' : BitVec 64,
      ⌜ipStep (envTier W K I hI hN).I a.a a.fe a.σ = .ok (v, σ') ∧ (ipSig nd).res v σ' s ∧
        KRep (envTier W K I hI hN).V ((ipSig nd).view a.a a.fe v) x' σ' ∧ IGeom (envTier W K I hI hN) a.x x' ∧
        KAcc (envTier W K I hI hN).V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ a.rt.toNat ≤ rt'.toNat ∧
        IbRoomOK a.rb rt' a.rl ∧ ipFireOut W K I hI hN a x'⌝ ∗
      (KCells (envTier W K I hI hN).V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
        (ipSig nd).xcells a.a ∗ (ipSig nd).out a.a v s a.rt rt' ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

end ConLecheX86.Prove.F11.Blk
