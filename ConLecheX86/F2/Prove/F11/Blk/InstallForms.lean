import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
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
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.F11.Blk.InstallForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2

/-! ## The descriptor list DL that `ib_install` makes -/

/-! ## `ib_install(rdi p0, rsi Q) → rax DL` -/

variable [XHost] (T : TierI)

def installIC (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) :
    Contract (IArgs T ConLecheX86.Prove.F11.Blk.InA) :=
  { ibC T (ConLecheX86.Prove.F11.Blk.inSig FA nd) (fun x _ => do
        let cs ← @blockConstantsF2 RState T.I x.p
        @bumpLGenN RState T.I cs.length
        pure cs) with
    post := fun a t s => ∃∗ v : List CInfoH, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
      ∃∗ fvs : List RecRuleFireH,
      ⌜(((do
            let cs ← @blockConstantsF2 RState T.I a.a.p
            @bumpLGenN RState T.I cs.length
            pure cs) : AM RState (List CInfoH)) a.σ = .ok (v, σ') ∧ (ConLecheX86.Prove.F11.Blk.inSig FA nd).res v σ' s ∧
          KRep T.V ((ConLecheX86.Prove.F11.Blk.inSig FA nd).view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
          KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
          IbRoomOK a.rb rt' a.rl) ∧
        (∃ recs : List (BitVec 64), recs.length = v.length ∧
          ∀ j (h1 : j < recs.length) (h2 : j < v.length), CR x'.env recs[j] v[j]) ∧
        ∀ fv ∈ fvs, ConLecheX86.Prove.F7.FireLive σ'.store fv⌝ ∗
      (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ (ConLecheX86.Prove.F11.Blk.inSig FA nd).xcells a.a ∗
        ConLecheX86.Prove.F11.Blk.inOutF a.a v fvs s a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

structure InstBridge (W : ConLecheX86.F2.Prove.F7.KView) where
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
  inst : ∀ (wk : Wk) (E : EnvT) (L : List CInfoH) (Q : List ProjTableH) (σ : RState) (img : StoreImg2)
    (tv : W.T.Img) (hs : List (BitVec 32)) (k : W.Kept) (ews : List (BitVec 64)) (offs : List Nat)
    (lr : BitVec 64) (e' : ConLecheX86.Prove.Env.EnvImg),
    W.T.ok σ.store img tv → W.hOK (EnvV.ofT E wk) σ.store hs → W.keptOK (EnvV.ofT E wk) img k σ →
    NamesOK σ.store (EnvV.ofT E wk) →
    (∀ o ∈ offs, ∃ vn, σ.store.node? (ConLecheX86.Prove.Env.Block.nameAt ews o) = some (.n vn)) →
    (∀ h k, σ.store.declOf h = k + 1 → k < E.consts.size) →
    σ.store.WF2 →
    ConLecheX86.Prove.Env.Block.Fresh σ.store L →
    (∀ c ∈ L, (σ.store.decCI c).isSome = true) →
    (∀ t ∈ Q, (σ.store.decPT t).isSome = true) →
    StoreImgOK2 (ConLecheX86.Prove.Env.Block.instAll wk L (σ.store, E)).1
      { img with us := ConLecheX86.F2.Prove.Env.Block.nwFold ews img.us offs } →
    F2.Prove.Env.EnvRep (ConLecheX86.Prove.Env.Block.instAll wk L (σ.store, E)).1
      (EnvV.ofT (ConLecheX86.Prove.Env.Block.envAfter wk σ.store E L Q) wk)
      { img with us := ConLecheX86.F2.Prove.Env.Block.nwFold ews img.us offs } e' →
    ConLecheX86.Prove.Env.Block.LitView (ConLecheX86.Prove.Env.Block.instAll wk L (σ.store, E)).1 lr →
    let st' := (ConLecheX86.Prove.Env.Block.instAll wk L (σ.store, E)).1
    let img' := { img with us := ConLecheX86.F2.Prove.Env.Block.nwFold ews img.us offs }
    let fe' := EnvV.ofT (ConLecheX86.Prove.Env.Block.envAfter wk σ.store E L Q) wk
    W.T.ok st' img' tv ∧ W.hOK fe' st' hs ∧ W.keptOK fe' img' (upd k lr) { σ with store := st' }

def ipFireOut (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (a : IArgs (envTier W K I hI hN) ConLecheX86.Prove.F11.Blk.IpA) (x' : KImg (envTier W K I hI hN).V) : Prop :=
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
def installPrefixIC (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd : Nat) :
    Contract (IArgs (envTier W K I hI hN) ConLecheX86.Prove.F11.Blk.IpA) :=
  { ibWC (envTier W K I hI hN) (ConLecheX86.Prove.F11.Blk.ipSig nd) (fun _ => emp)
      (ConLecheX86.Prove.F11.Blk.ipStep (envTier W K I hI hN).I)
      (fun a => a.fe = EnvV.pushAll a.a.cs (EnvV.ofT a.a.E a.a.wk) ∧
        ConLecheX86.Prove.Env.Block.Fresh a.σ.store a.a.cs ∧
        (a.x.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32) with
    post := fun a t s => ∃∗ v : EnvT, ∃∗ σ' : RState, ∃∗ x' : KImg (envTier W K I hI hN).V, ∃∗ φ' : Nat,
      ∃∗ rt' : BitVec 64,
      ⌜ConLecheX86.Prove.F11.Blk.ipStep (envTier W K I hI hN).I a.a a.fe a.σ = .ok (v, σ') ∧ (ConLecheX86.Prove.F11.Blk.ipSig nd).res v σ' s ∧
        KRep (envTier W K I hI hN).V ((ConLecheX86.Prove.F11.Blk.ipSig nd).view a.a a.fe v) x' σ' ∧ IGeom (envTier W K I hI hN) a.x x' ∧
        KAcc (envTier W K I hI hN).V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
        IbRoomOK a.rb rt' a.rl ∧ ipFireOut W K I hI hN a x'⌝ ∗
      (KCells (envTier W K I hI hN).V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
        (ConLecheX86.Prove.F11.Blk.ipSig nd).xcells a.a ∗ (ConLecheX86.Prove.F11.Blk.ipSig nd).out a.a v s a.rt rt' ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

end ConLecheX86.F2.Prove.F11.Blk
