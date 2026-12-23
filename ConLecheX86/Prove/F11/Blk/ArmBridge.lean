import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M4b.Arm
import ConLecheX86.M4b.Route
import ConLecheX86.Prove.F11.FamForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9.Arms

namespace ConLecheX86.Prove.F11.Blk

/-- The table `E'` is `E` with constants and tables pushed (`installH`'s `pushConst`, `indArmH`'s `tables ++ Q`). -/
def EnvGrows (E E' : EnvT) : Prop :=
  (∃ cs : List CInfoH, E'.consts = E.consts ++ cs.toArray) ∧ ∃ ts : List ProjTableH, E'.tables = E.tables ++ ts.toArray

open ConLecheX86.Prove.Env (EnvImg EnvGeom) in
/-- **The ENV image grown** from `e` to `e'`: what the declaration level's layout growth asks of the ENV image, its five conjuncts verbatim: every area's place and
size (`EnvGeom`), the top not lower, ENV's words below the old top in place, the old offsets a prefix, the first
new record at the old top (`NewAtW`). -/
def EnvGrowImg (e e' : EnvImg) : Prop :=
  EnvGeom e e' ∧ e.et ≤ e'.et ∧ (∀ j, j < e.et → e'.ews.getD j 0#64 = e.ews.getD j 0#64) ∧
    e.off <+: e'.off ∧ (e'.off[e.off.length]?).getD e'.et = e.et

open ConLecheX86.Prove.Env (EnvImg) in
/-- **The new records' dead fire records**, from the ENV image `e` to `e'`, at the store `st'` after the step: `GrowsW`'s seventeenth conjunct at the two
ENV images, word for word. Every record past the old offsets is fire-dead at every word list agreeing with `e'`
below its top and at every store whose top is not lower than `st'`'s and which keeps `st'`'s nodes. The IND arm
gives it from the block's install. -/
def EnvFireNew (e e' : EnvImg) (st' : Store) : Prop :=
  ∀ (k o : Nat), e.off.length ≤ k → e'.off[k]? = some o →
    ∀ (ws : List (BitVec 64)) (st : Store), (∀ j, j < e'.et → ws.getD j 0#64 = e'.ews.getD j 0#64) →
      st'.top ≤ st.top → (∀ x, (st'.node? x).isSome → (st.node? x).isSome) →
        ConLecheX86.Prove.Env.Laid.FireDead ws st o

variable [XHost]

/-- **The IND arm's view of the F11 tier**. -/
structure ArmBridge (A : ArmsI) (T : TierI) (L : Leaf.EnvLink T.V) : Type where
  /-- the reduction state of a core state, and a reduction state put back into a core state -/
  toR : A.C.CS → RState
  ofR : A.C.CS → RState → A.C.CS
  toR_ofR : ∀ c r, toR (ofR c r) = r
  ofR_toR : ∀ c, ofR c (toR c) = c
  /-- the core's store is the reduction state's -/
  store_toR : ∀ c, A.C.store c = (toR c).store
  /-- the core's store update is the reduction state's (an install writes the name word and the literal bits) -/
  withStore_ofR : ∀ c r st, A.C.withStore (ofR c r) st = ofR c { r with store := st }
  /-- the arm's model is M4b's inductive arm -/
  ind : A.indArm = indArmH A.C A.K
  /-- M4b's route at the core's context is the route at the tier's context -/
  delta : ∀ (fe : EnvV) (b : List CInfoH) (nP : Nat) (c : A.C.CS),
    @checkIndDelta A.C.CS (indCtx A.C A.K) fe b nP c =
      Except.map (fun p => (p.1, ofR c p.2)) (@checkIndDelta RState T.I fe b nP (toR c))
  equivL : ∀ (u v : Handle) (c : A.C.CS),
    A.C.isEquivL u v c = Except.map (fun p => (p.1, ofR c p.2)) (T.I.isEquivL u v (toR c))
  leqL : ∀ (u v : Handle) (c : A.C.CS),
    A.C.leqL u v c = Except.map (fun p => (p.1, ofR c p.2)) (T.I.leqL u v (toR c))
  /-- the view split into the tier's cells and a frame, and closed back after the arm's callees -/
  split : ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64), A.LoOK g lo →
    ∃ (x : KImg T.V) (φ : Nat) (lim rb rt rl : BitVec 64) (F : SepProp),
      (A.V S B σ g ⊢
        ⌜KRep T.V (view σ) x (toR σ.core) ∧ φ ≤ fuelTop ∧
          IbRoomOK rb rt rl ∧ 0 < rb.toNat ∧ IbRoomOK rb rb rl ∧ rl.toNat - rb.toNat ≤ 2 ^ 30 ∧
          (A.Acc S B → KAcc T.V S B x ∧ IbRoomAcc S rb rl) ∧
          ∀ (x' : KImg T.V) (r' : RState) (φ' : Nat) (rt' : BitVec 64) (E' : EnvT),
            IGeom T x x' → (toR σ.core).store.Ext r'.store → φ' ≤ φ → IbRoomOK rb rt' rl → EnvGrows σ.env E' →
            EnvGrowImg (L.img x.env) (L.img x'.env) → EnvFireNew (L.img x.env) (L.img x'.env) r'.store →
            (A.Acc S B → KAcc T.V S B x') →
            KRep T.V (view { σ with core := ofR σ.core r', env := E' }) x' r' →
            ∃ g' : A.G,
              ((KCells T.V S B x' ∗ KnotWords S lim φ' false ∗
                  (IbRoom S rb rt' rl ∗ memRegion rb (rt'.toNat - rb.toNat))) ∗ F ⊢
                A.V S B { σ with core := ofR σ.core r', env := E' } g') ∧
              A.Grows σ g { σ with core := ofR σ.core r', env := E' } g'⌝ ∗
        ((KCells T.V S B x ∗ KnotWords S lim φ false ∗
          (IbRoom S rb rt rl ∗ memRegion rb (rt.toNat - rb.toNat))) ∗ F)) ∧
      lo.toNat + cStackSlack ≤ lim.toNat

omit [XHost] in
/-- **The W_IB room's top is not address 0** when its base is not: `IbRoomOK` gives `base ≤ top`. -/
theorem ib_rt_pos {rb rt rl : BitVec 64} (h : IbRoomOK rb rt rl) (hp : 0 < rb.toNat) : 0 < rt.toNat :=
  Nat.lt_of_lt_of_le hp h.le1

end ConLecheX86.Prove.F11.Blk
