import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.M4b.Arm
import ConLecheX86.M4b.Route
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.ArmBridge
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F9.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

variable [XHost]

/-- **The IND arm's view of the F11 tier, marking** (`ArmBridge` at `ArmsIR`). -/
structure ArmBridgeR (A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR) (T : ConLecheX86.F2.Prove.F11.TierI)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) : Type where
  /-- the reduction state of a core state, and a reduction state put back into a core state -/
  toR : A.C.CS → RState
  ofR : A.C.CS → RState → A.C.CS
  toR_ofR : ∀ c r, toR (ofR c r) = r
  ofR_toR : ∀ c, ofR c (toR c) = c
  /-- the core's store is the reduction state's -/
  store_toR : ∀ c, A.C.store c = (toR c).store
  /-- with a live record in hand nothing is open: the declaration level's state -/
  closed : ∀ σ g r, A.RL σ g r → (toR σ.core).store.ctx = []
  /-- the core's store update is the reduction state's (an install writes the name word and the literal bits) -/
  withStore_ofR : ∀ c r st, A.C.withStore (ofR c r) st = ofR c { r with store := st }
  /-- the arm's model is the marking inductive arm -/
  ind : A.indArm = indArmHRF2 A.C A.K
  /-- the route at the core's marking context is the route at the tier's context -/
  delta : ∀ (fe : EnvV) (b : List CInfoH) (nP : Nat) (c : A.C.CS),
    @checkIndDeltaF2 A.C.CS (indCtxR A.C A.K) fe b nP c =
      Except.map (fun p => (p.1, ofR c p.2)) (@checkIndDeltaF2 RState T.I fe b nP (toR c))
  /-- the core's level comparisons are the tier's -/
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
            IGeom T x x' → (toR σ.core).store.Ext r'.store → φ' ≤ φ →
            ConLecheX86.F2.Prove.F7.KPadsKept (toR σ.core).store r'.store x.img x'.img →
            IbRoomOK rb rt' rl → EnvGrows σ.env E' →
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

end ConLecheX86.F2.Prove.F11.Blk
