import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.Prove.F11.Blk.ArmBridge
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind
open ConLecheX86.Prove.F7 (KnotWords fuelTop cStackSlack)
open ConLecheX86.Prove.F11 (IbRoomOK IbRoom IbRoomAcc)
open ConLecheX86.F2.Prove.F7 (KImg KCells KRep KAcc)
open ConLecheX86.F2.Prove.F11 (TierI IGeom)
namespace ConLecheX86.F2.Compose.Values.ArmSplit
variable [XHost]

def SplitTR (A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR) (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (toR : A.C.CS → RState) (ofR : A.C.CS → RState → A.C.CS) : Prop :=
  ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64), A.LoOK g lo →
    ∃ (x : KImg T.V) (φ : Nat) (lim rb rt rl : BitVec 64) (F : SepProp),
      (A.V S B σ g ⊢
        ⌜KRep T.V (view σ) x (toR σ.core) ∧ φ ≤ fuelTop ∧
          IbRoomOK rb rt rl ∧ 0 < rb.toNat ∧ IbRoomOK rb rb rl ∧ rl.toNat - rb.toNat ≤ 2 ^ 30 ∧
          (A.Acc S B → KAcc T.V S B x ∧ IbRoomAcc S rb rl) ∧
          ∀ (x' : KImg T.V) (r' : RState) (φ' : Nat) (rt' : BitVec 64) (E' : EnvT),
            IGeom T x x' → (toR σ.core).store.Ext r'.store → φ' ≤ φ →
            ConLecheX86.F2.Prove.F7.KPadsKept (toR σ.core).store r'.store x.img x'.img → IbRoomOK rb rt' rl →
            ConLecheX86.Prove.F11.Blk.EnvGrows σ.env E' →
            ConLecheX86.Prove.F11.Blk.EnvGrowImg (L.img x.env) (L.img x'.env) →
            ConLecheX86.Prove.F11.Blk.EnvFireNew (L.img x.env) (L.img x'.env) r'.store →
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

end ConLecheX86.F2.Compose.Values.ArmSplit
