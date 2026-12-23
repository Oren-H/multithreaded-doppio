import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Prove.Head.KnotC
import ConLecheX86.F2.Prove.Head.WmCode
import ConLecheX86.F2.Prove.Head.WmIotaC
import ConLecheX86.F2.Models.Head.Num
import ConLecheX86.F2.Prove.F7.LoopC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.WmIota (WmI wmIotaC)
open ConLecheX86.Prove.F7.IotaB (IsName)
open ConLecheX86.Prove.F7 (FireLive)

namespace ConLecheX86.F2.Prove.Head

variable [XHost]

/-- The machine's answer of the iota step. -/
def ansOf : WmI → IotaAns
  | .no => .no
  | .ask => .ask
  | .fire b major nf => .fire b major nf

def NumOK (W : KView) (fe : EnvV) (num : Handle → Nat) : Prop :=
  ∀ {x : KImg (KView.withEnv W)} {σ : RState} {h : Handle} {v : NodeN}, KRep (KView.withEnv W) fe x σ → σ.store.node? h = some (.n v) →
    numCls ((x.img.us.getD (h + 5) 0#32).toNat % 32) = num h

/-- **The value kept at a constant's node** (byte 28) is the state's. -/
def KeptValOK (W : KView) : Prop :=
  ∀ {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {h n us : Handle}, KRep (KView.withEnv W) fe x σ → σ.store.viewE? h = some (.const n us) →
    σ.constVal.get? h = (if (x.img.us.getD (h + 7) 0#32).toNat = 0 then none else some (x.img.us.getD (h + 7) 0#32).toNat) ∧
      ∀ v, σ.constVal.get? h = some v → LiveE σ.store v

/-- What the rule tables of the environment say about a recursor's record, for `iota_rec`'s and `wm_iota`'s arguments. -/
def RecLiveOK (W : KView) : Prop :=
  ∀ {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {n : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH},
    KRep (KView.withEnv W) fe x σ → fe.base.findH σ.store n = some (.recInfo cv mI rP isK rules) →
      n = cv.name ∧ (σ.store.decodeE cv.type).isSome ∧ (∀ rl ∈ rules, IsName σ.store rl.ctor) ∧ IsName σ.store cv.name ∧
        ∀ rl ∈ rules, FireLive σ.store rl.fire

structure Callees (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns) (lr : EnvV → Handle → Handle → Array Handle → RM Handle)
    (wm : WMem (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) RunA) : Prop where
  force : ∀ m, (forceC GdS LvS lr (KView.withEnv W) wm m).Meets 0 (Kraken.Labels.label! "wm_force")
  forceF : ∀ A i, (runP K C n y).C.force A i = wmForceHF2 (lr y.fe) A i
  /-- what `wm_force` gives: every reading stays, and the slot's term is built (the form of `FnsFall.of_laws`) -/
  forceOK : ∀ {A : Area} {i : Nat} {σ : RState} {v : Handle × Area} {σ' : RState}, (runP K C n y).C.force A i σ = .ok (v, σ') →
    ∀ {lo bt hi : Nat} {X : ConLeche.Expr}, σ.store.WF → A.Wf → SlotR GdS (LvS y.fe) σ.store A lo bt hi i X →
      Built GdS (LvS y.fe) bt A σ v.2 σ' ∧ σ'.store.decodeE v.1 = some X ∧ v.1 ≠ 0 ∧ v.2.h i = v.1
  nat2 : (Loop.natTwoC (KView.withEnv W) K 0 n).Meets 0 (Kraken.Labels.label! "reduce_nat2")
  /-- the numbers 9 to 22 are the operations on two numbers -/
  numOp : ∀ c, 8 < (runP K C n y).C.num c → (runP K C n y).C.num c ≤ 22 → (M3c.natBinOpOfH? y.fe c).isSome = true
  iota : (wmIotaC W K n).Meets 0 (Kraken.Labels.label! "wm_iota")
  iotaF : ∀ (d : Nat) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) (m : Handle),
    (runP K C n y).C.iota d c us (.recInfo cv mI rP isK rules) m =
      (ConLecheX86.F2.Prove.F7.WmIota.wmIotaHF2 y.fe y.e (K y.fe n y.e) d c us cv mI isK rules m >>= fun v => pure (ansOf v))
  /-- a rule that fires finds its constructor applied to the fields at least -/
  iotaFire : ∀ {d : Nat} {c us : Handle} {ci : CInfoH} {m : Handle} {σ σ' : RState} {body major : Handle} {nf : Nat},
    (runP K C n y).C.iota d c us ci m σ = .ok (.fire body major nf, σ') → σ.store.WF → σ'.store.WF → LiveE σ'.store major →
      ∃ (H : ConLeche.Expr) (fs : List ConLeche.Expr), σ'.store.decodeE major = some (ConLeche.Expr.mkAppN H fs) ∧ nf ≤ fs.length
  iotaRec : (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec")
  iotaRecF : ∀ (d : Nat) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) (args : List Handle),
    (runP K C n y).C.iotaRec d c us (.recInfo cv mI rP isK rules) args = iotaRecHF2 y.fe y.e (K y.fe n y.e) d c us cv mI rP isK rules args.toArray
  num : NumOK W y.fe (runP K C n y).C.num
  kept : KeptValOK W
  recs : RecLiveOK W

variable (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
  (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (wm : WMem (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData)
  (b : BitVec 64) (M : Except Stop ((Handle × Bool) × RState))

/-- **R7**: the region of a recursor at the head. -/
def RecrRegion : Prop :=
  ∀ {k : Nat}, XInfixAt WmCode.code_wm_run k → StepKeeps L (runP K C n y) → StepFalls L (runP K C n y) → Callees W K C lr wm n y →
    ∀ (post : MachineState → Prop), EndsAt t R post → ∀ (g : G W), (cuts L hs K C wm n y R ra t b M).Region post (.lab .recr g)

end ConLecheX86.F2.Prove.Head
