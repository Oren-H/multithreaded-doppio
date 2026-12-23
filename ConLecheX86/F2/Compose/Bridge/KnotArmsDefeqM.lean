import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Compose.Bridge.KnotArmsDefeq
import ConLecheX86.Compose.Bridge.CcvArmsA
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.F2.Compose.Bridge.KnotArms
import ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.KnotArmsLiftM
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG GrowsW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.View (WholeImg WholeLaws)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Bridge.KnotArmsM (stepS)
open ConLecheX86.Compose.Bridge.KnotArmsDefeq (defeqK coreDefeq)

noncomputable section

namespace ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM

open ConLecheX86.F2.Prove.F9.Arms (AArgs AArgsR ASig ASigR amC amCR resZ fvx fvxR defeqC defeqCR)
open ConLecheX86.F2.Prove.F9.Arms.WholeM (armsWhole)

section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-- A call's ghost from its fields, at the map's record. -/
abbrev AYM {α : Type} (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α) :
    AArgsR (armsWhole M O L) α :=
  ⟨S, B, d, σ, g, lo, a⟩

def LiftAt (KVm : ConLecheX86.F2.Prove.F7.KView) (lb : Int64) : Prop :=
  ∀ (α β α' : Type) (R : RState → α → MachineData → Prop) (Q : β → RState → MachineData → Prop)
    (nk : Nat) (mk : α → EnvV → Bool → RM β) (asig : ASigR (armsWhole M O L) α' β)
    (am : AArgsR (armsWhole M O L) α' → Except Exit (β × DS (armsWhole M O L).C)) (ka : α' → α),
    (∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α') (t : MachineData),
      asig.regs (AYM M O L S B d σ g lo a) t → R σ.rs (ka a) t) →
    nk ≤ asig.need →
    (∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α') (v : β) (σ1 : RState),
      mk (ka a) (fvW σ) false σ.rs = .ok (v, σ1) → am (AYM M O L S B d σ g lo a) = .ok (v, stepS σ σ1)) →
    (∀ (σ : St L2) (v : β) (σ1 : RState) (x' : ConLecheX86.F2.Prove.F7.KImg KVm) (s : MachineData),
      ConLecheX86.F2.Prove.F7.KRep KVm (fvW σ) x' σ1 → Q v σ1 s → asig.res v (stepS σ σ1) s) →
    (ConLecheX86.F2.Prove.F7.rmC KVm { regs := R, res := Q, need := nk } mk
      ConLecheX86.Prove.F7.fuelTop).Meets 0 lb →
    (amCR (armsWhole M O L) asig am).Meets 0 lb

theorem liftAt (WL : WholeLaws L2) (hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore O) :
    LiftAt M O L (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL) l :=
  fun _ _ _ R Q nk mk asig am ka hregs hneed hmodel hres h =>
    ConLecheX86.F2.Compose.Bridge.KnotArmsM.liftM O L M WL
      (ConLecheX86.F2.Compose.Bridge.KnotArmsM.knotViewM O M) hO R Q nk mk asig am ka hregs hneed hmodel hres h

/-- **`F7.defeqC` at ANY knot view is the knot form with the model `defeqM`**. -/
theorem defeqC_eq_at (KVm : ConLecheX86.F2.Prove.F7.KView) :
    ConLecheX86.F2.Prove.F7.defeqC KVm (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
        ConLecheX86.Prove.F7.fuelTop =
      ConLecheX86.F2.Prove.F7.rmC KVm
        { regs := ConLecheX86.Prove.F7.HHD.regs, res := ConLecheX86.Prove.F7.resB, need := 0 }
        (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq.defeqM L2) ConLecheX86.Prove.F7.fuelTop := rfl

/-- The arms' signature of `defeq(rdi a, rsi b, rdx 0) -> eax`, at the map's record. -/
abbrev defeqS : ASigR (armsWhole M O L) (Handle × Handle) Bool :=
  { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧ t.regs.rsi.toBitVec.toNat = x.a.2 ∧
      t.regs.rdx.toBitVec = 0#64 ∧ ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L) x.σ x.a.1 ∧
      ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L) x.σ x.a.2
    res := resZ, need := 0 }

/-- The arms' model of `defeq` at the map's record: the core's `defeq` at the boundary view, depth 0. -/
abbrev defeqA (x : AArgsR (armsWhole M O L) (Handle × Handle)) :
    Except Exit (Bool × DS (armsWhole M O L).C) :=
  liftC (armsWhole M O L).C
    ((armsWhole M O L).C.defeq (fvxR (armsWhole M O L) x) 0 x.a.1 x.a.2) x.σ

theorem defeqC_arms_eq : defeqCR (armsWhole M O L) = amCR (armsWhole M O L) (defeqS M O L) (defeqA M O L) := rfl

/-- A live expression node that decodes is a view of the store, at the map's record. -/
theorem liveK_of_arms {σ : St L2} {h : Handle}
    (hle : ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L) σ h) :
    ConLecheX86.Prove.F7.LiveE σ.rs.store h := by
  obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.mp hle.2
  obtain ⟨v0, hv0, -⟩ := ConLecheX86.Prove.F10.B3.node_of_decodeE hev
  have hv0' : σ.rs.store.viewE? h = some v0 := hv0
  show (σ.rs.store.viewE? h).isSome = true
  rw [hv0'] <;> rfl

theorem defeq_hregs : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64)
    (a : Handle × Handle) (t : MachineData), (defeqS M O L).regs (AYM M O L S B d σ g lo a) t →
      ConLecheX86.Prove.F7.HHD.regs σ.rs (defeqK a) t := by
  intro S B d σ g lo a t ⟨hdi, hsi, hdx, hla, hlb⟩
  have hd0 : t.regs.rdx.toBitVec.toNat = (defeqK a).d := by rw [hdx] <;> rfl
  exact ⟨hdi, hsi, hd0, liveK_of_arms M O L hla, liveK_of_arms M O L hlb⟩

omit [XHost] in
/-- `defeq_hmodel`, step 1 of 4: the model `defeqM` is the knot's `defeq` at depth 0.

The four steps are theorems of their own, and `defeq_hmodel` applies them, so that each change of form is checked
against the stated type of the step before it (as `KnotArmsInferM.infer_hmodel`). Written as one tactic proof with a
`have` per step, each `have` is a `let`; a checker that infers a `let` by substituting its value (con-leche, and the
Leap text, which follows it) then compares the arms' form of step 3 with the knot's form of step 1 directly, and the
lazy unfolding runs down the knot's tower without end. -/
theorem defeq_hmodel_knot (σ : St L2) (a : Handle × Handle) (v : Bool) (σ1 : RState)
    (hrun : ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq.defeqM L2 (defeqK a) (fvW σ) false σ.rs = .ok (v, σ1)) :
    (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) (fvW σ)
      ConLecheX86.Prove.F7.fuelTop false).defeq 0 a.1 a.2 σ.rs = .ok (v, σ1) := by
  simpa only [ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq.defeqM, defeqK] using hrun

omit [XHost] in
/-- `defeq_hmodel`, step 2 of 4: the knot's `defeq` is the arms' core `CW L2`'s, named by `coreDefeq`. -/
theorem defeq_hmodel_core (σ : St L2) (a : Handle × Handle) (v : Bool) (σ1 : RState)
    (h1 : (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) (fvW σ)
      ConLecheX86.Prove.F7.fuelTop false).defeq 0 a.1 a.2 σ.rs = .ok (v, σ1)) :
    coreDefeq (CW L2) (fvW σ) 0 a.1 a.2 σ.core = .ok (v, σ1) := h1

/-- `defeq_hmodel`, step 3 of 4: the same call at the core, the boundary view and the arguments of the arms' view
at the map, read off the call's ghost (`coreDefeq` on both sides: compared argument by argument). -/
theorem defeq_hmodel_arms (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64)
    (a : Handle × Handle) (v : Bool) (σ1 : RState)
    (h3 : coreDefeq (CW L2) (fvW σ) 0 a.1 a.2 σ.core = .ok (v, σ1)) :
    coreDefeq (armsWhole M O L).C (fvxR (armsWhole M O L) (AYM M O L S B d σ g lo a)) 0
      (AYM M O L S B d σ g lo a).a.1 (AYM M O L S B d σ g lo a).a.2
      (AYM M O L S B d σ g lo a).σ.core = .ok (v, σ1) := h3

theorem defeq_hmodel_lift (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64)
    (a : Handle × Handle) (v : Bool) (σ1 : RState)
    (h5 : coreDefeq (armsWhole M O L).C (fvxR (armsWhole M O L) (AYM M O L S B d σ g lo a)) 0
      (AYM M O L S B d σ g lo a).a.1 (AYM M O L S B d σ g lo a).a.2
      (AYM M O L S B d σ g lo a).σ.core = .ok (v, σ1)) :
    defeqA M O L (AYM M O L S B d σ g lo a) = .ok (v, stepS σ σ1) :=
  ConLecheX86.Compose.Bridge.KnotArms.liftC_ok (C := (armsWhole M O L).C)
    (m := coreDefeq (armsWhole M O L).C (fvxR (armsWhole M O L) (AYM M O L S B d σ g lo a)) 0
      (AYM M O L S B d σ g lo a).a.1 (AYM M O L S B d σ g lo a).a.2)
    (σ := (AYM M O L S B d σ g lo a).σ) h5

theorem defeq_hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64)
    (a : Handle × Handle) (v : Bool) (σ1 : RState),
    ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq.defeqM L2 (defeqK a) (fvW σ) false σ.rs = .ok (v, σ1) →
      defeqA M O L (AYM M O L S B d σ g lo a) = .ok (v, stepS σ σ1) :=
  fun S B d σ g lo a v σ1 hrun =>
    defeq_hmodel_lift M O L S B d σ g lo a v σ1
      (defeq_hmodel_arms M O L S B d σ g lo a v σ1
        (defeq_hmodel_core σ a v σ1 (defeq_hmodel_knot σ a v σ1 hrun)))

/-- The answer: `resB` (`rax` = 0 or 1) gives `resZ`. The knot view is arbitrary here, because the proof reads
only the result predicate. -/
theorem defeq_hres (KVm : ConLecheX86.F2.Prove.F7.KView) : ∀ (σ : St L2) (v : Bool) (σ1 : RState)
    (x' : ConLecheX86.F2.Prove.F7.KImg KVm) (s : MachineData),
    ConLecheX86.F2.Prove.F7.KRep KVm (fvW σ) x' σ1 → ConLecheX86.Prove.F7.resB v σ1 s →
      (defeqS M O L).res v (stepS σ σ1) s :=
  fun _ _ _ _ _ _ hq => ConLecheX86.Compose.Bridge.CcvArmsA.resZ_of_toNat hq

/-- **`defeq`, from the knot form to the arms' form at `armsWhole M O L`, GIVEN THE LIFT AT THE MAP.** -/
theorem defeq_bridge_of_lift (KVm : ConLecheX86.F2.Prove.F7.KView) (hlift : LiftAt M O L KVm l)
    (h : (ConLecheX86.F2.Prove.F7.defeqC KVm
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (defeqCR (armsWhole M O L)).Meets 0 l := by
  rw [defeqC_eq_at (L2 := L2) KVm] at h
  rw [defeqC_arms_eq M O L]
  exact hlift ConLecheX86.Prove.F7.HHD Bool (Handle × Handle) ConLecheX86.Prove.F7.HHD.regs
    ConLecheX86.Prove.F7.resB 0 (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq.defeqM L2) (defeqS M O L)
    (defeqA M O L) defeqK (defeq_hregs M O L) (Nat.zero_le _) (defeq_hmodel M O L) (defeq_hres M O L KVm) h

/-- **`defeq`, from the knot form to the arms' form at `armsWhole M O L`**, with nothing left to supply but the
outer areas' keep: `defeq_bridge_of_lift` at the map's own knot view, the lift discharged by `liftM`. -/
theorem defeq_bridge_at (WL : WholeLaws L2) (hO : ConLecheX86.F2.Compose.Bridge.KnotArms.OuterKeepCore O)
    (h : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (defeqCR (armsWhole M O L)).Meets 0 l :=
  defeq_bridge_of_lift M O L (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL) (liftAt M O L WL hO) h

end

end ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM

end
