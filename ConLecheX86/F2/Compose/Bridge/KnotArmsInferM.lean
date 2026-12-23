import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.KnotArms
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.KnotArmsLiftM
import ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG IfaceWholeLaws IfaceWholeLawsR LiveW)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.Arms.WholeM (armsWhole)
open ConLecheX86.F2.Compose.Bridge.KnotArms (stepS OuterKeepCore)

namespace ConLecheX86.F2.Compose.Bridge.KnotArmsInferM

noncomputable section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-- The arms' signature of `infer(rdi a, rsi 0, rdx 0) -> rax`, at the map's record. -/
abbrev inferS : ConLecheX86.F2.Prove.F9.Arms.ASigR (armsWhole M O L) Handle Handle :=
  { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec = 0#64 ∧
      t.regs.rdx.toBitVec = 0#64 ∧ ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L) x.σ x.a
    res := ConLecheX86.F2.Prove.F9.Arms.resHER (armsWhole M O L), need := 0 }

/-- The arms' model of `infer` at the map's record: the core's `infer` at the boundary view, depth 0. -/
abbrev inferA (x : ConLecheX86.F2.Prove.F9.Arms.AArgsR (armsWhole M O L) Handle) :
    Except Exit (Handle × DS (armsWhole M O L).C) :=
  liftC (armsWhole M O L).C
    ((armsWhole M O L).C.infer (ConLecheX86.F2.Prove.F9.Arms.fvxR (armsWhole M O L) x) 0 x.a) x.σ

theorem inferC_arms_eq :
    ConLecheX86.F2.Prove.F9.Arms.inferCR (armsWhole M O L) =
      ConLecheX86.F2.Prove.F9.Arms.amCR (armsWhole M O L) (inferS M O L) (inferA M O L) := rfl

theorem liveE_of_knot_at (KVm : ConLecheX86.F2.Prove.F7.KView) {σ : St L2} {v : Handle} {σ1 : RState}
    {x' : ConLecheX86.F2.Prove.F7.KImg KVm}
    (hrep' : ConLecheX86.F2.Prove.F7.KRep KVm (fvW σ) x' σ1) (hl : ConLecheX86.Prove.F7.LiveE σ1.store v) :
    ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L) (stepS σ σ1) v := by
  obtain ⟨w, hw⟩ : ∃ w, σ1.store.viewE? v = some w := Option.isSome_iff_exists.mp hl
  have hn : σ1.store.node? v = some (.e w) := ConLecheX86.Link.node?_of_viewE hw
  have hlt : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep'.1.wf2 hl
  refine ⟨⟨?_, hlt⟩, ConLecheX86.Link.decodeE_isSome_of_view hrep'.1.wf hw⟩
  show (σ1.store.node? v).isSome = true
  rw [hn] <;> rfl

/-- The registers of the arms' `infer` at the map's record: `rsi` = 0 is the `infer` slot, `rdx` = 0 the
depth; a live node that decodes is a view. -/
theorem infer_regs_at (σ : St L2) (a : Handle) (t : MachineData)
    (h : t.regs.rdi.toBitVec.toNat = a ∧ t.regs.rsi.toBitVec = 0#64 ∧ t.regs.rdx.toBitVec = 0#64 ∧
      ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L) σ a) :
    ConLecheX86.Prove.F7.HFD.regs σ.rs (ConLecheX86.Compose.Bridge.KnotArms.inferK a) t := by
  obtain ⟨hdi, hsi, hdx, hle⟩ := h
  have hs0 : t.regs.rsi.toBitVec.toNat = (ConLecheX86.Compose.Bridge.KnotArms.inferK a).f.toNat := by
    rw [hsi] <;> rfl
  have hd0 : t.regs.rdx.toBitVec.toNat = (ConLecheX86.Compose.Bridge.KnotArms.inferK a).d := by
    rw [hdx] <;> rfl
  obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.mp hle.2
  obtain ⟨v0, hv0, -⟩ := ConLecheX86.Prove.F10.B3.node_of_decodeE hev
  have hv0' : σ.rs.store.viewE? a = some v0 := hv0
  refine ⟨hdi, hs0, hd0, ?_⟩
  show (σ.rs.store.viewE? a).isSome = true
  rw [hv0'] <;> rfl

/-- The answer at the map's record: `rax` is the handle, a live expression node of the new state below
`2^32`. The knot view is arbitrary. -/
theorem infer_res_at (KVm : ConLecheX86.F2.Prove.F7.KView) (σ : St L2) (v : Handle) (σ1 : RState)
    (x' : ConLecheX86.F2.Prove.F7.KImg KVm) (s : MachineData)
    (hrep' : ConLecheX86.F2.Prove.F7.KRep KVm (fvW σ) x' σ1) (hq : ConLecheX86.Prove.F7.resH v σ1 s) :
    ConLecheX86.F2.Prove.F9.Arms.resHER (armsWhole M O L) v (stepS σ σ1) s :=
  ⟨hq.1, liveE_of_knot_at M O L KVm hrep' hq.2⟩

theorem infer_hres (KVm : ConLecheX86.F2.Prove.F7.KView) : ∀ (σ : St L2) (v : Handle) (σ1 : RState)
    (x' : ConLecheX86.F2.Prove.F7.KImg KVm) (s : MachineData),
    ConLecheX86.F2.Prove.F7.KRep KVm (fvW σ) x' σ1 → ConLecheX86.Prove.F7.resH v σ1 s →
      (inferS M O L).res v (stepS σ σ1) s :=
  fun σ v σ1 x' s hrep' hq => infer_res_at M O L KVm σ v σ1 x' s hrep' hq

theorem inferC_eq_at (KVm : ConLecheX86.F2.Prove.F7.KView) :
    ConLecheX86.F2.Prove.F7.inferC KVm (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
        ConLecheX86.Prove.F7.fuelTop =
      ConLecheX86.F2.Prove.F7.rmC KVm
        { regs := ConLecheX86.Prove.F7.HFD.regs, res := ConLecheX86.Prove.F7.resH, need := 0 }
        (ConLecheX86.F2.Compose.Bridge.KnotArms.inferM L2) ConLecheX86.Prove.F7.fuelTop := rfl

theorem infer_hregs : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : Handle)
    (t : MachineData), (inferS M O L).regs (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a) t →
      ConLecheX86.Prove.F7.HFD.regs σ.rs (ConLecheX86.Compose.Bridge.KnotArms.inferK a) t :=
  fun _ _ _ σ _ _ a t hr => infer_regs_at M O L σ a t hr

omit [XHost] in
/-- `infer_hmodel`, step 1 of 4: the model `inferM` at the `infer` slot (`rsi` = 0) is the knot's `infer` at
depth 0.

The four steps are theorems of their own, and `infer_hmodel` applies them, so that each change of form is checked
against the stated type of the step before it. Written as one tactic proof with a `have` per step, each `have` is a
`let`; a checker that infers a `let` by substituting its value (con-leche, and the Leap text, which follows it)
then compares the arms' form of step 3 with the type of step 1's value, the knot's form, directly: different heads,
and the lazy unfolding runs down the knot's tower without end. The `coreInfer` constant makes steps 2 and 3 argument-by-argument comparisons only when each is checked
against the stated type before it. -/
theorem infer_hmodel_knot (σ : St L2) (a v : Handle) (σ1 : RState)
    (hrun : ConLecheX86.F2.Compose.Bridge.KnotArms.inferM L2 (ConLecheX86.Compose.Bridge.KnotArms.inferK a) (fvW σ)
      false σ.rs = .ok (v, σ1)) :
    (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) (fvW σ)
      ConLecheX86.Prove.F7.fuelTop false).infer 0 a σ.rs = .ok (v, σ1) := by
  simpa only [ConLecheX86.F2.Compose.Bridge.KnotArms.inferM, ConLecheX86.Compose.Bridge.KnotArms.inferK,
    Bool.false_eq_true, ↓reduceIte] using hrun

omit [XHost] in
/-- `infer_hmodel`, step 2 of 4: the knot's `infer` is the arms' core `CW L2`'s, named by `coreInfer`
(`fuelTop` and `knotFuel` agree by definition). -/
theorem infer_hmodel_core (σ : St L2) (a v : Handle) (σ1 : RState)
    (h1 : (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) (fvW σ)
      ConLecheX86.Prove.F7.fuelTop false).infer 0 a σ.rs = .ok (v, σ1)) :
    ConLecheX86.Compose.Bridge.KnotArms.coreInfer (CW L2) (fvW σ) 0 a σ.core = .ok (v, σ1) := h1

/-- `infer_hmodel`, step 3 of 4: the same call at the core, the boundary view and the arguments of the arms' view at
the map, read off the call's ghost (`coreInfer` on both sides: compared argument by argument). -/
theorem infer_hmodel_arms (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a v : Handle)
    (σ1 : RState)
    (h3 : ConLecheX86.Compose.Bridge.KnotArms.coreInfer (CW L2) (fvW σ) 0 a σ.core = .ok (v, σ1)) :
    ConLecheX86.Compose.Bridge.KnotArms.coreInfer (armsWhole M O L).C
      (ConLecheX86.F2.Prove.F9.Arms.fvxR (armsWhole M O L)
        (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a)) 0
      (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a).a
      (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a).σ.core = .ok (v, σ1) := h3

/-- `infer_hmodel`, step 4 of 4: the core call, lifted into the arms' state (`liftC_ok`). -/
theorem infer_hmodel_lift (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a v : Handle)
    (σ1 : RState)
    (h5 : ConLecheX86.Compose.Bridge.KnotArms.coreInfer (armsWhole M O L).C
      (ConLecheX86.F2.Prove.F9.Arms.fvxR (armsWhole M O L)
        (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a)) 0
      (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a).a
      (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a).σ.core = .ok (v, σ1)) :
    inferA M O L (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a) = .ok (v, stepS σ σ1) :=
  ConLecheX86.Compose.Bridge.KnotArms.liftC_ok (C := (armsWhole M O L).C)
    (m := ConLecheX86.Compose.Bridge.KnotArms.coreInfer (armsWhole M O L).C
      (ConLecheX86.F2.Prove.F9.Arms.fvxR (armsWhole M O L)
        (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a)) 0
      (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a).a)
    (σ := (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a).σ) h5

theorem infer_hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : Handle)
    (v : Handle) (σ1 : RState),
    ConLecheX86.F2.Compose.Bridge.KnotArms.inferM L2 (ConLecheX86.Compose.Bridge.KnotArms.inferK a) (fvW σ) false
        σ.rs = .ok (v, σ1) →
      inferA M O L (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a) = .ok (v, stepS σ σ1) :=
  fun S B d σ g lo a v σ1 hrun =>
    infer_hmodel_lift M O L S B d σ g lo a v σ1
      (infer_hmodel_arms M O L S B d σ g lo a v σ1
        (infer_hmodel_core σ a v σ1 (infer_hmodel_knot σ a v σ1 hrun)))

/-- **`infer`, from the knot form to the arms' form at `armsWhole M O L`, at an arbitrary knot view**, the
lift taken as `LiftAt`. -/
theorem infer_bridge_of_lift (KVm : ConLecheX86.F2.Prove.F7.KView)
    (hlift : ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.LiftAt M O L KVm l)
    (h : (ConLecheX86.F2.Prove.F7.inferC KVm (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2))
      ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.inferCR (armsWhole M O L)).Meets 0 l := by
  rw [inferC_eq_at (L2 := L2) KVm] at h
  rw [inferC_arms_eq M O L]
  exact hlift ConLecheX86.Prove.F7.HFD Handle Handle ConLecheX86.Prove.F7.HFD.regs
    ConLecheX86.Prove.F7.resH 0 (ConLecheX86.F2.Compose.Bridge.KnotArms.inferM L2) (inferS M O L) (inferA M O L)
    ConLecheX86.Compose.Bridge.KnotArms.inferK (infer_hregs M O L) (Nat.zero_le _) (infer_hmodel M O L)
    (infer_hres M O L KVm) h

theorem infer_bridge_at (WL : WholeLaws L2) (hO : OuterKeepCore O)
    (h : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL)
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.inferCR (armsWhole M O L)).Meets 0 l :=
  infer_bridge_of_lift M O L (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL)
    (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.liftAt M O L WL hO) h

end

end ConLecheX86.F2.Compose.Bridge.KnotArmsInferM

/-! Axiom guards. -/

/-! The axioms of the two top theorems, printed. -/
