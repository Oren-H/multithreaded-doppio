import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.Bridge.KnotArmsInferM
import ConLecheX86.F2.Prove.F7.Infer.WantSig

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

namespace ConLecheX86.F2.Compose.Bridge.KnotArmsInferWM

noncomputable section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-- The registers of `infer_body` at the lambda `a.1` with the wanted type `a.2`, depth 0. -/
def lamRegs (σ : RState) (a : Handle × Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = a.1 ∧ t.regs.rsi.toBitVec.toNat = a.2 * 2 ^ 32 ∧ t.regs.rdx.toBitVec.toNat = 0 ∧
    (∃ ty b, σ.store.viewE? a.1 = some (.lam ty b)) ∧ ConLecheX86.Prove.F7.LiveE σ.store a.2

/-- The answer: the handle, a live expression node, and the flag in bit 32 of `rax`. -/
def lamRes (v : Handle × Bool) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v.1 + v.2.toNat * 2 ^ 32 ∧ ConLecheX86.Prove.F7.LiveE σ'.store v.1

/-- The model: the lambda's inference with the wanted type at the arms' knot. -/
def lamM (L2 : Lim2) (a : Handle × Handle) (fe : EnvV) (e : Bool) : RM (Handle × Bool) :=
  inferLamWHF2 (probeU fe e .infer) (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) fe ConLecheX86.Prove.F7.fuelTop e)
    0 a.2 a.1

/-- **`infer_body` at a lambda with a wanted type, the knot's form**, at the checker's fuel. -/
def lamKC (KVm : ConLecheX86.F2.Prove.F7.KView) (L2 : Lim2) :
    Contract (ConLecheX86.F2.Prove.F7.KArgs KVm (Handle × Handle)) :=
  ConLecheX86.F2.Prove.F7.rmC KVm
    { regs := lamRegs, res := lamRes, need := 0 } (lamM L2)
    ConLecheX86.Prove.F7.fuelTop

/-- The knot's form at the depth 0 from `infer_body`'s contract at a lambda, `lamWC`, at every wanted type, for any knot and rank. -/
theorem lam_gen (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
    (h : ∀ P : Handle, (ConLecheX86.F2.Prove.F7.Infer.Body.lamWC W K P n).Meets 0 l) :
    (ConLecheX86.F2.Prove.F7.rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := lamRegs, res := lamRes, need := 0 }
      (fun a fe e => inferLamWHF2 (probeU fe e .infer) (K fe n e) 0 a.2 a.1) n).Meets 0 l := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨h1, h2, ⟨r1, r2, r3, ⟨ty, b, hv⟩, r5⟩, h4⟩ := hargs
  have hl : ConLecheX86.Prove.F7.LiveE a.σ.store a.a.1 := by
    show (a.σ.store.viewE? a.a.1).isSome = true
    rw [hv]; rfl
  exact h a.a.2 ⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.e, a.lo, a.lim, ⟨a.a.1, false, 0⟩⟩ R ra t
    hcall ⟨h1, h2, ⟨r1, r2, r3, rfl, hl, Or.inr r5, ty, b, hv⟩, h4⟩ hacc hstk

/-- `lamKC` from `lamWC` at the arms' knot and the checker's fuel. -/
theorem lamKC_of (W : ConLecheX86.F2.Prove.F7.KView)
    (h : ∀ P : Handle, (ConLecheX86.F2.Prove.F7.Infer.Body.lamWC W
      (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) P ConLecheX86.Prove.F7.fuelTop).Meets 0 l) :
    (lamKC (ConLecheX86.F2.Prove.F7.KView.withEnv W) L2).Meets 0 l :=
  lam_gen W (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)) ConLecheX86.Prove.F7.fuelTop h

abbrev inferWS : ConLecheX86.F2.Prove.F9.Arms.ASigR (armsWhole M O L) (Handle × Handle) (Handle × Bool) :=
  { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧ t.regs.rsi.toBitVec.toNat = x.a.2 * 2 ^ 32 ∧
      t.regs.rdx.toBitVec = 0#64 ∧
      isLamH (ConLecheX86.F2.Prove.F9.Arms.stOR (armsWhole M O L) x.σ) x.a.1 = true ∧
      ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L) x.σ x.a.1 ∧
      ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L) x.σ x.a.2
    res := ConLecheX86.F2.Prove.F9.Arms.resHEWR (armsWhole M O L)
    need := ConLecheX86.F2.Prove.F9.Arms.calleeNeed }

abbrev inferWA (x : ConLecheX86.F2.Prove.F9.Arms.AArgsR (armsWhole M O L) (Handle × Handle)) :
    Except Exit ((Handle × Bool) × DS (armsWhole M O L).C) :=
  liftC (armsWhole M O L).C
    ((armsWhole M O L).C.inferW (ConLecheX86.F2.Prove.F9.Arms.fvxR (armsWhole M O L) x) 0 x.a.1 x.a.2) x.σ

theorem inferWC_arms_eq :
    ConLecheX86.F2.Prove.F9.Arms.inferWCR (armsWhole M O L) =
      ConLecheX86.F2.Prove.F9.Arms.amCR (armsWhole M O L) (inferWS M O L) (inferWA M O L) := rfl

/-- A live term of the arms is a live expression node of the knot. -/
theorem liveE_knot {σ : St L2} {h : Handle}
    (hl : ConLecheX86.F2.Prove.F9.Arms.LiveER (armsWhole M O L) σ h) : ConLecheX86.Prove.F7.LiveE σ.rs.store h := by
  obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.mp hl.2
  obtain ⟨v0, hv0, -⟩ := ConLecheX86.Prove.F10.B3.node_of_decodeE hev
  have hv0' : σ.rs.store.viewE? h = some v0 := hv0
  show (σ.rs.store.viewE? h).isSome = true
  rw [hv0'] <;> rfl

theorem isLamH_view {st : Store} {h : Handle} (hl : isLamH st h = true) : ∃ ty b, st.viewE? h = some (.lam ty b) := by
  unfold isLamH at hl
  split at hl
  · exact ⟨_, _, by assumption⟩
  · exact Bool.noConfusion hl

theorem inferW_hregs : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : Handle × Handle)
    (t : MachineData), (inferWS M O L).regs (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a) t →
      lamRegs σ.rs a t := by
  rintro S B d σ g lo a t ⟨hdi, hsi, hdx, hlam, -, hp⟩
  exact ⟨hdi, hsi, by rw [hdx] <;> rfl, isLamH_view hlam, liveE_knot M O L hp⟩

/-- The arms' core at a lambda with a wanted type is `lamM`, in the plain tower. -/
theorem inferW_core (V : EnvV) (a : Handle × Handle) (s : RState) :
    (CW L2).inferW V 0 a.1 a.2 s = lamM L2 a V false s := rfl

theorem inferW_hmodel : ∀ (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : Handle × Handle)
    (v : Handle × Bool) (σ1 : RState), lamM L2 a (fvW σ) false σ.rs = .ok (v, σ1) →
      inferWA M O L (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a) = .ok (v, stepS σ σ1) := by
  intro S B d σ g lo a v σ1 hrun
  have h1 : (CW L2).inferW (fvW σ) 0 a.1 a.2 σ.core = .ok (v, σ1) := (inferW_core (fvW σ) a σ.rs).trans hrun
  exact ConLecheX86.Compose.Bridge.KnotArms.liftC_ok (C := (armsWhole M O L).C)
    (m := (armsWhole M O L).C.inferW
      (ConLecheX86.F2.Prove.F9.Arms.fvxR (armsWhole M O L)
        (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a)) 0 a.1 a.2)
    (σ := (ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.AYM M O L S B d σ g lo a).σ) h1

theorem inferW_hres (KVm : ConLecheX86.F2.Prove.F7.KView) : ∀ (σ : St L2) (v : Handle × Bool) (σ1 : RState)
    (x' : ConLecheX86.F2.Prove.F7.KImg KVm) (s : MachineData),
    ConLecheX86.F2.Prove.F7.KRep KVm (fvW σ) x' σ1 → lamRes v σ1 s → (inferWS M O L).res v (stepS σ σ1) s :=
  fun _ _ _ _ _ hrep' hq => ⟨hq.1, ConLecheX86.F2.Compose.Bridge.KnotArmsInferM.liveE_of_knot_at M O L KVm hrep' hq.2⟩

/-- **`infer_body` at a lambda with its declared type, from the knot's form to the arms' form at the map.** -/
theorem inferW_bridge_at (WL : WholeLaws L2) (hO : OuterKeepCore O)
    (h : (lamKC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M WL) L2).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.inferWCR (armsWhole M O L)).Meets 0 l := by
  rw [inferWC_arms_eq M O L]
  exact ConLecheX86.F2.Compose.Bridge.KnotArmsDefeqM.liftAt M O L WL hO (Handle × Handle) (Handle × Bool)
    (Handle × Handle) lamRegs lamRes _ (lamM L2) (inferWS M O L) (inferWA M O L) id (inferW_hregs M O L)
    (Nat.zero_le _) (inferW_hmodel M O L) (inferW_hres M O L _) h

end

end ConLecheX86.F2.Compose.Bridge.KnotArmsInferWM
