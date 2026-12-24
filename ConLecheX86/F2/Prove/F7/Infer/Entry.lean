import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.SideWalk
import ConLecheX86.Prove.F7.Infer.Entry

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- What `subq $1` and `jbe` leave of the fuel: two at least before the step. -/
theorem fuel_two {φ : Nat} (h : (1#64).ult (BitVec.ofNat 64 φ) = true) (h2 : φ < 2 ^ 64) : 2 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
  omega

/-- A live expression node is not handle 0 and lies below `2^32`. -/
theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; cases e <;> simp only [Node.words] <;> (try split) <;> omega
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rintro rfl
  exact absurd hs.1 (by decide)

/-! ## The callees' forms -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `kr_type_get(rdi h)` in the knot form at `fuelTop`: T1's probe `probeT fe e h`. -/
def typeGetK (probeT : EnvV → Bool → Handle → RM (Option Handle)) (ng : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := E1.regs, res := resOH, need := ng } (fun h fe e => probeT fe e h) fuelTop

/-- `kr_type_put(rdi h, rsi v)` in the knot form at `fuelTop`: T1's put `putT fe e h v`. -/
def typePutK (putT : EnvV → Bool → Handle → Handle → RM Unit) (np : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := HH.regs, res := resU, need := np } (fun x fe e => putT fe e x.a x.b) fuelTop

def xGetK (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle)) (ng : Nat) : Contract (KArgs V HF) :=
  rmC V { regs := fun σ x t => HF.regs σ x t ∧ x.f < 4, res := resOH, need := ng } (fun x fe e => probeX fe e x.f x.h) fuelTop

def xPutK (putX : EnvV → Bool → Nat → Handle → Handle → RM Unit) (np : Nat) : Contract (KArgs V HFV) :=
  rmC V { regs := fun σ x t => HFV.regs σ x t ∧ x.f < 4, res := resU, need := np } (fun x fe e => putX fe e x.f x.h x.v) fuelTop

/-- `kr_x_get(rdi h, rsi 4)`: the type that the term `h` was accepted at (`wantGetH`), 0 without one. Nothing is said of the answer's node: the caller compares it. -/
def wantGetK (ng : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := fun σ h t => t.regs.rdi.toBitVec.toNat = h ∧ t.regs.rsi.toBitVec.toNat = 4 ∧ LiveE σ.store h,
          res := fun (o : Option Handle) _ s => s.regs.rax.toBitVec.toNat = o.getD 0 ∧ o.getD 0 < 2 ^ 32, need := ng } (fun h fe e => wantGetH e fe h) fuelTop

/-- `kr_x_put(rdi h, rsi 4, rdx W)`: the type `W` is kept at the term `h` (`wantPut1H`), whatever the names in `W` are: its caller has asked that. -/
def wantPutK (np : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = 4 ∧ t.regs.rdx.toBitVec.toNat = x.b ∧ LiveE σ.store x.a ∧ LiveE σ.store x.b ∧
            (∀ f a, σ.store.viewE? x.a = some (.app f a) → (∃ ty b, σ.store.viewE? x.b = some (.lam ty b)) ∧ σ.store.lbr x.b = 0),
          res := resU, need := np } (fun x fe e => wantPut1H e fe x.a x.b) fuelTop

/-- `infer_body(rdi e, rsi io, rdx d)` at rank `n` over any view. -/
noncomputable def bodyR (L : Lim2) (n : Nat) : Contract (KArgs V HFD) :=
  rmC V { regs := HFD.regs, res := resH } (bodyM L K n) n

omit [XHost] in
theorem bodyC_eq (L : Lim2) (W : KView) [XHost] (n : Nat) :
    bodyC L W K n = bodyR (ConLecheX86.F2.Prove.F7.KView.withEnv W) K L n := rfl

theorem rmC.pull {α β γ : Type} {sig : KSig α γ} {sig' : KSig β γ} {m : α → EnvV → Bool → RM γ}
    {m' : β → EnvV → Bool → RM γ} {n : Nat} {l : Int64} (g : β → α)
    (hregs : ∀ σ b t, sig'.regs σ b t → sig.regs σ (g b) t) (hm : ∀ b fe e, m' b fe e = m (g b) fe e)
    (hres : ∀ v σ s, sig.res v σ s → sig'.res v σ s) (hx : ∀ b, sig'.xcells b = sig.xcells (g b))
    (hxa : ∀ b, sig'.xacc b → sig.xacc (g b)) (hneed : sig.need ≤ sig'.need)
    (h : (rmC V sig m n).Meets 0 l) : (rmC V sig' m' n).Meets 0 l := by
  refine Contract.Meets.refine h ?_
  intro y t mm R hargs hacc _
  refine ⟨{ y with a := g y.a }, emp, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  · show _ ⊢ (KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sig.xcells (g y.a) ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ emp
    rw [sepConj_emp, ← hx]
    exact SepProp.entails_refl _
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hargs
    exact ⟨h1, h2, hregs _ _ _ h3, h4, h5, h6, h7, Nat.le_trans (Nat.add_le_add_left hneed _) h8⟩
  · obtain ⟨a1, a2, a3⟩ := hacc
    exact ⟨a1, hxa _ a2, a3⟩
  · intro s
    rw [sepConj_emp]
    show (∃∗ v : γ, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
      ⌜m (g y.a) y.fe y.e y.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V y.fe x' σ' ∧ KGeom V y.x x' ∧
        y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img⌝ ∗
      (KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ sig.xcells (g y.a) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))) ⊢ _
    refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' =>
      Entails.sepExists_elim fun x' => Entails.sepExists_elim fun φ' => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ'
      (Entails.sepExists_right x' (Entails.sepExists_right φ' ?_)))
    refine Entails.pure_left fun ⟨q1, q2, q3⟩ => Entails.pure_right ⟨?_, hres _ _ _ q2, q3⟩ ?_
    · rw [hm]; exact q1
    · rw [hx]; exact SepProp.entails_refl _

def xGetAt (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle)) (f0 ng : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := fun σ h t => t.regs.rdi.toBitVec.toNat = h ∧ t.regs.rsi.toBitVec.toNat = f0 ∧ LiveE σ.store h,
          res := resOH, need := ng } (fun h fe e => probeX fe e f0 h) fuelTop

theorem xGetK.at {probeX : EnvV → Bool → Nat → Handle → RM (Option Handle)} {ng : Nat} {f0 : Nat} (hf0 : f0 < 4) {l : Int64}
    (h : (xGetK V probeX ng).Meets 0 l) : (xGetAt V probeX f0 ng).Meets 0 l :=
  rmC.pull V (fun h => (⟨h, f0⟩ : HF)) (fun _ _ _ h => And.intro h hf0) (fun _ _ _ => rfl) (fun _ _ _ h => h) (fun _ => rfl)
    (fun _ h => h) (Nat.le_refl _) h

/-! ## The knot view's read of T1 (the inline probe's premise) -/

def T1Inline (probeT : EnvV → Bool → Handle → RM (Option Handle)) : Prop :=
  ∀ (S B lim : BitVec 64) (φ : Nat) (fe : EnvV) (x : KImg V) (σ : RState) (h : Nat) (M : SepProp),
    KRep V fe x σ → LiveE σ.store h → KAcc V S B x →
    ∃ (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp),
      (KCells V S B x ∗ KnotWords S lim φ false ∗ M) = (ConLecheX86.F2.Prove.Kept.TypeGet.Cells S B a ∗ Fr) ∧
      a.h = h ∧ a.e = false ∧ h + 2 < a.us.length ∧
      (ConLecheX86.F2.Prove.Kept.smallU a.us h = false → h + 5 < a.us.length) ∧ a.us.length ≤ 2 ^ 32 ∧
      T1OK a.t1 ∧ a.n < 2 ^ 64 ∧ RdOK B (4 * a.us.length) ∧ T1Rd B a.t1 ∧
      (ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 →
        probeT fe false h σ = .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), σ) ∧
        LiveE σ.store (ConLecheX86.F2.Prove.Kept.TypeGet.plain a)) ∧
      (ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0 → a.n = 0 → probeT fe false h σ = .ok (none, σ))

/-! ## The cut table -/

inductive Cut (V : KView) where
  | entry
  /-- `infer__io`: after the guard, the fuel and the pushes, `io = 1` -/
  | io
  /-- `infer__out`: the answer `v` in `eax`, the model state, the image and `S_FUEL` -/
  | out (σp : RState) (xp : KImg V) (φp v : Nat)
  /-- `infer__slow`: after the guard and the fuel, the path through the call of `kr_type_get` -/
  | slow
  /-- `infer__miss`: the plain read of T1 (ghost `a`, frame `Fr`) is `0` -/
  | miss (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp)
  /-- `infer__probe`: the walk along the node's path in T1M stands at the place `d` (ghost `a`, frame `Fr`) -/
  | probe (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (d : Nat)

/-- What holds at `infer__io` besides the memory. -/
def IoPre (n : Nat) (y : KArgs V HFD) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rdi.toBitVec.toNat = y.a.i ∧ s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧
  y.a.f = true ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ 2 ≤ y.φ ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧
  KRep V y.fe y.x y.σ ∧ LiveE y.σ.store y.a.i ∧ KAcc V y.S y.B y.x

/-- What holds at `infer__out` besides the memory. -/
def OutPre (n : Nat) (y : KArgs V HFD) (t : MachineData) (σp : RState) (xp : KImg V) (φp v : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rax.toBitVec.toNat = v ∧
  y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
  StackArea y.lo t.regs.rsp.toBitVec ∧ inferM K n y.a y.fe y.e y.σ = .ok (v, σp) ∧ LiveE σp.store v ∧
  KRep V y.fe xp σp ∧ KGeom V y.x xp ∧ y.σ.store.Ext σp.store ∧ φp ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σp.store y.x.img xp.img

/-- What holds after the stack guard and the fuel step, while nothing is pushed (`infer__slow`, and the part of
`infer__miss`'s facts that is not T1's). -/
def FuelPre (n : Nat) (y : KArgs V HFD) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.r14.toBitVec = y.S ∧ s.regs.r15.toBitVec = y.B ∧
  HFD.regs y.σ y.a s ∧ KRep V y.fe y.x y.σ ∧ 2 ≤ y.φ ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
  KAcc V y.S y.B y.x ∧ StackArea y.lo s.regs.rsp.toBitVec

/-- What holds after the fuel step and before the stack guard, while nothing is pushed (`infer__probe`):
`FuelPre` without `y.lim ≤ rsp`. -/
def FuelPre0 (n : Nat) (y : KArgs V HFD) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.r14.toBitVec = y.S ∧ s.regs.r15.toBitVec = y.B ∧
  HFD.regs y.σ y.a s ∧ KRep V y.fe y.x y.σ ∧ 2 ≤ y.φ ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
  KAcc V y.S y.B y.x ∧ StackArea y.lo s.regs.rsp.toBitVec

/-- The memory after the fuel step while nothing is pushed, in the knot's form. -/
def FuelMem (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim (y.φ - 1) y.e ∗
    memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)

/-- T1's facts at the ghost `a` and the frame `Fr` (the inline probe's): the knot's cells are `a`'s beside `Fr`. -/
def T1Facts (probeT : EnvV → Bool → Handle → RM (Option Handle)) (y : KArgs V HFD) (t : MachineData)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) : Prop :=
  (KCells V y.S y.B y.x ∗ KnotWords y.S y.lim (y.φ - 1) false ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) =
    (ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∧
  a.h = y.a.i ∧ a.e = false ∧ y.a.f = false ∧ y.e = false ∧ y.a.i + 2 < a.us.length ∧
  (ConLecheX86.F2.Prove.Kept.smallU a.us y.a.i = false → y.a.i + 5 < a.us.length) ∧ a.us.length ≤ 2 ^ 32 ∧
  T1OK a.t1 ∧ a.n < 2 ^ 64 ∧ RdOK y.B (4 * a.us.length) ∧ T1Rd y.B a.t1 ∧
  (ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 →
    probeT y.fe false y.a.i y.σ = .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), y.σ) ∧
    LiveE y.σ.store (ConLecheX86.F2.Prove.Kept.TypeGet.plain a)) ∧
  (ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0 → a.n = 0 → probeT y.fe false y.a.i y.σ = .ok (none, y.σ))

/-- What holds at the probe head where the walk along the node's path in T1M stands at the place `p` (`XImg.At`, `r8` for `kr_type_get`'s `rdx`), before
the stack guard; the frame `Fr` holds the stack area (`kr_far_t1m`'s room is taken from it behind the guard). -/
def ProbePre (n : Nat) (probeT : EnvV → Bool → Handle → RM (Option Handle)) (y : KArgs V HFD) (t : MachineData)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (p : Nat) (s : MachineData) : Prop :=
  FuelPre0 V n y t s ∧ T1Facts V probeT y t a Fr ∧
  ConLecheX86.F2.Prove.Kept.smallU a.us y.a.i = true ∧ s.regs.rcx.toBitVec = a.t1.base ∧
  s.regs.rax.toBitVec.toNat = 8 * p ∧ ConLecheX86.Prove.Kept.XImg.At (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p ∧
  ∃ F0 : SepProp, Fr = (F0 ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat))

/-- What holds at `infer__miss`: T1's plain read is `0`. -/
def MissPre (n : Nat) (probeT : EnvV → Bool → Handle → RM (Option Handle)) (y : KArgs V HFD) (t : MachineData)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (s : MachineData) : Prop :=
  FuelPre V n y t s ∧ T1Facts V probeT y t a Fr ∧ ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0

def cuts (probeT : EnvV → Bool → Handle → RM (Option Handle)) (n : Nat) (y : KArgs V HFD) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "infer" | .io => "infer__io" | .out .. => "infer__out" | .slow => "infer__slow"
    | .miss .. => "infer__miss" | .probe .. => "infer__probe"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (inferC V K n).args y s ∧ (inferC V K n).acc y s
    | .io => IoPre V n y t
    | .out σp xp φp v => OutPre V K n y t σp xp φp v
    | .slow => FuelPre V n y t
    | .miss a Fr => MissPre V n probeT y t a Fr
    | .probe a Fr d => ProbePre V n probeT y t a Fr d
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
          ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
    | .io => fun _ => SepProp.Satisfies (FrameCells3 ra t ∗
        ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim (y.φ - 1) y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R))
    | .out _ xp φp _ => fun _ => SepProp.Satisfies (FrameCells3 ra t ∗
        ((KCells V y.S y.B xp ∗ KnotWords y.S y.lim φp y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R))
    | .slow => fun _ => SepProp.Satisfies (FuelMem V y R ra t)
    | .miss a Fr => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∗ R))
    | .probe a Fr _ => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .io => fun _ => 1
    | .out .. => fun _ => 0
    | .slow => fun _ => 2
    | .miss .. => fun _ => 3
    | .probe a _ p => fun _ => 4 + ConLecheX86.Prove.Kept.XImg.left (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p

end ConLecheX86.F2.Prove.F7.Infer.Entry
