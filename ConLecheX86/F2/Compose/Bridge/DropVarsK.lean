import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Install
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-! ## The knot's store view with the environment image pinned -/

/-- **`Wk` with the environment image pinned and the tower flag free** (see the module doc). -/
def WkK (T : ConLecheX86.F2.Prove.F11.TierI) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64) (nw : Nat)
    (ee : Bool) : ConLecheX86.F2.Prove.F11.G0.SView where
  Img := WkImg T.V
  arena wi := wi.x.img.us
  rest B S wi := StoreRest B S wi.x.img ∗
    ((T.V.T.cells S wi.x.tv ∗ T.V.envCells S B wi.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) wi.x.hs ∗
      T.V.keptCells S B wi.x.kept) ∗ ConLecheX86.Prove.F7.KnotWords S lim wi.φ ee)
  ok st wi := (KRep T.V fe wi.x { σ0 with store := st } ∧ σ0.store.Ext st ∧ IGeom T x0 wi.x ∧
    wi.φ ≤ φ0 ∧ ConLecheX86.F2.Prove.F7.KPadsKept σ0.store st x0.img wi.x.img) ∧ wi.x.env = x0.env
  ok_arena _ _ h := h.1.1.1.arena
  acc B S wi := KAcc T.V S B wi.x
  need := nw
  lok _ lo := lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ lim.toNat

/-- The view's cells are the knot's cells and words, as `Wk`'s are. -/
theorem wkK_cells (T : ConLecheX86.F2.Prove.F11.TierI) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64) (nw : Nat)
    (ee : Bool) (B S : BitVec 64) (wi : WkImg T.V) :
    (WkK T fe σ0 x0 φ0 lim nw ee).cells B S wi = (KCells T.V S B wi.x ∗ ConLecheX86.Prove.F7.KnotWords S lim wi.φ ee) := by
  simp only [ConLecheX86.F2.Prove.F11.G0.SView.cells, WkK, ConLecheX86.F2.Prove.F7.KCells,
    ConLecheX86.F2.Compose.Bridge.storeCells_eq, SepProp.sepConj_assoc]

/-! ## The bridge -/

theorem dropVarsK_of_dropVarsC (T : ConLecheX86.F2.Prove.F11.TierI) {nd nw d : Nat} {l : Int64}
    (hnd : 32 + nw ≤ nd)
    (h : ∀ (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat), φ0 ≤ ConLecheX86.Prove.F7.fuelTop →
      ∀ (lim : BitVec 64) (ee : Bool),
        (@ConLecheX86.F2.Prove.F11.G0.dropVarsC _ RState T.I (WkK T fe σ0 x0 φ0 lim nw ee)).Meets d l) :
    (ConLecheX86.F2.Prove.F11.Iota.PartsOf.dropVarsK T nd).Meets d l := by
  intro y R ra t hcall hargs hacc hstk
  refine Contract.Meets.refine
    (c2 := { ConLecheX86.F2.Prove.F11.Iota.PartsOf.dropVarsK T nd with
             args := fun y' t' => y' = y ∧ (ConLecheX86.F2.Prove.F11.Iota.PartsOf.dropVarsK T nd).args y' t' })
    (h y.fe y.σ y.x y.φ hargs.2.2.2.2.2.1 y.lim y.e) ?_ y R ra t hcall ⟨rfl, hargs⟩ hacc hstk
  intro y' t' m R' ⟨hy, hargs'⟩ hacc' _
  subst hy
  obtain ⟨h14, h15, ⟨hrdi, hrsi, hlive⟩, hrep, -, hφtop, hslack, hneed⟩ := hargs'
  obtain ⟨hkacc, -, hsa⟩ := hacc'
  have hwf2 : y'.σ.store.WF2 := hrep.1.wf2
  have hwf : y'.σ.store.WF := hrep.1.wf
  have he32 : t'.noMem.regs.rsi.toBitVec.toNat % 2 ^ 32 = y'.a.e := by
    rw [hrsi, Nat.mod_eq_of_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlive)]
  refine ⟨⟨y'.σ, ⟨y'.x, y'.φ⟩, y'.lo⟩, emp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show ConLecheX86.F2.Prove.F7.KCells T.V y'.S y'.B y'.x ∗ ConLecheX86.Prove.F7.KnotWords y'.S y'.lim y'.φ y'.e ∗
        emp ∗ memRegion y'.lo (t'.noMem.regs.rsp.toBitVec.toNat - y'.lo.toNat) ⊢
      ((WkK T y'.fe y'.σ y'.x y'.φ y'.lim nw y'.e).cells t'.noMem.regs.r15.toBitVec
          t'.noMem.regs.r14.toBitVec ⟨y'.x, y'.φ⟩ ∗ ConLecheX86.Prove.F11.G0.StackMem y'.lo t'.noMem) ∗ emp
    rw [wkK_cells, h14, h15]
    simp only [ConLecheX86.Prove.F11.G0.StackMem, SepProp.sepConj_assoc]
    xentU
  ·
    refine ⟨⟨⟨?_, ?_, igeom_refl T _, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_eq _ _ _⟩, rfl⟩, ?_, ?_, hslack, ?_⟩
    · show ConLecheX86.F2.Prove.F7.KRep T.V y'.fe y'.x { y'.σ with store := T.I.store y'.σ }
      rw [T.store_eq]; exact hrep
    · show y'.σ.store.Ext (T.I.store y'.σ)
      rw [T.store_eq]; exact Store.Ext.refl _
    · show (T.I.store y'.σ).WF2
      rw [T.store_eq]; exact hwf2
    · show ((T.I.store y'.σ).viewE? (t'.noMem.regs.rsi.toBitVec.toNat % 2 ^ 32)).isSome
      rw [T.store_eq, he32]; exact hlive
    · show y'.lo.toNat + 32 + nw ≤ t'.noMem.regs.rsp.toBitVec.toNat
      have : y'.lo.toNat + nd ≤ t'.noMem.regs.rsp.toBitVec.toNat := hneed
      omega
  ·
    refine ⟨?_, hsa⟩
    show ConLecheX86.F2.Prove.F7.KAcc T.V t'.noMem.regs.r14.toBitVec t'.noMem.regs.r15.toBitVec y'.x
    rw [h14, h15]; exact hkacc
  ·
    intro s
    show (∃∗ s' : RState, ∃∗ wi' : WkImg T.V,
        ⌜@exprDropVarsF2 RState T.I t'.noMem.regs.rdi.toBitVec.toNat
              (t'.noMem.regs.rsi.toBitVec.toNat % 2 ^ 32) y'.σ = .ok (s.regs.rax.toBitVec.toNat, s') ∧
          ((ConLecheX86.F2.Prove.F7.KRep T.V y'.fe wi'.x { y'.σ with store := T.I.store s' } ∧
            y'.σ.store.Ext (T.I.store s') ∧ IGeom T y'.x wi'.x ∧ wi'.φ ≤ y'.φ ∧
            ConLecheX86.F2.Prove.F7.KPadsKept y'.σ.store (T.I.store s') y'.x.img wi'.x.img) ∧ wi'.x.env = y'.x.env) ∧
          ConLecheX86.F2.Prove.F7.KAcc T.V t'.noMem.regs.r14.toBitVec t'.noMem.regs.r15.toBitVec wi'.x ∧
          y'.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y'.lim.toNat⌝ ∗
        ((WkK T y'.fe y'.σ y'.x y'.φ y'.lim nw y'.e).cells t'.noMem.regs.r15.toBitVec
            t'.noMem.regs.r14.toBitVec wi' ∗ ConLecheX86.Prove.F11.G0.StackMem y'.lo t'.noMem)) ∗ emp ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun s' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun wi' => ?_
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun ⟨hrun, ⟨⟨hk', hx', hg', hφ', hpk'⟩, henv⟩, hacc'', _⟩ => ?_
    rw [hrdi, he32] at hrun
    obtain ⟨st, rfl⟩ := dv_frame T _ hrun
    rw [T.store_eq] at hk' hx' hpk'
    obtain ⟨-, -, hlv⟩ := dv_live T hwf hlive hrun
    rw [h14, h15] at hacc''
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right
      { y'.σ with store := st } (Entails.sepExists_right wi'.x (Entails.sepExists_right wi'.φ ?_)))
    refine entails_trans ?_ (SepProp.pure_intro
      ⟨hrun, ⟨rfl, hlv⟩, hk', ⟨hg'.1, hg'.2.1, henv, hg'.2.2.1, hg'.2.2.2.1⟩, hx', hφ', hpk'⟩)
    rw [wkK_cells, h14, h15]
    dsimp only
    simp only [ConLecheX86.Prove.F11.G0.StackMem, SepProp.sepConj_assoc]
    xentU
  · intro _ _; trivial
  · intro _ _ he; exact he

end ConLecheX86.F2.Compose.Bridge
