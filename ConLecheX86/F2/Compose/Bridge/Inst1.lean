import ConLecheX86.Compose.Bridge.Inst1
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-- The view's geometry from the call grows by a knot call's step. -/
theorem igeom_kgeom (T : ConLecheX86.F2.Prove.F11.TierI) {x0 x x' : KImg T.V} (h : IGeom T x0 x) (hk : KGeom T.V x x') : IGeom T x0 x' :=
  ⟨ConLecheX86.F2.Prove.F7.Geom.trans h.1 hk.1, T.V.tGeom_trans h.2.1 hk.2.1, hk.2.2.2.1.trans h.2.2.1,
    T.V.keptGeom_trans h.2.2.2.1 hk.2.2.2.2,
    T.V.envG_trans h.2.2.2.2 (by rw [hk.2.2.1]; exact T.V.envG_refl _)⟩

variable [XHost]

/-- `wk_cells` at an image of the view's own type. -/
theorem wk_cells_img (T : ConLecheX86.F2.Prove.F11.TierI) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64) (nw : Nat)
    (B S : BitVec 64) (wi : (Wk T fe σ0 x0 φ0 lim nw).Img) :
    (Wk T fe σ0 x0 φ0 lim nw).cells B S wi = (KCells T.V S B wi.x ∗ KnotWords S lim wi.φ false) :=
  wk_cells T fe σ0 x0 φ0 lim nw B S wi

theorem inst1WC_of_inst1C (T : ConLecheX86.F2.Prove.F11.TierI) {nd nw : Nat} (hnd : nd ≤ nw) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V)
    {φ0 : Nat} (hφ0 : φ0 ≤ fuelTop) (lim : BitVec 64) {d : Nat} {l : Int64}
    (hm : (ConLecheX86.F2.Prove.F11.Dread.inst1C T nd).Meets d l) :
    (@ConLecheX86.F2.Prove.F11.G0.inst1WC _ RState T.I (Wk T fe σ0 x0 φ0 lim nw)).Meets d l := by
  letI : IndCtx RState := T.I
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨hrep, hx0, hgeo, hφ, hpk0⟩, _, ⟨_, _, hle, hlv⟩, hlok, hneed⟩ := hargs
  obtain ⟨hka, hsa⟩ := hacc
  refine ⟨(⟨t.regs.r14.toBitVec, t.regs.r15.toBitVec, fe, y.wi.x, { σ0 with store := IndCtx.store y.s }, y.wi.φ,
      false, y.lo, lim, ⟨t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat, t.regs.rdx.toBitVec.toNat⟩⟩ :
      KArgs T.V HHN), emp,
    ?_, ⟨rfl, rfl, ⟨rfl, rfl, rfl, hle, hlv⟩, hrep, Nat.le_trans hφ hφ0, Nat.le_trans hφ hφ0, hlok,
      Nat.le_trans (Nat.add_le_add_left hnd _) hneed⟩, ⟨hka, trivial, hsa⟩, ?_, fun _ _ => trivial,
    fun _ _ he => he⟩
  ·
    show (Wk T fe σ0 x0 φ0 lim nw).cells t.regs.r15.toBitVec t.regs.r14.toBitVec y.wi ∗ G0.StackMem y.lo t.noMem ⊢
      (KCells T.V t.regs.r14.toBitVec t.regs.r15.toBitVec y.wi.x ∗ KnotWords t.regs.r14.toBitVec lim y.wi.φ false ∗
        emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ emp
    rw [wk_cells_img]
    simp only [G0.StackMem, SepProp.sepConj_assoc]
    xentU
  ·
    intro s
    show (∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat,
        ⌜@instantiate1FastF2 RState T.I coreWalkFuel t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
            t.regs.rdx.toBitVec.toNat { σ0 with store := IndCtx.store y.s } = .ok (v, σ') ∧ resH v σ' s ∧
          KRep T.V fe x' σ' ∧ KGeom T.V y.wi.x x' ∧
          ({ σ0 with store := IndCtx.store y.s } : RState).store.Ext σ'.store ∧ φ' ≤ y.wi.φ ∧
          ConLecheX86.F2.Prove.F7.KPadsKept ({ σ0 with store := IndCtx.store y.s } : RState).store σ'.store
            y.wi.x.img x'.img⌝ ∗
        (KCells T.V t.regs.r14.toBitVec t.regs.r15.toBitVec x' ∗ KnotWords t.regs.r14.toBitVec lim φ' false ∗
          emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat))) ∗ emp ⊢ _
    rw [sepExists_sepConj]; refine sepExists_elim fun v => ?_
    rw [sepExists_sepConj]; refine sepExists_elim fun σ' => ?_
    rw [sepExists_sepConj]; refine sepExists_elim fun x' => ?_
    rw [sepExists_sepConj]; refine sepExists_elim fun φ' => ?_
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun ⟨hrun, ⟨hrax, _⟩, hrep', hkg, hx', hφ', hpk⟩ => ?_
    unfold instantiate1FastF2 at hrun
    obtain ⟨st', hf, rfl⟩ := runStoreW_inv hrun
    rw [T.store_eq] at hf
    have hrun' := runStoreW_of (σ := RState) (s := y.s) (f := (inst1WF2 · t.regs.rdi.toBitVec.toNat
      t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat)) hf
    rw [← hrax] at hrun'
    rw [T.setStore_eq] at hrep' hx' hpk
    refine Entails.sepExists_right (IndCtx.setStore y.s st') (Entails.sepExists_right ⟨x', φ'⟩ ?_)
    refine entails_trans ?_ (SepProp.pure_intro ⟨hrun', ⟨?_, ?_, igeom_kgeom T hgeo hkg, Nat.le_trans hφ' hφ, ?_⟩,
      ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hkg, hlok⟩)
    · rw [wk_cells]
      simp only [G0.StackMem, SepProp.sepConj_assoc]
      xentU
    · show KRep T.V fe x' { σ0 with store := T.I.store (T.I.setStore y.s st') }
      rw [T.setStore_eq, T.store_eq]; exact hrep'
    · show σ0.store.Ext (T.I.store (T.I.setStore y.s st'))
      rw [T.setStore_eq, T.store_eq]; exact Store.Ext.trans hx0 hx'
    · show ConLecheX86.F2.Prove.F7.KPadsKept σ0.store (T.I.store (T.I.setStore y.s st')) x0.img x'.img
      rw [T.setStore_eq, T.store_eq]; exact ConLecheX86.F2.Prove.F7.KPadsKept.trans hx0 hx' hpk0 hpk

end ConLecheX86.F2.Compose.Bridge
