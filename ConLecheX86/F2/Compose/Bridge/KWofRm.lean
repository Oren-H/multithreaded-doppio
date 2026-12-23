import ConLecheX86.Compose.Bridge.KWofRm
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.F11.Iota.PartsOfForms
import X86WP.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B70
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.B70

variable [XHost]

theorem ibKW_of_rmC (T : ConLecheX86.F2.Prove.F11.TierI) {α β : Type} (sig : ISig α β) (m : α → EnvV → RM β)
    (wargs : IArgs T α → Prop) {d : Nat} {l : Int64}
    (hview : ∀ (x : α) (fe : EnvV) (v : β), sig.view x fe v = fe)
    (hout : ∀ (x : α) (v : β) (s : MachineData) (rt : BitVec 64), sig.out x v s rt rt = emp)
    (h : (rmC T.V (kSig sig) (fun x fe _ => m x fe) fuelTop).Meets d l) :
    (ibKW T sig m wargs).Meets d l := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨h14, h15, hregs, hrep, htop, hslack, hneed, hroom⟩, -⟩ := hargs
  obtain ⟨hkacc, -, hxacc, hsa⟩ := hacc
  refine ⟨ConLecheX86.F2.Prove.F11.IArgs.k (T := T) y y.a, IbRoom y.S y.rb y.rt y.rl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (sig.xcells y.a ∗ emp) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ sig.xcells y.a ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ IbRoom y.S y.rb y.rt y.rl
    simp only [SepProp.sepConj_emp, SepProp.sepConj_assoc]
    xentU
  ·
    exact ⟨h14, h15, hregs, hrep, htop, htop, hslack, hneed⟩
  ·
    exact ⟨hkacc, hxacc, hsa⟩
  ·
    intro s
    show (∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat,
        ⌜m y.a y.fe y.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep T.V y.fe x' σ' ∧ KGeom T.V y.x x' ∧
          y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img⌝ ∗
        (KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' false ∗ sig.xcells y.a ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))) ∗
      IbRoom y.S y.rb y.rt y.rl ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun σ' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun x' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun φ' => ?_
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun ⟨hrun, hres, hk', hg', hext, hφ', hpk⟩ => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' (Entails.sepExists_right y.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro
      ⟨⟨hrun, hres, by rw [hview]; exact hk', ConLecheX86.F2.Prove.F11.IGeom.of_kgeom (T := T) hg', ConLecheX86.F2.Prove.F7.KAcc.of_geom hkacc hg', hext, hφ',
        hpk, Nat.le_refl _, hroom⟩, hg'.2.2.1⟩)
    rw [hout]
    simp only [SepProp.sepConj_assoc]
    xentU
  · intro _ _; trivial
  · intro _ _ he; exact he

theorem ibKW_of_rmC_def (T : ConLecheX86.F2.Prove.F11.TierI) {α β : Type} (regs : RState → α → MachineData → Prop)
    (res : β → RState → MachineData → Prop) (xcells : α → SepProp) (xacc : α → Prop) (need : Nat)
    (m : α → EnvV → RM β) (wargs : IArgs T α → Prop) {d : Nat} {l : Int64}
    (h : (rmC T.V { regs := regs, res := res, xcells := xcells, xacc := xacc, need := need }
      (fun x fe _ => m x fe) fuelTop).Meets d l) :
    (ibKW T { regs := regs, res := res, xcells := xcells, xacc := xacc, need := need } m wargs).Meets d l :=
  ibKW_of_rmC T _ m wargs (fun _ _ _ => rfl)
    (fun _ _ _ rt => by
      show memRegion rt (rt.toNat - rt.toNat) = emp
      rw [Nat.sub_self, memRegion_zero]) h

/-- **A knot-form contract read through a map of the argument records**: a function that meets `rmC` over `α`
meets it over `α'` whenever every `α'` entry is an `α` entry with the same registers, cells and model, and asks
for at least as much stack. -/
theorem rmC_reindex {V : ConLecheX86.F2.Prove.F7.KView} {α α' β : Type} (sig : KSig α β) (sig' : KSig α' β)
    (m : α → EnvV → Bool → RM β) (m' : α' → EnvV → Bool → RM β) {n d : Nat} {l : Int64} (f : α' → α)
    (hregs : ∀ σ x t, sig'.regs σ x t → sig.regs σ (f x) t)
    (hres : ∀ v σ s, sig.res v σ s → sig'.res v σ s)
    (hxcells : ∀ x, sig'.xcells x = sig.xcells (f x))
    (hxacc : ∀ x, sig'.xacc x → sig.xacc (f x))
    (hneed : sig.need ≤ sig'.need)
    (hm : ∀ x fe e, m' x fe e = m (f x) fe e)
    (h : (rmC V sig m n).Meets d l) : (rmC V sig' m' n).Meets d l := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, hregs', hrep, hn, htop, hslack, hneed'⟩ := hargs
  obtain ⟨hkacc, hxacc', hsa⟩ := hacc
  refine ⟨{ y with a := f y.a }, emp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sig'.xcells y.a ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    rw [hxcells]
    simp only [SepProp.sepConj_emp]
    exact entails_refl _
  · exact ⟨h14, h15, hregs _ _ _ hregs', hrep, hn, htop, hslack, Nat.le_trans
      (Nat.add_le_add_left hneed _) hneed'⟩
  · exact ⟨hkacc, hxacc _ hxacc', hsa⟩
  · intro s
    show (∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
        ⌜m (f y.a) y.fe y.e y.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V y.fe x' σ' ∧ KGeom V y.x x' ∧
          y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img⌝ ∗
        (KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ sig.xcells (f y.a) ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))) ∗ emp ⊢ _
    rw [SepProp.sepConj_emp]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
      sepExists_elim fun φ' => ?_
    refine pure_elim fun ⟨hrun, hr, hk', hg', hext, hφ', hext_pk⟩ => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' ?_)))
    rw [hxcells]
    exact SepProp.pure_intro ⟨by rw [hm]; exact hrun, hres _ _ _ hr, hk', hg', hext, hφ', hext_pk⟩
  · intro _ _; trivial
  · intro _ _ he; exact he

theorem dropVarsKW_of_dropVarsK (T : ConLecheX86.F2.Prove.F11.TierI) {nd d : Nat} {l : Int64}
    (wargs : IArgs T ConLecheX86.Prove.F11.NE → Prop)
    (h : (rmC T.V ({ regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧
                       t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e,
                     res := resH, need := nd } : KSig ConLecheX86.Prove.F11.Iota.PartsOf.DVA Handle)
        (fun x _ _ => @ConLecheX86.Model.Ind.exprDropVarsF2 RState T.I x.n x.e) fuelTop).Meets d l) :
    (ibKW T (dvSig nd) (fun x _ => @ConLecheX86.Model.Ind.exprDropVarsF2 RState T.I x.n x.e) wargs).Meets d l := by
  refine ibKW_of_rmC T (dvSig nd) _ wargs (fun _ _ _ => rfl)
    (fun _ _ _ rt => by
      show memRegion rt (rt.toNat - rt.toNat) = emp
      rw [Nat.sub_self, memRegion_zero]) ?_
  exact rmC_reindex
    (sig := ({ regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧
                 t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e,
               res := resH, need := nd } : KSig ConLecheX86.Prove.F11.Iota.PartsOf.DVA Handle))
    (sig' := kSig (dvSig nd))
    (m := fun x _ _ => @ConLecheX86.Model.Ind.exprDropVarsF2 RState T.I x.n x.e)
    (m' := fun x _ _ => @ConLecheX86.Model.Ind.exprDropVarsF2 RState T.I x.n x.e)
    (f := fun x => ⟨x.n, x.e⟩) (fun _ _ _ hr => hr) (fun _ _ _ hr => hr)
    (fun _ => rfl) (fun _ hx => hx) (Nat.le_refl _) (fun _ _ _ => rfl) h

end ConLecheX86.F2.Compose.Bridge.B70
