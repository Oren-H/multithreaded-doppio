import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

theorem dropVarsIC_of_dropVarsC_fuel (T : ConLecheX86.F2.Prove.F11.TierI) {nd nw d : Nat} {l : Int64}
    (hnd : 32 + nw ≤ nd)
    (h : ∀ (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat), φ0 ≤ ConLecheX86.Prove.F7.fuelTop →
      ∀ (lim : BitVec 64),
      (@ConLecheX86.F2.Prove.F11.G0.dropVarsC _ RState T.I
        (ConLecheX86.F2.Compose.Bridge.Wk T fe σ0 x0 φ0 lim nw)).Meets d l) :
    (ConLecheX86.F2.Prove.F11.Tbl.dropVarsIC T nd).Meets d l := by
  intro y R ra t hcall hargs hacc hstk
  have hφ : y.φ ≤ ConLecheX86.Prove.F7.fuelTop := by
    obtain ⟨-, -, -, -, hφ, -⟩ := hargs
    exact hφ
  refine Contract.Meets.refine
    (c2 := { ConLecheX86.F2.Prove.F11.Tbl.dropVarsIC T nd with args := fun y' t' => y' = y ∧ (ConLecheX86.F2.Prove.F11.Tbl.dropVarsIC T nd).args y' t' })
    (h y.fe y.σ y.x y.φ hφ y.lim) ?_ y R ra t hcall ⟨rfl, hargs⟩ hacc hstk
  intro y' t' m R' ⟨hy, hargs'⟩ hacc' _
  subst hy
  obtain ⟨h14, h15, ⟨hrdi, hrsi, hlive⟩, hrep, -, hslack, hneed, hroom⟩ := hargs'
  obtain ⟨hkacc, -, -, hsa⟩ := hacc'
  have hwf : y'.σ.store.WF := hrep.1.wf
  have hwf2 : y'.σ.store.WF2 := hrep.1.wf2
  have he32 : t'.noMem.regs.rsi.toBitVec.toNat % 2 ^ 32 = y'.a.e := by
    rw [hrsi, Nat.mod_eq_of_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlive)]
  refine ⟨⟨y'.σ, ⟨y'.x, y'.φ⟩, y'.lo⟩, IbRoom y'.S y'.rb y'.rt y'.rl ∗ emp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show ConLecheX86.F2.Prove.F7.KCells T.V y'.S y'.B y'.x ∗ ConLecheX86.Prove.F7.KnotWords y'.S y'.lim y'.φ false ∗ IbRoom y'.S y'.rb y'.rt y'.rl ∗ emp ∗
        memRegion y'.lo (t'.noMem.regs.rsp.toBitVec.toNat - y'.lo.toNat) ⊢
      ((ConLecheX86.F2.Compose.Bridge.Wk T y'.fe y'.σ y'.x y'.φ y'.lim nw).cells t'.noMem.regs.r15.toBitVec t'.noMem.regs.r14.toBitVec
          ⟨y'.x, y'.φ⟩ ∗ G0.StackMem y'.lo t'.noMem) ∗ (IbRoom y'.S y'.rb y'.rt y'.rl ∗ emp)
    rw [wk_cells, h14, h15]
    simp only [G0.StackMem, SepProp.sepConj_assoc]
    xentU
  ·
    refine ⟨⟨?_, ?_, igeom_refl T _, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_eq _ _ _⟩, ?_, ?_, hslack, ?_⟩
    · show KRep T.V y'.fe y'.x { y'.σ with store := T.I.store y'.σ }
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
    show KAcc T.V t'.noMem.regs.r14.toBitVec t'.noMem.regs.r15.toBitVec y'.x
    rw [h14, h15]; exact hkacc
  ·
    intro s
    show (∃∗ s' : RState, ∃∗ wi' : WkImg T.V,
        ⌜@exprDropVarsF2 RState T.I t'.noMem.regs.rdi.toBitVec.toNat (t'.noMem.regs.rsi.toBitVec.toNat % 2 ^ 32) y'.σ =
            .ok (s.regs.rax.toBitVec.toNat, s') ∧
          (KRep T.V y'.fe wi'.x { y'.σ with store := T.I.store s' } ∧ y'.σ.store.Ext (T.I.store s') ∧
            IGeom T y'.x wi'.x ∧ wi'.φ ≤ y'.φ ∧
            ConLecheX86.F2.Prove.F7.KPadsKept y'.σ.store (T.I.store s') y'.x.img wi'.x.img) ∧
          KAcc T.V t'.noMem.regs.r14.toBitVec t'.noMem.regs.r15.toBitVec wi'.x ∧
          y'.lo.toNat + cStackSlack ≤ y'.lim.toNat⌝ ∗
        ((ConLecheX86.F2.Compose.Bridge.Wk T y'.fe y'.σ y'.x y'.φ y'.lim nw).cells t'.noMem.regs.r15.toBitVec t'.noMem.regs.r14.toBitVec wi' ∗
          G0.StackMem y'.lo t'.noMem)) ∗ (IbRoom y'.S y'.rb y'.rt y'.rl ∗ emp) ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun s' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun wi' => ?_
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun ⟨hrun, ⟨hk', hx', hg', hφ', hpk'⟩, hacc'', _⟩ => ?_
    rw [hrdi, he32] at hrun
    obtain ⟨st, rfl⟩ := dv_frame T _ hrun
    rw [T.store_eq] at hk' hx' hpk'
    obtain ⟨-, -, hlv⟩ := dv_live T hwf hlive hrun
    rw [h14, h15] at hacc''
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y'.σ with store := st }
      (Entails.sepExists_right wi'.x (Entails.sepExists_right wi'.φ (Entails.sepExists_right y'.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hrun, ⟨rfl, hlv⟩, hk', hg', hacc'', hx', hφ', hpk', Nat.le_refl _, hroom⟩)
    rw [wk_cells, h14, h15]
    dsimp only
    rw [Nat.sub_self, memRegion_zero]
    simp only [G0.StackMem, SepProp.sepConj_assoc]
    xentU
  · intro _ _; trivial
  · intro _ _ he; exact he

end ConLecheX86.F2.Compose.Bridge
