import ConLecheX86.Compose.Bridge.Alloc
import ConLecheX86.F2.Prove.F11.G2.Forms
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

theorem allocIC_of_ibAllocC [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {l : Int64} (h : ibAllocC.Meets 0 l) :
    (ConLecheX86.F2.Prove.F11.G2.allocIC T nd).Meets 0 l := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨h14, -, hrdi, hrep, -, -, -, hroom⟩, -⟩ := hargs
  obtain ⟨hka, hra, -, -⟩ := hacc
  refine ⟨⟨y.rb, y.rt, y.rl⟩, KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗
    memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, hroom, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he⟩
  ·
    show KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      IbRoom t.noMem.regs.r14.toBitVec y.rb y.rt y.rl ∗ (KCells T.V y.S y.B y.x ∗
        KnotWords y.S y.lim y.φ false ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))
    rw [h14]
    xent
  ·
    show IbRoomAcc t.noMem.regs.r14.toBitVec y.rt y.rl
    rw [h14]; exact hra
  ·
    intro s
    show (⌜t.noMem.regs.rdi.toBitVec.toNat ≤ y.rl.toNat - y.rt.toNat ∧ s.regs.rax.toBitVec = y.rt⌝ ∗
        (IbRoom t.noMem.regs.r14.toBitVec y.rb (y.rt + BitVec.ofNat 64 (round8 t.noMem.regs.rdi.toBitVec.toNat))
            y.rl ∗ memRegion y.rt (round8 t.noMem.regs.rdi.toBitVec.toNat))) ∗
        (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢ _
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun ⟨hle, hrax⟩ => ?_
    rw [hrdi, h14] at *
    have hrl := y.rl.isLt
    have hr8 : round8 y.a.n ≤ y.rl.toNat - y.rt.toNat :=
      round8_le hle (by have := hroom.al_top; have := hroom.al_lim; have := hroom.le2; omega)
    have hm8 := round8_mod y.a.n
    have hrt' : (y.rt + BitVec.ofNat 64 (round8 y.a.n)).toNat = y.rt.toNat + round8 y.a.n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : round8 y.a.n < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hroom.le2; omega)]
    have hroom' : IbRoomOK y.rb (y.rt + BitVec.ofNat 64 (round8 y.a.n)) y.rl :=
      ⟨by rw [hrt']; have := hroom.le1; omega, by rw [hrt']; have := hroom.le2; omega,
        by rw [hrt']; have := hroom.al_top; omega, hroom.al_lim⟩
    refine Entails.sepExists_right () (Entails.sepExists_right y.σ (Entails.sepExists_right y.x
      (Entails.sepExists_right y.φ (Entails.sepExists_right (y.rt + BitVec.ofNat 64 (round8 y.a.n)) ?_))))
    refine entails_trans ?_ (SepProp.pure_intro ⟨⟨rfl, trivial, hrep, ⟨Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩, hka, Store.Ext.refl _,
      Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, by rw [hrt']; omega, hroom'⟩, rfl⟩)
    show _ ⊢ KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗
      IbRoom y.S y.rb (y.rt + BitVec.ofNat 64 (round8 y.a.n)) y.rl ∗ emp ∗
      (⌜s.regs.rax.toBitVec = y.rt ∧ (y.rt + BitVec.ofNat 64 (round8 y.a.n)).toNat = y.rt.toNat + round8 y.a.n⌝ ∗
        memRegion y.rt (round8 y.a.n)) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)
    rw [pure_sepConj_of_true ⟨hrax, hrt'⟩]
    xent

end ConLecheX86.F2.Compose.Bridge
