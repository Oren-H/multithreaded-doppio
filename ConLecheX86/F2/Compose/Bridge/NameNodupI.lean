import ConLecheX86.F2.Compose.Bridge.MentAnyI
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KnotWords resB)
open ConLecheX86.F2.Prove.F7 (KCells)
open ConLecheX86.Prove.F11 (IbRoom)
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.Compose.Bridge.WalkFuelK (meets_refine_res)
open ConLecheX86.Compose.Bridge.MentAnyI (hsRO_facts hsRO_elim hsRO_intro u32s_map)
open ConLecheX86.Prove.F11.Nest (restrictC)
open ConLecheX86.F2.Prove.F11 (TierI ibC)

namespace ConLecheX86.F2.Compose.Bridge.NameNodupI

variable [XHost]

theorem nameNodupIC_of_nameNodupC (T : TierI) {nd : Nat} (hnd : 16 ≤ nd) {entry : Int64}
    (h : ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 entry) :
    (restrictC (ConLecheX86.F2.Prove.F11.G4.nameNodupIC T nd) (fun a => a.a.names.length < 2 ^ 60)).Meets 0
      entry := by
  refine meets_refine_res h ?_
  intro y t mm R hargs hacc hmem
  obtain ⟨⟨h14, h15, ⟨hdi, hsi0⟩, hrep, _, _, hneed, hroom⟩, hlen⟩ := hargs
  have hsi : t.noMem.regs.rsi.toBitVec.toNat = y.a.names.length := by first | exact hsi0 | exact hsi0.1
  obtain ⟨hka, _, _, harea⟩ := hacc
  obtain ⟨vs, hvs, hrd⟩ := hsRO_facts
    (P := (ConLecheX86.F2.Prove.F11.G4.nameNodupIC T nd).pre y t.noMem)
    (L := y.a.pA) (hs := y.a.names)
    (Q := KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))
    (by
      simp only [ConLecheX86.F2.Prove.F11.G4.nameNodupIC, ibC]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl)) hmem
  have hvs' : vs = u32s y.a.names := by rw [← hvs, u32s_map]
  subst hvs'
  have hb : ∀ x ∈ y.a.names, x < 2 ^ 32 := by
    intro x hx
    rw [← hvs] at hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact a.isLt
  have hlenu : (u32s y.a.names).length = y.a.names.length := List.length_map _
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  refine ⟨⟨y.a.pA, u32s y.a.names, y.lo⟩,
    KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ hf => hf.elim⟩
  ·
    simp only [restrictC, ConLecheX86.F2.Prove.F11.G4.nameNodupIC, ibC]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (hsRO_elim _ _))))) ?_
    simp only [ConLecheX86.Prove.F11.G0.nameNodupC, ConLecheX86.Prove.F11.G0.StackMem]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  ·
    refine ⟨hdi, ?_, ?_, ?_⟩
    · rw [hlenu]; exact hsi
    · rw [hlenu]; exact hlen
    · show y.lo.toNat + 16 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    exact ⟨hrd, harea⟩
  ·
    intro s hres
    have hres' : resB (nameNodup y.a.names) y.σ s := by
      have hr : s.regs.rax.toBitVec.toNat = (nameNodup ((u32s y.a.names).map BitVec.toNat)).toNat := hres
      show s.regs.rax.toBitVec.toNat = _
      rw [hr, hvs]
    simp only [ConLecheX86.Prove.F11.G0.nameNodupC, ConLecheX86.Prove.F11.G0.StackMem, restrictC,
      ConLecheX86.F2.Prove.F11.G4.nameNodupIC, ibC]
    refine Entails.sepExists_right (nameNodup y.a.names) (Entails.sepExists_right y.σ
      (Entails.sepExists_right y.x (Entails.sepExists_right y.φ (Entails.sepExists_right y.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro ⟨rfl, hres', hrep,
      ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩, hka,
      Store.Ext.refl _,
      Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, Nat.le_refl _, hroom⟩)
    simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (hsRO_intro hb (by rw [← hlenu]; exact hrd))))))
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)

theorem nameNodupIC_of_nameNodupC' (T : TierI) {nd : Nat} (hnd : 16 ≤ nd)
    (hb : ∀ (σ : RState) (a : ConLecheX86.Prove.F11.G4.NnA) (t : MachineData),
      ConLecheX86.Prove.F11.G4.NnA.regs σ a t → a.names.length < 2 ^ 60)
    {entry : Int64} (h : ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.G4.nameNodupIC T nd).Meets 0 entry := by
  intro x R ra t hcall hargs hacc hstk
  exact nameNodupIC_of_nameNodupC T hnd h x R ra t hcall ⟨hargs, hb x.σ x.a t.noMem hargs.2.2.1⟩ hacc hstk

end ConLecheX86.F2.Compose.Bridge.NameNodupI
