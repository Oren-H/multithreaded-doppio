import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.StreamClosedK
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KnotWords)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.StreamClosedK (meets_refine_res storeRest kRest kgeom_refl)

namespace ConLecheX86.F2.Compose.Bridge.PiResultG

/-- The knot's pre is the arena units beside the frame. -/
theorem pre_eq (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (X M : SepProp) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ X ∗ M) =
      ((X86WP.Heap.pointsToWords32 B x.img.us) ∗
        ((storeRest S x.img ∗ kRest V S B x) ∗ (KnotWords S lim φ e ∗ X ∗ M))) := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, storeRest, kRest, sepConj_assoc]

variable [XHost]

theorem piResultG_of_piResultC (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {entry : Int64}
    (h : (@ConLecheX86.F2.Prove.F11.G0.piResultC _ RState T.I).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.piResultG T nd).Meets 0 entry := by
  refine meets_refine_res h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hrdi, hlive⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hka, -, -⟩ := hacc
  have h15' : t.noMem.regs.r15.toBitVec = y.B := h15
  have hst : T.I.store y.σ = y.σ.store := T.store_eq y.σ
  have hrdi' : t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32 = y.a.e := by
    rw [← hrdi, BitVec.toNat_setWidth]
  refine ⟨⟨y.σ, y.x.img⟩, (storeRest y.S y.x.img ∗ kRest T.V y.S y.B y.x) ∗
    (KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show ConLecheX86.F2.Prove.F7.KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (X86WP.Heap.pointsToWords32 t.noMem.regs.r15.toBitVec y.x.img.us) ∗ _
    rw [h15', pre_eq]
    exact entails_refl _
  ·
    refine ⟨?_, ?_⟩
    · show (T.I.store y.σ).WF2 ∧ ArenaOK2 (T.I.store y.σ) y.x.img.us
      rw [hst]; exact ⟨hrep.1.wf2, hrep.1.arena⟩
    · show ((T.I.store y.σ).viewE? (t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome
      rw [hst, hrdi']; exact hlive
  ·
    show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
    rw [h15']; exact RdOK.of_wr hka.1.2.1
  ·
    intro s hr
    obtain ⟨r, hrun, hax⟩ := hr
    rw [hrdi'] at hrun
    show (X86WP.Heap.pointsToWords32 t.noMem.regs.r15.toBitVec y.x.img.us) ∗ _ ⊢ _
    rw [h15', ← pre_eq]
    exact Entails.sepExists_right r (Entails.sepExists_right y.σ (Entails.sepExists_right y.x
      (Entails.sepExists_right y.φ (SepProp.pure_intro
        ⟨hrun, hax, hrep, kgeom_refl T.V y.x, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩))))
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he.elim

end ConLecheX86.F2.Compose.Bridge.PiResultG
