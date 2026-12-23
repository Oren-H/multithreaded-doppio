import ConLecheX86.Compose.Bridge.FormerShape
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F7.KFacts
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
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLeche (PropWhen)

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The bridge -/

variable [XHost]

/-- The knot's cells and words besides the arena words and the limit word: the frame of the call. -/
def FsFrame (T : ConLecheX86.F2.Prove.F11.TierI) (S B : BitVec 64) (x : KImg T.V) (φ : Nat) (e : Bool) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi) ∗
  (T.V.T.cells S x.tv ∗ T.V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    T.V.keptCells S B x.kept) ∗ FuelCell S φ ∗ TowerCell S e

theorem formerShapeG_of_formerShapeC (T : ConLecheX86.F2.Prove.F11.TierI) {nd d : Nat} {l : Int64} (hnd : 16 ≤ nd)
    (h : (@ConLecheX86.F2.Prove.F11.G0.formerShapeC _ RState T.I).Meets d l) :
    (ConLecheX86.F2.Prove.F11.G2.formerShapeG T nd).Meets d l := by
  refine meets_refine_res h ?_
  intro y t m R hargs hacc _
  obtain ⟨h14, h15, ⟨hrdi, hlive⟩, hrep, -, -, hslack, hneed⟩ := hargs
  obtain ⟨hka, -, hsa⟩ := hacc
  have hwf : y.σ.store.WF := hrep.1.wf
  have hty : t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32 = y.a.cv.type := by
    rw [← hrdi, BitVec.toNat_setWidth]
  refine ⟨⟨y.σ, y.x.img, 0#64, y.lim, y.lo⟩, FsFrame T y.S y.B y.x y.φ y.e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (ConLecheX86.F2.Prove.F11.G0.Arena t.noMem.regs.r15.toBitVec y.x.img ∗ ((t.noMem.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
        G0.StackMem y.lo t.noMem) ∗ FsFrame T y.S y.B y.x y.φ y.e
    rw [h14, h15]
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell, FsFrame, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, SepProp.sepConj_assoc]
    xentU
  ·
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (T.I.store y.σ).WF2 ∧ ArenaOK2 (T.I.store y.σ) y.x.img.us
      rw [T.store_eq]; exact ⟨hrep.1.wf2, hrep.1.arena⟩
    · show ((T.I.store y.σ).viewE? (t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome
      rw [T.store_eq, hty]; exact hlive
    · show y.lo.toNat + 16 ≤ t.noMem.regs.rsp.toBitVec.toNat
      have : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
      omega
    · show y.lo.toNat + 32 ≤ y.lim.toNat
      have : y.lo.toNat + cStackSlack ≤ y.lim.toNat := hslack
      unfold cStackSlack at this
      omega
  ·
    refine ⟨?_, ?_, hsa⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact RdOK.of_wr hka.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.sub (RdOK.of_wr hka.1.1) 56 8 (by decide)
  ·
    intro s hres
    obtain ⟨r, hfr, -, hrdx⟩ := hres
    dsimp only at hfr hrdx
    rw [hty] at hfr
    rw [T.store_eq] at hrdx
    obtain ⟨v, hz, hiff⟩ := @formerZ_run RState T.I y.a.cv y.σ r (by rw [T.store_eq]; exact hwf) hfr
    rw [T.store_eq] at hiff
    have hz2 := zOf_le y.σ.store r
    have hsw : (s.regs.rdx.toBitVec.setWidth 32 = 0#32 ↔ v.isNever = true) := by
      rw [hiff]
      constructor
      · intro h0
        have h1 := congrArg BitVec.toNat h0
        rw [BitVec.toNat_setWidth, hrdx] at h1
        simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
        omega
      · intro h0
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hrdx, h0]
        rfl
    show (ConLecheX86.F2.Prove.F11.G0.Arena t.noMem.regs.r15.toBitVec y.x.img ∗ ((t.noMem.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
        G0.StackMem y.lo t.noMem) ∗ FsFrame T y.S y.B y.x y.φ y.e ⊢
      ∃∗ v' : PropWhen, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat,
        ⌜@formerZ RState T.I y.a.cv y.σ = .ok (v', σ') ∧
          (s.regs.rdx.toBitVec.setWidth 32 = 0#32 ↔ v'.isNever = true) ∧ KRep T.V y.fe x' σ' ∧
          KGeom T.V y.x x' ∧ y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img⌝ ∗
        (KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ emp ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))
    refine Entails.sepExists_right v (Entails.sepExists_right y.σ (Entails.sepExists_right y.x
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hz, hsw, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)
    rw [h14, h15]
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell, FsFrame, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, SepProp.sepConj_assoc]
    xentU
  · intro _ _; trivial
  · intro _ _ he; exact he

end ConLecheX86.F2.Compose.Bridge
