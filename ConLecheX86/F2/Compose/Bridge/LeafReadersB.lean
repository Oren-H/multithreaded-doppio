import ConLecheX86.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.DreadCallees
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Heap.LendContract
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.F2.Compose.Bridge.LeafReadersB
export ConLecheX86.Compose.Bridge.LeafReadersB (mem_u32s meets_resPost lpsNatC lends_ibList lpsNatC_meets)
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The W_IB list: owned cells lend read-only -/

/-! ## The handle looked for, as a cell of the u32 list -/

section L33

variable [XHost]

open ConLecheX86.Prove.F9.LpsHas (Args lpsHasC)

/-- The native ghost of a knot call of `lps_has`: the list's address, its cells, the handle in `edx`. -/
def lpsArgs (T : ConLecheX86.F2.Prove.F11.TierI) (y : KArgs T.V Leaf.XH) (t : MachineData) : Args :=
  ⟨y.a.X, Leaf.u32s y.a.xs, t.regs.rdx.toBitVec.setWidth 32⟩

theorem leafLpsHasK_of_lpsHasC (T : ConLecheX86.F2.Prove.F11.TierI) {entry : Int64} (h : lpsHasC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.lpsHasK T nd).Meets 0 entry := by
  refine Contract.Meets.refine (lpsNatC_meets h) ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hlen, hcell⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hka, hxa, -⟩ := hacc
  have hlenm : (Leaf.u32s y.a.xs).length = y.a.xs.length := List.length_map _
  have hsi' : t.regs.rsi.toBitVec = BitVec.ofNat 64 (Leaf.u32s y.a.xs).length := by
    rw [hlenm, ← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨lpsArgs T y t,
    KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat),
    ?_, ⟨hdi, hsi', rfl, by show (Leaf.u32s y.a.xs).length < 2 ^ 60; rw [hlenm]; omega⟩,
    ?_, ?_, fun _ _ => trivial, fun _ _ he => he.elim⟩
  ·
    show KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ IbList y.a.X (Leaf.u32s y.a.xs) ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (IbList y.a.X (Leaf.u32s y.a.xs) ∗ emp) ∗ _
    rw [sepConj_emp]
    xentU
  ·
    show X86WP.RdOK y.a.X (4 * (Leaf.u32s y.a.xs).length)
    rw [hlenm]; exact hxa
  ·
    intro s
    show (⌜lpsHasC.res (lpsArgs T y t) t.noMem s⌝ ∗ (IbList y.a.X (Leaf.u32s y.a.xs) ∗ emp)) ∗ _ ⊢ _
    rw [sepConj_emp, sepConj_assoc]
    refine pure_elim fun hr => ?_
    obtain ⟨hrax, -⟩ := hr
    have hdx' : (BitVec.setWidth 32 t.regs.rdx.toBitVec).toNat = y.a.h := hdx
    have hiff : (BitVec.setWidth 32 t.regs.rdx.toBitVec ∈ Leaf.u32s y.a.xs) ↔ y.a.h ∈ y.a.xs := by
      rw [show BitVec.setWidth 32 t.regs.rdx.toBitVec = BitVec.ofNat 32 y.a.h by
        rw [← hdx', BitVec.ofNat_toNat, BitVec.setWidth_eq]]
      exact mem_u32s hcell (by rw [← hdx']; exact (BitVec.setWidth 32 t.regs.rdx.toBitVec).isLt)
    have hrax' : s.regs.rax.toBitVec =
        if BitVec.setWidth 32 t.regs.rdx.toBitVec ∈ Leaf.u32s y.a.xs then 1#64 else 0#64 := hrax
    have hres : s.regs.rax.toBitVec.toNat = (y.a.xs.contains y.a.h).toNat := by
      rw [hrax']
      by_cases hmem : y.a.h ∈ y.a.xs
      · have h1 : BitVec.setWidth 32 t.regs.rdx.toBitVec ∈ Leaf.u32s y.a.xs := hiff.mpr hmem
        simp [h1, hmem]
      · have h1 : BitVec.setWidth 32 t.regs.rdx.toBitVec ∉ Leaf.u32s y.a.xs := fun hc => hmem (hiff.mp hc)
        simp [h1, hmem]
    refine Entails.sepExists_right (y.a.xs.contains y.a.h) (Entails.sepExists_right y.σ
      (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨rfl, hres, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)
    show IbList y.a.X (Leaf.u32s y.a.xs) ∗ KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ IbList y.a.X (Leaf.u32s y.a.xs) ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
    xentU

omit [XHost] in
theorem text_eq : ConLecheX86.Text.F2.fn.lps_has = ConLecheX86.Text.Lps.fn.lps_has := rfl

theorem leafLpsHasK_of_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lps_has k) (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.lpsHasK T nd).Meets 0 (Kraken.Labels.label! "lps_has") :=
  leafLpsHasK_of_lpsHasC T (ConLecheX86.Prove.F9.LpsHas.lps_has_meets (text_eq ▸ hk)) nd

end L33

section L32

variable [XHost]

theorem inst1IK_eq_inst1C (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) : ConLecheX86.F2.Prove.F11.Leaf.inst1IK T nd = ConLecheX86.F2.Prove.F11.Dread.inst1C T nd := rfl

theorem leafInst1IK_of_inst1C (T : ConLecheX86.F2.Prove.F11.TierI) {nd d : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Dread.inst1C T nd).Meets d entry) : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T nd).Meets d entry := by
  rw [inst1IK_eq_inst1C]; exact h

end L32

end ConLecheX86.F2.Compose.Bridge.LeafReadersB
