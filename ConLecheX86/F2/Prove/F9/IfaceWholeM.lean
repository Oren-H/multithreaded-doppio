import ConLecheX86.F2.Prove.F9.M3RU5
import X86WP.Heap.Extra
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.M1.Layout
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreCells2 StoreAcc2 StoreImg2)
open ConLecheX86.F2.Prove.View (WholeImg wT)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG topW RecLiveW GrowsW LoOKW lo_growsW IfaceWholeLaws)
open ConLecheX86.Prove.F9.IfaceWhole (fuelTop_lt)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR sat_pure_ofW)
open ConLecheX86.Prove.F1.Decl (RecAt declTag)

namespace ConLecheX86.F2.Prove.F9.IfaceWholeM
open_if_ns ConLecheX86.Prove.F9.IfaceWholeM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

section
variable [XHost] {L2 : Lim2} (O : Outer L2)

/-- **The pure part of the view over the map**; its last conjunct is the four tables' geometry, as in
`IfaceWhole.PureW` (so that `PureW_full` stays `rfl` after the `WholeRep` rewrite). -/
def PureW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (σ : St L2) (g : DG O) : Prop :=
  F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs ∧
    (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B → F2.Prove.View.WholeM.WholeAcc M S B g.w) ∧ g.phi ≤ ConLecheX86.Prove.F7.fuelTop ∧
    8192 + 4 * g.w.hs.length ≤ M.endB ∧ ConLecheX86.Prove.Store.TabsZeroOK2 g.w.img g.w.tv.gen

/-- What the view holds besides the reduction state, over the map. -/
def RestW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o ∗ ⌜PureW O M S B σ g⌝

/-- **The view without the ENV_TOP word**, over the map. -/
def VRW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  StoreCells2 B S g.w.img ∗ wT.cells S g.w.tv ∗ EnvCellsR S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    RestW O M S B σ g

/-- **The view** over the map: the ENV_TOP word, then the rest. -/
def VW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW O S B g) ∗ VRW O M S B σ g

theorem v_whole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (σ : St L2) (g : DG O) :
    VW O M S B σ g = (F2.Prove.View.WholeM.WholeCells M S B g.w ∗ RestW O M S B σ g) := by
  simp only [VW, VRW, topW, F2.Prove.View.WholeM.WholeCells, F2.Prove.View.wEnvCells, ConLecheX86.Prove.Env.EnvCells, EnvCellsR]
  ac_rfl

/-- **What the view's cells say of the state** over the map. -/
def InvW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (σ : St L2) (g : DG O) : Prop :=
  F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs ∧ 8192 + 4 * g.w.hs.length ≤ M.endB

theorem inv_ofW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (σ : St L2) (g : DG O) (m : Mem 64) (F : SepProp)
    (h : m ⊨ VW O M S B σ g ∗ F) : InvW O M σ g := by
  have e : (VW O M S B σ g ∗ F) = ((⌜PureW O M S B σ g⌝ ∗ (F2.Prove.View.WholeM.WholeCells M S B g.w ∗
      ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o)) ∗ F) := by
    rw [v_whole]; simp only [RestW]; ac_rfl
  rw [e] at h
  obtain ⟨hr, -, -, hh, -⟩ := sat_pure_ofW h
  exact ⟨hr, hh⟩

/-- The fuel of a layout whose pure part holds is a word. -/
theorem phi_lt_of_pureW {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {S B : BitVec 64} {σ : St L2} {g : DG O} (h : PureW O M S B σ g) :
    g.phi < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.2.2.1 fuelTop_lt

end

/-- **THE declaration level's interface on the whole-state view, over the map `M`** (one instance per map). -/
noncomputable def ifaceWhole [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLaws L2 rd room cap preB) : ConLecheX86.Prove.F9.Decl.Iface where
  P := ConLecheX86.F2.Link.theCheckerM3RU5 L2 rd room cap preB
  G := DG O
  V := VW O M
  top := topW O
  VR := VRW O M
  v_top _ _ _ _ := rfl
  DeclAt d k r := RecAt d.dw d.bw d.top k r
  tagOf := declTag
  tag_byte _ _ _ h := ConLecheX86.Prove.F1.Decl.DeclAt.tag h
  Acc := ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap
  Live := RecLiveW
  Grows := GrowsW O
  live_kind σ _ σ' _ r hl hg := L.live_kind σ σ' r hl hg.1
  basis_stable σ _ σ' _ r hl hg hk hb := L.basis_stable σ σ' r hl hg.1 hk hb
  LoOK := LoOKW O
  lo_grows := lo_growsW O
  Inv := InvW O M
  inv_of := inv_ofW O M

end ConLecheX86.F2.Prove.F9.IfaceWholeM

/-! ## The axioms of what this file adds -/

/-! Axiom prints: bare in this commit; guarded from its build. -/