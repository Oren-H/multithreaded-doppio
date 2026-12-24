import X86WP.Heap.Extra
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.M1.Layout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreCells StoreAcc StoreImg)
open ConLecheX86.Prove.View (WholeImg wT)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG topW EnvCellsR RecLiveW GrowsW LoOKW lo_growsW
  IfaceWholeLaws sat_pure_ofW fuelTop_lt)
open ConLecheX86.Prove.F1.Decl (RecAt declTag)

namespace ConLecheX86.Prove.F9.IfaceWholeM

section
variable [XHost] (O : Outer)

def AccW (M : LMap) (S B : BitVec 64) : Prop :=
  (RdOK S M.endB ∧ WrOK S 4096 ∧ WrOK (S + BitVec.ofNat 64 M.ib) M.cIb ∧ WrOK (S + 56623104#64) (8 * 135168) ∧
    WrOK (S + 58265664#64) 16 ∧ WrOK (S + BitVec.ofNat 64 (M.arena + 4 * M.arenaLimit)) (4 * (M.arenaWords - M.arenaLimit))) ∧
    B = S + BitVec.ofNat 64 M.arena

/-- From a region that may be written whole. -/
theorem AccW.of_wr {M : LMap} {S B : BitVec 64} (h : WrOK S M.endB) (hib : M.ib + M.cIb ≤ M.endB) (hr : 58720272 ≤ M.endB)
    (hl : M.arenaLimit ≤ M.arenaWords) (ha : M.arena + 4 * M.arenaWords ≤ M.endB) (hB : B = S + BitVec.ofNat 64 M.arena) : AccW M S B :=
  ⟨⟨RdOK.of_wr h, fun j hj => h j (by omega), h.sub _ _ hib, h.sub 56623104 (8 * 135168) (by omega), h.sub 58265664 16 (by omega),
    h.sub _ _ (by omega)⟩, hB⟩

def PureW (M : LMap) (S B : BitVec 64) (σ : St) (g : DG O) : Prop :=
  ConLecheX86.Prove.View.WholeM.WholeRep M (fvW σ) g.w σ.rs ∧
    (AccW M S B → ConLecheX86.Prove.View.WholeM.WholeAcc M S B g.w) ∧ g.phi ≤ ConLecheX86.Prove.F7.fuelTop ∧
    8192 + 4 * g.w.hs.length ≤ M.endB ∧ ConLecheX86.Prove.Store.TabsZeroOK g.w.img g.w.tv.gen

/-- What the view holds besides the reduction state, over the map. -/
def RestW (M : LMap) (S B : BitVec 64) (σ : St) (g : DG O) : SepProp :=
  ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o ∗ ⌜PureW O M S B σ g⌝

/-- **The view without the ENV_TOP word**, over the map. -/
def VRW (M : LMap) (S B : BitVec 64) (σ : St) (g : DG O) : SepProp :=
  StoreCells B S g.w.img ∗ wT.cells S g.w.tv ∗ EnvCellsR S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ ConLecheX86.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    RestW O M S B σ g

/-- **The view** over the map: the ENV_TOP word, then the rest. -/
def VW (M : LMap) (S B : BitVec 64) (σ : St) (g : DG O) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW O S B g) ∗ VRW O M S B σ g

theorem v_whole (M : LMap) (S B : BitVec 64) (σ : St) (g : DG O) :
    VW O M S B σ g = (ConLecheX86.Prove.View.WholeM.WholeCells M S B g.w ∗ RestW O M S B σ g) := by
  simp only [VW, VRW, topW, ConLecheX86.Prove.View.WholeM.WholeCells, ConLecheX86.Prove.View.wEnvCells, ConLecheX86.Prove.Env.EnvCells, EnvCellsR]
  ac_rfl

/-- **What the view's cells say of the state** over the map. -/
def InvW (M : LMap) (σ : St) (g : DG O) : Prop :=
  ConLecheX86.Prove.View.WholeM.WholeRep M (fvW σ) g.w σ.rs ∧ 8192 + 4 * g.w.hs.length ≤ M.endB

theorem inv_ofW (M : LMap) (S B : BitVec 64) (σ : St) (g : DG O) (m : Mem 64) (F : SepProp)
    (h : m ⊨ VW O M S B σ g ∗ F) : InvW O M σ g := by
  have e : (VW O M S B σ g ∗ F) = ((⌜PureW O M S B σ g⌝ ∗ (ConLecheX86.Prove.View.WholeM.WholeCells M S B g.w ∗
      ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o)) ∗ F) := by
    rw [v_whole]; simp only [RestW]; ac_rfl
  rw [e] at h
  obtain ⟨hr, -, -, hh, -⟩ := sat_pure_ofW h
  exact ⟨hr, hh⟩

end

/-- **THE declaration level's interface on the whole-state view, over the map `M`** (one instance per map). -/
def ifaceWhole [XHost] (M : LMap) (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB) : ConLecheX86.Prove.F9.Decl.Iface where
  P := theCheckerM3R rd room cap preB
  G := DG O
  V := VW O M
  top := topW O
  VR := VRW O M
  v_top _ _ _ _ := rfl
  DeclAt d k r := RecAt d.dw d.bw d.top k r
  tagOf := declTag
  tag_byte _ _ _ h := ConLecheX86.Prove.F1.Decl.DeclAt.tag h
  Acc := AccW M
  Live := fun σ _ r => RecLiveW σ r
  Grows := GrowsW O
  live_kind σ _ σ' _ r hl hg := L.live_kind σ σ' r hl hg.1
  basis_stable σ _ σ' _ r hl hg hk hb := L.basis_stable σ σ' r hl hg.1 hk hb
  cur := fun _ => 0
  CurOK := fun _ _ => True
  cur_lt _ _ _ := Nat.two_pow_pos 32
  cur_grows _ _ _ _ _ _ _ := trivial
  cur_gate _ _ _ _ := rfl
  LoOK := LoOKW O
  lo_grows := lo_growsW O
  Inv := InvW O M
  inv_of := inv_ofW O M

end ConLecheX86.Prove.F9.IfaceWholeM

/-! ## The axioms of what this file adds -/

/-! Axiom prints: bare in this commit; guarded from its build. -/
