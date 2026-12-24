import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.Hand.Lx.ModelT
import ConLecheX86.F2.Prove.F5c.LPModelG
import ConLecheX86.Hand.Lx.ModelG
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb stackCells_split)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.App

open ConLecheX86.Hand.Lx

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ConLecheX86.Hand.Lx

/-! ## The memory at an arm's cut, in the arm's own registers -/

/-- The store's cells besides the arena (`StoreCells2` = the arena units ∗ these). -/
def StoreRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

theorem storeCells_eq (B S : BitVec 64) (img : StoreImg2) :
    StoreCells2 B S img = X86WP.Heap.pointsToWords32 B img.us ∗ StoreRest S img := rfl

variable [XHost]

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

omit [XHost] in
/-- The callee's memory at the ghost value `LXArgs.at x ls`, written out. -/
theorem lpMem_at {V : Tables2} (x : GXArgs V) (ls : LS V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (gen : BitVec 32) (ws : List (BitVec 64)) :
    LPMem (LXArgs.at x ls).toLPArgs B S r img vi gen ws = StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗
      LimitCell S x.lim ∗ WalkCells S gen x.wbase ws ∗ StackCells x.lo r := rfl

/-- Opening an existential of a callee's post. -/
theorem wpS_open {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (SepProp.Satisfies (A ∗ (P a ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ ((∃∗ a, P a) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists A] at hp
  obtain ⟨a, hp⟩ := hp
  exact h a m ⟨hh, hp, hk⟩

/-- Taking the fact of a callee's post. -/
theorem wpS_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A C F : SepProp}
    (h : φ → wpS p Q E s (SepProp.Satisfies (A ∗ (C ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
theorem lp_iff {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} (hd : (st.decodeE c).isSome) :
    (img.us.getD c 0#32 &&& 512#32 = 0#32) ↔ st.hasLP c = false := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  obtain ⟨⟨res, hh⟩, -⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hok hv
  have hlp : (ConLecheX86.Prove.Store.fld ((img.us.getD c 0#32).setWidth 64) 9 1 = 1) = ((st.hdrD c).lp = true) := hh.lp
  have hlt := (img.us.getD c 0#32).isLt
  have hf : ConLecheX86.Prove.Store.fld ((img.us.getD c 0#32).setWidth 64) 9 1 = (img.us.getD c 0#32).toNat / 2 ^ 9 % 2 ^ 1 := by
    show (BitVec.setWidth 64 (img.us.getD c 0#32)).toNat / 2 ^ 9 % 2 ^ 1 = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (img.us.getD c 0#32).toNat < 2 ^ 64 by omega)]
  have e : (img.us.getD c 0#32 &&& 512#32).toNat = (img.us.getD c 0#32).toNat / 2 ^ 9 % 2 ^ 1 * 2 ^ 9 := by
    rw [BitVec.toNat_and, show (512#32).toNat = (2 ^ 1 - 1) <<< 9 by decide, and_mask]
  show _ ↔ (st.hdrD c).lp = false
  constructor
  · intro h0
    have h1 : (img.us.getD c 0#32).toNat / 2 ^ 9 % 2 ^ 1 = 0 := by
      have := congrArg BitVec.toNat h0
      rw [e] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega
    cases hb : (st.hdrD c).lp
    · rfl
    · have : ConLecheX86.Prove.Store.fld ((img.us.getD c 0#32).setWidth 64) 9 1 = 1 := by rw [hlp, hb]
      omega
  · intro h0
    have h1 : ConLecheX86.Prove.Store.fld ((img.us.getD c 0#32).setWidth 64) 9 1 ≠ 1 := fun h => by rw [hlp, h0] at h; cases h
    apply BitVec.eq_of_toNat_eq
    rw [e]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega

/-- A frame at a state whose kept registers, DF and `Kept` fields are those of a framed state. -/
theorem frame_mv {V : Tables2} {N n : Nat} {x : GXArgs V} {t s s' : MachineData} (hF : Frame V N x t n s)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.rbx = s.regs.rbx) (h3 : s'.regs.rbp = s.regs.rbp)
    (h4 : s'.regs.r12 = s.regs.r12) (h5 : s'.regs.r14 = s.regs.r14) (h6 : s'.regs.r15 = s.regs.r15)
    (h7 : s'.df = false) (h8 : X86WP.Mech.keptC 0 = 0) (h9 : X86WP.Mech.keptC 1 = 0)
    (h10 : X86WP.Mech.keptC 2 = 0) (h11 : X86WP.Mech.keptC 3 = 0) : Frame V N x t n s' := by
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, -, ⟨k1, k2, k3, k4⟩, hfa, hlim⟩ := hF
  exact ⟨by rw [h1]; exact hsp, h2.trans hbx, h3.trans hbp, h4.trans h12, h5.trans h14, h6.trans h15, h7,
    ⟨h8.trans k1, h9.trans k2, h10.trans k3, h11.trans k4⟩, hfa, hlim⟩

end ConLecheX86.Hand.Prove.F5c.ILPX.App

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.Hand.Lx

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX.App

variable [XHost]

end ConLecheX86.Hand.Prove.F5c.ILPX
