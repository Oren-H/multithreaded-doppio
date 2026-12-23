import ConLecheX86.FlushCone.Cap16.PromoteGoCuts
import ConLecheX86.FlushCone.Cap16.ScratchCarry
import ConLecheX86.FlushCone.Cap16.PartSrcBelow
import ConLecheX86.FlushCone.Cap16.PromoteLeafStep
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.Store.AccGrow

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16.GoLeafArms

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts
open ConLecheX86.Prove.Cap16.GoLeaf (arm_bvar)

/-! ## The node at the arm head -/

theorem shape_bvar {nd : Node} (h : tagOf nd = 1) : ∃ i, nd = .e (.bvar i) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

/-- A node fits the machine's fields (`WF.fits`). -/
theorem fits_of_node {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hn : st.node? h = some v) :
    v.fits = true := by
  unfold Store.node? at hn
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hn
  exact hwf.fits h ent he

theorem shape_sort {nd : Node} (h : tagOf nd = 3) : ∃ u, nd = .e (.sort u) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

theorem shape_lsucc {nd : Node} (h : tagOf nd = 17) : ∃ u, nd = .l (.succ u) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

theorem shape_lparam {nd : Node} (h : tagOf nd = 20) : ∃ u, nd = .l (.param u) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

theorem shape_strlit {nd : Node} (h : tagOf nd = 10) : ∃ u, nd = .e (.strLit u) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

theorem shape_nnum {nd : Node} (h : tagOf nd = 26) : ∃ p k, nd = .n (.num p k) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

theorem shape_lzero {nd : Node} (h : tagOf nd = 16) : nd = .l .zero := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

theorem shape_nanon {nd : Node} (h : tagOf nd = 24) : nd = .n .anonymous := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

theorem node_isSome {st : Store} {u : Handle} (h : (st.nodes[u]?).isSome = true) :
    (st.node? u).isSome = true := by
  simpa [Store.node?] using h

/-! ## What a node's one child is -/

theorem kid_sort {st : Store} (hwf : st.WF) {h u : Handle} (hn : st.node? h = some (.e (.sort u))) :
    (st.decodeL u).isSome = true := by
  have hold : st.decodeE h = (st.decodeL u).map ConLeche.Expr.sort :=
    ConLecheX86.Link.decodeE_view_lt (ConLecheX86.Link.viewE_of_node hn) (hwf.kids_lt hn)
  have hd : (st.decodeE h).isSome = true := hwf.decodes_of_node hn
  rwa [hold, Option.isSome_map] at hd

theorem kid_lsucc {st : Store} (hwf : st.WF) {h u : Handle} (hn : st.node? h = some (.l (.succ u))) :
    (st.decodeL u).isSome = true := by
  have hold : st.decodeL h = (st.decodeL u).map ConLeche.Level.succ :=
    ConLecheX86.Link.decodeL_view_lt (ConLecheX86.Link.viewL_of_node hn) (hwf.kids_lt hn)
  have hd : (st.decodeL h).isSome = true := hwf.decodes_of_node hn
  rwa [hold, Option.isSome_map] at hd

theorem kid_lparam {st : Store} (hwf : st.WF) {h u : Handle} (hn : st.node? h = some (.l (.param u))) :
    (st.decodeN u).isSome = true := by
  have hold : st.decodeL h = (st.decodeN u).map ConLeche.Level.param :=
    ConLecheX86.Link.decodeL_view_lt (ConLecheX86.Link.viewL_of_node hn) (hwf.kids_lt hn)
  have hd : (st.decodeL h).isSome = true := hwf.decodes_of_node hn
  rwa [hold, Option.isSome_map] at hd

theorem kid_strlit {st : Store} (hwf : st.WF) {h u : Handle} (hn : st.node? h = some (.e (.strLit u)))
    (hm : u < byteMark) : (st.decodeS u).isSome = true := by
  have hd : (st.decodeE h).isSome = true := hwf.decodes_of_node hn
  rwa [(ConLecheX86.Link.decodeE_of_view hwf (ConLecheX86.Link.viewE_of_node hn)).trans (ite_eq_left hm),
    Option.isSome_map] at hd

/-- The child of a byte array literal is a STRING node: it reads as bytes. -/
theorem kid_bytelit {st : Store} (hwf : st.WF) {h u : Handle}
    (hn : st.node? h = some (.e (.strLit (u + byteMark)))) : (st.decodeB u).isSome = true := by
  have hd : (st.decodeE h).isSome = true := hwf.decodes_of_node hn
  rwa [(ConLecheX86.Link.decodeE_of_view hwf (ConLecheX86.Link.viewE_of_node hn)).trans
    (ite_eq_right (Nat.not_lt.2 (Nat.le_add_left ..))), Nat.add_sub_cancel, Option.isSome_map] at hd

theorem kid_nnum {st : Store} (hwf : st.WF) {h p : Handle} {k : Nat} (hn : st.node? h = some (.n (.num p k))) :
    (st.decodeN p).isSome = true := by
  have hold : st.decodeN h = (st.decodeN p).map (ConLeche.Name.num · k) :=
    ConLecheX86.Link.decodeN_view_lt (ConLecheX86.Link.viewN_of_node hn) (hwf.kids_lt hn)
  have hd : (st.decodeN h).isSome = true := hwf.decodes_of_node hn
  rwa [hold, Option.isSome_map] at hd

/-! ## The literal arm: its tag, its bit 11 -/

theorem shape_natlit {nd : Node} (h : tagOf nd = 9) : ∃ v, nd = .e (.natLit v) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

theorem and2048_mod (a : Nat) : a % 2 ^ 32 &&& 2 ^ 11 = a &&& 2 ^ 11 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  by_cases hi : 11 = i
  · subst hi; simp
  · simp [hi]

theorem and2048_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 2048#32).toNat = w.toNat &&& 2048 := by
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact and2048_mod w.toNat

/-- Clear means `fld w 11 1 = 0`, so the literal is a small one by `NatBitOK`. -/
theorem small_of {w : BitVec 64} {v : Nat} (hb : (fld w 11 1 = 1) = (2 ^ 64 ≤ v))
    (h : BitVec.setWidth 32 w &&& 2048#32 = 0#32) : v < 2 ^ 64 := by
  have h2 := congrArg BitVec.toNat h
  rw [and2048_toNat] at h2
  have h3 : w.toNat.testBit 11 = false := by
    have := congrArg (fun z => z.testBit 11) h2
    simp only [Nat.testBit_and, BitVec.toNat_ofNat, Nat.zero_testBit] at this
    have e : (2048 : Nat).testBit 11 = true := by decide
    rw [e, Bool.and_true] at this
    exact this
  have hf : fld w 11 1 ≠ 1 := by
    unfold ConLecheX86.Prove.Store.fld
    rw [Nat.testBit_eq_decide_div_mod_eq] at h3
    simp only [decide_eq_false_iff_not] at h3
    simpa using h3
  have : ¬ (2 ^ 64 ≤ v) := by
    intro hv
    exact hf (by rw [hb]; exact hv)
  omega

/-! ## The literal word survives an intern -/

/-! ## The stack area -/

/-- The return cell of a call at the top of the area. -/
theorem area_split {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [memRegion_split_below (n := 8) h, e]

/-- The caller's frame out of a callee's frame at an end. -/
theorem drop_to {F R X : SepProp} {m : Mem 64} (h : F ⊢ R ∗ X) (hm : m ⊨ anyHeap ∗ F) : m ⊨ anyHeap ∗ R := by
  have h1 : m ⊨ anyHeap ∗ (R ∗ X) := Satisfies.mono (sepConj_mono_right h) hm
  have h2 : m ⊨ anyHeap ∗ (X ∗ R) := by rw [sepConj_comm R X] at h1; exact h1
  rw [← sepConj_assoc] at h2
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h2

theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

variable [XHost]

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

end ConLecheX86.Prove.Cap16.GoLeafArms
