import ConLecheX86.Prove.F7.Infer.ProjModel
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.F7.Infer.GuardSig
import ConLecheX86.Prove.F7.LitK
import ConLecheX86.Prove.F5c.ConstAtC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.Infer.Body.Proj

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

/-! ## Loads inside a word list, by a fact the proof states (`RdAt`) -/

/-- A load of width `w` at `ea` inside the word list `ws` at `a` reads `v` (in every assertion that holds the list). -/
def RdAt [XHost] (a : BitVec 64) (ws : List (BitVec 64)) (ea : BitVec 64) (w : Width) (v : w.type) : Prop :=
  ∀ (P F : SepProp), (P ⊢ (a ↦₆₄* ws) ∗ F) → X86WP.MemRd (Satisfies P) ea w v

@[xside] theorem MemRd.of_rdAt [XHost] {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {w : Width}
    {v : w.type} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : RdAt a ws ea w v) : X86WP.MemRd (Satisfies P) ea w v :=
  hr P F h

/-! ## Small facts -/

theorem wpS_ent' [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The fields of a live expression node's words. -/
theorem fields_of_view {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : FieldsOK ws h (.e v) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have := (har.node h ent hn).2
  rw [he] at this; exact this

/-- A live expression node's machine-fit fact. -/
theorem fits_of_view {st : Store} (hwf : st.WF) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) :
    (Node.e v).fits = true := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have := hwf.fits h ent hn
  rw [he] at this; exact this

/-- The 56 bytes of locals as five words and the rest. -/
theorem locals_split (sp : BitVec 64) :
    memRegion sp 56 = memRegion sp 8 ∗ memRegion (sp + 8#64) 8 ∗ memRegion (sp + 16#64) 8 ∗
      memRegion (sp + 24#64) 8 ∗ memRegion (sp + 32#64) 8 ∗ memRegion (sp + 40#64) 16 := by
  rw [show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide)]
  have e1 : sp + BitVec.ofNat 64 8 = sp + 8#64 := rfl
  have e2 : sp + 8#64 + BitVec.ofNat 64 8 = sp + 16#64 := by bv_omega
  have e3 : sp + 16#64 + BitVec.ofNat 64 8 = sp + 24#64 := by bv_omega
  have e4 : sp + 24#64 + BitVec.ofNat 64 8 = sp + 32#64 := by bv_omega
  have e5 : sp + 32#64 + BitVec.ofNat 64 8 = sp + 40#64 := by bv_omega
  rw [e1, e2, e3, e4, e5]

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem natLT {a b : Nat} (h : a < b) : a < b := h

theorem live_of_decodeE {st : Store} {c : Handle} {E : ConLeche.Expr} (hd : st.decodeE c = some E) :
    LiveE st c := by
  show (st.viewE? c).isSome = true
  have hd' := hd
  rw [Store.decodeE.eq_def] at hd'
  cases hvb : st.viewE? c with
  | none =>
    rw [hvb] at hd'
    have h0 : (none : Option ConLeche.Expr) = some E := hd'
    cases h0
  | some _ => rfl

theorem bool_lt32 (f : Bool) : f.toNat < 2 ^ 32 := by cases f <;> decide

theorem stack_facts [XHost] {t s : MachineData} {lo lim : BitVec 64}
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64) (hlim : lim.toNat ≤ t.regs.rsp.toBitVec.toNat)
    (hslack : lo.toNat + cStackSlack ≤ lim.toNat) (harea : StackArea lo t.regs.rsp.toBitVec)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 ∧
      lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat + 88 ∧
      StackArea lo (s.regs.rsp.toBitVec - 8#64) ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 := by
  have hcs : cStackSlack = 1048576 := rfl
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsn, by omega, ?_, by omega⟩
  have h := harea.below (n := 96) (by omega)
  rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at h

/-- A handle that decodes as a name is a name node. -/
theorem name_node {st : Store} {h : Handle} {n : ConLeche.Name} (hd : st.decodeN h = some n) :
    ∃ v, st.node? h = some (.n v) := by
  have hi := ConLecheX86.Link.decodeN_inv hd
  cases n with
  | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN hi⟩
  | str p x => obtain ⟨_, _, hv, -⟩ := hi; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  | num p k => obtain ⟨_, hv, -⟩ := hi; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩

/-- The children of a live `proj` node: the name a name node, the struct below it and live. -/
theorem proj_kids {st : Store} (hwf : st.WF) {h sn i pe : Nat} (hv : st.viewE? h = some (.proj sn i pe)) :
    sn < h ∧ pe < h ∧ (∃ v, st.node? sn = some (.n v)) ∧ LiveE st pe := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨en, ee, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨sn', pe', hv', h1, h2, hd1, hd2⟩ := ConLecheX86.Link.decodeE_proj_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨h1, h2, name_node hd1, live_of_decodeE hd2⟩

/-- The children of a live `const` node: the name a name node, the level list a level-list node. -/
theorem const_kids {st : Store} (hwf : st.WF) {h c us : Nat} (hv : st.viewE? h = some (.const c us)) :
    c < h ∧ us < h ∧ (∃ v, st.node? c = some (.n v)) ∧ ∃ usL, st.viewLs? us = some usL := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨en, eus, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨c', us', hv', h1, h2, hd1, hd2⟩ := ConLecheX86.Link.decodeE_const_inv hE
  rw [hv] at hv'
  cases hv'
  obtain ⟨hs, hvs, -⟩ := ConLecheX86.Link.decodeLs_inv hd2
  exact ⟨h1, h2, name_node hd1, hs, hvs⟩

/-! ## The reads of the arm, in the normaliser's form -/

/-! ## The stack slot of a call to a leaf, carved from the stack area -/

theorem slot_split (lo sp : BitVec 64) (h : lo.toNat + 8 ≤ sp.toNat) :
    memRegion lo (sp.toNat - lo.toNat) =
      memRegion (sp - 8#64) 8 ∗ memRegion lo ((sp - 8#64).toNat - lo.toNat) := by
  have hsub : (sp - 8#64).toNat = sp.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) h, hsub]

/-! ## Native calls (`d = 0`): `spine_len`, `spine_fill`, the three lookups -/

section Calls

variable [XHost]

omit [XHost] in
theorem sat_open1 {α : Type} {A F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

end Calls

section CallKc

variable [XHost] (V : KView)

end CallKc

theorem proj_fits {st : Store} (hwf : st.WF) {h sn i pe : Nat} (hv : st.viewE? h = some (.proj sn i pe)) :
    i < 2 ^ 64 := by
  have := fits_of_view hwf hv
  have e : (Node.e (.proj sn i pe)).fits = decide (i < 2 ^ 64) := rfl
  rw [e] at this
  exact of_decide_eq_true this

/-- A state with three registers named by their values (after a call that returned them). -/
theorem state_regs3 {s' : MachineData} {a d c : BitVec 64} (ha : s'.regs.rax.toBitVec = a)
    (hd : s'.regs.rdx.toBitVec = d) (hc : s'.regs.rcx.toBitVec = c) :
    s' = { s' with regs := { s'.regs with rax := ⟨a⟩, rdx := ⟨d⟩, rcx := ⟨c⟩ } } := by
  subst ha hd hc; rfl

theorem base_off_ne0 {eb : BitVec 64} {p : Nat} (h0 : 0 < eb.toNat) (hb : eb.toNat + 8 * p < 2 ^ 64) :
    eb + BitVec.ofNat 64 (8 * p) ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

theorem findTable_mem {st : Store} {V : EnvV} {T : Handle} {tb : ProjTableH} (h : V.findTableV st T = some tb) :
    tb.structName = T ∧ tb ∈ V.base.tables.toList := by
  have h' : (if (V.findV st T).isSome then V.base.tables.toList.reverse.find? (·.structName == T) else none) =
      some tb := h
  split at h'
  · exact ⟨by simpa using List.find?_some h', List.mem_reverse.1 (List.mem_of_find?_eq_some h')⟩
  · cases h'

theorem hi32_fld (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> (8 * 4))) = BitVec.ofNat 64 (fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  delta fld
  omega

theorem lo32_fld (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = fld w 0 32 := by
  simp only [BitVec.toNat_setWidth]
  delta fld
  omega

theorem const_of_tag {v : NodeE} (h : BitVec.ofNat 32 (tagOf (.e v)) = 4#32) : ∃ c us, v = .const c us := by
  cases v <;> simp [tagOf] at h ⊢

set_option hygiene false in
/-- A jump to a give-up label `g` (`cl_reject`, `cl_decline`, `cl_exhausted`) closes the goal: `rmC.out_end`. -/
macro "xgive " g:term : tactic =>
  `(tactic| (xend; exact rmC.out_end _ $g h14 h15 (by first | rfl | exact hdf) hkept (end_any hm (by xent))))

section Proof

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The reduction state's cells, with the words the arm reads apart -/

/-- The environment's cells besides `S_ENV_BASE` and ENV's words. -/
def ERest (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

/-- The frame above the locals: the return cell and the four saved words. -/
def FrameTop (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec)

/-! ## The cut table: the arm's label and `infer_body__ret` -/

/-! ## The cut table: the arm's label, `infer_body__ptype`, `infer_body__pmiss` and `infer_body__ret` -/

inductive Cut (I : Type)
  | proj
  | ptype (te b nk pe : Nat) (x4 : I) (σ4 : RState) (φ4 : Nat)
  | pmiss (sn fi pe T us : Nat) (w0 : BitVec 64) (x2 : I) (σ2 : RState) (φ2 : Nat)
  | ret (v : Handle) (σ' : RState) (x' : I) (φ' : Nat)

end Proof

end ConLecheX86.Prove.F7.Infer.Body.Proj
