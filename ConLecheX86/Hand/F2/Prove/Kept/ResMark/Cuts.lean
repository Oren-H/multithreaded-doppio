import X86WP.Loop.Tactic
import ConLecheX86.Hand.F2.Prove.Kept.ResMarkX
import ConLecheX86.Hand.F2.Prove.Kept.ResMark.Model
import ConLecheX86.Hand.F2.Prove.Kept.ResMark.Code
import ConLecheX86.Hand.F2.Prove.Kept.MarkByte
import ConLecheX86.F2.Prove.Kept.ResWalkLemmas
import ConLecheX86.M4a.WalksLink
import ConLecheX86.Prove.Kept.Ret
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.LitView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.F2.Prove.Kept.Fresh

namespace ConLecheX86.Hand.F2.Prove.Kept.ResMark
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

/-- The kinds of nodes with a label of their own. -/
inductive Arm
  | two | const | proj | lett | nat | str

/-- The nodes of an arm. -/
def Arm.Is : Arm → NodeE → Prop
  | .two, v => ∃ f a, Bin v f a
  | .const, v => ∃ c us, v = .const c us
  | .proj, v => ∃ sn i e, v = .proj sn i e
  | .lett, v => ∃ ty w b, v = .letE ty w b
  | .nat, v => ∃ w, v = .natLit w
  | .str, v => ∃ w, v = .strLit w

inductive Cut
  | entry
  | node (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle)
  | kind (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle) (v : NodeE)
  | arm (a : Arm) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle) (v : NodeE)
  | both (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (k1 k2 : Handle)
  | second (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (k1 k2 : Handle)
  | one (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (k : Handle)
  | pop (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64)
  | no (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64)

def Marks (x : RArgs) (M : HSet) (us : List (BitVec 32)) : Prop := ArenaOK2 { x.st with res := M } us ∧ FreshW x.st x.us us

/-- The walk's law at the ghost of the call. -/
abbrev WInv (x : RArgs) (M : HSet) (W P : List Handle) : Prop := Inv { x.st with res := {} } x.V x.lN x.lS x.h x.vis M W P

/-- A node decodes with the marks or without them. -/
theorem dec0 (st : Store) (c : Handle) : ({ st with res := {} } : Store).decodeE c = st.decodeE c := ConLecheX86.Link.decodeE_res st {} c

/-- A node that waits or is to be looked at decodes. -/
theorem WInv.dec {x : RArgs} {M : HSet} {W P : List Handle} (h : WInv x M W P) {k : Handle} (hk : k ∈ W ∨ k ∈ P) : (x.st.decodeE k).isSome = true := by
  rw [← dec0]; exact (h.todo k hk).2.1

/-- The memory: the return cell, the arena's units, the two words of the state block, the free stack, the nodes that wait, the root, the frame. -/
def WMem (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec us) ∗ (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗
    (memRegion x.lo (p.toNat - x.lo.toNat) ∗ ((p ↦₆₄* (W.map (BitVec.ofNat 64))) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ R))))))

variable [XHost]

/-- What the walk keeps from its entry `t`. -/
structure Stat (x : RArgs) (t : MachineData) : Prop where
  wf : x.st.WF2
  ar : ArenaOK2 { x.st with res := x.vis } x.us
  name : NameOK x.st x.V x.us
  l0 : x.lit.getLsbD 0 = x.lN
  l1 : (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.lS
  dec : (x.st.decodeE x.h).isSome = true
  lim : x.lo.toNat + 16 ≤ x.lim.toNat
  wrB : RdOK t.regs.r15.toBitVec (4 * x.us.length)
  rdS : RdOK t.regs.r14.toBitVec 4096
  stk : StackArea x.lo t.regs.rsp.toBitVec
  new : x.vis.contains x.h = false
  rdi : t.regs.rdi.toBitVec.toNat = x.h
  kw : ConLecheX86.Prove.Store.KeptWr t.regs.r15.toBitVec x.st

/-- The registers inside the walk. -/
structure RegK (x : RArgs) (t s : MachineData) (W : List Handle) (p : BitVec 64) : Prop where
  rsp : s.regs.rsp.toBitVec = p
  top : p.toNat + 8 * W.length + 8 = t.regs.rsp.toBitVec.toNat
  low : x.lo.toNat ≤ p.toNat
  rdx : s.regs.rdx.toBitVec = t.regs.rsp.toBitVec
  rsi : s.regs.rsi.toBitVec = t.regs.rdi.toBitVec
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false

/-- The turns that are left. -/
def turns (x : RArgs) (M : HSet) (W : List Handle) : Nat := 16 * left M (x.h + 1) + 2 * W.length

def cuts (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "res_mark" | .node .. => "res_mark__node" | .kind .. => "res_mark__t" | .both .. => "res_mark__both" | .second .. => "res_mark__second" | .one .. => "res_mark__one" | .pop .. => "res_mark__pop" | .no .. => "res_mark__no"
    | .arm .two .. => "res_mark__two" | .arm .const .. => "res_mark__const" | .arm .proj .. => "res_mark__proj" | .arm .lett .. => "res_mark__let" | .arm .nat .. => "res_mark__nat"
    | .arm .str .. => "res_mark__str"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ resMarkX.args x t.noMem ∧ resMarkX.acc x t.noMem
    | .node M us W p c => fun s => RegK x t s W p ∧ Stat x t ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x M W [c] ∧ M.contains c = false ∧ (c = x.h ∨ M.contains x.h = true) ∧ Marks x M us
    | .kind M us W p c v => fun s => RegK x t s W p ∧ Stat x t ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x M W [c] ∧ M.contains c = false ∧ (M.insert c).contains x.h = true ∧
        x.st.viewE? c = some v ∧ (x.st.decodeE c).isSome = true ∧ c ≤ x.h ∧ Marks x (M.insert c) us
    | .arm a M us W p c v => fun s => RegK x t s W p ∧ Stat x t ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x M W [c] ∧ M.contains c = false ∧ (M.insert c).contains x.h = true ∧
        x.st.viewE? c = some v ∧ (x.st.decodeE c).isSome = true ∧ c ≤ x.h ∧ a.Is v ∧ Marks x (M.insert c) us
    | .both M us W p k1 k2 => fun s => RegK x t s W p ∧ Stat x t ∧ s.regs.rdi.toBitVec.toNat = k1 ∧ s.regs.rcx.toBitVec.toNat = k2 ∧ WInv x M W [k1, k2] ∧ k1 < x.h ∧ k2 < x.h ∧
        M.contains x.h = true ∧ Marks x M us
    | .second M us W p k1 k2 => fun s => RegK x t s W p ∧ Stat x t ∧ s.regs.rdi.toBitVec.toNat = k1 ∧ s.regs.rcx.toBitVec.toNat = k2 ∧ WInv x M W [k1, k2] ∧ k1 < x.h ∧ k2 < x.h ∧
        M.contains k2 = false ∧ M.contains x.h = true ∧ Marks x M us
    | .one M us W p k => fun s => RegK x t s W p ∧ Stat x t ∧ s.regs.rdi.toBitVec.toNat = k ∧ WInv x M W [k] ∧ M.contains x.h = true ∧ Marks x M us
    | .pop M us W p => fun s => RegK x t s W p ∧ Stat x t ∧ WInv x M W [] ∧ M.contains x.h = true ∧ Marks x M us
    | .no M us W p => fun s => RegK x t s W p ∧ Stat x t ∧ (∃ v, RwRes x false v) ∧ Marks x M us
  mem
    | .entry => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.us t.regs.rsp.toBitVec ∗ R))
    | .node _ us W p _ | .kind _ us W p _ _ | .arm _ _ us W p _ _ | .both _ us W p _ _ | .second _ us W p _ _ | .one _ us W p _ | .pop _ us W p | .no _ us W p => fun _ => Satisfies (WMem x R ra t us W p)
  meas
    | .entry => fun _ => turns x x.vis [] + 1
    | .node M _ W _ _ => fun _ => turns x M W
    | .kind M _ W _ c _ => fun _ => turns x (M.insert c) W + 8
    | .arm _ M _ W _ c _ => fun _ => turns x (M.insert c) W + 7
    | .both M _ W _ _ _ => fun _ => turns x M W + 4
    | .second M _ W _ _ _ | .one M _ W _ _ => fun _ => turns x M W + 3
    | .pop M _ W _ => fun _ => turns x M W + 1
    | .no .. => fun _ => 0

/-! ## The ways out -/

/-- A give-up. -/
theorem m_end {x : RArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : resMarkX.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl⟩, hm⟩

/-- A return with the answer `b`. -/
theorem m_ret {x : RArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b : Bool) (M : HSet) (us : List (BitVec 32))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : MkRes x b M ∧ st.regs.rax.toBitVec = (if b then 1#64 else 0#64) ∧ ArenaOK2 { x.st with res := M } us ∧ FreshW x.st x.us us)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x us t.regs.rsp.toBitVec ∗ R)) :
    resMarkX.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.Prove.Kept.leaf_ret (P := resMarkX.post x t.noMem st.noMem) rfl hrsp hdf hsaved hkept trivial ?_
  rw [memRegion_zero, SepProp.emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right (b, M, us) (SepProp.pure_intro hφ)

omit [XHost] in
/-- Words are bytes. -/
theorem words_region : ∀ (ws : List (BitVec 64)) (p : BitVec 64), 8 * ws.length ≤ 2 ^ 64 → (p ↦₆₄* ws) ⊢ memRegion p (8 * ws.length)
  | [], p, _ => by
    show emp ⊢ memRegion p 0
    rw [memRegion_zero]; exact entails_refl _
  | w :: ws, p, h => by
    rw [List.length_cons] at h
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega, memRegion_split p 8 (8 * ws.length) (by omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (words_region ws _ (by omega))

omit [XHost] in
/-- The stack given back. -/
theorem wmem_back {x : RArgs} {R : SepProp} {ra : Int64} {t : MachineData} {us : List (BitVec 32)} {W : List Handle} {p : BitVec 64}
    (ht : p.toNat + 8 * W.length + 8 = t.regs.rsp.toBitVec.toNat) (hl : x.lo.toNat ≤ p.toNat) :
    WMem x R ra t us W p ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x us t.regs.rsp.toBitVec ∗ R) := by
  unfold WMem rwCells
  generalize hr : t.regs.rsp.toBitVec = r at *
  have hrt := r.isLt
  have hlen : (W.map (BitVec.ofNat 64)).length = W.length := List.length_map _
  have e1 : memRegion x.lo (r.toNat - x.lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion x.lo ((r.toNat - 8) - x.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega)]
  have e2 : memRegion x.lo ((r.toNat - 8) - x.lo.toNat) = memRegion x.lo (p.toNat - x.lo.toNat) ∗ memRegion p (8 * W.length) := by
    rw [show (r.toNat - 8) - x.lo.toNat = (p.toNat - x.lo.toNat) + 8 * W.length by omega, memRegion_split _ _ _ (by omega)]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := p.isLt; omega
  rw [e1, e2]
  have h1 := words_region (W.map (BitVec.ofNat 64)) p (by omega)
  rw [hlen] at h1
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono h1 (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) ?_
  exact Entails.of_eq (by ac_rfl)

omit [XHost] in
/-- The room for one word more. -/
theorem free_split {lo p : BitVec 64} (h : lo.toNat + 8 ≤ p.toNat) :
    memRegion lo (p.toNat - lo.toNat) = memRegion (p - 8#64) 8 ∗ memRegion lo ((p - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e8 : (p - 8#64).toNat = p.toNat - 8 := by
    have := p.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e8]

/-- The stack's words may be read and written. -/
theorem Stat.wr {x : RArgs} {t : MachineData} (h : Stat x t) {q : BitVec 64} (h1 : x.lo.toNat ≤ q.toNat) (h2 : q.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat + 8) : WrOK q 8 := by
  obtain ⟨_, _, hw⟩ := h.stk
  refine hw.within ?_
  have := q.isLt; have := x.lo.isLt
  rw [BitVec.toNat_sub]; omega

/-! ## Facts of a node -/

variable {x : RArgs} {t : MachineData} {M : HSet} {us : List (BitVec 32)} {c : Handle} {v : NodeE}

/-- The units' number. -/
theorem units_of (hst : Stat x t) (h : Marks x M us) : us.length = x.us.length ∧ us.length ≤ 2 ^ 32 := by
  have h1 : us.length = x.st.cap := h.1.len
  have h2 := hst.wf.cap_le
  exact ⟨h.2.1, by omega⟩

/-- A node lies inside the arena. -/
theorem room (hst : Stat x t) (h : Marks x M us) (hv : x.st.viewE? c = some v) : c + 3 ≤ us.length ∧ c + (Node.e v).units ≤ us.length := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hs1, hs2⟩ := hst.wf.span c ent hent
  have hlen : us.length = x.st.cap := h.1.len
  have htop := hst.wf.top_le
  have hw3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; omega
  rw [hentv] at hw3 hs2
  simp only [Handle] at *
  omega

omit [XHost] in
/-- A node's bit is its mark. -/
theorem bit_of (h : Marks x M us) (hdc : (x.st.decodeE c).isSome = true) : (us.getD c 0#32 &&& 1024#32 = 0#32) ↔ M.contains c = true := by
  obtain ⟨vc, hvc⟩ := viewE_of_decodeE hdc
  obtain ⟨entc, hentc, _⟩ := nodes_of_viewE hvc
  exact nres_clear2 (h.1.node c entc hentc).1

omit [XHost] in
/-- Its fields. -/
theorem fields_of (h : Marks x M us) (hv : x.st.viewE? c = some v) : FieldsOK2 us c (.e v) := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  rw [← hentv]; exact (h.1.node c ent hent).2

omit [XHost] in
/-- The first byte's compare. -/
theorem tag_is (h : Marks x M us) (hv : x.st.viewE? c = some v) {k : Nat} (hk32 : k < 2 ^ 32) (hk : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD c 0#32)) = BitVec.ofNat 32 k) :
    tagOf (.e v) = k := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  rw [← hentv]; exact tag_of2 (h.1.node c ent hent).1 hk32 hk

omit [XHost] in
/-- **A mark more.** -/
theorem Marks.mark (hwf : x.st.WF2) (h : Marks x M us) (hv : x.st.viewE? c = some v) (hl : c < us.length) : Marks x (M.insert c) (us.set c (us.getD c 0#32 &&& ~~~1024#32)) := by
  obtain ⟨ent, hent, _⟩ := nodes_of_viewE hv
  exact ⟨ArenaOK2.mark hwf h.1 hent, FreshW.mark h.2 hent hl⟩

end ConLecheX86.Hand.F2.Prove.Kept.ResMark
