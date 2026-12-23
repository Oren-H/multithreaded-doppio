import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec
import ConLecheX86.F2.Prove.F11.G4T.FieldsOfRokLend
import ConLecheX86.Pilot.WordArrays
import X86WP.Loop.Tactic
import X86WP.Heap.Lend
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsOf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf (code code_eq_text)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewFVarTy_apply ExprOpsAux.tagV)

/-! ## The model, one field at a time -/

section Model

variable {I : IndCtx RState}

end Model

/-! ## Frame and memory tools -/

set_option maxHeartbeats 1000000 in
/-- The eleven words below `r` (the four saves and the seven slots), and the area below them. -/
theorem frame11 {lo r : BitVec 64} (h : lo.toNat + 88 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 88#64) 8 ∗ (memRegion (r - 80#64) 8 ∗
      (memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
      (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 88#64).toNat - lo.toNat))))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 88) h]
  have hs : ∀ (b : BitVec 64) (k n : Nat), n = 8 + k → k + 8 ≤ 2 ^ 64 → memRegion b n = memRegion b 8 ∗
      memRegion (b + BitVec.ofNat 64 8) k := fun b k n hn hk => hn ▸ memRegion_split b 8 k (by omega)
  rw [hs _ 80 88 rfl (by decide), hs _ 72 80 rfl (by decide), hs _ 64 72 rfl (by decide),
    hs _ 56 64 rfl (by decide), hs _ 48 56 rfl (by decide), hs _ 40 48 rfl (by decide), hs _ 32 40 rfl (by decide),
    hs _ 24 32 rfl (by decide), hs _ 16 24 rfl (by decide), hs _ 8 16 rfl (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have e1 : r - 88#64 + 8#64 = r - 80#64 := by bv_omega
  have e2 : r - 88#64 + 16#64 = r - 72#64 := by bv_omega
  have e3 : r - 88#64 + 24#64 = r - 64#64 := by bv_omega
  have e4 : r - 88#64 + 32#64 = r - 56#64 := by bv_omega
  have e5 : r - 88#64 + 40#64 = r - 48#64 := by bv_omega
  have e6 : r - 88#64 + 48#64 = r - 40#64 := by bv_omega
  have e7 : r - 88#64 + 56#64 = r - 32#64 := by bv_omega
  have e8 : r - 88#64 + 64#64 = r - 24#64 := by bv_omega
  have e9 : r - 88#64 + 72#64 = r - 16#64 := by bv_omega
  have e10 : r - 88#64 + 80#64 = r - 8#64 := by bv_omega
  have e11 : r.toNat - 88 - lo.toNat = (r - 88#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  simp only [sepConj_assoc]

set_option maxHeartbeats 1000000 in
/-- The same frame, addressed from the stack pointer `r` of the body (`r + 88` the return cell). -/
theorem frame11s {lo r : BitVec 64} (h : lo.toNat + 88 ≤ (r + 88#64).toNat) :
    memRegion lo ((r + 88#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
      (memRegion (r + 40#64) 8 ∗ (memRegion (r + 48#64) 8 ∗ (memRegion (r + 56#64) 8 ∗
      (memRegion (r + 64#64) 8 ∗ (memRegion (r + 72#64) 8 ∗ (memRegion (r + 80#64) 8 ∗
        memRegion lo (r.toNat - lo.toNat))))))))))) := by
  rw [frame11 h]
  have e0 : r + 88#64 - 88#64 = r := by bv_omega
  have e1 : r + 88#64 - 80#64 = r + 8#64 := by bv_omega
  have e2 : r + 88#64 - 72#64 = r + 16#64 := by bv_omega
  have e3 : r + 88#64 - 64#64 = r + 24#64 := by bv_omega
  have e4 : r + 88#64 - 56#64 = r + 32#64 := by bv_omega
  have e5 : r + 88#64 - 48#64 = r + 40#64 := by bv_omega
  have e6 : r + 88#64 - 40#64 = r + 48#64 := by bv_omega
  have e7 : r + 88#64 - 32#64 = r + 56#64 := by bv_omega
  have e8 : r + 88#64 - 24#64 = r + 64#64 := by bv_omega
  have e9 : r + 88#64 - 16#64 = r + 72#64 := by bv_omega
  have e10 : r + 88#64 - 8#64 = r + 80#64 := by bv_omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

/-- The arena facts of a live expression node: its tag byte, its fields, its span. -/
theorem node_facts' {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) :
    (us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) ∧ FieldsOK2 us h (.e v) ∧ 1 ≤ h ∧
      h + 3 ≤ us.length ∧ us.length ≤ 2 ^ 32 := by
  have hsp := ConLecheX86.F2.Prove.F11.viewE_span hwf har hv
  have h3 : 3 ≤ (Node.e v).units := by
    have := ConLecheX86.Prove.F11.words_e_ge v
    unfold Node.units; split <;> omega
  have hcap := hwf.cap_le
  have hlen := har.len
  have hsp2 := hsp.2
  simp only [Handle] at *
  refine ⟨ConLecheX86.F2.Prove.F11.viewE_tag har hv, ConLecheX86.F2.Prove.F11.viewE_fields har hv, hsp.1,
    by omega, by omega⟩

/-- An `fvar` node's index fits in 32 bits (the store's `fits`). -/
theorem fvar_i_lt {st : Store} (hwf : st.WF2) {h i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    i < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have := hwf.fits h ent he
  rw [hn] at this
  simpa [Node.fits] using this

theorem tag_byte32' (w : BitVec 32) : (BitVec.setWidth 8 w).toNat = w.toNat % 256 := by
  simp [BitVec.toNat_setWidth]

theorem hi_unit' {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (h + 3) 0#32)).toNat = b := by
  have h1 := ConLecheX86.Prove.Store.toNat_u64AtU us (h + 2)
  rw [hf, show h + 2 + 1 = h + 3 by omega] at h1
  simp only [pack, BitVec.toNat_ofNat] at h1
  have : a + b * 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this] at h1
  have := (us.getD (h + 2) 0).isLt
  have := (us.getD (h + 3) 0).isLt
  rw [show (0#32 : BitVec 32) = 0 from rfl, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## Memory reshaping at the return -/

macro_rules
  | `(tactic| xcallK $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The cuts -/

section Cuts

variable [XHost] (T : TierI)

/-- The number of fields, of ih pairs, of members. -/
abbrev nF (a : IArgs T Args) : Nat := a.a.fvs.length
abbrev nI (a : IArgs T Args) : Nat := a.a.ihs.length
abbrev nK (a : IArgs T Args) : Nat := a.a.p.k

/-- The names list's address (after the `nF` KIND words) and the room's top after both allocations. -/
abbrev nA (a : IArgs T Args) : BitVec 64 := a.rt + BitVec.ofNat 64 (8 * nF T a)
abbrev top2 (a : IArgs T Args) : BitVec 64 := nA T a + BitVec.ofNat 64 (round8 (4 * nK T a))

/-- The member names as the text copies them (`MS_NAME`, the low half of word `5 t` of the member array). -/
def names (a : IArgs T Args) : List (BitVec 32) := (List.range (nK T a)).map fun t => lo32 a.a.mw (5 * t)

/-- The fields' u32 cells (`HsRO`'s list, fixed by the handles). -/
abbrev fvw (a : IArgs T Args) : List (BitVec 32) := a.a.fvs.map (BitVec.ofNat 32)

/-- The argument records, opened: SHAPE's words, the member words, the ih pairs' cells, the fields' cells. -/
def ro (a : IArgs T Args) : SepProp :=
  (a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.mw) ∗ (a.a.ihA ↦₃₂ᵣ* MinorSlot.ihWords a.a.ihs) ∗
    (a.a.fvA ↦₃₂ᵣ* fvw T a)

structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  ks : List ClassField
  top : BitVec 64

/-- The ghost after `ib_nest_occ`: the field's walked type, the answer, the image, the fuel word, the state. -/
structure H where
  w : Handle
  occ : Bool
  σ : RState
  x : KImg T.V
  φ : Nat

inductive Cut (T : TierI) | entry | names (j : Nat) | loop (g : G T) | w (g : G T) (w : Handle)
  | hits (g : G T) (h : H T) (j : Nat) | judge (g : G T) (h : H T) | occ (g : G T) (h : H T)

/-- The facts every cut keeps: the frame's place, the saved registers' state, the entry's arguments and access
facts, the argument records' access facts, the room's size. -/
def Base (nd : Nat) (a : IArgs T Args) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (fieldsOfC T nd).args a s0 ∧ (fieldsOfC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    RdOK a.a.pA (8 * a.a.hdr.length) ∧ RdOK (shMembers a.a.hdr) (8 * a.a.mw.length) ∧
    RdOK a.a.ihA (8 * nI T a) ∧ RdOK a.a.fvA (4 * nF T a) ∧
    a.rt.toNat + 8 * nF T a + round8 (4 * nK T a) ≤ a.rl.toNat ∧ (∀ f ∈ a.a.fvs, f < 2 ^ 32)

/-- The frame words (the return cell, the four saves, the seven slots) at the body's `rsp = r`. -/
def frameM (a : IArgs T Args) (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 88#64) ↦₆₄ ra.toBitVec) ∗ ((r + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 48#64) ↦₆₄ a.rt) ∗ ((r + 40#64) ↦₆₄ nA T a) ∗
    ((r + 32#64) ↦₆₄ BitVec.ofNat 64 (nF T a)) ∗ ((r + 24#64) ↦₆₄ a.a.fvA) ∗
    ((r + 16#64) ↦₆₄ BitVec.ofNat 64 (nI T a)) ∗ ((r + 8#64) ↦₆₄ a.a.ihA) ∗ (r ↦₆₄ a.a.pA)

/-- The memory of the names loop after `j` names. -/
def namesMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t s : MachineData) (j : Nat) : SepProp :=
  frameM T a ra t s.regs.rsp.toBitVec ∗ KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb (top2 T a) a.rl ∗ memRegion a.rt (8 * nF T a) ∗
    IbList (nA T a) ((names T a).take j) ∗
    memRegion (nA T a + BitVec.ofNat 64 (4 * j)) (round8 (4 * nK T a) - 4 * j) ∗
    ro T a ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The facts of the names loop after `j` names. -/
def NamesRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (j : Nat) : Prop :=
  Base T nd a t s ∧ j ≤ nK T a ∧ s.regs.r8.toBitVec.toNat = j ∧ s.regs.rax.toBitVec = nA T a ∧
    s.regs.rcx.toBitVec.toNat = nK T a ∧
    s.regs.rsi.toBitVec = shMembers a.a.hdr + BitVec.ofNat 64 (40 * j) ∧ IbRoomOK a.rb (top2 T a) a.rl

def loopMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (x : KImg T.V) (φ : Nat) :
    SepProp :=
  frameM T a ra t s.regs.rsp.toBitVec ∗ KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗
    IbRoom a.S a.rb g.top a.rl ∗ X86WP.Heap.pointsToWords32 a.rt (Env.Halves.halves (g.ks.map kindWord)) ∗
    memRegion (a.rt + BitVec.ofNat 64 (8 * g.i)) (8 * (nF T a - g.i)) ∗ IbList (nA T a) (names T a) ∗
    memRegion (nA T a + BitVec.ofNat 64 (4 * nK T a)) (g.top.toNat - (nA T a).toNat - 4 * nK T a) ∗
    ro T a ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The facts of the field loop (ghost `g`). -/
def LoopRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) : Prop :=
  Base T nd a t s ∧ g.i ≤ nF T a ∧ g.ks.length = g.i ∧ KindsOK g.ks ∧
    s.regs.rbx.toBitVec.toNat = g.i ∧ s.regs.r12.toBitVec = a.rt + BitVec.ofNat 64 (8 * g.i) ∧
    @ConLecheX86.Prove.F11.G4T.FieldsOf.Prefix T.I a.a.p a.a.ihs a.a.fvs a.σ g.i g.ks g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ KGeom T.V a.x g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    IbRoomOK a.rb g.top a.rl ∧ (top2 T a).toNat ≤ g.top.toNat

/-- The facts after `ib_nest_occ` (ghost `h`), the first `j` pairs scanned. -/
def HitsRegs (a : IArgs T Args) (s : MachineData) (g : G T) (h : H T) (j : Nat) : Prop :=
  g.i < nF T a ∧ s.regs.r13.toBitVec.toNat = h.w ∧
    @fvarTypeD RState T.I (a.a.fvs.getD g.i 0) g.σ = .ok (h.w, g.σ) ∧
    @nestOcc RState T.I a.a.p.memberNames 0 0 h.w g.σ = .ok (h.occ, h.σ) ∧
    KRep T.V a.fe h.x h.σ ∧ KGeom T.V g.x h.x ∧ g.σ.store.Ext h.σ.store ∧ h.φ ≤ g.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store h.σ.store g.x.img h.x.img ∧
    LiveE h.σ.store h.w ∧ s.regs.rbp.toBitVec.toNat = h.occ.toNat ∧
    j ≤ nI T a ∧ s.regs.rsi.toBitVec = a.a.ihA + BitVec.ofNat 64 (8 * j) ∧
    s.regs.rcx.toBitVec.toNat = nI T a - j ∧ s.regs.r8.toBitVec.toNat = (ConLecheX86.Prove.F11.G4T.FieldsOf.hitsJ a.a.ihs g.i j).length ∧
    s.regs.r9.toBitVec.toNat = ((ConLecheX86.Prove.F11.G4T.FieldsOf.hitsJ a.a.ihs g.i j).getD 0 default).2

/-- The facts at the judge (ghost `h`): every ih pair scanned, `r8` the count of the field's pairs, `r9` the class of
the first. -/
def JudgeRegs (a : IArgs T Args) (s : MachineData) (g : G T) (h : H T) : Prop :=
  g.i < nF T a ∧ s.regs.r13.toBitVec.toNat = h.w ∧
    @fvarTypeD RState T.I (a.a.fvs.getD g.i 0) g.σ = .ok (h.w, g.σ) ∧
    @nestOcc RState T.I a.a.p.memberNames 0 0 h.w g.σ = .ok (h.occ, h.σ) ∧
    KRep T.V a.fe h.x h.σ ∧ KGeom T.V g.x h.x ∧ g.σ.store.Ext h.σ.store ∧ h.φ ≤ g.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store h.σ.store g.x.img h.x.img ∧
    LiveE h.σ.store h.w ∧ s.regs.rbp.toBitVec.toNat = h.occ.toNat ∧
    s.regs.r8.toBitVec.toNat = (a.a.ihs.filter (·.1 == g.i)).length ∧
    s.regs.r9.toBitVec.toNat = ((a.a.ihs.filter (·.1 == g.i)).getD 0 default).2

omit [XHost] in
theorem names_length (a : IArgs T Args) : (names T a).length = nK T a := by
  simp [names]

omit [XHost] in
theorem names_get (a : IArgs T Args) (j : Nat) (hj : j < nK T a) :
    (names T a)[j]'(by rw [names_length]; exact hj) = lo32 a.a.mw (5 * j) := by
  simp [names]

omit [XHost] in
theorem names_snoc (a : IArgs T Args) (j : Nat) (hj : j < nK T a) :
    IbList (nA T a) ((names T a).take (j + 1)) =
      IbList (nA T a) ((names T a).take j) ∗ ((nA T a + BitVec.ofNat 64 (4 * j)) ↦₃₂ lo32 a.a.mw (5 * j)) := by
  have hj' : j < (names T a).length := by rw [names_length]; exact hj
  rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some, names_get T a j hj, IbList,
    X86WP.Heap.WordList.words32_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj'),
    X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, SepProp.sepConj_emp]

omit [XHost] in
/-- The names stand for the members' names. -/
theorem names_hs (a : IArgs T Args) (hms : MsNames a.a.p a.a.mw) :
    IbList.hs (names T a) = a.a.p.memberNames := by
  have hlen : a.a.p.memberNames.length = nK T a := by simp [BlockShape.memberNames, BlockShape.k]
  apply List.ext_getElem
  · simp only [IbList.hs, List.length_map, names_length, hlen]
  · intro n h1 h2
    simp only [IbList.hs, List.getElem_map]
    have hn : n < nK T a := by rw [← hlen]; exact h2
    rw [names_get T a n hn, hms.2 n hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

def cuts (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_class_fields_of" | .names _ => "ib_class_fields_of__names"
      | .loop _ => "ib_class_fields_of__loop" | .w .. => "ib_class_fields_of__w"
      | .hits .. => "ib_class_fields_of__hits" | .judge .. => "ib_class_fields_of__judge"
      | .occ .. => "ib_class_fields_of__occ"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fieldsOfC T nd).args a s ∧ (fieldsOfC T nd).acc a s
    | .names j => fun s => NamesRegs T nd a t s j
    | .loop g => fun s => LoopRegs T nd a t s g
    | .w g w => fun s => LoopRegs T nd a t s g ∧ g.i < nF T a ∧ s.regs.r13.toBitVec.toNat = w ∧
        @fvarTypeD RState T.I (a.a.fvs.getD g.i 0) g.σ = .ok (w, g.σ) ∧ LiveE g.σ.store w
    | .hits g h j => fun s => LoopRegs T nd a t s g ∧ HitsRegs T a s g h j
    | .judge g h => fun s => LoopRegs T nd a t s g ∧ JudgeRegs T a s g h
    | .occ g h => fun s => LoopRegs T nd a t s g ∧ JudgeRegs T a s g h ∧ h.occ = true
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((fieldsOfC T nd).pre a t.noMem ∗ R))
    | .names j => fun s => SepProp.Satisfies (namesMem T a R ra t s j)
    | .loop g => fun s => SepProp.Satisfies (loopMem T a R ra t s g g.x g.φ)
    | .w g _ => fun s => SepProp.Satisfies (loopMem T a R ra t s g g.x g.φ)
    | .hits g h _ => fun s => SepProp.Satisfies (loopMem T a R ra t s g h.x h.φ)
    | .judge g h => fun s => SepProp.Satisfies (loopMem T a R ra t s g h.x h.φ)
    | .occ g h => fun s => SepProp.Satisfies (loopMem T a R ra t s g h.x h.φ)
  meas
    | .entry => fun _ => (nF T a + 1) * (nI T a + 5) + nK T a + 2
    | .names j => fun _ => (nF T a + 1) * (nI T a + 5) + (nK T a - j) + 1
    | .loop g => fun _ => (nF T a - g.i) * (nI T a + 5) + nI T a + 4
    | .w g _ => fun _ => (nF T a - g.i) * (nI T a + 5) + nI T a + 3
    | .hits g _ j => fun _ => (nF T a - g.i) * (nI T a + 5) + (nI T a - j) + 2
    | .judge g _ => fun _ => (nF T a - g.i) * (nI T a + 5) + 1
    | .occ g _ => fun _ => (nF T a - g.i) * (nI T a + 5)

end Cuts

/-! ## Tools of the ih scan and the KIND writes -/

/-! ## The regions -/

section Regions

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((fieldsOfC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, hhl, hshk, hms, hnf, hni, hq, hlive⟩, hrep, hφ, hlim, hneed,
    hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h88 : a.lo.toNat + 88 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) h88
  refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_pure (by
    conv =>
      lhs
      simp only [fieldsOfC, sig]
      delta ibC MachineData.noMem
      dsimp only
      simp only [ConLecheX86.Prove.F11.G4T.FieldsOf.cells, ShapeRO, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hsh => ?_)
  refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_pure (by
    conv => lhs; simp only [IhRO, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hih => ?_)
  refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_ex (by
    conv => lhs; simp only [HsRO, sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun vs => ?_)
  refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_pure (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hvs => ?_)
  obtain ⟨hvs, hrfv⟩ := hvs
  have hvs' : vs = fvw T a := by
    show vs = a.a.fvs.map _
    rw [← hvs, List.map_map]
    conv => lhs; rw [← List.map_id vs]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp, id, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hf32 : ∀ f ∈ a.a.fvs, f < 2 ^ 32 := by
    intro f hf; rw [← hvs] at hf; obtain ⟨v, _, rfl⟩ := List.mem_map.1 hf; exact v.isLt
  have hvl : vs.length = nF T a := by show vs.length = a.a.fvs.length; rw [← hvs, List.length_map]
  rw [hvl] at hrfv
  rw [hvs', ← hsp, frame11 h88]
  xrun hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hni' : nI T a < 2 ^ 32 := hni
  obtain ⟨hrpA, hrmw⟩ := hsh
  have hhl' : a.a.hdr.length = 9 := hhl
  have h8bv : s.regs.r8.toBitVec = BitVec.ofNat 64 (nF T a) := by
    apply BitVec.eq_of_toNat_eq; rw [h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdxbv : s.regs.rdx.toBitVec = BitVec.ofNat 64 (nI T a) := by
    apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn8 : (BitVec.ofNat 64 (nF T a) * 8#64).toNat = 8 * nF T a := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hr8 : round8 (8 * nF T a) = 8 * nF T a := by unfold round8; omega
  have hr88 : (s.regs.rsp.toBitVec - 88#64).toNat = s.regs.rsp.toBitVec.toNat - 88 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hlo' : s.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr88]; omega
  rw [hdi, hsi, hcx, h8bv, hdxbv]
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat
  case hroom => rw [hr88]; omega
  case hD => omega
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 88#64).toNat % 16 = 0; rw [hr88]; omega
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14']; rw [h14]; exact hra
  case hstk =>
    have := (harea.below (n := 96) (by omega)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 88#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 96 by bv_omega]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact ConLecheX86.Prove.F11.G4T.FieldsOf.end_any' hm' (by xent)
  case hret =>
    intro s1 hres1
    obtain ⟨hrax1, -⟩ := hres1
    have hrax1' : s1.regs.rax.toBitVec = a.rt := hrax1
    refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14', ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_rdi', hn8, hr8] at hal1 ⊢
    rw [hlo', h14]
    xrun hk
    obtain ⟨hroom1, ht1⟩ := ConLecheX86.Prove.F11.G4T.FieldsOf.roomOK_alloc hroom hal1.1 (by omega)
    have hk32 : nK T a < 2 ^ 32 := by
      have := hshk; unfold ShK lo32 at this; show a.a.p.k < _; rw [← this]; exact BitVec.isLt _
    have hK : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = nK T a := by
      rw [ConLecheX86.Prove.F11.G4T.FieldsOf.lo_toNat]; have := hshk; unfold ShK lo32 at this; show _ = a.a.p.k; rw [← this, BitVec.toNat_setWidth]
    have hK4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) <<< 2).toNat = 4 * nK T a := by
      rw [BitVec.toNat_shiftLeft, hK, Nat.shiftLeft_eq]; omega
    have hlo2 : s.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat) =
        a.lo := hlo'
    xcallRe hal0 with (⟨a.rb, a.rt + BitVec.ofNat 64 (8 * nF T a), a.rl⟩ : AllocArgs)
    case room => exact (s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat
    case hroom => rw [hr88]; omega
    case hD => omega
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14']
      rw [hlo2, h14]
      xent
    case hal => show (s.regs.rsp.toBitVec - 88#64).toNat % 16 = 0; rw [hr88]; omega
    case hdf => rfl
    case hargs => exact hroom1
    case hacc =>
      show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec (a.rt + BitVec.ofNat 64 (8 * nF T a)) a.rl
      rw [ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14']; rw [h14]
      have hal1' : 8 * nF T a ≤ a.rl.toNat - a.rt.toNat := hal1.1
      exact ConLecheX86.Prove.F11.G4T.FieldsOf.roomAcc_up hra (by have := hroom.le2; omega)
    case hstk =>
      have := (harea.below (n := 96) (by omega)).guard (slack := 0) (by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
      simp only [Reg64s.get64]
      rwa [show s.regs.rsp.toBitVec - 88#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 96 by bv_omega]
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      · exact ConLecheX86.Prove.F11.G4T.FieldsOf.end_any' hm' (by xent)
    case hret =>
      intro s2 hres2
      obtain ⟨hrax2, -⟩ := hres2
      have hrax2' : s2.regs.rax.toBitVec = a.rt + BitVec.ofNat 64 (8 * nF T a) := hrax2
      refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_pure (by
        conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hal2 => ?_)
      simp only [Reg64s.get64, ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14', ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_rdi', hK4] at hal2 ⊢
      rw [hlo2, h14]
      xrun hk
      have hal2' : 4 * nK T a ≤ a.rl.toNat - (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat := hal2.1
      have hr48 : round8 (4 * nK T a) ≤ a.rl.toNat - (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat := by
        have h1 := hroom1.al_top; have h2 := hroom1.al_lim; have h3 := hroom1.le2
        unfold round8; omega
      obtain ⟨hroom2, ht2⟩ := ConLecheX86.Prove.F11.G4T.FieldsOf.roomOK_alloc hroom1 hr48 (by unfold round8; omega)
      obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
      xcut (.names 0)
      · refine ⟨⟨?_, h14', h15', rfl, hkept, by rw [← h14']; exact h14, by rw [← h15']; exact h15,
          ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hrpA, hrmw, hih, hrfv, by rw [← ht1, ← ht2]; exact hroom2.le2,
          hf32⟩,
          Nat.zero_le _, ?_, hrax2', hK, ?_, hroom2⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 88#64 + 88#64
          rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
        · show (BitVec.setWidth 64 (0#32 : BitVec 32)).toNat = 0
          rfl
        · show a.a.hdr.getD 6 0#64 = shMembers a.a.hdr + BitVec.ofNat 64 (40 * 0)
          simp
      · rw [hrax2', hrax1', hbx, hbp, h12, h13] at hm
        simp only [namesMem, frameM, ro, MinorSlot.IhCellsRO, List.take_zero, Nat.mul_zero, BitVec.add_zero,
          Nat.sub_zero, IbList, X86WP.Heap.pointsToWords32_nil, emp_sepConj, nA, top2] at hm ⊢
        xnormt
        xsep hm
      · show _ < (nF T a + 1) * (nI T a + 5) + nK T a + 2
        omega

set_option maxHeartbeats 4000000 in
theorem r_names {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd)
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts T nd a R ra t).Region ((fieldsOfC T nd).Outcome 0 a R ra t) (.names j) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw, hih, hrfv, hrl, hf32⟩, hj, h8,
    hax, hcx, hsi, hroom2⟩ := hpre
  obtain ⟨-, -, ⟨-, -, -, -, -, hhl, hshk, hms, hnf, hni, hq, hlive⟩, hrep, hφ, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by omega)
  rw [hts] at hsr hsw
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hmwl : a.a.mw.length = 5 * nK T a := hms.1
  have hrl64 := a.rl.isLt
  simp only [namesMem, frameM, ro] at hmem ⊢
  have hK4 : 4 * nK T a ≤ round8 (4 * nK T a) := ConLecheX86.Prove.F11.G4T.FieldsOf.round8_ge' _
  xrun hk
  ·
    rename_i hne
    have hjK : j < nK T a := by
      have : s.regs.r8.toBitVec ≠ s.regs.rcx.toBitVec := by simpa using hne
      have : j ≠ nK T a := fun h => this (BitVec.eq_of_toNat_eq (by rw [h8, hcx, h]))
      omega
    have hnA : (nA T a).toNat = a.rt.toNat + 8 * nF T a := by
      show (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * nF T a) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have haddr : nA T a + BitVec.ofNat 64 (4 * j) = s.regs.rax.toBitVec + s.regs.r8.toBitVec * 4#64 := by
      rw [hax]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hmaddr : shMembers a.a.hdr + BitVec.ofNat 64 (5 * j) * 8#64 = s.regs.rsi.toBitVec := by
      rw [hsi, ConLecheX86.WordArrays.ofNat_mul8, show 8 * (5 * j) = 40 * j by omega]
    have hrd : RdOK s.regs.rsi.toBitVec 8 := by
      rw [hsi]; exact hrmw.sub (40 * j) 8 (by omega)
    have hwr : WrOK (s.regs.rax.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := by
      rw [← haddr]
      have := hra.2.2.2.sub (8 * nF T a + 4 * j) 4 (by omega)
      rwa [show a.rt + BitVec.ofNat 64 (8 * nF T a + 4 * j) = nA T a + BitVec.ofNat 64 (4 * j) by
        rw [BitVec.add_assoc, BitVec.ofNat_add]] at this
    rw [ConLecheX86.WordArrays.wordsRO_split (shMembers a.a.hdr) a.a.mw (5 * j) (by omega), hmaddr,
      ConLecheX86.Prove.F11.G4T.FieldsOf.split4' (a := nA T a + BitVec.ofNat 64 (4 * j)) (by omega) (by omega), haddr]
    xrun hk
    xcut (.names (j + 1))
    · refine ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw, hih, hrfv, hrl, hf32⟩, hjK,
        ?_, hax, hcx, ?_, hroom2⟩
      · show (s.regs.r8.toBitVec + 1#64).toNat = j + 1
        rw [BitVec.toNat_add, h8, BitVec.toNat_ofNat]; omega
      · show s.regs.rsi.toBitVec + 40#64 = _
        rw [hsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · rw [← haddr, ← hmaddr, ← ConLecheX86.WordArrays.wordsRO_split _ _ _ (by omega)] at hm
      simp only [namesMem, frameM, ro]
      have e1 : nA T a + BitVec.ofNat 64 (4 * (j + 1)) = nA T a + BitVec.ofNat 64 (4 * j) + 4#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [names_snoc T a j hjK, e1, show round8 (4 * nK T a) - 4 * (j + 1) = round8 (4 * nK T a) - 4 * j - 4 by omega]
      simp only [lo32]
      xsep hm
    · show (nF T a + 1) * (nI T a + 5) + (nK T a - (j + 1)) + 1 < (nF T a + 1) * (nI T a + 5) + (nK T a - j) + 1
      omega
  ·
    rename_i heq _
    have hjK : j = nK T a := by rw [← h8, ← hcx, heq]
    subst hjK
    have hnA : (nA T a).toNat = a.rt.toNat + 8 * nF T a := by
      show (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * nF T a) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have ht2 : (top2 T a).toNat = (nA T a).toNat + round8 (4 * nK T a) := by
      show (nA T a + BitVec.ofNat 64 (round8 (4 * nK T a))).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * nK T a)) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    xcut (.loop ⟨0, a.σ, a.x, a.φ, [], top2 T a⟩)
    · have hbase : Base T nd a t s := ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw,
        hih, hrfv, hrl, hf32⟩
      refine ⟨hbase, Nat.zero_le _, rfl, ?_, rfl, ?_, ConLecheX86.Prove.F11.G4T.FieldsOf.prefix_zero _ _ _ _, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hroom2, Nat.le_refl _⟩
      · intro k h; simp at h
      · show a.rt = _; simp
    · simp only [loopMem, frameM, ro, List.map_nil, Env.Halves.halves, X86WP.Heap.pointsToWords32_nil, emp_sepConj,
        Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      rw [List.take_of_length_le (Nat.le_of_eq (names_length T a))] at hm
      rw [show (top2 T a).toNat - (nA T a).toNat - 4 * nK T a = round8 (4 * nK T a) - 4 * nK T a by omega]
      xnormt
      xsep hm
    · show (nF T a - 0) * (nI T a + 5) + nI T a + 4 < (nF T a + 1) * (nI T a + 5) + (nK T a - nK T a) + 1
      rw [Nat.sub_zero, Nat.sub_self, Nat.succ_mul]; omega

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd)
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((fieldsOfC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨hbase, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩ := hpre
  have hbase0 := hbase
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw, hih, hrfv, hrl, hf32⟩ := hbase
  obtain ⟨-, -, ⟨-, -, -, -, -, hhl, hshk, hms, hnf, hni, hq, hlive⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by omega)
  rw [hts] at hsr hsw
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hrl64 := a.rl.isLt
  simp only [loopMem, frameM, ro] at hmem ⊢
  xrun hk
  ·
    rename_i hne
    have hiF : g.i < nF T a := by
      have : s.regs.rbx.toBitVec ≠ BitVec.ofNat 64 (nF T a) := by simpa using hne
      have : g.i ≠ nF T a := fun h => this (BitVec.eq_of_toNat_eq (by
        rw [hbx, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
      omega
    have hfl : (fvw T a).length = nF T a := List.length_map _
    have hiF' : g.i < a.a.fvs.length := hiF
    have hfmem : a.a.fvs.getD g.i 0 ∈ a.a.fvs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiF', Option.getD_some]; exact List.getElem_mem _
    have hfi : (fvw T a).getD s.regs.rbx.toBitVec.toNat 0#32 = BitVec.ofNat 32 (a.a.fvs.getD g.i 0) := by
      rw [hbx]
      show (a.a.fvs.map (BitVec.ofNat 32)).getD g.i 0#32 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiF', Option.map_some,
        Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiF', Option.getD_some]
    have hf32' : a.a.fvs.getD g.i 0 < 2 ^ 32 := hf32 _ hfmem
    have hlf : LiveE g.σ.store (a.a.fvs.getD g.i 0) := LiveE.ext hext (hlive _ hfmem)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlf
    have hwf := hrep.1.wf2
    have har := hrep.1.arena
    obtain ⟨htag, hfld, hh1, hh3, hlen⟩ := node_facts' hwf har hv
    have hB' : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
      rw [h15, hB]; exact (hka.of_geom hgeo).1.2.1
    have hrd : RdOK (a.a.fvA + s.regs.rbx.toBitVec * 4#64) 4 := by
      have := hrfv.sub (4 * g.i) 4 (by omega)
      rwa [show a.a.fvA + BitVec.ofNat 64 (4 * g.i) = a.a.fvA + s.regs.rbx.toBitVec * 4#64 by
        congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, hbx, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega] at this
    have hr13v : (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.fvs.getD g.i 0))).toNat = a.a.fvs.getD g.i 0 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hh3' := ConLecheX86.Prove.F11.G4T.FieldsOf.nat_le3' hh3
    have hidx2 : a.a.fvs.getD g.i 0 < g.x.img.us.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hh3'
    have hidx3 : (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.fvs.getD g.i 0))).toNat < g.x.img.us.length := by
      rw [hr13v]; exact hidx2
    have hidx4 : (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.fvs.getD g.i 0))).toNat + 1 < g.x.img.us.length := by
      rw [hr13v]; omega
    rw [ConLecheX86.Prove.F9.words32RO_splitB a.a.fvA s.regs.rbx.toBitVec (fvw T a) (by rw [hbx, hfl]; exact hiF), hfi]
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [← hB, ← h15]
    have hv' : (T.I.store g.σ).viewE? (a.a.fvs.getD g.i 0) = some v := by rw [T.store_eq]; exact hv
    have hlen' : nF T a - g.i = (nF T a - (g.i + 1)) + 1 := by omega
    xrun hk
    ·
      rename_i hz
      rw [hr13v] at hz
      have hnf2 : ConLecheX86.Prove.F11.G4T.FieldsOf.fvTy v (a.a.fvs.getD g.i 0) = a.a.fvs.getD g.i 0 := by
        cases v with
        | fvar i0 ty =>
          exfalso
          have h8 : BitVec.setWidth 8 (g.x.img.us.getD (a.a.fvs.getD g.i 0) 0#32) = 2#8 := by
            apply BitVec.eq_of_toNat_eq; rw [tag_byte32']; exact htag
          rw [h8] at hz; exact absurd hz (by decide)
        | _ => rfl
      xcut (.w g (a.a.fvs.getD g.i 0))
      · refine ⟨⟨hbase0, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩, hiF, hr13v, ?_, hlf⟩
        rw [ConLecheX86.Prove.F11.G4T.FieldsOf.fvarTypeD_run hv', hnf2]
      · rw [h15, hB, ← hfi,
          ← ConLecheX86.Prove.F9.words32RO_splitB a.a.fvA s.regs.rbx.toBitVec (fvw T a) (by rw [hbx, hfl]; exact hiF)]
          at hm
        simp only [loopMem, frameM, ro, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        xsep hm
      · show _ < (nF T a - g.i) * (nI T a + 5) + nI T a + 4
        omega
    ·
      rename_i hz
      rw [hr13v] at hz
      have h2 : ConLecheX86.Prove.Store.tagOf (.e v) = 2 := by
        rw [← htag]; have := congrArg BitVec.toNat hz; rw [tag_byte32'] at this; exact this
      obtain ⟨i0, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by
        cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at h2 ⊢
      have hw1 : u64At g.x.img.us (a.a.fvs.getD g.i 0 + 2) = pack i0 ty := hfld
      have hi0 := fvar_i_lt hwf hv
      obtain ⟨hlty, hty3⟩ := echildF hwf.toWF hv
      have hty3' := ConLecheX86.Prove.F11.G4T.FieldsOf.nat_le3' hty3
      have hty : (BitVec.setWidth 64 (g.x.img.us.getD (a.a.fvs.getD g.i 0 + 3) 0#32)).toNat = ty :=
        hi_unit' hw1 hi0 (by omega)
      have hsp := ConLecheX86.F2.Prove.F11.viewE_span hwf har hv
      have hu4 : 4 ≤ (Node.e (.fvar i0 ty)).units := by
        have := ConLecheX86.Prove.F11.words_e_ge (.fvar i0 ty)
        show 4 ≤ 2 * (Node.e (.fvar i0 ty)).words
        omega
      have h5 : a.a.fvs.getD g.i 0 + 4 ≤ g.x.img.us.length := Nat.le_trans (Nat.add_le_add_left hu4 _) hsp.2
      have hidx5 : (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.fvs.getD g.i 0))).toNat + 3 < g.x.img.us.length := by
        rw [hr13v]; exact h5
      xrun hk
      xcut (.w g ty)
      · refine ⟨⟨hbase0, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩, hiF, ?_, ?_, hlty⟩
        · show (BitVec.setWidth 64 (g.x.img.us.getD
            ((BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.fvs.getD g.i 0))).toNat + 3) 0#32)).toNat = ty
          rw [hr13v]; exact hty
        · rw [ConLecheX86.Prove.F11.G4T.FieldsOf.fvarTypeD_run hv']; rfl
      · rw [h15, hB, ← hfi,
          ← ConLecheX86.Prove.F9.words32RO_splitB a.a.fvA s.regs.rbx.toBitVec (fvw T a) (by rw [hbx, hfl]; exact hiF)]
          at hm
        simp only [loopMem, frameM, ro, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        xsep hm
      · show _ < (nF T a - g.i) * (nI T a + 5) + nI T a + 4
        omega
  ·
    rename_i hz
    have hiF : g.i = nF T a := by
      have := congrArg BitVec.toNat hz; rw [hbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    xend
    rw [hiF] at hpfx
    have hnA : (nA T a).toNat = a.rt.toNat + 8 * nF T a := by
      show (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * nF T a) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have ht2 : (top2 T a).toNat = (nA T a).toNat + round8 (4 * nK T a) := by
      show (nA T a + BitVec.ofNat 64 (round8 (4 * nK T a))).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * nK T a)) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hK4 : 4 * nK T a ≤ round8 (4 * nK T a) := ConLecheX86.Prove.F11.G4T.FieldsOf.round8_ge' _
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T g.ks g.σ g.x g.φ g.top ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨ConLecheX86.Prove.F11.G4T.FieldsOf.prefix_done hpfx, trivial, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, hka.of_geom hgeo, hext, hφ, hext_pk, by omega, hroom⟩ ?_
    · simp only [htsp]; bv_omega
    · have hlo88 : a.lo.toNat + 88 ≤ (s.regs.rsp.toBitVec + 88#64).toNat := by rw [← htsp]; omega
      rw [htsp, frame11s (lo := a.lo) (r := s.regs.rsp.toBitVec) hlo88]
      show m ⊨ _
      dsimp only [sig, ConLecheX86.Prove.F11.G4T.FieldsOf.cells, out, ShapeRO, IhRO, HsRO, MachineData.noMem]
      simp only [sepExists_sepConj, sepConj_sepExists]
      refine SepProp.Satisfies.mono (sepExists_intro (fvw T a)) ?_
      have hfl : (fvw T a).length = nF T a := List.length_map _
      have hfm : (fvw T a).map BitVec.toNat = a.a.fvs := by
        show (a.a.fvs.map (BitVec.ofNat 32)).map BitVec.toNat = _
        rw [List.map_map]
        conv => rhs; rw [← List.map_id a.a.fvs]
        apply List.map_congr_left
        intro f hf
        simp only [Function.comp, id, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (hf32 f hf)
      rw [pure_sepConj_of_true ⟨hrpA, hrmw⟩, pure_sepConj_of_true hih, pure_sepConj_of_true ⟨hfm, by rw [hfl]; exact hrfv⟩,
        pure_sepConj_of_true ⟨trivial, by rw [hksl, hiF], hks, by show a.rt.toNat + 8 * nF T a ≤ g.top.toNat; omega⟩]
      simp only [MinorSlot.IhCellsRO]
      rw [Env.Halves.words_halves,
        show g.top.toNat - a.rt.toNat - 8 * a.a.fvs.length = 4 * nK T a + (g.top.toNat - (nA T a).toNat - 4 * nK T a)
          by show g.top.toNat - a.rt.toNat - 8 * nF T a = _; omega,
        memRegion_split (nA T a) (4 * nK T a) _ (by have := g.top.isLt; omega)]
      rw [hiF, Nat.sub_self, Nat.mul_zero, memRegion_zero] at hm
      have hm1 := ConLecheX86.Prove.F11.G4T.FieldsOf.sat_swap hm (A := IbList (nA T a) (names T a)) (by xent)
        (ConLecheX86.Prove.F11.G4T.FieldsOf.words32_memRegion' (names T a) (nA T a) (by rw [names_length]; omega))
      rw [names_length] at hm1
      have hm2 := ConLecheX86.Prove.F11.G4T.FieldsOf.sat_swap hm1 (A := ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ a.rt) ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ nA T a) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (nF T a)) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ a.a.fvA) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (nI T a)) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.a.ihA) ∗
        (s.regs.rsp.toBitVec ↦₆₄ a.a.pA)) (by xent) (ConLecheX86.Prove.F11.G4T.FieldsOf.pts12_mr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      xsep hm2

end Regions

section RegionsW

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
/-- **Region `w`**: `ib_nest_occ` on the field's walked type, then the ih scan's start. -/
theorem r_w {k : Nat} (hk : XInfixAt code k) (nd ndN : Nat) (hnd : 96 + ndN ≤ nd)
    (hno : (nestOccROK T ndN).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (w : Handle) :
    (cuts T nd a R ra t).Region ((fieldsOfC T nd).Outcome 0 a R ra t) (.w g w) := by
  xenter hk
  obtain ⟨⟨hbase, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩, hiF, h13, hfw, hlw⟩ := hpre
  have hbase0 := hbase
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw, hih, hrfv, hrl, hf32⟩ := hbase
  obtain ⟨-, -, ⟨-, -, -, -, -, hhl, hshk, hms, hnf, hni, hq, hlive⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by omega)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hhl' : a.a.hdr.length = 9 := hhl
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hrl64 := a.rl.isLt
  have hk32 : nK T a < 2 ^ 32 := by
    have := hshk; unfold ShK lo32 at this; show a.a.p.k < _; rw [← this]; exact BitVec.isLt _
  have hK : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = nK T a := by
    rw [lo_toNat]; have := hshk; unfold ShK lo32 at this; show _ = a.a.p.k; rw [← this, BitVec.toNat_setWidth]
  have hw32 := nat_lt' (show w < 2 ^ 32 by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlw
    obtain ⟨-, -, -, h3, hl⟩ := node_facts' hrep.1.wf2 hrep.1.arena hv
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (nat_le3' h3)) hl)
  have h13' := h13
  have hxacc : RdOK (nA T a) (4 * (names T a).length) := by
    rw [names_length]
    have := hra.2.2.2.sub (8 * nF T a) (4 * nK T a) (by have := round8_ge' (4 * nK T a); omega)
    exact RdOK.of_wr this
  simp only [loopMem, frameM, ro] at hmem ⊢
  xrun hk
  xcallKrok T.cells_noRO hno with
      (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨nA T a, names T a, 0, 0, w⟩⟩ :
        KArgs T.V NestOccRArgs) (IbList (nA T a) (names T a))
      (ConLecheX86.Prove.F9.pointsToWords32RO (nA T a) (names T a)) emp (frame := F1)
  case hl => exact lends_words32 _ _
  case hx => exact hsRO_of_words_rok rfl hxacc
  case hdup => rw [sepConj_emp]; exact entails_refl _
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, sepConj_emp]
    xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14, hS]
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15, hB]
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, hlw, ?_⟩
    · rfl
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = (names T a).length
      rw [hK, names_length]
    · rfl
    · rfl
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = w
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h13]; omega
    · show (names T a).length < 2 ^ 60
      rw [names_length]; omega
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + ndN + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka.of_geom hgeo
  case hxacc => exact hxacc
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact end_any' hm' (by xent)
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    have hocc : @nestOcc RState T.I a.a.p.memberNames 0 0 w g.σ = .ok (v1, σ1) := by
      have := hm1; rw [show IbList.hs (names T a) = a.a.p.memberNames from names_hs T a hms] at this; exact this
    have hrax1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
    xcut (.hits g ⟨w, v1, σ1, x1, φ1⟩ 0)
    · refine ⟨⟨⟨htsp, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw,
        hih, hrfv, hrl, hf32⟩, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩, hiF, h13, hfw, hocc,
        hrep1, hgeo1, hext1, hφ1, hext1_pk, LiveE.ext hext1 hlw, ?_, Nat.zero_le _, ?_, ?_, rfl, rfl⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1.toNat
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrax1]; cases v1 <;> rfl
      · show a.a.ihA = a.a.ihA + BitVec.ofNat 64 (8 * 0); simp
      · show (BitVec.ofNat 64 (nI T a)).toNat = nI T a - 0
        rw [BitVec.toNat_ofNat]; have := hni; simp only [nI]; omega
    · simp only [loopMem, frameM, ro]
      xsep hm
    · show _ < (nF T a - g.i) * (nI T a + 5) + nI T a + 3
      omega

end RegionsW

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf
