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
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.F2.Store.Given (wpS_rd rd_tag rd_unit acc_unit acc_unit0)
namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf (code)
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
      memRegion (b + BitVec.ofNat 64 8) k := fun b k n hn hk => hn ▸ memRegion_split b 8 k (by lia)
  rw [hs _ 80 88 rfl (by decide), hs _ 72 80 rfl (by decide), hs _ 64 72 rfl (by decide),
    hs _ 56 64 rfl (by decide), hs _ 48 56 rfl (by decide), hs _ 40 48 rfl (by decide), hs _ 32 40 rfl (by decide),
    hs _ 24 32 rfl (by decide), hs _ 16 24 rfl (by decide), hs _ 8 16 rfl (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have e1 : r - 88#64 + 8#64 = r - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 88#64 + 16#64 = r - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 88#64 + 24#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 88#64 + 32#64 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 88#64 + 40#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 88#64 + 48#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 88#64 + 56#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 88#64 + 64#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r - 88#64 + 72#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : r - 88#64 + 80#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : r.toNat - 88 - lo.toNat = (r - 88#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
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
  have e0 : r + 88#64 - 88#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : r + 88#64 - 80#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 88#64 - 72#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 88#64 - 64#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 88#64 - 56#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 88#64 - 48#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 88#64 - 40#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 88#64 - 32#64 = r + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r + 88#64 - 24#64 = r + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r + 88#64 - 16#64 = r + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : r + 88#64 - 8#64 = r + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

/-- The arena facts of a live expression node: its tag byte, its fields, its span. -/
theorem node_facts' {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) :
    (us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) ∧ FieldsOK2 us h (.e v) ∧ 1 ≤ h ∧
      h + 3 ≤ us.length ∧ us.length ≤ 2 ^ 32 := by
  have hsp := ConLecheX86.F2.Prove.F11.viewE_span hwf har hv
  have h3 : 3 ≤ (Node.e v).units := by
    have := ConLecheX86.Prove.F11.words_e_ge v
    unfold Node.units; split <;> lia
  have hcap := hwf.cap_le
  have hlen := har.len
  have hsp2 := hsp.2
  simp only [Handle] at *
  refine ⟨ConLecheX86.F2.Prove.F11.viewE_tag har hv, ConLecheX86.F2.Prove.F11.viewE_fields har hv, hsp.1,
    by lia, by lia⟩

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
  rw [hf, show h + 2 + 1 = h + 3 by lia] at h1
  simp only [pack, BitVec.toNat_ofNat] at h1
  have : a + b * 2 ^ 32 < 2 ^ 64 := by lia
  rw [Nat.mod_eq_of_lt this] at h1
  have := (us.getD (h + 2) 0).isLt
  have := (us.getD (h + 3) 0).isLt
  rw [show (0#32 : BitVec 32) = 0 from rfl, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]
  lia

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

end Regions

section RegionsW

variable [XHost] (T : TierI)

end RegionsW

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf
