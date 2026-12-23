import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import ConLecheX86.Hand.Prove.F7.DomMatch.Code
import ConLecheX86.Hand.Models.DomMatch

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code

/-! ## The contract -/

/-- The ghost of a call: the store and its image, the stack-limit word, the stack area's lowest byte, the range
(its end `top` and its cells in memory order). -/
structure GoA where
  st : Store
  img : StoreImg2
  lim : BitVec 64
  lo : BitVec 64
  top : BitVec 64
  cs : List (BitVec 32)

/-- The range's handles in memory order (entry `c` from the top is `args[k - 1 - c]`). -/
def GoA.args (x : GoA) : Array Handle := (x.cs.map BitVec.toNat).toArray

/-- The cells a call is handed: the arena units, the stack-limit word, the range, the stack area below the entry. -/
def GoCells (x : GoA) (t : MachineData) : SepProp :=
  X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)

/-- The model's answer on the argument registers. -/
def goModel (x : GoA) (t : MachineData) : Bool :=
  domMatchGo x.st x.args x.cs.length x.cs.length t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat
    t.regs.rsi.toBitVec.toNat

/-- What a call asks of its registers: the pins, the range below `top`, `e` and `t` decode, the cursor below the
saturation, every entry of the range decodes. -/
def goNeed (x : GoA) (t : MachineData) : Prop :=
  t.regs.r10.toBitVec = x.top ∧ t.regs.r11.toBitVec.toNat = x.cs.length ∧ 4 * x.cs.length ≤ x.top.toNat ∧
    (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧ (x.st.decodeE t.regs.rsi.toBitVec.toNat).isSome ∧
    t.regs.rdx.toBitVec.toNat < satLbr ∧ ∀ v ∈ x.cs, (x.st.decodeE v.toNat).isSome

variable [XHost]

/-- **The contract of `dom_match_go`** (reservation 0: its frames are in the stack area): the answer, and the pins
as at the call. -/
def goC : Contract GoA where
  pre x t := GoCells x t
  args x t := StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧ goNeed x t
  post x t _ := GoCells x t
  res x t s := s.regs.rax.toBitVec.toNat = (goModel x t).toNat ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The contract for visited handles below `n` (the induction: every call goes to a child, a smaller handle). -/
def goBelow (n : Nat) : Contract GoA :=
  { goC with args := fun x t => goC.args x t ∧ t.regs.rdi.toBitVec.toNat < n }

/-! ## The node's header, as the stepper reads it -/

omit [XHost] in
/-- The range field of a live node's header is M1's `lbr`. -/
theorem lbr_fld {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 16 16 = st.lbr h := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have hH := (hok.arena.node h ent hent).1
  rw [hH.lbr]
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]

omit [XHost] in
/-- `movzwl 2(%r15,%rdi,4); cmpq %rdx, %rax`: the cursor is below the range iff the node is not cut there. -/
theorem cut_test {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (D : BitVec 64) (hd : D.toNat < satLbr) :
    D.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)))) =
      !(lbrCut st h D.toNat) := by
  have e := rng64u img.us h
  rw [lbr_fld hok hv] at e
  have hlt : st.lbr h < 2 ^ 16 := by rw [← lbr_fld hok hv]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  simp only [BitVec.ult, e, lbrCut, satLbr] at hd ⊢
  by_cases h1 : st.lbr h < 65535 <;> by_cases h2 : st.lbr h ≤ D.toNat <;> simp [h1, h2] <;> omega

omit [XHost] in
/-- A tag byte read alone (`cmpb %al, 0(%r15,%rsi,4)` compares the two low bytes): its value is the tag field. -/
theorem tag8_toNat (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  show (us.getD j 0#32).toNat % 2 ^ 8 = (us.getD j 0#32).toNat % 2 ^ 64 % 2 ^ 8
  have := (us.getD j 0#32).isLt
  omega

omit [XHost] in
/-- Two tag bytes are equal iff the two tag fields are. -/
theorem tag8_eq (us : List (BitVec 32)) (j j' : Nat) :
    BitVec.setWidth 8 (us.getD j' 0#32) = BitVec.setWidth 8 (us.getD j 0#32) ↔
      ConLecheX86.Prove.Store.fld (hdrAt us j') 0 8 = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  rw [← tag8_toNat, ← tag8_toNat]
  exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩

omit [XHost] in
/-- `xorl %eax, %eax; cmpl %esi, %edi; sete %al` on two handles below `2^32`: the answer bit of `e == t`. -/
theorem sete_eq {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    ((0#64).replaceLow (BitVec.ofNat 8 (BitVec.setWidth 32 a == BitVec.setWidth 32 b).toNat)).toNat =
      (a.toNat == b.toNat).toNat := by
  have e : (BitVec.setWidth 32 a == BitVec.setWidth 32 b) = (a.toNat == b.toNat) := by
    by_cases h : a.toNat = b.toNat
    · have : BitVec.setWidth 32 a = BitVec.setWidth 32 b := BitVec.eq_of_toNat_eq (by simp [h])
      simp [this, h]
    · have : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b := by
        intro he; have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_setWidth] at this; apply h; omega
      rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]
  rw [e]
  cases (a.toNat == b.toNat) <;> decide

/-! ## The match's steps (the model at one node) -/

section Model

variable {st : Store} {args : Array Handle} {n k h d t : Nat}

omit [XHost] in
theorem dm_cut (hc : lbrCut st h d = true) : domMatchGo st args n k h d t = (h == t) := by
  rw [domMatchGo]; simp only [hc, ite_true]

omit [XHost] in
theorem dm_bvar (hc : lbrCut st h d = false) {i : Nat} (hv : st.viewE? h = some (.bvar i)) :
    domMatchGo st args n k h d t =
      if hj : i - d < k ∧ i - d < n ∧ n ≤ args.size then
        if i - d = 0 || lbrCut st (args[n - 1 - (i - d)]'(by omega)) d then
          args[n - 1 - (i - d)]'(by omega) == t
        else false
      else false := by
  rw [domMatchGo]; simp only [hc, Bool.false_eq_true, ite_false, hv]

omit [XHost] in
/-- A node past the cut whose tag is not `t`'s and that is not a bound variable: "not known". -/
theorem dm_ntag (hc : lbrCut st h d = false) {v vt : NodeE} (hv : st.viewE? h = some v)
    (hvt : st.viewE? t = some vt) (hne : tagOf (.e v) ≠ tagOf (.e vt)) (h1 : tagOf (.e v) ≠ 1) :
    domMatchGo st args n k h d t = false := by
  have hht : h ≠ t := by intro e; subst e; rw [hv] at hvt; cases hvt; exact hne rfl
  rw [domMatchGo]
  simp only [hc, Bool.false_eq_true, ite_false, hv]
  cases v <;> cases vt <;> simp_all [tagOf]

omit [XHost] in
/-- A leaf past the cut (no leaf is past the cut in a well-formed store, but the text does not need it): `h == t`. -/
theorem dm_leaf (hc : lbrCut st h d = false) {v : NodeE} (hv : st.viewE? h = some v)
    (h1 : tagOf (.e v) ≠ 1) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6) (h7 : tagOf (.e v) ≠ 7)
    (h8 : tagOf (.e v) ≠ 8) (h11 : tagOf (.e v) ≠ 11) :
    domMatchGo st args n k h d t = (h == t) := by
  rw [domMatchGo]
  simp only [hc, Bool.false_eq_true, ite_false, hv]
  cases v <;> simp_all [tagOf]

omit [XHost] in
theorem dm_app (hc : lbrCut st h d = false) {f a g b : Nat} (hv : st.viewE? h = some (.app f a))
    (hvt : st.viewE? t = some (.app g b)) (hf : f < h) (ha : a < h) :
    domMatchGo st args n k h d t = (domMatchGo st args n k a d b && domMatchGo st args n k f d g) := by
  rw [domMatchGo]; simp only [hc, Bool.false_eq_true, ite_false, hv, hvt, hf, ha, ite_true]

omit [XHost] in
theorem dm_lam (hc : lbrCut st h d = false) {ty b ty' b' : Nat} (hv : st.viewE? h = some (.lam ty b))
    (hvt : st.viewE? t = some (.lam ty' b')) (h1 : ty < h) (h2 : b < h) :
    domMatchGo st args n k h d t = (domMatchGo st args n k ty d ty' && decide (d + 1 < satLbr) &&
      domMatchGo st args n k b (d + 1) b') := by
  rw [domMatchGo]; simp only [hc, Bool.false_eq_true, ite_false, hv, hvt, h1, h2, ite_true]

omit [XHost] in
theorem dm_pi (hc : lbrCut st h d = false) {ty b ty' b' : Nat} (hv : st.viewE? h = some (.forallE ty b))
    (hvt : st.viewE? t = some (.forallE ty' b')) (h1 : ty < h) (h2 : b < h) :
    domMatchGo st args n k h d t = (domMatchGo st args n k ty d ty' && decide (d + 1 < satLbr) &&
      domMatchGo st args n k b (d + 1) b') := by
  rw [domMatchGo]; simp only [hc, Bool.false_eq_true, ite_false, hv, hvt, h1, h2, ite_true]

omit [XHost] in
theorem dm_let (hc : lbrCut st h d = false) {ty v b ty' v' b' : Nat} (hv : st.viewE? h = some (.letE ty v b))
    (hvt : st.viewE? t = some (.letE ty' v' b')) (h1 : ty < h) (h2 : v < h) (h3 : b < h) :
    domMatchGo st args n k h d t = (domMatchGo st args n k ty d ty' && domMatchGo st args n k v d v' &&
      decide (d + 1 < satLbr) && domMatchGo st args n k b (d + 1) b') := by
  rw [domMatchGo]; simp only [hc, Bool.false_eq_true, ite_false, hv, hvt, h1, h2, h3, ite_true]

omit [XHost] in
theorem dm_proj (hc : lbrCut st h d = false) {sn i e sn' i' e' : Nat} (hv : st.viewE? h = some (.proj sn i e))
    (hvt : st.viewE? t = some (.proj sn' i' e')) (h1 : e < h) :
    domMatchGo st args n k h d t = (sn == sn' && i == i' && domMatchGo st args n k e d e') := by
  rw [domMatchGo]; simp only [hc, Bool.false_eq_true, ite_false, hv, hvt, h1, ite_true]

end Model

/-! ## The cut table -/

/-- The cuts: the entry (the guard), the loop head past the guard, the arms' heads, the two joins before a tail
jump. -/
inductive Cut | go | top | bvar | app | app_f | bin | bin_b | lett | proj

/-- What holds at every cut of the activation entered at `t`, at the state `s`: the entry's `rsp`, the saved
registers, the call's facts at the current arguments `(rdi, rsi, rdx)` below the bound `n`, the access facts, and
the call's answer is the answer at the current arguments, the pins as at the entry. -/
def At (n : Nat) (x : GoA) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧
    goNeed x s ∧ s.regs.rdi.toBitVec.toNat < n ∧
    RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (s.regs.r14.toBitVec + 56#64) 8 ∧
    RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length) ∧ StackArea x.lo s.regs.rsp.toBitVec ∧
    StackAt 0 s.regs.rsp.toBitVec ∧ goModel x t = goModel x s ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- Past the guard and past the cut at the head: the stack above the limit, the node not cut at the cursor. -/
def Past (x : GoA) (s : MachineData) : Prop :=
  x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rdx.toBitVec.toNat = false

/-- The memory at every cut: the return cell, the empty reservation, the call's cells, the caller's frame. -/
def AtMem (n : Nat) (x : GoA) (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    ((goBelow n).pre x t.noMem ∗ R)

/-- The cut table of `dom_match_go` for the entry `t`, the bound `n`, the frame `R`, the return address `ra`. -/
def cuts (n : Nat) (x : GoA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .go => "dom_match_go" | .top => "dom_match_go__top" | .bvar => "dom_match_go__bvar"
    | .app => "dom_match_go__app"
    | .app_f => "dom_match_go__app_f" | .bin => "dom_match_go__bin" | .bin_b => "dom_match_go__bin_b"
    | .lett => "dom_match_go__let" | .proj => "dom_match_go__proj"
  pre
    | .go => fun s => At n x t s
    | .top => fun s => At n x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat
    | .bvar => fun s => At n x t s ∧ Past x s ∧
        ∃ i, x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.bvar i)
    | .app => fun s => At n x t s ∧ Past x s ∧
        ∃ f a g b, x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.app f a) ∧
          x.st.viewE? s.regs.rsi.toBitVec.toNat = some (.app g b)
    | .app_f => fun s => At n x t s ∧ Past x s ∧
        ∃ f a g b, x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.app f a) ∧
          x.st.viewE? s.regs.rsi.toBitVec.toNat = some (.app g b) ∧
          goModel x s = domMatchGo x.st x.args x.cs.length x.cs.length f s.regs.rdx.toBitVec.toNat g
    | .bin => fun s => At n x t s ∧ Past x s ∧
        ∃ ty b ty' b', (x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.lam ty b) ∧
            x.st.viewE? s.regs.rsi.toBitVec.toNat = some (.lam ty' b')) ∨
          (x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.forallE ty b) ∧
            x.st.viewE? s.regs.rsi.toBitVec.toNat = some (.forallE ty' b'))
    | .bin_b => fun s => At n x t s ∧ Past x s ∧
        ∃ ty b ty' b', ((x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.lam ty b) ∧
            x.st.viewE? s.regs.rsi.toBitVec.toNat = some (.lam ty' b')) ∨
          (x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.forallE ty b) ∧
            x.st.viewE? s.regs.rsi.toBitVec.toNat = some (.forallE ty' b'))) ∧
          goModel x s = (decide (s.regs.rdx.toBitVec.toNat + 1 < satLbr) &&
            domMatchGo x.st x.args x.cs.length x.cs.length b (s.regs.rdx.toBitVec.toNat + 1) b')
    | .lett => fun s => At n x t s ∧ Past x s ∧
        ∃ ty v b ty' v' b', x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.letE ty v b) ∧
          x.st.viewE? s.regs.rsi.toBitVec.toNat = some (.letE ty' v' b')
    | .proj => fun s => At n x t s ∧ Past x s ∧
        ∃ sn i e sn' i' e', x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.proj sn i e) ∧
          x.st.viewE? s.regs.rsi.toBitVec.toNat = some (.proj sn' i' e')
  mem
    | _ => fun s => SepProp.Satisfies (AtMem n x R ra t s)
  meas
    | .go => fun s => 3 * s.regs.rdi.toBitVec.toNat + 3
    | .top => fun s => 3 * s.regs.rdi.toBitVec.toNat + 2
    | .bvar | .app | .bin | .lett | .proj => fun s => 3 * s.regs.rdi.toBitVec.toNat + 1
    | .app_f | .bin_b => fun s => 3 * s.regs.rdi.toBitVec.toNat

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
