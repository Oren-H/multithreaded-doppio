import ConLecheX86.F2.FlushCone.Cap16.MovedArm
import ConLecheX86.F2.FlushCone.Cap16.PromoteLList
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.ScratchCarry
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoEntry2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (StackFit)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.Cap16.LList120
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

open ConLecheX86.F2.Prove.Cap16.GoTable
open_if_ns ConLecheX86.F2.Prove.Cap16

/-! ## The frame -/

def bufSize (k : Nat) : Nat := (4 * k + 15) / 16 * 16

/-- The elements of the node at `h` (empty when it is not a level list). -/
def elems {V : Tables2} (x : GoArgs V) (h : Nat) : List Handle := (x.src.viewLs? h).getD []

/-- The number of elements of the node in `rdi` at the entry `t`. -/
abbrev kOf {V : Tables2} (x : GoArgs V) (t : MachineData) : Nat := (elems x t.regs.rdi.toBitVec.toNat).length

/-- The buffer's lowest byte. -/
def bufOf (t : MachineData) (k : Nat) : BitVec 64 :=
  t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize k)

variable [XHost]

/-- **The registers at `llist i`**: `rsp` at the index word, `r13` the buffer, `rbp` the count, `r12` the
node's first element, `rbx` the node; the entry's facts; the node is the level
list; the guard passed. -/
def LRegs (V : Tables2) (n : Nat) (x : GoArgs V) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = bufOf t (kOf x t) - 16#64 ∧ s.regs.r13.toBitVec = bufOf t (kOf x t) ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 (kOf x t) ∧
    s.regs.r12.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * t.regs.rdi.toBitVec.toNat + 16) ∧
    s.regs.rbx.toBitVec = t.regs.rdi.toBitVec ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goBelow V n).args x t ∧
    (goBelow V n).acc x t ∧ RdOK t.regs.rsp.toBitVec 8 ∧
    x.src.viewLs? t.regs.rdi.toBitVec.toNat = some (elems x t.regs.rdi.toBitVec.toNat) ∧ i ≤ kOf x t ∧
    x.lim.toNat + 40 + bufSize (kOf x t) ≤ t.regs.rsp.toBitVec.toNat ∧
    Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat (.ls (elems x t.regs.rdi.toBitVec.toNat))

/-- The ghost values at `llist i`: the store the `i`-th promotion left, its two images, the buffer's cells. -/
structure LG (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 32)
  sus : List (BitVec 32)

/-- **What the loop has built after `i` elements**: the first `i` elements promoted left to right, from the
entry's store to `g.st`, into the buffer's first `i` cells; the images stand for `g.st`; the literal word. -/
def LFacts (V : Tables2) (x : GoArgs V) (t : MachineData) (i : Nat) (g : LG V) : Prop :=
  PromotedList x.sb x.src x.st g.st ((elems x t.regs.rdi.toBitVec.toNat).take i) (g.ws.map (·.toNat)) ∧
    g.ws.length = i ∧ StoreImgOK2 g.st g.img ∧ V.ok g.st g.img g.vi ∧ V.acc t.regs.r14.toBitVec g.vi ∧
    Grow2 x.img g.img ∧ LitResOK g.st x.lr ∧ ScratchOK x.src g.img.us x.old ∧ SrcAgree x.src g.st x.sb ∧
    g.st.decl = x.st.decl ∧
    (∀ (h : Handle) (v : NodeN), g.st.node? h = some (.n v) → x.st.node? h = none →
      F2.Prove.Env.nw g.img.us h = 0) ∧
    ConLecheX86.F2.Flush.Promote.CacheZero2 g.st g.img.us x.st.top ∧
    ConLecheX86.Model.Store.PadsOK2 g.st g.img.us ∧
    Moved.Marks x.src g.st x.img.limit x.sb x.old g.sus ∧ Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus g.sus

/-- **The memory at `llist i`**, right-nested: the return cell, the five saved words, the buffer's unwritten
tail, the two pushed words, the buffer's written head, `go`'s cells at the loop's stack pointer, the frame. -/
def LCells (V : Tables2) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (g : LG V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (bufOf t (kOf x t) + BitVec.ofNat 64 (4 * i)) (bufSize (kOf x t) - 4 * i) ∗
    ((bufOf t (kOf x t) - 8#64) ↦₆₄ 0#64) ∗ ((bufOf t (kOf x t) - 16#64) ↦₆₄ BitVec.ofNat 64 i) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (bufOf t (kOf x t)) g.ws ∗
    (({ x with sus := g.sus } : GoArgs V).cells t.regs.r15.toBitVec t.regs.r14.toBitVec g.img g.vi (bufOf t (kOf x t) - 16#64) ∗ R)

/-- **The level-list loop's cut, for the handles below `n`.** The ghost values are a `Prop`-level existential
of the memory (the cut index carries only `i`). The other two loops' fields are `False` here: their rows give
theirs, and the final table takes one record per `n`. -/
def lcuts (V : Tables2) (n : Nat) : LoopCuts V where
  preW _ _ _ _ _ _ := False
  memW _ _ _ _ _ _ _ := False
  preB _ _ _ _ _ _ := False
  memB _ _ _ _ _ _ _ := False
  preL x _ _ t i s := LRegs V n x t i s
  memL x R ra t i _ m := ∃ g : LG V, LFacts V x t i g ∧ m ⊨ LCells V x R ra t i g

/-! ## Helpers -/

/-- A memory predicate with a ghost value and a fact, opened (the `wpS` of every memory in it). -/
theorem wpS_ghost {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : α → Prop} {P : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (SepProp.Satisfies (P a))) :
    wpS p Q E s (fun m => ∃ a, φ a ∧ m ⊨ P a) :=
  fun m ⟨a, hφ, hm⟩ => h a hφ m hm

/-- `rsp` written with the value it is known to hold. -/
theorem wpS_rsp {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rsp.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rsp := UInt64.ofBitVec v } } M) : wpS p Q E s M := by
  subst h; exact hw

/-- `rbx` written with the value it is known to hold. -/
theorem wpS_rbx {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rbx.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rbx := UInt64.ofBitVec v } } M) : wpS p Q E s M := by
  subst h; exact hw

/-- `r14` and `r15` written with the entry's. -/
theorem wpS_r1415 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v w : UInt64} (h14 : s.regs.r14 = v) (h15 : s.regs.r15 = w)
    (hw : wpS p Q E { s with regs := { s.regs with r14 := v, r15 := w } } M) : wpS p Q E s M := by
  subst h14; subst h15; exact hw

omit [XHost] in
/-- The top four words of the stack area below `r`, and the rest. -/
theorem area4 (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)))) := by
  have hr := r.isLt
  have hl := lo.isLt
  have e32 : (r - 32#64).toNat = r.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e32]
  have e : r.toNat - lo.toNat = r.toNat - 32 - lo.toNat + 8 + 8 + 8 + 8 := by lia
  rw [e, memRegion_split lo _ 8 (by lia), memRegion_split lo _ 8 (by lia),
    memRegion_split lo _ 8 (by lia), memRegion_split lo _ 8 (by lia)]
  have a1 : lo + BitVec.ofNat 64 (r.toNat - 32 - lo.toNat) = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a2 : lo + BitVec.ofNat 64 (r.toNat - 32 - lo.toNat + 8) = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a3 : lo + BitVec.ofNat 64 (r.toNat - 32 - lo.toNat + 8 + 8) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a4 : lo + BitVec.ofNat 64 (r.toNat - 32 - lo.toNat + 8 + 8 + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1, a2, a3, a4]
  ac_rfl

omit [XHost] in
/-- Tag 21 is the level list. (F9's `tag21`.) -/
theorem tag21 {v : Node} (h : tagOf v = 21) : ∃ us, v = .ls us := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h ⊢

omit [XHost] in
/-- The arena units of a level-list node: the count in units `h + 2`, `h + 3`, the handles one to a unit from
`h + 4`. -/
theorem ls_fields {src : Store} {us0 old cur : List (BitVec 32)} {lim : Nat} (hS : ScratchOK src us0 old)
    {h : Handle} {us : List Handle} (hn : src.node? h = some (.ls us)) (hw : Moved.Whole lim old cur h (.ls us)) (hl : us0.length = lim) (hh : lim ≤ h) :
    FieldsOK2 (us0 ++ cur) h (.ls us) := Moved.fields_of_src hS hn hw hl hh

omit [XHost] in
/-- A level list fits: fewer than `2 ^ 32` elements. -/
theorem ls_len {st : Store} (hwf : st.WF2) {h : Handle} {us : List Handle} (hn : st.node? h = some (.ls us)) :
    us.length < 2 ^ 32 := by
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hen⟩ := hn
  have hf := hwf.toWF.fits h ent he
  rw [hen] at hf
  simpa [Node.fits] using hf

omit [XHost] in
/-- `st_mk_llist`'s model keeps the literal word: interning copies `natRes` and `strRes`. -/
theorem internLs_litRes {st st' : Store} {us : List Handle} {h : Handle} {lr : BitVec 64}
    (hi : st.internLsC2 us = some (h, st')) (hl : LitResOK st lr) : LitResOK st' lr := by
  rcases Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact hl
  · exact hl
  · exact hl

/-! ## Arithmetic and the frame -/

omit [XHost] in
theorem and_m16' (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  lia

omit [XHost] in
theorem frame_toNat {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 64 k <<< 2 + 15#64 &&& 18446744073709551600#64).toNat = bufSize k := by
  rw [and_m16']
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  unfold bufSize
  lia

theorem bend_any' {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
/-- The buffer of `b` bytes and the two pushed words carved from the top of the stack area below `r`. -/
theorem carve2 (lo r : BitVec 64) (b : Nat) (h : lo.toNat + b + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 b) b ∗ (memRegion (r - BitVec.ofNat 64 b - 8#64) 8 ∗
        (memRegion (r - BitVec.ofNat 64 b - 16#64) 8 ∗
          memRegion lo ((r - BitVec.ofNat 64 b - 16#64).toNat - lo.toNat))) := by
  have hr := r.isLt
  have hl := lo.isLt
  have e16 : (r - BitVec.ofNat 64 b - 16#64).toNat = r.toNat - b - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e16]
  have e : r.toNat - lo.toNat = r.toNat - b - 16 - lo.toNat + 8 + 8 + b := by lia
  rw [e, memRegion_split lo _ b (by lia), memRegion_split lo _ 8 (by lia),
    memRegion_split lo _ 8 (by lia)]
  have a1 : lo + BitVec.ofNat 64 (r.toNat - b - 16 - lo.toNat) = r - BitVec.ofNat 64 b - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a2 : lo + BitVec.ofNat 64 (r.toNat - b - 16 - lo.toNat + 8) = r - BitVec.ofNat 64 b - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a3 : lo + BitVec.ofNat 64 (r.toNat - b - 16 - lo.toNat + 8 + 8) = r - BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1, a2, a3]
  ac_rfl

omit [XHost] in
theorem lea16 (b r : BitVec 64) (hr : r.toNat < 2 ^ 32) :
    b + r * 4#64 + 16#64 = b + BitVec.ofNat 64 (4 * r.toNat + 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem ls_span {src : Store} {us0 old sus : List (BitVec 32)} (hS : ScratchOK src us0 old) (hc : sus.length = old.length)
    {h : Nat} {us : List Handle} (hn : src.node? h = some (.ls us)) :
    h + 4 + us.length ≤ (us0 ++ sus).length ∧ (us0 ++ sus).length ≤ 2 ^ 32 := by
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hen⟩ := hn
  have hs := hS.1.span h ent he
  have hs2 : (h : Nat) + ent.node.units ≤ src.top := hs.2
  rw [hen] at hs2
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at hs2
  have := hS.1.top_le
  have := hS.1.cap_le
  rw [List.length_append, hc, ← List.length_append, hS.2.1.len]
  exact ⟨by lia, by lia⟩

set_option maxHeartbeats 4000000 in
/-- **The region of `arm 21`** (the level list), for every loop record `L` whose level-list fields are this
file's. -/
theorem r_arm21 {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.GoTable.code k) (n nw : Nat) (L : LoopCuts V)
    (hL : L.preL = (lcuts V (n + 1)).preL) (hM : L.memL = (lcuts V (n + 1)).memL)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 21) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlimt⟩, hbx, hnode⟩ := hpre
  obtain ⟨⟨hok, hvok, hwf, hsb, hlr, hscr, hsa, hlimsb, hdi32, hsbh, htop, hlive, hfit, hpz, hma0⟩, hlt⟩ := id hargs
  obtain ⟨hsacc, hvacc, harea, hscacc⟩ := id hacc
  have hslack : x.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ x.lim.toNat := hfit.1
  have hsl : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hroom : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) hroom
  have hll : x.img.us.length = x.img.limit := GoEntry.len_limit hok
  have hBw : RdOK t.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := GoEntry.joinAcc hok hsacc hscacc
  have hSw : WrOK t.regs.r14.toBitVec 4096 := hsacc.1
  have e8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨nd, hnd, htag, hwh⟩ : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 21 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := hnode
  obtain ⟨us, rfl⟩ := tag21 htag
  have hF := ls_fields hscr hnd hwh hll (Nat.le_trans hlimsb hsbh)
  have hk32 := ls_len hscr.1 hnd
  have hw1 : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 us.length := hF.1
  obtain ⟨hspan, hwl⟩ := ls_span hscr hma0.len hnd
  have hspan' := hspan
  have hwl' := hwl
  rw [List.length_append] at hspan' hwl'
  simp only [BodyMem]
  rw [GoEntry.cells_join x _ _ _ _ _ hll]
  simp only [GoEntry.StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
  rw [area4 x.lo (t.regs.rsp.toBitVec - 8#64) (by lia)]
  refine wpS_rsp hsp (wpS_rbx hbx (wpS_r1415 h14 h15 ?_))
  xstep 5
  xstep 1
  simp only [hw1]
  xrun hk
  · xend
    exact Or.inr ⟨⟨GiveUp.exhausted, rfl, rfl, hdf, hkept⟩, bend_any' hm (by xent)⟩
  · xend
    exact Or.inr ⟨⟨GiveUp.exhausted, rfl, rfl, hdf, hkept⟩, bend_any' hm (by xent)⟩
  rename_i hjb hja _
  have hb1 : 4 * us.length ≤ bufSize us.length ∧ bufSize us.length ≤ 4 * us.length + 15 ∧
      bufSize us.length % 16 = 0 := by unfold bufSize; lia
  have hr9 : (BitVec.ofNat 64 us.length <<< 2 + 15#64 &&& 18446744073709551600#64) =
      BitVec.ofNat 64 (bufSize us.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [frame_toNat hk32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  rw [hr9] at hja
  have e40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hjb' : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, e40] at hjb; lia
  have hja' : bufSize us.length ≤ t.regs.rsp.toBitVec.toNat - 40 - x.lim.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat, e40] at hja
    lia
  simp only [hr9]
  rw [carve2 x.lo (t.regs.rsp.toBitVec - 40#64) (bufSize us.length) (by rw [e40]; lia)]
  obtain ⟨hsr2, hsw2⟩ := harea.guard (slack := 56 + bufSize us.length) (by lia)
  xstep 2
  have hvl : x.src.viewLs? t.regs.rdi.toBitVec.toNat = some us := ConLecheX86.Link.viewLs_of_node hnd
  have hel : elems x t.regs.rdi.toBitVec.toNat = us := by simp only [elems, hvl, Option.getD_some]
  rw [hbp, h12, h13] at *
  xrun hk
  xcut (.llist 0)
  case pre =>
    rw [hL]
    show LRegs V (n + 1) x t 0 _
    simp only [LRegs, bufOf, kOf, hel]
    exact ⟨trivial, trivial, trivial, lea16 _ _ hdi32, trivial, trivial, trivial, hdf, hkept, hal, hargs, hacc,
      hrd, hvl, Nat.zero_le _, by lia, hwh⟩
  case mem =>
    rw [hM]
    refine ⟨⟨x.st, x.img, x.vi, [], x.sus⟩, ⟨by simp only [List.take_zero, List.map_nil]; exact PromotedList.nil,
      rfl, hok, hvok, hvacc, Grow2.refl _, hlr, hscr, hsa, rfl,
      fun h v hn hno => (by rw [hno] at hn; cases hn),
      GoLeafArms.cacheZero_refl _ _, hpz, hma0, Moved.KeepFrom.refl _ _ _⟩, ?_⟩
    have ex : ({ x with sus := x.sus } : GoArgs V) = x := rfl
    simp only [LCells, bufOf, kOf, hel, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
      ConLecheX86.Prove.Store.pointsToWords32_nil, ex]
    rw [GoEntry.cells_join x _ _ _ _ _ hll]
    simp only [GoEntry.StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
    xsep hm
  case meas =>
    simp only [ConLecheX86.Prove.Cap16.GoCuts.GoCut.meas]; lia

end ConLecheX86.F2.Prove.Cap16.LList120
