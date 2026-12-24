import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardBase
import ConLecheX86.Prove.F9.PinsC.BiSlots
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split wpS_open1 giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons pointsToWords32RO_nil words32RO_append)

namespace ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.NatOpGuard

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

/-! ## Memory shapes -/

theorem frame40 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 40) 40 =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8))) := by
  have h := ConLecheX86.Prove.F9.Decl.grant_frame32 r 8 (by omega)
  rw [show (8 + 32 : Nat) = 40 from rfl] at h
  rw [h, show r - 32#64 - BitVec.ofNat 64 8 = r - 40#64 by bv_omega]

theorem words_rec4 (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j + 4 ≤ ws.length)
    (hA : A = a + BitVec.ofNat 64 (8 * j)) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take j) ∗ ((A ↦₆₄ ws.getD j 0#64) ∗ ((A + 8#64) ↦₆₄ ws.getD (j + 1) 0#64) ∗
      ((A + 16#64) ↦₆₄ ws.getD (j + 2) 0#64) ∗ ((A + 24#64) ↦₆₄ ws.getD (j + 3) 0#64) ∗
      ((A + 32#64) ↦₆₄* ws.drop (j + 4))) := by
  have e : ws.drop j = ws.getD j 0#64 :: ws.getD (j + 1) 0#64 :: ws.getD (j + 2) 0#64 :: ws.getD (j + 3) 0#64 ::
      ws.drop (j + 4) := by
    rw [List.drop_eq_getElem_cons (i := j) (by omega), List.drop_eq_getElem_cons (i := j + 1) (by omega),
      List.drop_eq_getElem_cons (i := j + 1 + 1) (by omega), List.drop_eq_getElem_cons (i := j + 1 + 1 + 1) (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < ws.length by omega),
      List.getElem?_eq_getElem (show j + 1 < ws.length by omega), List.getElem?_eq_getElem (show j + 2 < ws.length by omega),
      List.getElem?_eq_getElem (show j + 3 < ws.length by omega), Option.getD_some]
  conv => lhs; rw [← List.take_append_drop j ws]
  rw [WordList.words_append, e, List.length_take, Nat.min_eq_left (by omega), ← hA]
  simp only [pointsToWords64_cons]
  have e1 : A + 8#64 + 8#64 = A + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : A + 16#64 + 8#64 = A + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : A + 24#64 + 8#64 = A + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [e1, e2, e3]

variable [XHost]

theorem pre_eq (T : Tables2) (x : QArgs T NOGArgs) (t : MachineData) :
    (natOpGuardC T).pre x t = QCells x.x ∗ (DeclCells x.a.S x.a.d ∗ NatOpTblCells) ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := rfl

/-! ## The cut table -/

inductive Cut | entry | find | hit | dep | depsOk | stored | yes | no

/-- What holds at every cut of the body (after the prologue): the frame 40 bytes below the entry `rsp`, the callee-
saved registers the body keeps, `rbx` at record `k`, `r13` its name, the entry's facts. -/
def BodyRegs (T : Tables2) (x : QArgs T NOGArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ s.regs.rbx.toBitVec = x.a.d.db + BitVec.ofNat 64 (8 * (4 * x.a.k)) ∧
    s.regs.r13.toBitVec.toNat = x.a.cv.name ∧
    (natOpGuardC T).args x t.noMem ∧ (natOpGuardC T).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

def depOk {T : Tables2} (x : QArgs T NOGArgs) (o : Nat) : Bool :=
  hof x.x.hs o == x.a.cv.name || (x.x.V.findV x.x.st (hof x.x.hs o)).isSome

def cuts (T : Tables2) (x : QArgs T NOGArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_op_guard" | .find => "nat_op_guard__find" | .hit => "nat_op_guard__hit"
    | .dep => "nat_op_guard__dep" | .depsOk => "nat_op_guard__deps_ok" | .stored => "nat_op_guard__stored"
    | .yes => "nat_op_guard__yes" | .no => "nat_op_guard__no"
  pre
    | .entry => fun s => s = t ∧ s.df = false ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        (natOpGuardC T).args x t.noMem ∧ (natOpGuardC T).acc x t.noMem
    | .find => fun s => BodyRegs T x t s ∧ ∃ j, j ≤ 15 ∧
        s.regs.r12.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j) ∧ s.regs.rbp.toBitVec = BitVec.ofNat 64 j ∧
        ∀ i < j, hof x.x.hs (ent i).nm ≠ x.a.cv.name
    | .hit => fun s => BodyRegs T x t s ∧ ∃ j, j < 15 ∧
        s.regs.r12.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j) ∧ nogIdx x.x.hs x.a.cv.name = some j
    | .dep => fun s => BodyRegs T x t s ∧ ∃ j i, j < 15 ∧
        s.regs.r12.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j) ∧ nogIdx x.x.hs x.a.cv.name = some j ∧
        nogLit x.x = true ∧ i ≤ (ent j).deps.length ∧ s.regs.rbp.toBitVec = BitVec.ofNat 64 i ∧
        ((ent j).deps.take i).all (depOk x) = true
    | .depsOk => fun s => BodyRegs T x t s ∧ ∃ j, j < 15 ∧
        s.regs.r12.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j) ∧ nogIdx x.x.hs x.a.cv.name = some j ∧
        nogLit x.x = true ∧ nogDeps x.x x.a.cv.name (ent j) = true
    | .stored => fun s => BodyRegs T x t s ∧ ∃ j, j < 15 ∧
        s.regs.r12.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j) ∧ nogIdx x.x.hs x.a.cv.name = some j ∧
        nogLit x.x = true ∧ nogDeps x.x x.a.cv.name (ent j) = true ∧ nogBool x.x (ent j) = true
    | .yes => fun s => BodyRegs T x t s ∧ ∃ j, j < 15 ∧
        s.regs.r12.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j) ∧ nogIdx x.x.hs x.a.cv.name = some j ∧
        natOpGuardM x.x x.a = some true
    | .no => fun s => BodyRegs T x t s ∧ ∃ j, j < 15 ∧
        s.regs.r12.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j) ∧ nogIdx x.x.hs x.a.cv.name = some j ∧
        natOpGuardM x.x x.a = some false
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((natOpGuardC T).pre x t.noMem ∗ R))
    | .find => fun _ => SepProp.Satisfies (CutMem x t ra R)
    | .hit => fun _ => SepProp.Satisfies (CutMem x t ra R)
    | .dep => fun _ => SepProp.Satisfies (CutMem x t ra R)
    | .depsOk => fun _ => SepProp.Satisfies (CutMem x t ra R)
    | .stored => fun _ => SepProp.Satisfies (CutMem x t ra R)
    | .yes => fun _ => SepProp.Satisfies (CutMem x t ra R)
    | .no => fun _ => SepProp.Satisfies (CutMem x t ra R)
  meas
    | .entry => fun _ => 10000
    | .find => fun s => 1000 + (15 - s.regs.rbp.toBitVec.toNat)
    | .hit => fun _ => 900
    | .dep => fun s => 100 + (8 - s.regs.rbp.toBitVec.toNat)
    | .depsOk => fun _ => 50
    | .stored => fun _ => 40
    | .yes => fun _ => 30
    | .no => fun _ => 20

/-- `BodyRegs` at a later state with the same kept registers. -/
theorem BodyRegs.mono {T : Tables2} {x : QArgs T NOGArgs} {t s s' : MachineData} (h : BodyRegs T x t s)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.r14 = s.regs.r14) (h3 : s'.regs.r15 = s.regs.r15)
    (h4 : s'.df = false) (h5 : Kept s s') (h6 : s'.regs.rbx = s.regs.rbx) (h7 : s'.regs.r13 = s.regs.r13) :
    BodyRegs T x t s' := by
  obtain ⟨hsp, h14, h15, -, hk, hbx, h13, ha, hc, hal⟩ := h
  exact ⟨by rw [h1]; exact hsp, h2.trans h14, h3.trans h15, h4, ConLecheX86.Prove.Exit.kept_trans hk h5,
    by rw [h6]; exact hbx, by rw [h7]; exact h13, ha, hc, hal⟩

omit [XHost] in
/-- `nat_shape`'s answer read by `testl %eax, %eax`. -/
theorem ns_bool {b : Bool} {s s1 : MachineData} (h : resB b (afterCall s s1)) :
    (BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 → b = false) ∧
      ((BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false → b = true) := by
  simp only [resB, afterCall] at h
  rw [h]
  cases b <;> decide

omit [XHost] in
theorem nog_false {T : Tables2} {x : QX T} {a : NOGArgs} {j : Nat} (hj : nogIdx x.hs a.cv.name = some j)
    (h : (nogLit x && nogDeps x a.cv.name (ent j) && nogBool x (ent j) && nogStored x a (ent j)) = false) :
    natOpGuardM x a = some false := by
  unfold natOpGuardM; rw [hj]; exact congrArg some h

set_option hygiene false in
/-- Close a cut's memory from `hm` (the body's cells in the region's rewritten form). -/
macro "nog_mem" : tactic => `(tactic| (simp only [BodyMem, QCells, DeclCells, HCells,
  ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]; rw [hS, hS14, ← hsp]; xsep hm))

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (x : QArgs T NOGArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((natOpGuardC T).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hdf, hal, hargs, hacc⟩ := hpre
  have hargs0 := hargs
  have hacc0 := hacc
  obtain ⟨h14, h15, ⟨hS, hdi, hk32, hkn, hshape, hrec, hnm, hty, htop⟩, hrep, hroom⟩ := hargs
  obtain ⟨hqacc, ⟨hdacc, htacc⟩, harea⟩ := hacc
  simp only [MachineData.noMem] at h14 h15 hdi hroom harea
  have hroom80 : x.x.lo.toNat + 80 ≤ s.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  clear hmem
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, ← hS]; exact hdacc.1
  have hDw : RdOK x.a.d.db (8 * x.a.d.dw.length) := hdacc.2.1
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  have hdlen : x.a.d.dw.length = 4 * x.a.d.cap := hshape.2.1
  have hw1 : (x.a.d.dw.getD (4 * x.a.k + 1) 0#64).toNat % 2 ^ 32 = x.a.cv.name := hrec.2.1.1
  rw [pre_eq]
  simp only [MachineData.noMem]
  rw [stack_split (n := 40) (by omega), frame40]
  simp only [QCells, DeclCells, NatOpTblCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [hS, ← h14, ← h15]
  have hA : x.a.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 =
      x.a.d.db + BitVec.ofNat 64 (8 * (4 * x.a.k)) := by
    rw [hdi]; congr 1
    apply BitVec.eq_of_toNat_eq
    have : x.a.d.cap < 2 ^ 58 := by first | exact hshape.2.2 | exact hshape.2.2.1
    have := hshape.1
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (a := x.a.k) (by omega), Nat.mod_eq_of_lt (a := x.a.k) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hnc := hshape.1
  rw [words_rec4 x.a.d.db _ x.a.d.dw (4 * x.a.k) (by omega) hA]
  have hAw : RdOK (x.a.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5) 32 := by
    rw [hA]; exact hDw.sub (8 * (4 * x.a.k)) 32 (by omega)
  xrun hk
  xcut .find
  · refine ⟨⟨rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hA, ?_, hargs0, hacc0, hal⟩, 0, by omega, by simp, rfl,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.d.dw.getD (4 * x.a.k + 1) 0#64))).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
    exact hrec.2.1.1
  · refine sat_cut (x.x.f, x.x.gen, x.x.ws) (Nat.le_refl _) hrep ?_
    show m ⊨ BodyMem x s ra R x.x
    simp only [BodyMem, QCells, DeclCells, NatOpTblCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells]
    rw [hS, ← h14, ← h15, words_rec4 x.a.d.db _ x.a.d.dw (4 * x.a.k) (by omega) hA]
    xsep hm

/-! ## The table scan -/

/-- The slot offsets of the table's entries: H-area words (`8192 ≤ off < 8192 + 4 * 4096`, multiples of 4); at most
7 dependencies. -/
def OffOk (o : Nat) : Prop := 8192 ≤ o ∧ o < 24576 ∧ o % 4 = 0

instance (o : Nat) : Decidable (OffOk o) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

omit [XHost] in
theorem hcell_addr' (S : BitVec 64) {N : Nat} (h1 : 8192 ≤ N) (h2 : N < 24576) :
    S + 8192#64 + BitVec.ofNat 64 (N - 8192) = S + BitVec.setWidth 64 (BitVec.ofNat 32 N) := by
  have e1 : BitVec.setWidth 64 (BitVec.ofNat 32 N) = BitVec.ofNat 64 N := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := N) (by omega),
      Nat.mod_eq_of_lt (a := N) (by omega)]
  rw [e1, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_sub_cancel' h1]

omit [XHost] in
/-- The H cell at byte offset `N` from `S` (the effective address `(%r14,%rax)` with `rax` the zero-extended `N`). -/
theorem hcell (S : BitVec 64) (hs : List (BitVec 32)) {N : Nat} (h : OffOk N) (hlen : hs.length = 4096) :
    X86WP.Heap.pointsToWords32 (S + 8192#64) hs =
      ((S + BitVec.setWidth 64 (BitVec.ofNat 32 N)) ↦₃₂ hs.getD ((N - 8192) / 4) 0#32) ∗
        (X86WP.Heap.pointsToWords32 (S + 8192#64) (hs.take ((N - 8192) / 4)) ∗
          X86WP.Heap.pointsToWords32 (S + BitVec.setWidth 64 (BitVec.ofNat 32 N) + 4#64) (hs.drop ((N - 8192) / 4 + 1))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : S + 8192#64 + BitVec.ofNat 64 (4 * ((N - 8192) / 4)) = S + BitVec.setWidth 64 (BitVec.ofNat 32 N) := by
    rw [show 4 * ((N - 8192) / 4) = N - 8192 by omega]
    exact hcell_addr' S h1 h2
  rw [WordList.words32_cell _ hs ((N - 8192) / 4) (by omega), e]

/-- An H slot at a literal byte offset `c` from `S` may be read. -/
theorem hrd {S : BitVec 64} (hH : RdOK (S + 8192#64) 16384) (c : Nat) (h1 : 8192 ≤ c) (h2 : c + 4 ≤ 24576) :
    RdOK (S + BitVec.ofNat 64 c) 4 := by
  have := hH.sub (c - 8192) 4 (by omega)
  rwa [BitVec.add_assoc, show (8192#64 : BitVec 64) = BitVec.ofNat 64 8192 from rfl, BitVec.ofNat_add_ofNat,
    Nat.add_sub_cancel' h1] at this

/-- Slot `N` of the handle table, stated with its access right before the step that reads it. -/
theorem wpS_hs {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {S : BitVec 64} {hs : List (BitVec 32)} (N : Nat) (h : P ⊢ X86WP.Heap.pointsToWords32 (S + 8192#64) hs ∗ F) (h1 : 8192 ≤ N ∧ N < 24576) (h2 : N % 4 = 0)
    (h3 : (N - 8192) / 4 < hs.length) (hacc : RdOK (S + BitVec.ofNat 64 N) 4)
    (k : MemRd (Satisfies P) (S + BitVec.ofNat 64 N) .W32 (hs.getD ((N - 8192) / 4) 0#32) → RdOK (S + BitVec.ofNat 64 N) 4 →
      wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  k (X86WP.Heap.MemRd.of_words32_in h (by
    rw [show S + BitVec.ofNat 64 N = S + 8192#64 + BitVec.ofNat 64 (N - 8192) by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_sub_cancel' h1.1], X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    omega) (by omega) h3) hacc

omit [XHost] in
theorem sw_hof (hs : List (BitVec 32)) (i : Nat) : (BitVec.setWidth 64 (hs.getD i 0#32)).toNat = hslot hs i := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]; rfl

omit [XHost] in
theorem sw_ofNat (v : BitVec 32) : BitVec.setWidth 64 v = BitVec.ofNat 64 v.toNat := (BitVec.ofNat_toNat _ _).symm

omit [XHost] in
theorem eq32_iff {r : BitVec 64} {v : BitVec 32} {c : Nat} (hr : r.toNat = c) (hc : c < 2 ^ 32) :
    BitVec.setWidth 32 r = v ↔ v.toNat = c := by
  constructor
  · intro h; rw [← h, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hc]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hc, h]

omit [XHost] in
theorem ent_eq {j : Nat} (hj : j < natOpTbl.length) : natOpTbl[j] = ent j := by
  show _ = natOpTbl.getD j _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

omit [XHost] in
theorem nogIdx_hit {hs : List (BitVec 32)} {c j : Nat} (hj : j < 15) (hm : hof hs (ent j).nm = c)
    (hprev : ∀ i < j, hof hs (ent i).nm ≠ c) : nogIdx hs c = some j := by
  unfold nogIdx
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨by rw [natOpTbl_length]; exact hj, ?_, fun i hi => ?_⟩
  · rw [ent_eq]; simp only [beq_iff_eq]; exact hm
  · rw [ent_eq]; simp only [beq_iff_eq]; exact hprev i hi

theorem ent_ok : ∀ j : Fin 15, OffOk (ent j.val).nm ∧ OffOk (ent j.val).ty ∧ (ent j.val).deps.length ≤ 7 ∧
    ∀ o ∈ (ent j.val).deps, OffOk o := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem r_find {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (x : QArgs T NOGArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((natOpGuardC T).Outcome 0 x R ra t) .find := by
  xenter hk
  obtain ⟨hB, j, hj, hr12, hrbp, hprev⟩ := hpre
  have hB0 := hB
  obtain ⟨hsp, h14s, h15s, hdf, hkept, hrbx, hr13, hargs, hacc, hal⟩ := hB
  obtain ⟨h14, h15, ⟨hS, hdi, hk32, hkn, hshape, hrec, hnm, hty, htop⟩, hrep, hroom⟩ := hargs
  simp only [MachineData.noMem] at h14 h15
  have hS14 : x.x.S = s.regs.r14.toBitVec := by rw [h14s]; exact h14.symm
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  clear hmem
  refine wpS_cut (fun q hq1 hq2 => ?_)
  simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS, hS14]
  xstep 3
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14s h15s hdf hkept, by xdrop hm⟩
  · rename_i hlt
    have hj' : j < 15 := by
      rw [hrbp] at hlt
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      omega
    obtain ⟨hN1, hN2, hN3⟩ := (ent_ok ⟨j, hj'⟩).1
    obtain ⟨hqacc, ⟨hdacc, htacc⟩, harea⟩ := hacc
    have hTr : RdOK s.regs.r12.toBitVec 48 := by
      rw [hr12]; exact htacc.sub (48 * j) 48 (by rw [natOpWords_length]; omega)
    have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) 16384 := by
      have := hqacc.2.2.2.1; rw [hS14, hlen] at this; exact this
    rw [tbl_cells j hj' hr12]
    generalize hN : (ent j).nm = N at hN1 hN2 hN3 ⊢
    rw [hcell _ _ ⟨hN1, hN2, hN3⟩ hlen]
    have hHN : RdOK (s.regs.r14.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 N)) 4 := by
      rw [← hcell_addr' _ hN1 hN2]
      exact hHr.sub _ 4 (by omega)
    have hc32 : x.a.cv.name < 2 ^ 32 := by rw [← hrec.2.1.1]; exact Nat.mod_lt _ (by decide)
    have hcell_eq : hof x.x.hs N = (x.x.hs.getD ((N - 8192) / 4) 0#32).toNat := rfl
    xstep 6
    ·
      rename_i heq
      have hm' : hof x.x.hs (ent j).nm = x.a.cv.name := by
        rw [hN, hcell_eq]; exact (eq32_iff hr13 hc32).mp heq
      xcut .hit
      · exact ⟨hB0, j, hj', hr12, nogIdx_hit hj' hm' hprev⟩
      · refine sat_cut q hq1 hq2 ?_
        simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
        rw [hS, hS14, tbl_cells j hj' hr12, hN, hcell _ _ ⟨hN1, hN2, hN3⟩ hlen]
        xsep hm
      · omega
    ·
      rename_i hne
      xcut .find
      · refine ⟨hB0, j + 1, by omega, ?_, ?_, ?_⟩
        · rw [hr12, BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.ofNat_add_ofNat,
            show 48 * j + 48 = 48 * (j + 1) by omega]
        · rw [hrbp]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact hprev i h
          · rw [hN, hcell_eq]
            intro he
            have := (eq32_iff hr13 hc32).mpr he
            simp [this] at hne
      · refine sat_cut q hq1 hq2 ?_
        simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
        rw [hS, hS14, tbl_cells j hj' hr12, hN, hcell _ _ ⟨hN1, hN2, hN3⟩ hlen]
        xsep hm
      · have h1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32)).toNat = j + 1 := by
          rw [hrbp]
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        have h2 : s.regs.rbp.toBitVec.toNat = j := by
          rw [hrbp, BitVec.toNat_ofNat]; omega
        rw [h1, h2]; omega

/-! ## `natLitSupported`: the three `nat_shape` calls -/

set_option maxHeartbeats 4000000 in
theorem r_hit {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hns : (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape"))
    (x : QArgs T NOGArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((natOpGuardC T).Outcome 0 x R ra t) .hit := by
  xenter hk
  obtain ⟨hB, j, hj, hr12, hidx⟩ := hpre
  have hB0 := hB
  obtain ⟨hsp, h14s, h15s, hdf, hkept, hrbx, hr13, hargs, hacc, hal⟩ := hB
  obtain ⟨h14, h15, ⟨hS, hdi, hk32, hkn, hshape, hrec, hnm, hty, htop⟩, hrep, hroom⟩ := hargs
  obtain ⟨hqacc, ⟨hdacc, htacc⟩, harea⟩ := hacc
  simp only [MachineData.noMem] at h14 h15 hroom harea
  have hroom80 : x.x.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat := hroom
  have hS14 : x.x.S = s.regs.r14.toBitVec := by rw [h14s]; exact h14.symm
  have hB15 : x.x.B = s.regs.r15.toBitVec := by rw [h15s]; exact h15.symm
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) 16384 := by
    have := hqacc.2.2.2.1; rw [hS14, hlen] at this; exact this
  have hrsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea0 : StackArea x.x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact harea.below (n := 40) (by omega)
  have hroom0 : x.x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have h8204 : RdOK (s.regs.r14.toBitVec + 8204#64) 4 := hrd hHr 8204 (by decide) (by decide)
  have h8208 : RdOK (s.regs.r14.toBitVec + 8208#64) 4 := hrd hHr 8208 (by decide) (by decide)
  have h8212 : RdOK (s.regs.r14.toBitVec + 8212#64) 4 := hrd hHr 8212 (by decide) (by decide)
  have h8468 : RdOK (s.regs.r14.toBitVec + 8468#64) 4 := hrd hHr 8468 (by decide) (by decide)
  have h8484 : RdOK (s.regs.r14.toBitVec + 8484#64) 4 := hrd hHr 8484 (by decide) (by decide)
  have h8488 : RdOK (s.regs.r14.toBitVec + 8488#64) 4 := hrd hHr 8488 (by decide) (by decide)
  clear hmem
  refine wpS_cut (fun q hq1 hq2 => ?_)
  simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS, hS14, ← hsp]
  clear hHr
  xstep 1
  refine wpS_hs (S := s.regs.r14.toBitVec) (hs := x.x.hs) 8204 (by xent) (by decide) (by decide) (by rw [hlen]; decide) h8204 (fun hl1 ha1 => ?_)
  xstep 2
  refine wpS_hs (S := s.regs.r14.toBitVec) (hs := x.x.hs) 8484 (by xent) (by decide) (by decide) (by rw [hlen]; decide) h8484 (fun hl2 ha2 => ?_)
  xstep 2
  refine call_ns (y := x.x.upd q) (a := ⟨hof x.x.hs 8204, 4, hof x.x.hs 8484, 1⟩) (F := ?F1) (by xtgt) hns ?m1
    hal0 hdf hS14.symm hB15.symm ?r1 hq2 hroom0 hqacc harea0 ?e1 ?k1
  case m1 =>
    simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
    rw [hS14]; xnormt; xent
  case r1 =>
    exact ⟨sw_hof _ _, node_of_decodeN (dec_BI_N_NAT hrep.pins), rfl, show (4 : Nat) < 2 ^ 32 by decide, sw_ofNat _,
      BitVec.isLt _, rfl, Nat.le_refl 1⟩
  case e1 =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14s h15s hkept, by xdrop hm'⟩))
  case k1 =>
  intro s1 p1 hp1 hrep1 hres1
  have hb1 := ns_bool hres1
  simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS14]
  xstep 2
  ·
    rename_i hz
    xcut .no
    · refine ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx, nog_false hidx ?_⟩
      have h1 : natShapeM x.x (hof x.x.hs 8204) 4 (hof x.x.hs 8484) 1 = false := hb1.1 hz
      simp only [nogLit, h1, Bool.false_and]
    · refine sat_cut p1 (Nat.le_trans hp1 hq1) hrep1 ?_
      nog_mem
  rename_i hnz
  refine wpS_hs (S := s.regs.r14.toBitVec) (hs := x.x.hs) 8208 (by xent) (by decide) (by decide) (by rw [hlen]; decide) h8208 (fun hl3 ha3 => ?_)
  xstep 2
  refine wpS_hs (S := s.regs.r14.toBitVec) (hs := x.x.hs) 8468 (by xent) (by decide) (by decide) (by rw [hlen]; decide) h8468 (fun hl4 ha4 => ?_)
  xstep 2
  refine call_ns (y := x.x.upd p1) (a := ⟨hof x.x.hs 8208, 5, hof x.x.hs 8468, 1⟩) (F := ?F2) (by xtgt) hns ?m2
    hal0 rfl hS14.symm hB15.symm ?r2 hrep1 hroom0 hqacc harea0 ?e2 ?k2
  case m2 =>
    simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
    rw [hS14]; xnormt; xent
  case r2 =>
    exact ⟨sw_hof _ _, node_of_decodeN (dec_BI_N_NAT_ZERO hrep.pins), rfl, show (5 : Nat) < 2 ^ 32 by decide,
      sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
  case e2 =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14s h15s hkept, by xdrop hm'⟩))
  case k2 =>
  intro s2 p2 hp2 hrep2 hres2
  have hb2 := ns_bool hres2
  have h1 : natShapeM x.x (hof x.x.hs 8204) 4 (hof x.x.hs 8484) 1 = true := hb1.2 hnz
  simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS14]
  xstep 2
  ·
    rename_i hz
    xcut .no
    · refine ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx, nog_false hidx ?_⟩
      have h2 : natShapeM x.x (hof x.x.hs 8208) 5 (hof x.x.hs 8468) 1 = false := hb2.1 hz
      simp only [nogLit, h1, h2, Bool.true_and, Bool.false_and]
    · refine sat_cut p2 (Nat.le_trans hp2 (Nat.le_trans hp1 hq1)) hrep2 ?_
      nog_mem
  rename_i hnz2
  refine wpS_hs (S := s.regs.r14.toBitVec) (hs := x.x.hs) 8212 (by xent) (by decide) (by decide) (by rw [hlen]; decide) h8212 (fun hl5 ha5 => ?_)
  xstep 2
  refine wpS_hs (S := s.regs.r14.toBitVec) (hs := x.x.hs) 8488 (by xent) (by decide) (by decide) (by rw [hlen]; decide) h8488 (fun hl6 ha6 => ?_)
  xstep 2
  refine call_ns (y := x.x.upd p2) (a := ⟨hof x.x.hs 8212, 5, hof x.x.hs 8488, 1⟩) (F := ?F3) (by xtgt) hns ?m3
    hal0 rfl hS14.symm hB15.symm ?r3 hrep2 hroom0 hqacc harea0 ?e3 ?k3
  case m3 =>
    simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
    rw [hS14]; xnormt; xent
  case r3 =>
    exact ⟨sw_hof _ _, node_of_decodeN (dec_BI_N_NAT_SUCC hrep.pins), rfl, show (5 : Nat) < 2 ^ 32 by decide,
      sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
  case e3 =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14s h15s hkept, by xdrop hm'⟩))
  case k3 =>
  intro s3 p3 hp3 hrep3 hres3
  have hb3 := ns_bool hres3
  have h2 : natShapeM x.x (hof x.x.hs 8208) 5 (hof x.x.hs 8468) 1 = true := hb2.2 hnz2
  have hp : p3.1 ≤ x.x.f := Nat.le_trans hp3 (Nat.le_trans hp2 (Nat.le_trans hp1 hq1))
  simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS14]
  xrun hk
  ·
    rename_i hz
    xcut .no
    · refine ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx, nog_false hidx ?_⟩
      have h3 : natShapeM x.x (hof x.x.hs 8212) 5 (hof x.x.hs 8488) 1 = false := hb3.1 hz
      simp only [nogLit, h1, h2, h3, Bool.true_and, Bool.false_and]
    · refine sat_cut p3 hp hrep3 ?_
      nog_mem
  ·
    rename_i hnz3 _
    have h3 : natShapeM x.x (hof x.x.hs 8212) 5 (hof x.x.hs 8488) 1 = true := hb3.2 hnz3
    xcut .dep
    · refine ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, 0, hj, hr12, hidx, ?_,
        Nat.zero_le _, rfl, by simp⟩
      simp only [nogLit, h1, h2, h3, Bool.true_and]
    · refine sat_cut p3 hp hrep3 ?_
      nog_mem

/-! ## The dependency loop -/

omit [XHost] in
theorem dep_addr (r rb : BitVec 64) (i : Nat) (hrb : rb = BitVec.ofNat 64 i) :
    r + rb * 4#64 + 20#64 = r + BitVec.ofNat 64 (4 * i + 20) := by
  rw [hrb, ConLecheX86.Prove.F9.ofNat_mul4, BitVec.add_assoc, show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl,
    BitVec.ofNat_add_ofNat]

omit [XHost] in
/-- The dependency word `i` out of the entry's 7, at the effective address of `20(%r12,%rbp,4)`. -/
theorem dep_cell (r rb : BitVec 64) (ds : List (BitVec 32)) (i : Nat) (hi : i < ds.length)
    (hrb : rb = BitVec.ofNat 64 i) :
    ((r + 20#64) ↦₃₂ᵣ* ds) = ((r + 20#64) ↦₃₂ᵣ* ds.take i) ∗ ((r + rb * 4#64 + 20#64) ↦₃₂ᵣ ds.getD i 0#32) ∗
      ((r + rb * 4#64 + 20#64 + 4#64) ↦₃₂ᵣ* ds.drop (i + 1)) := by
  rw [ConLecheX86.Prove.F9.words32RO_split _ ds i hi]
  have e : r + 20#64 + BitVec.ofNat 64 i * 4#64 = r + rb * 4#64 + 20#64 := by
    rw [hrb, BitVec.add_assoc, BitVec.add_comm 20#64, ← BitVec.add_assoc]
  rw [e]

theorem depW_getD {j i : Nat} (hi : i < (ent j).deps.length) :
    (depW j).getD i 0#32 = BitVec.ofNat 32 ((ent j).deps.getD i 0) := by
  have hi' : i < ((ent j).deps ++ List.replicate (7 - (ent j).deps.length) 0).length := by
    rw [List.length_append]; omega
  unfold depW
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem_append_left hi,
    Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

omit [XHost] in
theorem deps_slots : ∀ j : Fin 15, ∀ o ∈ (ent j.val).deps, ∃ j' : Fin 15, (o - 8192) / 4 = 27 + j'.val := by
  decide +kernel

omit [XHost] in
/-- Every dependency slot of the table holds a name node (BiSlots' `dec_ops`: slots 27 .. 41). -/
theorem dep_node {st : Store} {hs : List (BitVec 32)} (hp : ConLecheX86.Prove.F9.Pin.PinsOK st hs) {j o : Nat} (hj : j < 15)
    (ho : o ∈ (ent j).deps) : ∃ v, st.node? (hof hs o) = some (.n v) := by
  obtain ⟨j', hj'⟩ := deps_slots ⟨j, hj⟩ o ho
  have hl15 : (natOpNames ++ natDivModNames).length = 15 := by decide
  have hl : j'.val < (natOpNames ++ natDivModNames).length := by rw [hl15]; exact j'.isLt
  obtain ⟨N, hN⟩ : ∃ N, (natOpNames ++ natDivModNames)[j'.val]? = some N := ⟨_, List.getElem?_eq_getElem hl⟩
  have := dec_ops hp hN
  unfold hof; rw [hj']; exact node_of_decodeN this

theorem all_take_succ {l : List Nat} {p : Nat → Bool} {i : Nat} (hi : i < l.length) (h1 : (l.take i).all p = true)
    (h2 : p (l.getD i 0) = true) : (l.take (i + 1)).all p = true := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.all_append, h1, Bool.true_and]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h2
  simp [h2]

set_option maxHeartbeats 4000000 in
theorem r_dep {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : QArgs T NOGArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((natOpGuardC T).Outcome 0 x R ra t) .dep := by
  xenter hk
  obtain ⟨hB, j, i, hj, hr12, hidx, hlit, hi, hrbp, hall⟩ := hpre
  have hB0 := hB
  obtain ⟨hsp, h14s, h15s, hdf, hkept, hrbx, hr13, hargs, hacc, hal⟩ := hB
  obtain ⟨h14, h15, ⟨hS, hdi, hk32, hkn, hshape, hrec, hnm, hty, htop⟩, hrep, hroom⟩ := hargs
  obtain ⟨hqacc, ⟨hdacc, htacc⟩, harea⟩ := hacc
  simp only [MachineData.noMem] at h14 h15 hroom harea
  have hroom80 : x.x.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat := hroom
  have hS14 : x.x.S = s.regs.r14.toBitVec := by rw [h14s]; exact h14.symm
  have hB15 : x.x.B = s.regs.r15.toBitVec := by rw [h15s]; exact h15.symm
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) 16384 := by
    have := hqacc.2.2.2.1; rw [hS14, hlen] at this; exact this
  have hrsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea0 : StackArea x.x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact harea.below (n := 40) (by omega)
  have hroom0 : x.x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hTr : RdOK s.regs.r12.toBitVec 48 := by
    rw [hr12]; exact htacc.sub (48 * j) 48 (by rw [natOpWords_length]; omega)
  have hdl : (ent j).deps.length ≤ 7 := (ent_ok ⟨j, hj⟩).2.2.1
  have hdo : ∀ o ∈ (ent j).deps, OffOk o := (ent_ok ⟨j, hj⟩).2.2.2
  clear hmem
  refine wpS_cut (fun q hq1 hq2 => ?_)
  simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS, hS14, ← hsp, tbl_cells j hj hr12]
  have hrbpn : s.regs.rbp.toBitVec.toNat = i := by rw [hrbp, BitVec.toNat_ofNat]; omega
  xstep 3
  ·
    rename_i hge
    have hie : i = (ent j).deps.length := by
      rw [hrbp] at hge
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      omega
    xcut .depsOk
    · refine ⟨hB0, j, hj, hr12, hidx, hlit, ?_⟩
      rw [hie, List.take_length] at hall
      exact hall
    · refine sat_cut q hq1 hq2 ?_
      simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
      rw [hS, hS14, ← hsp, tbl_cells j hj hr12]
      xsep hm
    · omega
  rename_i hlt
  have hil : i < (ent j).deps.length := by
    rw [hrbp] at hlt
    simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
    omega
  have hdw : (depW j).length = 7 := depW_len ⟨j, hj⟩
  have hTi : RdOK (s.regs.r12.toBitVec + s.regs.rbp.toBitVec * 4#64 + 20#64) 4 := by
    rw [dep_addr _ _ i hrbp]; exact hTr.sub (4 * i + 20) 4 (by omega)
  rw [dep_cell _ _ (depW j) i (by omega) hrbp, depW_getD hil]
  have hOm : (ent j).deps.getD i 0 ∈ (ent j).deps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]; exact List.getElem_mem hil
  obtain ⟨hO1, hO2, hO3⟩ := hdo _ hOm
  generalize hO : (ent j).deps.getD i 0 = O at hO1 hO2 hO3 hOm ⊢
  rw [hcell _ _ ⟨hO1, hO2, hO3⟩ hlen]
  have hHN : RdOK (s.regs.r14.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 O)) 4 := by
    rw [← hcell_addr' _ hO1 hO2]
    exact hHr.sub _ 4 (by omega)
  clear hHr
  have hc32 : x.a.cv.name < 2 ^ 32 := by rw [← hrec.2.1.1]; exact Nat.mod_lt _ (by decide)
  have e24 : ∀ a : BitVec 64, a + 20#64 + 4#64 = a + 24#64 := fun a => by rw [BitVec.add_assoc]; rfl
  have hrbp1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32)).toNat = i + 1 := by
    rw [hrbp]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hrbp1' : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32) = BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq; rw [hrbp1, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i heq
    have hd : depOk x O = true := by
      have : hof x.x.hs O = x.a.cv.name := (eq32_iff hr13 hc32).mp heq.symm
      simp only [depOk, this, beq_self_eq_true, Bool.true_or]
    xcut .dep
    · exact ⟨BodyRegs.mono hB0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, i + 1, hj, hr12, hidx, hlit, hil,
        hrbp1', all_take_succ hil hall (hO ▸ hd)⟩
    · refine sat_cut q hq1 hq2 ?_
      simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
      rw [hS, hS14, ← hsp, tbl_cells j hj hr12, dep_cell _ _ (depW j) i (by omega) hrbp, depW_getD hil, hO,
        hcell _ _ ⟨hO1, hO2, hO3⟩ hlen, e24]
      xsep hm
    · rw [hrbp1, hrbpn]; omega
  rename_i hne
  have hne' : hof x.x.hs O ≠ x.a.cv.name := by
    intro he
    have := ((eq32_iff hr13 hc32).mpr he).symm
    rw [this, beq_self_eq_true] at hne
    exact Bool.noConfusion hne
  refine call_ef (y := x.x.upd q) (n := hof x.x.hs O) (F := ?F) (by xtgt) hef ?m hal0 hdf hS14.symm hB15.symm
    (sw_hof _ _) (dep_node hrep.pins hj hOm) hq2 (by dsimp only [QX.upd]; omega) hqacc harea0 ?e ?k
  case m =>
    simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
    rw [hS14, hcell _ _ ⟨hO1, hO2, hO3⟩ hlen]; xnormt; xent
  case e =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14s h15s hkept, by xdrop hm'⟩))
  case k =>
  intro s1 f1 hf1 hrep1 hz1
  simp only [afterCall, QX.upd] at hz1
  simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS14]
  xrun hk
  ·
    rename_i hz
    have hdf0 : depOk x O = false := by
      have hf : (x.x.V.findV x.x.st (hof x.x.hs O)).isSome = false := hz1.mp hz
      simp only [depOk, hf, Bool.or_false]
      exact beq_eq_false_iff_ne.mpr hne'
    have hnd : nogDeps x.x x.a.cv.name (ent j) = false := by
      rw [Bool.eq_false_iff]; intro h
      rw [nogDeps, List.all_eq_true] at h
      have h3 : depOk x O = true := h O hOm
      rw [hdf0] at h3; exact Bool.noConfusion h3
    xcut .no
    · exact ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx,
        nog_false hidx (by simp only [hnd, Bool.and_false, Bool.false_and])⟩
    · refine sat_cut (f1, q.2.1, q.2.2) (Nat.le_trans hf1 hq1) hrep1 ?_
      simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
      rw [hS, hS14, ← hsp, tbl_cells j hj hr12, dep_cell _ _ (depW j) i (by omega) hrbp, depW_getD hil, hO, e24]
      xsep hm
    · omega
  rename_i hnz
  have hnz' : s1.regs.rax.toBitVec ≠ 0#64 := by
    intro h; rw [h, beq_self_eq_true] at hnz; exact Bool.noConfusion hnz
  have hd : depOk x O = true := by
    have hsome : (x.x.V.findV x.x.st (hof x.x.hs O)).isSome = true := by
      cases hc : (x.x.V.findV x.x.st (hof x.x.hs O)).isSome with
      | true => rfl
      | false => exact absurd (hz1.mpr hc) hnz'
    simp only [depOk, hsome, Bool.or_true]
  xcut .dep
  · exact ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, i + 1, hj, hr12, hidx, hlit, hil,
      hrbp1', all_take_succ hil hall (hO ▸ hd)⟩
  · refine sat_cut (f1, q.2.1, q.2.2) (Nat.le_trans hf1 hq1) hrep1 ?_
    simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
    rw [hS, hS14, ← hsp, tbl_cells j hj hr12, dep_cell _ _ (depW j) i (by omega) hrbp, depW_getD hil, hO, e24]
    xsep hm
  · rw [hrbp1, hrbpn]; omega

/-! ## The Bool shapes (flag bit 0) -/

omit [XHost] in
theorem flag1 : ∀ j : Fin 15,
    ((BitVec.ofNat 32 (ent j.val).flags &&& 1#32) == 0#32) = ((ent j.val).flags % 2 == 0) := by
  decide +kernel

omit [XHost] in
theorem flag2 : ∀ j : Fin 15,
    ((BitVec.ofNat 32 (ent j.val).flags &&& 2#32) == 0#32) = ((ent j.val).flags / 2 % 2 == 0) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem r_depsOk {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hns : (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape"))
    (x : QArgs T NOGArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((natOpGuardC T).Outcome 0 x R ra t) .depsOk := by
  xenter hk
  obtain ⟨hB, j, hj, hr12, hidx, hlit, hdeps⟩ := hpre
  have hB0 := hB
  obtain ⟨hsp, h14s, h15s, hdf, hkept, hrbx, hr13, hargs, hacc, hal⟩ := hB
  obtain ⟨h14, h15, ⟨hS, hdi, hk32, hkn, hshape, hrec, hnm, hty, htop⟩, hrep, hroom⟩ := hargs
  obtain ⟨hqacc, ⟨hdacc, htacc⟩, harea⟩ := hacc
  simp only [MachineData.noMem] at h14 h15 hroom harea
  have hroom80 : x.x.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat := hroom
  have hS14 : x.x.S = s.regs.r14.toBitVec := by rw [h14s]; exact h14.symm
  have hB15 : x.x.B = s.regs.r15.toBitVec := by rw [h15s]; exact h15.symm
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) 16384 := by
    have := hqacc.2.2.2.1; rw [hS14, hlen] at this; exact this
  have hrsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea0 : StackArea x.x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact harea.below (n := 40) (by omega)
  have hroom0 : x.x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hTr : RdOK s.regs.r12.toBitVec 48 := by
    rw [hr12]; exact htacc.sub (48 * j) 48 (by rw [natOpWords_length]; omega)
  have h8364 : RdOK (s.regs.r14.toBitVec + 8364#64) 4 := hrd hHr 8364 (by decide) (by decide)
  have h8368 : RdOK (s.regs.r14.toBitVec + 8368#64) 4 := hrd hHr 8368 (by decide) (by decide)
  have h8516 : RdOK (s.regs.r14.toBitVec + 8516#64) 4 := hrd hHr 8516 (by decide) (by decide)
  have hf1 : ((BitVec.ofNat 32 (ent j).flags &&& 1#32) == 0#32) = ((ent j).flags % 2 == 0) := flag1 ⟨j, hj⟩
  clear hmem
  refine wpS_cut (fun q hq1 hq2 => ?_)
  simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS, hS14, ← hsp, tbl_cells j hj hr12]
  clear hHr
  xstep 3
  ·
    rename_i hz
    have hb : nogBool x.x (ent j) = true := by
      unfold nogBool; rw [← hf1, beq_iff_eq.mpr hz, Bool.true_or]
    xcut .stored
    · exact ⟨BodyRegs.mono hB0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx, hlit, hdeps, hb⟩
    · refine sat_cut q hq1 hq2 ?_
      simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
      rw [hS, hS14, ← hsp, tbl_cells j hj hr12]
      xsep hm
  rename_i hnz
  refine wpS_hs (S := s.regs.r14.toBitVec) (hs := x.x.hs) 8364 (by xent) (by decide) (by decide) (by rw [hlen]; decide) h8364 (fun hl7 ha7 => ?_)
  xstep 2
  refine wpS_hs (S := s.regs.r14.toBitVec) (hs := x.x.hs) 8516 (by xent) (by decide) (by decide) (by rw [hlen]; decide) h8516 (fun hl8 ha8 => ?_)
  xstep 2
  have hf0 : ((ent j).flags % 2 == 0) = false := by rw [← hf1]; exact hnz
  refine call_ns (y := x.x.upd q) (a := ⟨hof x.x.hs 8364, 0, hof x.x.hs 8516, 1⟩) (F := ?F1) (by xtgt) hns ?m1
    hal0 hdf hS14.symm hB15.symm ?r1 hq2 hroom0 hqacc harea0 ?e1 ?k1
  case m1 =>
    simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
    rw [hS14]; xnormt; xent
  case r1 =>
    exact ⟨sw_hof _ _, node_of_decodeN (dec_BI_N_BOOL_TRUE hrep.pins), by simp, show (0 : Nat) < 2 ^ 32 by decide,
      sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
  case e1 =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14s h15s hkept, by xdrop hm'⟩))
  case k1 =>
  intro s1 p1 hp1 hrep1 hres1
  have hb1 := ns_bool hres1
  simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS14]
  xstep 2
  · rename_i hz
    xcut .no
    · refine ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx, nog_false hidx ?_⟩
      have h1 : natShapeM x.x (hof x.x.hs 8364) 0 (hof x.x.hs 8516) 1 = false := hb1.1 hz
      simp only [nogBool, hf0, h1, Bool.false_and, Bool.false_or, Bool.and_false]
    · refine sat_cut p1 (Nat.le_trans hp1 hq1) hrep1 ?_
      simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
      rw [hS, hS14, ← hsp, tbl_cells j hj hr12]
      xsep hm
  rename_i hnz1
  refine wpS_hs (S := s.regs.r14.toBitVec) (hs := x.x.hs) 8368 (by xent) (by decide) (by decide) (by rw [hlen]; decide) h8368 (fun hl9 ha9 => ?_)
  xstep 2
  refine wpS_hs (S := s.regs.r14.toBitVec) (hs := x.x.hs) 8516 (by xent) (by decide) (by decide) (by rw [hlen]; decide) h8516 (fun hl10 ha10 => ?_)
  xstep 2
  have h1 : natShapeM x.x (hof x.x.hs 8364) 0 (hof x.x.hs 8516) 1 = true := hb1.2 hnz1
  refine call_ns (y := x.x.upd p1) (a := ⟨hof x.x.hs 8368, 0, hof x.x.hs 8516, 1⟩) (F := ?F2) (by xtgt) hns ?m2
    hal0 rfl hS14.symm hB15.symm ?r2 hrep1 hroom0 hqacc harea0 ?e2 ?k2
  case m2 =>
    simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
    rw [hS14]; xnormt; xent
  case r2 =>
    exact ⟨sw_hof _ _, node_of_decodeN (dec_BI_N_BOOL_FALSE hrep.pins), by simp, show (0 : Nat) < 2 ^ 32 by decide,
      sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
  case e2 =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14s h15s hkept, by xdrop hm'⟩))
  case k2 =>
  intro s2 p2 hp2 hrep2 hres2
  have hb2 := ns_bool hres2
  have hp : p2.1 ≤ x.x.f := Nat.le_trans hp2 (Nat.le_trans hp1 hq1)
  simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS14]
  xrun hk
  · rename_i hz
    xcut .no
    · refine ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx, nog_false hidx ?_⟩
      have h2 : natShapeM x.x (hof x.x.hs 8368) 0 (hof x.x.hs 8516) 1 = false := hb2.1 hz
      simp only [nogBool, hf0, h1, h2, Bool.false_and, Bool.false_or, Bool.and_false]
    · refine sat_cut p2 hp hrep2 ?_
      simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
      rw [hS, hS14, ← hsp, tbl_cells j hj hr12]
      xsep hm
  · rename_i hnz2
    have h2 : natShapeM x.x (hof x.x.hs 8368) 0 (hof x.x.hs 8516) 1 = true := hb2.2 hnz2
    xcut .stored
    · refine ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx, hlit, hdeps, ?_⟩
      simp only [nogBool, hf0, h1, h2, Bool.false_or, Bool.true_and]
    · refine sat_cut p2 hp hrep2 ?_
      simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
      rw [hS, hS14, ← hsp, tbl_cells j hj hr12]
      xsep hm

/-! ## The return -/

/-- A return of `nat_op_guard` with the model's answer `b` in `rax` and the entry `j`'s address in `rdx`; the frame's
four cells and the 8 bytes below them are the stack area again. -/
theorem nog_ret {T : Tables2} {x : QArgs T NOGArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {q : Nat × BitVec 32 × List (BitVec 64)} (hq1 : q.1 ≤ x.x.f) (hq2 : QRep (x.x.upd q))
    (hroom : x.x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    {b : Bool} (hres : natOpGuardM x.x x.a = some b) (hrax : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    {j : Nat} (hidx : nogIdx x.x.hs x.a.cv.name = some j)
    (hrdx : st.regs.rdx.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j))
    (hm : st.dmem ⊨ BodyMem x t ra R (x.x.upd q)) :
    (natOpGuardC T).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨⟨b, hres, hrax⟩, ⟨j, hidx, hrdx⟩⟩⟩
  apply sysv_ret_mem (by omega)
  rw [memRegion_zero, emp_sepConj]
  simp only [natOpGuardC, qC, sigNOG, MachineData.noMem]
  rw [stack_split (n := 40) hroom, frame40]
  have hφ : CheckStep x.x (x.x.upd q) ∧ QRep (x.x.upd q) := ⟨CheckStep.upd hq1, hq2⟩
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
    (SepProp.entails_trans (SepProp.pure_intro hφ) (fun _ h => ⟨x.x.upd q, h⟩)))) ?_
  simp only [BodyMem] at hm
  have hm' := SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
  xsep hm'

omit [XHost] in
/-- The frame's cells from the body's `rsp` (`s = r - 40`). -/
theorem fr_addr {r s : BitVec 64} (h : s = r - 40#64) :
    r - 32#64 = s + 8#64 ∧ r - 24#64 = s + 16#64 ∧ r - 16#64 = s + 24#64 ∧ r - 8#64 = s + 32#64 ∧
      r = s + 40#64 := by
  subst h; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

set_option maxHeartbeats 4000000 in
theorem r_no {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (x : QArgs T NOGArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((natOpGuardC T).Outcome 0 x R ra t) .no := by
  xenter hk
  obtain ⟨hB, j, hj, hr12, hidx, hno⟩ := hpre
  obtain ⟨hsp, h14s, h15s, hdf, hkept, hrbx, hr13, hargs, hacc, hal⟩ := hB
  obtain ⟨h14, h15, -, hrep, hroom⟩ := hargs
  obtain ⟨-, -, harea⟩ := hacc
  simp only [MachineData.noMem] at h14 h15 hroom harea
  have hroom80 : x.x.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨hsr, -⟩ := harea.guard (slack := 40) (by omega)
  have hst : RdOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsr
  have hp8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hst.sub 8 8 (by omega)
  have hp16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hst.sub 16 8 (by omega)
  have hp24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hst.sub 24 8 (by omega)
  have hp32 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := hst.sub 32 8 (by omega)
  have hp40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := hst.sub 40 8 (by omega)
  clear hsr hst
  obtain ⟨e1, e2, e3, e4, e5⟩ := fr_addr hsp
  refine wpS_cut (fun q hq1 hq2 => ?_)
  simp only [BodyMem]
  rw [← hsp, e1, e2, e3, e4, e5]
  xrun hk
  xend
  rw [← e1, ← e2, ← e3, ← e4, ← e5, hsp] at hm
  exact nog_ret hq1 hq2 (by omega) (by show s.regs.rsp.toBitVec + 48#64 = _; rw [e5, BitVec.add_assoc]; rfl) hdf
    ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept hno rfl hidx hr12 hm

set_option maxHeartbeats 4000000 in
theorem r_yes {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (x : QArgs T NOGArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((natOpGuardC T).Outcome 0 x R ra t) .yes := by
  xenter hk
  obtain ⟨hB, j, hj, hr12, hidx, hyes⟩ := hpre
  obtain ⟨hsp, h14s, h15s, hdf, hkept, hrbx, hr13, hargs, hacc, hal⟩ := hB
  obtain ⟨h14, h15, -, hrep, hroom⟩ := hargs
  obtain ⟨-, -, harea⟩ := hacc
  simp only [MachineData.noMem] at h14 h15 hroom harea
  have hroom80 : x.x.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨hsr, -⟩ := harea.guard (slack := 40) (by omega)
  have hst : RdOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsr
  have hp8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hst.sub 8 8 (by omega)
  have hp16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hst.sub 16 8 (by omega)
  have hp24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hst.sub 24 8 (by omega)
  have hp32 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := hst.sub 32 8 (by omega)
  have hp40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := hst.sub 40 8 (by omega)
  clear hsr hst
  obtain ⟨e1, e2, e3, e4, e5⟩ := fr_addr hsp
  refine wpS_cut (fun q hq1 hq2 => ?_)
  simp only [BodyMem]
  rw [← hsp, e1, e2, e3, e4, e5]
  xrun hk
  xend
  rw [← e1, ← e2, ← e3, ← e4, ← e5, hsp] at hm
  exact nog_ret hq1 hq2 (by omega) (by show s.regs.rsp.toBitVec + 48#64 = _; rw [e5, BitVec.add_assoc]; rfl) hdf
    ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept hyes rfl hidx hr12 hm

end ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard
