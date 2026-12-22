import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.Prove.F1.PfNatB1Run
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesPredict
import ConLecheX86.Hand.Prove.F1.PsLinesPred627
import ConLecheX86.Hand.Prove.F1.PsLinesSite

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt Win appHead win_app win_app' win_lend win_line win_prefix
  win_cmp win_cmp' win_join win_head win_sub nat_text nlf_bytesU bytesU_take_length rd_at_off rd_sub in_bytes nat_in_line
  lineInv_in wpS_rd)
open ConLecheX86.Prove.F1.PsNat (NatRes dist)
open ConLecheX86.Prove.F1.PfNat (NilRes nilAddr)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem D)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (NumOrHit)
open ConLecheX86.Hand.Prove.F1.PsLinesPred627 (Pred)

variable {V : Tables2} {W : RestView} [XHost]

/-! ## The three numbers' fields -/

/-- The argument's field: from byte 14 of line `j` on. -/
def a1 (x : LsArgs V W) (j : Nat) : LineArgs :=
  ⟨x.base + BitVec.ofNat 64 (off x.ls j + 14), x.L.drop (off x.ls j + 14)⟩

/-- The function's field: after the argument's `n1` bytes and `,"fn":`. -/
def a2 (x : LsArgs V W) (j n1 : Nat) : LineArgs :=
  ⟨x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6), x.L.drop (off x.ls j + 14 + n1 + 6)⟩

/-- The index's field: after the function's `n2` bytes and `},"ie":`. -/
def a3 (x : LsArgs V W) (j n1 n2 : Nat) : LineArgs :=
  ⟨x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2 + 7),
    x.L.drop (off x.ls j + 14 + n1 + 6 + n2 + 7)⟩

/-- A number read at the field `A`: `NatRes` without its two registers. -/
def NF (A : LineArgs) (n v : Nat) : Prop :=
  v < 10 ^ 19 ∧ n ≤ A.L.length ∧ 0x0A#8 ∉ A.L.take n ∧
    ConLeche.Json.parseNumber (line A.L) = some ((v : Int), (line A.L).drop n)

/-- What an id site leaves at its join, at the field `A`: in `rax` and `rdx` a number of `n` bytes that
con-leche reads there or the prediction's hit (`NumOrHit`), or `pf_nat`'s nil return. -/
def NumR (A : LineArgs) (s : MachineData) : Prop :=
  (∃ n v, s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 n ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 v ∧
    v < 10 ^ 19 ∧ n ≤ A.L.length ∧ 0x0A#8 ∉ A.L.take n ∧ NumOrHit A.L n v) ∨
  NilRes A s.regs.rax.toBitVec s.regs.rdx.toBitVec

/-! ## What holds along the path -/

/-- At every cut of the path: the loop invariant at line `j`, the line's index, the 14 bytes `{"app":{"arg":`. -/
def Base (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (s : MachineData) : Prop :=
  LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kApp0

/-- After the argument `v1` (`n1` bytes) and `,"fn":`, `r8 = v1`. -/
def Base2 (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (n1 v1 : Nat) (s : MachineData) : Prop :=
  Base room dc x t j p q s ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 v1 ∧ NF (a1 x j) n1 v1 ∧
    Win (bytesU x.L) (off x.ls j + 14 + n1) kApp1

/-- After the function `v2` (`n2` bytes) and `},"ie":`, `r9 = v2`. -/
def Base3 (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (n1 v1 n2 v2 : Nat) (s : MachineData) : Prop :=
  Base2 room dc x t j p q n1 v1 s ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 v2 ∧ NF (a2 x j n1) n2 v2 ∧
    Win (bytesU x.L) (off x.ls j + 14 + n1 + 6 + n2) kIe

/-- At `ps_lines__n1_zero`. -/
def ZeroP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ h8 : 8 ≤ A.L.length, A.L[0]'(by omega) = 0x30#8 ∧
    ∃ n, ∃ hn : n < 8, 1 ≤ n ∧ (∀ i (hi : i < n), IsD (A.L[i]'(by omega))) ∧ ¬ IsD (A.L[n]'(by omega)) ∧
      (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = 8 * n

/-- At `ps_lines__n1_nodigit`. -/
def NoDigP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ h8 : 8 ≤ A.L.length, s.regs.rax.toBitVec = xw A.L ∧ ¬ IsD (A.L[0]'(by omega))

/-- At `ps_lines__n1_long`. -/
def LongP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ h8 : 8 ≤ A.L.length, s.regs.rax.toBitVec = xw A.L ∧ ∀ i (hi : i < 8), IsD (A.L[i]'(by omega))

/-- At `ps_lines__n1_test`. -/
def TestP (A : LineArgs) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = A.p ∧ LineInv A.L ∧ X86WP.RdOK A.p A.L.length ∧
    ∃ m, ∃ _ : m < A.L.length, 8 ≤ m ∧ s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 m ∧
      (∀ i (hi : i < m), IsD (A.L[i]'(by omega))) ∧ A.L[0]'(by omega) ≠ 0x30#8 ∧
      s.regs.rax.toBitVec = BitVec.ofNat 64 (val A.L m)

/-- At `ps_lines__n1_ret`: what `pf_nat` returns. -/
def RetP (A : LineArgs) (s : MachineData) : Prop :=
  NatRes A s.regs.rax.toBitVec s.regs.rdx.toBitVec ∨ NilRes A s.regs.rax.toBitVec s.regs.rdx.toBitVec

/-! ## The cut table of the path -/

inductive ACut where
  | app
  | z1 | d1 | l1 | t1 | r1
  | s1 (n1 v1 : Nat)
  | fm (n1 v1 : Nat)
  | fj (n1 v1 : Nat)
  | fs (n1 v1 n2 v2 : Nat)
  | am (n1 v1 n2 v2 : Nat)
  | ap (n1 v1 n2 v2 : Nat)

/-- The cut table of the application path of line `j` (parse state `p`, image `q`). Every cut's memory is the
loop's (`LoopMem` at the cut's `rsp`): the path writes only the second prediction's cells. The measure falls
along the path, in the digit loop by the bytes left. -/
def acuts (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) : Cuts ACut where
  lab
    | .app => "ps_lines__app"
    | .z1 => "ps_lines__n1_zero" | .d1 => "ps_lines__n1_nodigit" | .l1 => "ps_lines__n1_long"
    | .t1 => "ps_lines__n1_test" | .r1 => "ps_lines__n1_ret"
    | .s1 .. => "ps_lines__n1_sep"
    | .fm .. => "ps_lines__t6m_fn"
    | .fj .. => "ps_lines__t6j_fn"
    | .fs .. => "ps_lines__m1_sep"
    | .am .. => "ps_lines__t6m_app"
    | .ap .. => "ps_lines__t6p_app"
  pre
    | .app => fun s => LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧ (D x j).take 8 = appHead
    | .z1 => fun s => Base room dc x t j p q s ∧ ZeroP (a1 x j) s
    | .d1 => fun s => Base room dc x t j p q s ∧ NoDigP (a1 x j) s
    | .l1 => fun s => Base room dc x t j p q s ∧ LongP (a1 x j) s
    | .t1 => fun s => Base room dc x t j p q s ∧ TestP (a1 x j) s
    | .r1 => fun s => Base room dc x t j p q s ∧ RetP (a1 x j) s
    | .s1 n1 v1 => fun s => Base room dc x t j p q s ∧
        s.regs.rdx.toBitVec = (a1 x j).p + BitVec.ofNat 64 n1 ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 v1 ∧
        NF (a1 x j) n1 v1 ∧ Win (bytesU x.L) (off x.ls j + 14 + n1) (kApp1.take 4)
    | .fm n1 v1 => fun s => Base2 room dc x t j p q n1 v1 s ∧ s.regs.rdi.toBitVec = (a2 x j n1).p ∧
        LineInv (a2 x j n1).L ∧ X86WP.RdOK (a2 x j n1).p (a2 x j n1).L.length
    | .fj n1 v1 => fun s => Base2 room dc x t j p q n1 v1 s ∧ NumR (a2 x j n1) s
    | .fs n1 v1 n2 v2 => fun s => Base2 room dc x t j p q n1 v1 s ∧
        s.regs.rdx.toBitVec = (a2 x j n1).p + BitVec.ofNat 64 n2 ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 v2 ∧
        NF (a2 x j n1) n2 v2 ∧ Win (bytesU x.L) (off x.ls j + 14 + n1 + 6 + n2) (kIe.take 4)
    | .am n1 v1 n2 v2 => fun s => Base3 room dc x t j p q n1 v1 n2 v2 s ∧ s.regs.rdi.toBitVec = (a3 x j n1 n2).p ∧
        LineInv (a3 x j n1 n2).L ∧ X86WP.RdOK (a3 x j n1 n2).p (a3 x j n1 n2).L.length
    | .ap n1 v1 n2 v2 => fun s => Base3 room dc x t j p q n1 v1 n2 v2 s ∧ s.regs.rdi.toBitVec = (a3 x j n1 n2).p ∧
        LineInv (a3 x j n1 n2).L ∧ X86WP.RdOK (a3 x j n1 n2).p (a3 x j n1 n2).L.length
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec)
  meas
    | .app => fun _ => 40 * 2 ^ 64
    | .z1 | .d1 | .l1 => fun _ => 38 * 2 ^ 64
    | .t1 => fun s => 37 * 2 ^ 64 + dist (a1 x j) s
    | .r1 => fun _ => 36 * 2 ^ 64
    | .s1 .. => fun _ => 34 * 2 ^ 64
    | .fm .. => fun _ => 33 * 2 ^ 64
    | .fj .. => fun _ => 32 * 2 ^ 64
    | .fs .. => fun _ => 31 * 2 ^ 64 + 1
    | .am .. => fun _ => 31 * 2 ^ 64
    | .ap .. => fun _ => 30 * 2 ^ 64

/-! ## Where the path ends: the hypotheses of its regions -/

/-- A run from `ps_lines__gen` (line `j` handed to the general reader) reaches `T`. -/
def GenH (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) (T : MachineState → Prop) : Prop :=
  ∀ s : MachineData, LoopRegs room dc x t j p q s →
    Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_lines__gen") s T

/-- A give-up (`r14`, `r15`, DF and `Kept` as at the entry `t`, the caller's frame `R` in memory) is in `T`. -/
def EndH (R : SepProp) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.Exit.GiveUpAt t a s → s.dmem ⊨ anyHeap ∗ R → Runs a s T

/-- What holds at `ps_lines__t6j_app`: the argument `v1` and the function `v2` read (in `r8`, `r9`), the bytes
up to the index's field matched, the prediction in `r12`, `r13` (in `LoopRegs`), and the index at its field. -/
def AjF (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (n1 v1 n2 v2 : Nat) (s : MachineData) : Prop :=
  Base3 room dc x t j p q n1 v1 n2 v2 s ∧ NumR (a3 x j n1 n2) s

/-- A run from `ps_lines__t6j_app` reaches `T`. -/
def AjH (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) (T : MachineState → Prop) : Prop :=
  ∀ (n1 v1 n2 v2 : Nat) (s : MachineData), AjF room dc x t j p q n1 v1 n2 v2 s →
    Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_lines__t6j_app") s T

/-- What holds after `}` and LF are matched: line `j` is the application line of the index `v3`, the function
`v2` and the argument `v1` (in `rax`, `r9`, `r8`), and `rdx + 2` is the next line's first byte. -/
def SepF (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (v1 v2 v3 : Nat) (s : MachineData) : Prop :=
  LoopRegs room dc x t j p q s ∧ ∃ hj : j < x.ls.length,
    s.regs.rax.toBitVec = BitVec.ofNat 64 v3 ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 v2 ∧
    s.regs.r8.toBitVec = BitVec.ofNat 64 v1 ∧ v1 < 10 ^ 19 ∧ v2 < 10 ^ 19 ∧ v3 < 10 ^ 19 ∧
    lineStep room p (x.ls[j]'hj) = exprEntryF2 p v3 (.app v2 v1) ∧
    s.regs.rdx.toBitVec + 2#64 = x.base + BitVec.ofNat 64 (off x.ls (j + 1))

/-! ## Facts the regions use -/

/-- The loop's memory, all but the caller's frame given up. -/
theorem loopMem_any {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {r : BitVec 64} {m : DataMem} (hm : m ⊨ LoopMem dc x R ra t q r) : m ⊨ anyHeap ∗ R := by
  simp only [LoopMem, ← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A give-up exit at `s'` of a run from a cut whose state `s` holds the loop invariant. -/
theorem giveUpAt_of {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {s s' : MachineData} {a : Int64} (hL : LoopRegs room dc x t j p q s)
    (ha : ConLecheX86.Prove.Exit.GiveUp a) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) (hk : Kept s s') : ConLecheX86.Prove.Exit.GiveUpAt t a s' :=
  ⟨ha, h14.trans hL.2.2.1, h15.trans hL.2.2.2.1, hdf, Kept.trans' hL.2.2.2.2.2.1 hk⟩

omit [XHost] in
/-- A load of `w` bytes at offset `i` of a field `A` that lies at offset `O` of a lend `a ↦ᵣ L`. -/
theorem rd_fld {Q F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} {A : LineArgs} {O : Nat}
    (hp : A.p = a + BitVec.ofNat 64 O) (hL : A.L = L.drop O) (i : Nat) (w : Width)
    (h : Q ⊢ (a ↦ᵣ L) ∗ F) (hoff : i + w.bytes ≤ A.L.length) {addr : BitVec 64}
    (haddr : addr = A.p + BitVec.ofNat 64 i) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w (wordOfBytes w ((A.L.drop i).take w.bytes)) := by
  have hl : O + i + w.bytes ≤ L.length := by
    rw [hL, List.length_drop] at hoff
    cases w <;> simp only [Width.bytes] at hoff ⊢ <;> omega
  rw [hL, List.drop_drop]
  exact rd_at (O + i) w h hl (by rw [haddr, hp, BitVec.add_assoc, BitVec.ofNat_add])

theorem Base.same {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {s s' : MachineData} (h : Base room dc x t j p q s) (hrsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hk : Kept s s')
    (hbp : s'.regs.rbp = s.regs.rbp) (hbx : s'.regs.rbx = s.regs.rbx) (hr12 : s'.regs.r12 = s.regs.r12)
    (hr13 : s'.regs.r13 = s.regs.r13) : Base room dc x t j p q s' :=
  ⟨ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same h.1 hrsp h14 h15 hdf hk hbp hbx hr12 hr13, h.2.1, h.2.2⟩

/-- `Base` at a state whose prediction registers changed: the rest as at `s`, the new prediction `hP`. -/
theorem Base.setP {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {s s' : MachineData} (h : Base room dc x t j p q s) (hrsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hk : Kept s s')
    (hbp : s'.regs.rbp = s.regs.rbp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hP : Pred s'.regs.r12.toBitVec s'.regs.r13.toBitVec) : Base room dc x t j p q s' :=
  ⟨ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.setP h.1 hrsp h14 h15 hdf hk hbp hbx hP, h.2.1, h.2.2⟩

theorem Base2.same {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {n1 v1 : Nat} {s s' : MachineData} (h : Base2 room dc x t j p q n1 v1 s)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hr12 : s'.regs.r12 = s.regs.r12) (hr13 : s'.regs.r13 = s.regs.r13) (h8 : s'.regs.r8 = s.regs.r8) :
    Base2 room dc x t j p q n1 v1 s' :=
  ⟨Base.same h.1 hrsp h14 h15 hdf hk hbp hbx hr12 hr13, by rw [h8]; exact h.2.1, h.2.2⟩

/-- `Base3` at a state whose prediction registers changed. -/
theorem Base3.setP {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {n1 v1 n2 v2 : Nat} {s s' : MachineData} (h : Base3 room dc x t j p q n1 v1 n2 v2 s)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hP : Pred s'.regs.r12.toBitVec s'.regs.r13.toBitVec) (h8 : s'.regs.r8 = s.regs.r8)
    (h9 : s'.regs.r9 = s.regs.r9) : Base3 room dc x t j p q n1 v1 n2 v2 s' :=
  ⟨⟨Base.setP h.1.1 hrsp h14 h15 hdf hk hbp hbx hP, by rw [h8]; exact h.1.2.1, h.1.2.2⟩,
    by rw [h9]; exact h.2.1, h.2.2⟩

/-- At every cut: line `j` holds its first 14 bytes. -/
theorem Base.len {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {s : MachineData} (h : Base room dc x t j p q s) : 14 ≤ (x.ls[j]'h.2.1).length :=
  win_prefix h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.1 (P := kApp0) (by decide) h.2.2

/-- After the argument: line `j` holds the argument and `,"fn":`. -/
theorem Base2.len {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {n1 v1 : Nat} {s : MachineData} (h : Base2 room dc x t j p q n1 v1 s) :
    14 + n1 + 6 ≤ (x.ls[j]'h.1.2.1).length := by
  obtain ⟨⟨hL, hj, wK⟩, -, ⟨-, hn1, hno1, -⟩, wF⟩ := h
  have hLA : ConLecheX86.Prove.F1.PsView.LinesAt x.ls x.L := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [a1] at hn1 hno1
  have wA := win_lend (o := off x.ls j + 14) hn1
  have hlA := bytesU_take_length hn1
  have nA := nlf_bytesU hno1
  have wP2 := win_app' (win_app' wK wA rfl) wF
    (by simp only [List.length_append, hlA, show kApp0.length = 14 from rfl]; omega)
  have := win_prefix hLA hj (by simp only [List.mem_append, not_or]; exact ⟨⟨by decide, nA⟩, by decide⟩) wP2
  simp only [List.length_append, hlA, show kApp0.length = 14 from rfl, show kApp1.length = 6 from rfl] at this
  omega

/-- After the function: line `j` holds the argument, `,"fn":`, the function and `},"ie":`. -/
theorem Base3.len {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {n1 v1 n2 v2 : Nat} {s : MachineData} (h : Base3 room dc x t j p q n1 v1 n2 v2 s) :
    14 + n1 + 6 + n2 + 7 ≤ (x.ls[j]'h.1.1.2.1).length := by
  obtain ⟨⟨⟨hL, hj, wK⟩, -, ⟨-, hn1, hno1, -⟩, wF⟩, -, ⟨-, hn2, hno2, -⟩, wI⟩ := h
  have hLA : ConLecheX86.Prove.F1.PsView.LinesAt x.ls x.L := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [a1, a2] at hn1 hno1 hn2 hno2
  have wA := win_lend (o := off x.ls j + 14) hn1
  have hlA := bytesU_take_length hn1
  have nA := nlf_bytesU hno1
  have wF' := win_lend (o := off x.ls j + 14 + n1 + 6) hn2
  have hlF := bytesU_take_length hn2
  have nF := nlf_bytesU hno2
  have hl0 : kApp0.length = 14 := rfl
  have hl1 : kApp1.length = 6 := rfl
  have hl2 : kIe.length = 7 := rfl
  have wP2 := win_app' (win_app' wK wA rfl) wF (by simp only [List.length_append, hlA, hl0]; omega)
  have wP3 := win_app' (win_app' wP2 wF' (by simp only [List.length_append, hlA, hl0, hl1]; omega)) wI
    (by simp only [List.length_append, hlA, hlF, hl0, hl1]; omega)
  have := win_prefix hLA hj (by
    simp only [List.mem_append, not_or]; exact ⟨⟨⟨⟨by decide, nA⟩, by decide⟩, nF⟩, by decide⟩) wP3
  simp only [List.length_append, hlA, hlF, hl0, hl1, hl2] at this
  omega

/-- The line read: after the index `v3` (`n3` bytes) the bytes `}` and LF; then line `j` is the application line
of the three numbers, and `rdx + 2` is line `j + 1`'s first byte. -/
theorem sepF_of {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {n1 v1 n2 v2 n3 v3 : Nat} {s : MachineData}
    (hB : Base3 room dc x t j p q n1 v1 n2 v2 s) (hN : NF (a3 x j n1 n2) n3 v3)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 v3)
    (hdx : s.regs.rdx.toBitVec = (a3 x j n1 n2).p + BitVec.ofNat 64 n3)
    (wE : Win (bytesU x.L) (off x.ls j + 14 + n1 + 6 + n2 + 7 + n3) (kEnd1 ++ [10])) :
    SepF room dc x t j p q v1 v2 v3 s := by
  obtain ⟨⟨⟨hL, hj, wK⟩, h12, ⟨hv1, hn1, hno1, hp1⟩, wF⟩, h13, ⟨hv2, hn2, hno2, hp2⟩, wI⟩ := hB
  obtain ⟨hv3, hn3, hno3, hp3⟩ := hN
  dsimp only [a1, a2, a3] at hn1 hno1 hp1 hn2 hno2 hp2 hn3 hno3 hp3 hdx
  have hLA : ConLecheX86.Prove.F1.PsView.LinesAt x.ls x.L := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hA := nat_text hn1 hno1 hp1
  have nA := nlf_bytesU hno1
  have wA := win_lend (o := off x.ls j + 14) hn1
  have hlA := bytesU_take_length hn1
  have hF := nat_text hn2 hno2 hp2
  have nF := nlf_bytesU hno2
  have wF' := win_lend (o := off x.ls j + 14 + n1 + 6) hn2
  have hlF := bytesU_take_length hn2
  have hI := nat_text hn3 hno3 hp3
  have nI := nlf_bytesU hno3
  have wI' := win_lend (o := off x.ls j + 14 + n1 + 6 + n2 + 7) hn3
  have hlI := bytesU_take_length hn3
  have hl0 : kApp0.length = 14 := rfl
  have hl1 : kApp1.length = 6 := rfl
  have hl2 : kIe.length = 7 := rfl
  have wP2 := win_app' (win_app' wK wA rfl) wF (by simp only [List.length_append, hlA, hl0]; omega)
  have wP3 := win_app' (win_app' wP2 wF' (by simp only [List.length_append, hlA, hl0, hl1]; omega)) wI
    (by simp only [List.length_append, hlA, hlF, hl0, hl1]; omega)
  have wP4 := win_app' wP3 wI' (by simp only [List.length_append, hlA, hlF, hl0, hl1, hl2]; omega)
  have wP5 := win_app' wP4 wE (by simp only [List.length_append, hlA, hlF, hlI, hl0, hl1, hl2]; omega)
  have wLine : Win (bytesU x.L) (off x.ls j) (appLine (bytesU ((x.L.drop (off x.ls j + 14)).take n1))
      (bytesU ((x.L.drop (off x.ls j + 14 + n1 + 6)).take n2))
      (bytesU ((x.L.drop (off x.ls j + 14 + n1 + 6 + n2 + 7)).take n3)) ++ [10]) := by
    simpa only [appLine, List.append_assoc] using wP5
  have hline := win_line hLA hj (by
    simp only [appLine, List.mem_append, not_or]
    exact ⟨⟨⟨⟨⟨⟨by decide, nA⟩, by decide⟩, nF⟩, by decide⟩, nI⟩, by decide⟩) wLine
  refine ⟨hL, hj, hax, h13, h12, hv1, hv2, hv3, ?_, ?_⟩
  · rw [hline]; exact ConLecheX86.F2.Prove.F1.PsLines.lineStep_expr (appLine_record hA hF hI)
  · have e : x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2 + 7) + BitVec.ofNat 64 n3 + 2#64 =
        x.base + BitVec.ofNat 64 (off x.ls j + 14 + n1 + 6 + n2 + 7 + n3 + 2) := by
      simp only [BitVec.ofNat_add]; ac_rfl
    rw [hdx, e, off_succ hj, hline]
    congr 2
    simp only [appLine, List.length_append, hlA, hlF, hlI, hl0, hl1, hl2, show kEnd1.length = 1 from rfl]
    omega

omit [XHost] in
/-- A window whose first byte is no digit: the byte of `L` there is no digit. -/
theorem nd_win {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (ho : o < L.length) (h : Win (bytesU L) o c)
    (hc : 0 < c.length) (hb : (c[0]'hc).toNat < 0x30 ∨ 0x39 < (c[0]'hc).toNat) : ¬ IsD (L[o]'ho) := by
  unfold Win at h
  have e := congrArg (fun l => l[0]?) h
  simp only [List.getElem?_take, hc, ite_true, List.getElem?_drop, Nat.add_zero, bytesU, List.getElem?_map,
    List.getElem?_eq_getElem ho, List.getElem?_eq_getElem hc, Option.map_some, Option.some.injEq] at e
  have e2 := congrArg UInt8.toNat e
  simp only [UInt8.toNat_ofBitVec] at e2
  unfold IsD
  omega

omit [XHost] in
/-- A window whose first byte is not LF: the byte of `L` there is not LF. -/
theorem nlf_win {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (ho : o < L.length) (h : Win (bytesU L) o c)
    (hc : 0 < c.length) (hb : (c[0]'hc).toNat ≠ 10) : L[o]'ho ≠ 0x0A#8 := by
  unfold Win at h
  have e := congrArg (fun l => l[0]?) h
  simp only [List.getElem?_take, hc, ite_true, List.getElem?_drop, Nat.add_zero, bytesU, List.getElem?_map,
    List.getElem?_eq_getElem ho, List.getElem?_eq_getElem hc, Option.map_some, Option.some.injEq] at e
  have e2 := congrArg UInt8.toNat e
  simp only [UInt8.toNat_ofBitVec] at e2
  intro hl
  rw [hl] at e2
  exact hb (by rw [← e2]; rfl)

omit [XHost] in
/-- A window of the lines at offset `O + i` is a window of the field `L.drop O` at `i`. -/
theorem win_fld {L : List (BitVec 8)} {O i : Nat} {c : List UInt8} (h : Win (bytesU L) (O + i) c) :
    Win (bytesU (L.drop O)) i c := by
  unfold Win at h ⊢
  rw [ConLecheX86.Prove.F1.PsLines.bytesU_drop, List.drop_drop]
  exact h

end ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs
