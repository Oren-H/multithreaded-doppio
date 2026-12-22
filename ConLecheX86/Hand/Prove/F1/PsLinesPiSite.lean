import ConLecheX86.Prove.F1.PsLinesPbody
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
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

namespace ConLecheX86.Hand.Prove.F1.PsLinesPiSite
open ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsLines (off Win kB_pb piPre)
open ConLecheX86.Prove.F1.PfNat (NilRes nilAddr)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem D)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (NumOrHit)

variable {V : Tables2} {W : RestView} [XHost]

/-! ## What holds along the path -/

/-- The index field of a `forallE` line whose prefix up to `},"ie":` is `J4` bytes long. -/
def aI (x : LsArgs V W) (j J4 : Nat) : LineArgs :=
  ⟨x.base + BitVec.ofNat 64 (off x.ls j + J4), x.L.drop (off x.ls j + J4)⟩

/-- What the index site leaves at its join for the field `A`: a number of `n` bytes with the value `v`, read by
`pf_nat` or predicted (`NumOrHit`), or `pf_nat`'s nil return. -/
def IdxRes (A : LineArgs) (rax rdx : BitVec 64) : Prop :=
  (∃ n v, rdx = A.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 v ∧ v < 10 ^ 19 ∧ n ≤ A.L.length ∧
    0x0A#8 ∉ A.L.take n ∧ NumOrHit A.L n v) ∨ rdx = nilAddr

/-- After the type: the loop invariant at line `j`, the line's prefix up to `},"ie":` (`J4` bytes, the body,
name and type texts `sB`, `sN`, `sT` with their values), and the three values in `r8`, `r9`, `r10`. -/
def NumsF (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat) (s : MachineData) : Prop :=
  LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧
  Win (bytesU x.L) (off x.ls j) (piPre bi ++ kB_pb ++ sB ++ kName ++ sN ++ kType ++ sT ++ kIe) ∧
  (piPre bi ++ kB_pb ++ sB ++ kName ++ sN ++ kType ++ sT ++ kIe).length = J4 ∧
  (10 : UInt8) ∉ sB ∧ (10 : UInt8) ∉ sN ∧ (10 : UInt8) ∉ sT ∧
  ConLeche.Json.NumberText sB (v1 : Int) ∧ ConLeche.Json.NumberText sN (v2 : Int) ∧
  ConLeche.Json.NumberText sT (v3 : Int) ∧ v1 < 10 ^ 19 ∧ v2 < 10 ^ 19 ∧ v3 < 10 ^ 19 ∧
  s.regs.r8.toBitVec = BitVec.ofNat 64 v1 ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 v2 ∧
  s.regs.r10.toBitVec = BitVec.ofNat 64 v3

/-- At the miss `ps_lines__t6m_pi` and at the call `ps_lines__t6p_pi`: `NumsF` and `rdi` at the index field. -/
def MissF (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat) (s : MachineData) : Prop :=
  NumsF room dc x t j p q bi sB sN sT v1 v2 v3 J4 s ∧ s.regs.rdi.toBitVec = (aI x j J4).p

/-- At the join `ps_lines__t6j_pi`: `NumsF` (with the next prediction in the loop invariant) and the index
(`rax`, `rdx`). -/
def JoinF (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat) (s : MachineData) : Prop :=
  NumsF room dc x t j p q bi sB sN sT v1 v2 v3 J4 s ∧
    IdxRes (aI x j J4) s.regs.rax.toBitVec s.regs.rdx.toBitVec

/-! ## The cut table of the path -/

inductive PCut where
  | head (bi : BinderInfoRec)
  | miss (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat)
  | pf (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat)
  | join (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat)

/-- The cut table of the `forallE` path of line `j` (parse state `p`, image `q`). Every cut's memory is the
loop's (`LoopMem` at the cut's `rsp`): the path writes only the second prediction's cells before `pa_pi`. -/
def pcuts (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) : Cuts PCut where
  lab
    | .head .. => "ps_lines__pbody"
    | .miss .. => "ps_lines__t6m_pi"
    | .pf .. => "ps_lines__t6p_pi"
    | .join .. => "ps_lines__t6j_pi"
  pre
    | .head bi => fun s => LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧
        (D x j).take (piPre bi).length = piPre bi ∧
        s.regs.rdx.toBitVec = s.regs.rbx.toBitVec + BitVec.ofNat 64 (piPre bi).length
    | .miss bi sB sN sT v1 v2 v3 J4 => fun s => MissF room dc x t j p q bi sB sN sT v1 v2 v3 J4 s
    | .pf bi sB sN sT v1 v2 v3 J4 => fun s => MissF room dc x t j p q bi sB sN sT v1 v2 v3 J4 s
    | .join bi sB sN sT v1 v2 v3 J4 => fun s => JoinF room dc x t j p q bi sB sN sT v1 v2 v3 J4 s
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec)
  meas
    | .head .. => fun _ => 3
    | .miss .. => fun _ => 2
    | .pf .. => fun _ => 1
    | .join .. => fun _ => 0

/-! ## Where the path ends: the hypotheses of its regions -/

/-- A run from `ps_lines__gen` (line `j` handed to the general reader) reaches `T`. -/
def GenH (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) (T : MachineState → Prop) : Prop :=
  ∀ s : MachineData, LoopRegs room dc x t j p q s →
    Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_lines__gen") s T

/-- A give-up (`r14`, `r15`, DF and `Kept` as at the entry `t`, the caller's frame `R` in memory) reaches `T`. -/
def EndH (R : SepProp) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.Exit.GiveUpAt t a s → s.dmem ⊨ anyHeap ∗ R → Runs a s T

/-- A run from `ps_lines__next` of line `j + 1` reaches `T`. -/
def NextH (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (T : MachineState → Prop) : Prop :=
  ∀ (p' : PState) (q' : PImg V W) (s : MachineData), LoopRegs room dc x t (j + 1) p' q' s →
    Satisfies (LoopMem dc x R ra t q' s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_lines__next") s T

/-! ## Facts the regions use -/

/-- A give-up of a callee called at `s` (`r14`, `r15`, `Kept` there as at the entry `t`) reaches `T`. -/
theorem endH_at {R : SepProp} {t : MachineData} {T : MachineState → Prop} (hend : EndH R t T)
    {s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : ConLecheX86.Prove.Exit.GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    Runs a st T :=
  hend a st ⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩ hm

/-- An exit to `ps_lines__gen` with the loop invariant and the loop's memory: `GenH`. -/
theorem exit_gen {ι : Type} {C : Cuts ι} {n : Nat} {room : Room} {dc : Nat} {x : LsArgs V W} {R : SepProp}
    {ra : Int64} {t : MachineData} {j : Nat} {p : PState} {q : PImg V W} {T : MachineState → Prop}
    (hgen : GenH room dc x R ra t j p q T) {s : MachineData} (hL : LoopRegs room dc x t j p q s) {M : SepProp}
    (hM : M ⊢ LoopMem dc x R ra t q s.regs.rsp.toBitVec) :
    ExitS (fun a s' => Runs a s' (C.Tgt (fun st => Runs st.pc st.data T) n)) (Kraken.Labels.label! "ps_lines__gen")
      s (Satisfies M) :=
  exit_end fun m hm => hgen { s with dmem := m } hL (Satisfies.mono hM hm)

/-- An exit to `ps_lines__next` of line `j + 1` with the loop invariant and the loop's memory: `NextH`. -/
theorem exit_next {ι : Type} {C : Cuts ι} {n : Nat} {room : Room} {dc : Nat} {x : LsArgs V W} {R : SepProp}
    {ra : Int64} {t : MachineData} {j : Nat} {T : MachineState → Prop} (hnext : NextH room dc x R ra t j T)
    (p' : PState) (q' : PImg V W) {s : MachineData} (hL : LoopRegs room dc x t (j + 1) p' q' s) {M : SepProp}
    (hM : M ⊢ LoopMem dc x R ra t q' s.regs.rsp.toBitVec) :
    ExitS (fun a s' => Runs a s' (C.Tgt (fun st => Runs st.pc st.data T) n)) (Kraken.Labels.label! "ps_lines__next")
      s (Satisfies M) :=
  exit_end fun m hm => hnext p' q' { s with dmem := m } hL (Satisfies.mono hM hm)

omit [XHost] in
/-- The first byte of a window at `o + n` is the byte `n` of the lend from `o` on. -/
theorem win_drop_get {L : List (BitVec 8)} {o n : Nat} {c : UInt8} {cs : List UInt8}
    (h : Win (bytesU L) (o + n) (c :: cs)) :
    ∃ h' : n < (L.drop o).length, UInt8.ofBitVec ((L.drop o)[n]'h') = c := by
  unfold Win at h
  have h0 := congrArg (fun l => l[0]?) h
  simp only [List.getElem?_take, List.length_cons, Nat.zero_lt_succ, ↓reduceIte, List.getElem?_cons_zero,
    List.getElem?_drop, Nat.add_zero] at h0
  have hlt : o + n < (bytesU L).length := by
    rcases Nat.lt_or_ge (o + n) (bytesU L).length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at h0; exact absurd h0 (by simp)
  have hl : o + n < L.length := by rw [bytesU_length] at hlt; exact hlt
  refine ⟨by rw [List.length_drop]; omega, ?_⟩
  rw [List.getElem?_eq_getElem hlt] at h0
  have e : (bytesU L)[o + n] = c := Option.some.inj h0
  rw [List.getElem_drop]
  simpa [bytesU] using e

omit [XHost] in
/-- The index read at the join, followed by `}`: con-leche reads it as a number. -/
theorem numOrHit_close {L : List (BitVec 8)} {o n v : Nat} {cs : List UInt8} (h : NumOrHit (L.drop o) n v)
    (hw : Win (bytesU L) (o + n) (0x7D :: cs)) :
    ConLeche.Json.parseNumber (line (L.drop o)) = some ((v : Int), (line (L.drop o)).drop n) := by
  obtain ⟨hlen, e⟩ := win_drop_get hw
  refine ConLecheX86.Hand.Prove.F1.PsLinesPredict.NumOrHit.resolve h hlen (by rw [e]; decide) ?_
  intro he
  rw [he] at e
  exact absurd e (by decide)

end ConLecheX86.Hand.Prove.F1.PsLinesPiSite
