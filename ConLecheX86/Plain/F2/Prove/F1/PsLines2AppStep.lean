import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppMk
import ConLecheX86.Plain.F2.Prove.F1.PsLines2PiAll
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmCnt

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off win_line)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- **An application line whole**: con-leche reads it as the application of the next id; its length, the next line's place. -/
theorem appStep {x : LsArgs V (withTab W)} {j : Nat} (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length) {room : Room} {p : PState}
    {P : List UInt8} {a f : Nat} (hT : FnOK P a f) (hnl : (10 : UInt8) ∉ P) (ha : a < 10 ^ 10) (hf : f < 10 ^ 10) {sI : List UInt8}
    (hI : NumTx sI p.exprs.size) (hw : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ sI ++ kEnd1) ++ [10])) :
    lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a) ∧
      off x.ls (j + 1) = off x.ls j + P.length + 7 + sI.length + 2 ∧
      12 ≤ x.ls[j].length + 1 ∧ x.ls[j].length + 1 ≤ 192 ∧ x.ls[j].length + 1 ≤ 51 + sI.length := by
  have hnL : (10 : UInt8) ∉ P ++ kIe ++ sI ++ kEnd1 := by
    simp only [List.mem_append, not_or]; exact ⟨⟨⟨hnl, by decide⟩, hI.1⟩, by decide⟩
  have hline := win_line hLA hj hnL hw
  have hoff : off x.ls (j + 1) = off x.ls j + P.length + 7 + sI.length + 2 := by
    rw [off_succ hj, hline]
    simp only [List.length_append, show kIe.length = 7 from rfl, show kEnd1.length = 1 from rfl]; omega
  obtain ⟨sA, sF, rfl, hA, hF⟩ := hT
  have l1 := number_len hA.2.1 ha (by decide)
  have l2 := number_len hF.2.1 hf (by decide)
  have l3 := hI.2.2
  have hlen : x.ls[j].length = 28 + sA.length + sF.length + sI.length := by
    rw [hline]
    simp only [List.length_append, show kApp0.length = 14 from rfl, show kApp1.length = 6 from rfl, show kIe.length = 7 from rfl,
      show kEnd1.length = 1 from rfl]
    omega
  refine ⟨?_, hoff, by omega, by omega, by omega⟩
  rw [hline]
  exact ConLecheX86.F2.Prove.F1.PsLines.lineStep_expr (appLine_record hA.2.1 hF.2.1 hI.2.1)

/-- The line read up to the function's id. -/
def AIe (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (t : MachineData)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (P : List UInt8) (a f : Nat) (s : MachineData) : Prop :=
  Ln LG room dc x t j p q g P s ∧ FnOK P a f ∧ a < p.exprs.size ∧ f < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧
    s.regs.rdi.toBitVec = (exAt q.ids f).setWidth 64 ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length)

/-- The same, and the due id of `n` digits stands behind `},"ie":`. -/
def AHit (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (t : MachineData)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (P : List UInt8) (a f n : Nat) (s : MachineData) : Prop :=
  AIe LG room dc x t j p q g P a f s ∧ 3 ≤ n ∧ n ≤ 9 ∧ g.off = BitVec.ofInt 32 ((n : Int) - 8) ∧
    ∃ sI, sI.length = n ∧ NumTx sI p.exprs.size ∧ Win (bytesU x.L) (off x.ls j) (P ++ kIe ++ sI)

/-- The line is whole and its own id is the next one: what stands until the maker's call. -/
def AppL (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (t : MachineData)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (a f : Nat) (s : MachineData) : Prop :=
  LoopCore LG room dc x t j p q g s ∧ LoopCnt x j q g ∧ (∃ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a) ∧
    12 ≤ x.ls[j].length + 1 ∧ x.ls[j].length + 1 ≤ 192) ∧ a < p.exprs.size ∧ f < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧
    s.regs.r8.toBitVec = (exAt q.ids f).setWidth 64 ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1))

inductive AiCut where
  | ie (g : Rd) (P : List UInt8) (a f : Nat)
  /-- the counter ran out: its word (`c`) means nothing here -/
  | cnt (g : Rd) (c : BitVec 64) (P : List UInt8) (a f n : Nat)
  | fin (g : Rd) (P : List UInt8) (a f n : Nat)
  | ieread (g : Rd) (P : List UInt8) (a f : Nat)
  | ierdv (g : Rd) (P : List UInt8) (a f : Nat)
  | dead (g : Rd) (a f : Nat)
  | learnt (g : Rd) (a f : Nat)

/-- The cut table of the line's own id. -/
def aicuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) :
    Cuts AiCut where
  lab
    | .ie .. => "ps_plain__app_ie"
    | .cnt .. => "ps_plain__app_cnt"
    | .fin .. => "ps_plain__app_end"
    | .ieread .. => "ps_plain__app_ieread"
    | .ierdv .. => "ps_plain__app_ierd_val"
    | .dead .. => "ps_plain__app_dead"
    | .learnt .. => "ps_plain__app_learnt"
  pre
    | .ie g P a f => AIe LG room dc x t j p q g P a f
    | .cnt g _ P a f n => AHit LG room dc x t j p q g P a f n
    | .fin g P a f n => AHit LG room dc x t j p q g P a f n
    | .ieread g P a f => AIe LG room dc x t j p q g P a f
    | .ierdv g P a f => fun s => Ln LG room dc x t j p q g (P ++ kIe) s ∧ FnOK P a f ∧ a < p.exprs.size ∧
        f < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧ s.regs.r8.toBitVec = (exAt q.ids f).setWidth 64 ∧
        s.regs.rdi.toBitVec = (fldA x j (P ++ kIe).length).p ∧
        NumRes (fldA x j (P ++ kIe).length) s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .dead g a f => fun s => AppL LG room dc x t j p q g a f s ∧ ∃ d1 d2, g.ie = ieW d1 ∧ g.fn = fnW d1 d2
    | .learnt g a f => fun s => AppL LG room dc x t j p q g a f s ∧ MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn
  mem
    | .cnt g c .. => fun s => Satisfies (LoopMem dc x R ra t q { g with cnt := c } s.regs.rsp.toBitVec)
    | .ie g .. | .fin g .. | .ieread g .. | .ierdv g .. | .dead g .. | .learnt g .. =>
        fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .ie .. => fun _ => 6
    | .cnt .. => fun _ => 5
    | .fin .. => fun _ => 4
    | .ieread .. => fun _ => 4
    | .ierdv .. => fun _ => 3
    | .dead .. => fun _ => 2
    | .learnt .. => fun _ => 1

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
