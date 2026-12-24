import ConLecheX86.Plain.F2.Prove.F1.PsLines3Tail
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Node
import ConLecheX86.Plain.F2.Prove.F1.PsLines2PiEnd

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win lamPre)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

section
variable (x : LsArgs V (withTab W)) (j : Nat)

/-- A lambda line's own id is the due one: `n` digits behind `{"ie":`. -/
def KOwn (n : Nat) (p : PState) : Prop := NumAt (x.L.drop (off x.ls j + 6)) n p.exprs.size

/-- The first two words of fixed bytes from byte `B` on are asked, `rax` holds the third eight bytes. -/
def KHd (B : Nat) (w1 w2 : BitVec 64) (s : MachineData) : Prop :=
  win x.L (off x.ls j + B) = w1 ∧ win x.L (off x.ls j + B + 8) = w2 ∧ s.regs.rax.toBitVec = win x.L (off x.ls j + B + 16)

/-- The line begins with `P`; `rdx` stands `c` bytes before its end. -/
def KAt (P : List UInt8) (c : Nat) (s : MachineData) : Prop :=
  Win (bytesU x.L) (off x.ls j) P ∧ (10 : UInt8) ∉ P ∧ s.regs.rdx.toBitVec + BitVec.ofNat 64 c = lpAt x j P.length

/-- `rax` holds the eight bytes behind `P`, `rcx` their place in a table of 4,096. -/
def KMiss (P : List UInt8) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec = win x.L (off x.ls j + P.length) ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (slot 12 (win x.L (off x.ls j + P.length)))

/-- Behind a lambda line's type: the first closing brace is asked, `rax` holds the eight bytes behind it. -/
def KEndLam (P : List UInt8) (s : MachineData) : Prop :=
  Win (bytesU x.L) (off x.ls j + P.length) [0x7D] ∧ s.regs.rax.toBitVec = win x.L (off x.ls j + P.length + 1)

/-- Behind an arrow line's type: `},"ie":` and the due id of `n` digits are asked, `rax` holds the eight bytes behind it. -/
def KEndPi (n : Nat) (p : PState) (P : List UInt8) (s : MachineData) : Prop :=
  Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n p.exprs.size) ∧
    s.regs.rax.toBitVec = win x.L (off x.ls j + P.length + 7 + n)
end

/-- `P` is the line up to the name's number; the body is the line before. -/
def KNm (Hd : List UInt8 → BinderInfoRec → Prop) (bi : BinderInfoRec) (p : PState) (P : List UInt8) : Prop :=
  ∃ P1, BodyOK Hd P1 bi (p.exprs.size - 1) ∧ P = P1 ++ kName

/-- A word with fixed bytes, as the regions read it: `o` its place, `c` the word. -/
theorem kt_rd {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r S : BitVec 64} {w : BitVec 32} {v : BitVec 64} (hS : S = t.regs.r14.toBitVec) (o : Nat) (c : BitVec 64)
    (h : 2425240 ≤ o ∧ (o - 2425240) % 8 = 0 ∧ ktxt[(o - 2425240) / 8]? = some c := by decide) :
    X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t q g r)) (S + BitVec.ofNat 64 o) .W64 c := by
  subst hS
  obtain ⟨h1, h2, h3⟩ := h
  have hl : (o - 2425240) / 8 < 26 := by
    rcases Nat.lt_or_ge ((o - 2425240) / 8) 26 with h | h
    · exact h
    · rw [List.getElem?_eq_none (by show 26 ≤ _; exact h)] at h3; exact absurd h3 (by simp)
  have e : (t.regs.r14.toBitVec + BitVec.ofNat 64 o - (t.regs.r14.toBitVec + 2425240#64)).toNat = o - 2425240 := by
    rw [show t.regs.r14.toBitVec + BitVec.ofNat 64 o - (t.regs.r14.toBitVec + 2425240#64) = BitVec.ofNat 64 o - 2425240#64 by
      generalize BitVec.ofNat 64 o = y; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  have hm := ConLecheX86.Prove.Store.MemRd.of_words64_in (P := LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t q g r)
    (a := t.regs.r14.toBitVec + 2425240#64) (ea := t.regs.r14.toBitVec + BitVec.ofNat 64 o) (ws := ktxt) (off := o - 2425240)
    (by simp only [LoopMem, KtCells]; xent) e h2 hl
  have hg : ktxt[(o - 2425240) / 8]'hl = c := by
    rw [List.getElem?_eq_getElem hl] at h3; exact Option.some.inj h3
  first
    | (rw [hg] at hm; exact hm)
    | (rw [List.getD_eq_getElem?_getD, h3] at hm; exact hm)

/-- And its access. -/
theorem kt_ok {S : BitVec 64} (h : WrOK (S + 2425240#64) 208) (o : Nat) (h1 : 2425240 ≤ o ∧ o + 8 ≤ 2425448 := by decide) : RdOK (S + BitVec.ofNat 64 o) 8 :=
  RdOK.of_wr (wr_part (b := 2425240) (n := 208) h o 8 h1.1 h1.2 (by decide))

/-- The cuts of a lambda line in the loop for six to eight digits. -/
inductive KlCut where
  | head (g : Rd)
  /-- the first two words behind the head are right, `rax` = the third; the binder is not `default` (`k2`), nor `implicit` (`k3`), nor `instImplicit` (`k4`) -/
  | k2 (g : Rd)
  | k3 (g : Rd)
  | k4 (g : Rd)
  /-- all fixed bytes up to the body's number but the last word are asked, `rdx` at the number -/
  | body (g : Rd) (bi : BinderInfoRec)
  /-- `P` = the line up to the name's number; its eight bytes are not in the table -/
  | nmiss (g : Rd) (bi : BinderInfoRec) (P : List UInt8)
  /-- it has `d` digits, one to seven -/
  | nput (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v2 : Nat)
  | name (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v2 : Nat)
  /-- `P` = the line up to the type's number; its eight bytes are not in the table -/
  | tmiss (g : Rd) (bi : BinderInfoRec) (P : List UInt8)
  | tput (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v3 : Nat)
  /-- the type is the id `v3`, of `d` digits -/
  | type (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v3 : Nat)
  /-- `P` = the line up to the end of the type's number; the brace behind it is asked, `rax` = the eight bytes behind it: not another lambda line -/
  | app (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat)
  | oth (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat)
  | slow (g : Rd)

/-- The reader's tables at a cut. -/
def KlCut.g : KlCut → Rd
  | .head g | .k2 g | .k3 g | .k4 g | .body g _ | .nmiss g .. | .nput g .. | .name g .. | .tmiss g .. | .tput g .. | .type g .. | .app g .. | .oth g .. | .slow g => g

/-- **The cut table of line `j`**, a lambda line, in the loop for six to eight digits. The state `p`, `q` is the one before the line; only the tables of texts change in it. -/
def Klcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (n : Nat) (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) : Cuts KlCut where
  lab
    | .head .. => "ps_plain__kl"
    | .k2 .. => "ps_plain__kl_k2"
    | .k3 .. => "ps_plain__kl_k3"
    | .k4 .. => "ps_plain__kl_k4"
    | .body .. => "ps_plain__kl_body"
    | .nmiss .. => "ps_plain__kl_nmiss"
    | .nput .. => "ps_plain__kl_nput"
    | .name .. => "ps_plain__kl_name"
    | .tmiss .. => "ps_plain__kl_tmiss"
    | .tput .. => "ps_plain__kl_tput"
    | .type .. => "ps_plain__kl_type"
    | .app .. => "ps_plain__kl_app"
    | .oth .. => "ps_plain__kl_oth"
    | .slow .. => "ps_plain__kl_slow"
  pre
    | .head g | .slow g => LpStW kLamW LG room dc x t n j p q g
    | .k2 g | .k3 g | .k4 g => fun s => LpStW kLamW LG room dc x t n j p q g s ∧ KOwn x j n p ∧ KHd x j (6 + n) 8879447468495610412#64 5292403994137289250#64 s
    | .body g bi => fun s => LpStW kLamW LG room dc x t n j p q g s ∧ KOwn x j n p ∧ (∀ w ∈ (lamWs bi).dropLast, win x.L (off x.ls j + (6 + n) + w.1) = w.2) ∧
        s.regs.rdx.toBitVec = lpAt x j ((6 + n) + ((biText bi).length + 31))
    | .nmiss g bi P => fun s => LpStW kLamW LG room dc x t n j p q g s ∧ KNm (HdLam p) bi p P ∧ KAt x j P 16 s ∧ KMiss x j P s
    | .nput g bi P d v2 => fun s => LpStW kLamW LG room dc x t n j p q g s ∧ KNm (HdLam p) bi p P ∧ KAt x j P 16 s ∧ KMiss x j P s ∧
        1 ≤ d ∧ d ≤ 7 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v2 ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 d
    | .name g bi P d v2 => fun s => LpStW kLamW LG room dc x t n j p q g s ∧ KNm (HdLam p) bi p P ∧ KAt x j P 16 s ∧
        1 ≤ d ∧ d ≤ 7 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v2 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 d
    | .tmiss g bi P => fun s => LpStW kLamW LG room dc x t n j p q g s ∧ NameOK (HdLam p) P bi (p.exprs.size - 1) ∧ KAt x j P 24 s ∧ KMiss x j P s
    | .tput g bi P d v3 => fun s => LpStW kLamW LG room dc x t n j p q g s ∧ NameOK (HdLam p) P bi (p.exprs.size - 1) ∧ KAt x j P 24 s ∧
        1 ≤ d ∧ d ≤ 9 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v3 ∧ v3 < p.exprs.size ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 d
    | .type g bi P d v3 => fun s => LpStW kLamW LG room dc x t n j p q g s ∧ NameOK (HdLam p) P bi (p.exprs.size - 1) ∧ KAt x j P 24 s ∧
        1 ≤ d ∧ d ≤ 9 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v3 ∧ v3 < p.exprs.size ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 d
    | .app g bi P v3 | .oth g bi P v3 => fun s => LpStW kLamW LG room dc x t n j p q g s ∧ TypeOK (HdLam p) P bi (p.exprs.size - 1) v3 ∧ KAt x j P 24 s ∧
        v3 < p.exprs.size ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧ KEndLam x j P s
  mem i := fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) i.g s.regs.rsp.toBitVec)
  meas
    | .head .. => fun _ => 20
    | .k2 .. => fun _ => 19
    | .k3 .. => fun _ => 18
    | .k4 .. => fun _ => 17
    | .body .. => fun _ => 16
    | .nmiss .. => fun _ => 15
    | .nput .. => fun _ => 14
    | .name .. => fun _ => 13
    | .tmiss .. => fun _ => 12
    | .tput .. => fun _ => 11
    | .type .. => fun _ => 10
    | .app .. => fun _ => 9
    | .oth .. => fun _ => 7
    | .slow .. => fun _ => 1

/-- The cuts of a lambda line in the loop for nine digits. -/
inductive QlCut where
  | head (g : Rd)
  /-- the first two words behind the head are right, `rax` = the third; the binder is not `default` (`k2`), nor `implicit` (`k3`), nor `instImplicit` (`k4`) -/
  | k2 (g : Rd)
  | k3 (g : Rd)
  | k4 (g : Rd)
  /-- all fixed bytes up to the body's number but the last word are asked, `rdx` at the number -/
  | body (g : Rd) (bi : BinderInfoRec)
  /-- `P` = the line up to the name's number; its eight bytes are not in the table -/
  | nmiss (g : Rd) (bi : BinderInfoRec) (P : List UInt8)
  /-- it has `d` digits, one to seven -/
  | nput (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v2 : Nat)
  | name (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v2 : Nat)
  /-- `P` = the line up to the type's number; its eight bytes are not in the table -/
  | tmiss (g : Rd) (bi : BinderInfoRec) (P : List UInt8)
  /-- the type is the id `v3`, of `d` digits -/
  | type (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v3 : Nat)
  /-- `P` = the line up to the end of the type's number; the brace behind it is asked, `rax` = the eight bytes behind it: not another lambda line -/
  | app (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat)
  | oth (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat)
  | slow (g : Rd)

/-- The reader's tables at a cut. -/
def QlCut.g : QlCut → Rd
  | .head g | .k2 g | .k3 g | .k4 g | .body g _ | .nmiss g .. | .nput g .. | .name g .. | .tmiss g .. | .type g .. | .app g .. | .oth g .. | .slow g => g

/-- **The cut table of line `j`**, a lambda line, in the loop for nine digits. The state `p`, `q` is the one before the line; only the tables of texts change in it. -/
def Qlcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) : Cuts QlCut where
  lab
    | .head .. => "ps_plain__ql"
    | .k2 .. => "ps_plain__ql_k2"
    | .k3 .. => "ps_plain__ql_k3"
    | .k4 .. => "ps_plain__ql_k4"
    | .body .. => "ps_plain__ql_body"
    | .nmiss .. => "ps_plain__ql_nmiss"
    | .nput .. => "ps_plain__ql_nput"
    | .name .. => "ps_plain__ql_name"
    | .tmiss .. => "ps_plain__ql_tmiss"
    | .type .. => "ps_plain__ql_type"
    | .app .. => "ps_plain__ql_app"
    | .oth .. => "ps_plain__ql_oth"
    | .slow .. => "ps_plain__ql_slow"
  pre
    | .head g | .slow g => LpStW kLamW LG room dc x t 9 j p q g
    | .k2 g | .k3 g | .k4 g => fun s => LpStW kLamW LG room dc x t 9 j p q g s ∧ KOwn x j 9 p ∧ KHd x j (6 + 9) 8879447468495610412#64 5292403994137289250#64 s
    | .body g bi => fun s => LpStW kLamW LG room dc x t 9 j p q g s ∧ KOwn x j 9 p ∧ (∀ w ∈ (lamWs bi).dropLast, win x.L (off x.ls j + (6 + 9) + w.1) = w.2) ∧
        s.regs.rdx.toBitVec = lpAt x j ((6 + 9) + ((biText bi).length + 31))
    | .nmiss g bi P => fun s => LpStW kLamW LG room dc x t 9 j p q g s ∧ KNm (HdLam p) bi p P ∧ KAt x j P 16 s ∧ KMiss x j P s
    | .nput g bi P d v2 => fun s => LpStW kLamW LG room dc x t 9 j p q g s ∧ KNm (HdLam p) bi p P ∧ KAt x j P 16 s ∧ KMiss x j P s ∧
        1 ≤ d ∧ d ≤ 7 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v2 ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 d
    | .name g bi P d v2 => fun s => LpStW kLamW LG room dc x t 9 j p q g s ∧ KNm (HdLam p) bi p P ∧ KAt x j P 16 s ∧
        1 ≤ d ∧ d ≤ 7 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v2 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 d
    | .tmiss g bi P => fun s => LpStW kLamW LG room dc x t 9 j p q g s ∧ NameOK (HdLam p) P bi (p.exprs.size - 1) ∧ KAt x j P 24 s ∧ KMiss x j P s
    | .type g bi P d v3 => fun s => LpStW kLamW LG room dc x t 9 j p q g s ∧ NameOK (HdLam p) P bi (p.exprs.size - 1) ∧ KAt x j P 24 s ∧
        1 ≤ d ∧ d ≤ 9 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v3 ∧ v3 < p.exprs.size ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 d
    | .app g bi P v3 | .oth g bi P v3 => fun s => LpStW kLamW LG room dc x t 9 j p q g s ∧ TypeOK (HdLam p) P bi (p.exprs.size - 1) v3 ∧ KAt x j P 24 s ∧
        v3 < p.exprs.size ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧ KEndLam x j P s
  mem i := fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) i.g s.regs.rsp.toBitVec)
  meas
    | .head .. => fun _ => 20
    | .k2 .. => fun _ => 19
    | .k3 .. => fun _ => 18
    | .k4 .. => fun _ => 17
    | .body .. => fun _ => 16
    | .nmiss .. => fun _ => 15
    | .nput .. => fun _ => 14
    | .name .. => fun _ => 13
    | .tmiss .. => fun _ => 12
    | .type .. => fun _ => 10
    | .app .. => fun _ => 9
    | .oth .. => fun _ => 7
    | .slow .. => fun _ => 1

/-- The cuts of an arrow line in the loop for six to eight digits. -/
inductive KpCut where
  | head (g : Rd)
  /-- the first two words behind the head are right, `rax` = the third; the binder is not `default` (`k2`), nor `implicit` (`k3`), nor `instImplicit` (`k4`) -/
  | k2 (g : Rd)
  | k3 (g : Rd)
  | k4 (g : Rd)
  /-- all fixed bytes up to the body's number but the last word are asked, `rdx` at the number -/
  | body (g : Rd) (bi : BinderInfoRec)
  /-- `P` = the line up to the name's number; its eight bytes are not in the table -/
  | nmiss (g : Rd) (bi : BinderInfoRec) (P : List UInt8)
  /-- it has `d` digits, one to seven -/
  | nput (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v2 : Nat)
  | name (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v2 : Nat)
  /-- `P` = the line up to the type's number; its eight bytes are not in the table -/
  | tmiss (g : Rd) (bi : BinderInfoRec) (P : List UInt8)
  | tput (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v3 : Nat)
  /-- the type is the id `v3`, of `d` digits -/
  | type (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v3 : Nat)
  /-- `P` = the line up to the end of the type's number; the line's own id and its image are asked, `rax` = the eight bytes behind it: not another arrow line -/
  | app (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat)
  | lam (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat)
  | oth (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat)
  | slow (g : Rd)

/-- The reader's tables at a cut. -/
def KpCut.g : KpCut → Rd
  | .head g | .k2 g | .k3 g | .k4 g | .body g _ | .nmiss g .. | .nput g .. | .name g .. | .tmiss g .. | .tput g .. | .type g .. | .app g .. | .lam g .. | .oth g .. | .slow g => g

/-- **The cut table of line `j`**, an arrow line, in the loop for six to eight digits. The state `p`, `q` is the one before the line; only the tables of texts change in it. -/
def Kpcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (n : Nat) (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) : Cuts KpCut where
  lab
    | .head .. => "ps_plain__kp"
    | .k2 .. => "ps_plain__kp_k2"
    | .k3 .. => "ps_plain__kp_k3"
    | .k4 .. => "ps_plain__kp_k4"
    | .body .. => "ps_plain__kp_body"
    | .nmiss .. => "ps_plain__kp_nmiss"
    | .nput .. => "ps_plain__kp_nput"
    | .name .. => "ps_plain__kp_name"
    | .tmiss .. => "ps_plain__kp_tmiss"
    | .tput .. => "ps_plain__kp_tput"
    | .type .. => "ps_plain__kp_type"
    | .app .. => "ps_plain__kp_app"
    | .lam .. => "ps_plain__kp_lam"
    | .oth .. => "ps_plain__kp_oth"
    | .slow .. => "ps_plain__kp_slow"
  pre
    | .head g | .slow g => LpStW kPiW LG room dc x t n j p q g
    | .k2 g | .k3 g | .k4 g => fun s => LpStW kPiW LG room dc x t n j p q g s ∧ True ∧ KHd x j 6 7071349854538394732#64 7380917594983001705#64 s
    | .body g bi => fun s => LpStW kPiW LG room dc x t n j p q g s ∧ True ∧ (∀ w ∈ (piWs bi).dropLast, win x.L (off x.ls j + 6 + w.1) = w.2) ∧
        s.regs.rdx.toBitVec = lpAt x j (6 + ((biText bi).length + 29))
    | .nmiss g bi P => fun s => LpStW kPiW LG room dc x t n j p q g s ∧ KNm HdPi bi p P ∧ KAt x j P 16 s ∧ KMiss x j P s
    | .nput g bi P d v2 => fun s => LpStW kPiW LG room dc x t n j p q g s ∧ KNm HdPi bi p P ∧ KAt x j P 16 s ∧ KMiss x j P s ∧
        1 ≤ d ∧ d ≤ 7 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v2 ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 d
    | .name g bi P d v2 => fun s => LpStW kPiW LG room dc x t n j p q g s ∧ KNm HdPi bi p P ∧ KAt x j P 16 s ∧
        1 ≤ d ∧ d ≤ 7 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v2 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 d
    | .tmiss g bi P => fun s => LpStW kPiW LG room dc x t n j p q g s ∧ NameOK HdPi P bi (p.exprs.size - 1) ∧ KAt x j P 24 s ∧ KMiss x j P s
    | .tput g bi P d v3 => fun s => LpStW kPiW LG room dc x t n j p q g s ∧ NameOK HdPi P bi (p.exprs.size - 1) ∧ KAt x j P 24 s ∧
        1 ≤ d ∧ d ≤ 9 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v3 ∧ v3 < p.exprs.size ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 d
    | .type g bi P d v3 => fun s => LpStW kPiW LG room dc x t n j p q g s ∧ NameOK HdPi P bi (p.exprs.size - 1) ∧ KAt x j P 24 s ∧
        1 ≤ d ∧ d ≤ 9 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v3 ∧ v3 < p.exprs.size ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 d
    | .app g bi P v3 | .lam g bi P v3 | .oth g bi P v3 => fun s => LpStW kPiW LG room dc x t n j p q g s ∧ TypeOK HdPi P bi (p.exprs.size - 1) v3 ∧ KAt x j P 24 s ∧
        v3 < p.exprs.size ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧ KEndPi x j n p P s
  mem i := fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) i.g s.regs.rsp.toBitVec)
  meas
    | .head .. => fun _ => 20
    | .k2 .. => fun _ => 19
    | .k3 .. => fun _ => 18
    | .k4 .. => fun _ => 17
    | .body .. => fun _ => 16
    | .nmiss .. => fun _ => 15
    | .nput .. => fun _ => 14
    | .name .. => fun _ => 13
    | .tmiss .. => fun _ => 12
    | .tput .. => fun _ => 11
    | .type .. => fun _ => 10
    | .app .. => fun _ => 9
    | .lam .. => fun _ => 8
    | .oth .. => fun _ => 7
    | .slow .. => fun _ => 1

/-- The cuts of an arrow line in the loop for nine digits. -/
inductive QpCut where
  | head (g : Rd)
  /-- the first two words behind the head are right, `rax` = the third; the binder is not `default` (`k2`), nor `implicit` (`k3`), nor `instImplicit` (`k4`) -/
  | k2 (g : Rd)
  | k3 (g : Rd)
  | k4 (g : Rd)
  /-- all fixed bytes up to the body's number but the last word are asked, `rdx` at the number -/
  | body (g : Rd) (bi : BinderInfoRec)
  /-- `P` = the line up to the name's number; its eight bytes are not in the table -/
  | nmiss (g : Rd) (bi : BinderInfoRec) (P : List UInt8)
  /-- it has `d` digits, one to seven -/
  | nput (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v2 : Nat)
  | name (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v2 : Nat)
  /-- `P` = the line up to the type's number; its eight bytes are not in the table -/
  | tmiss (g : Rd) (bi : BinderInfoRec) (P : List UInt8)
  /-- the type is the id `v3`, of `d` digits -/
  | type (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (d v3 : Nat)
  /-- `P` = the line up to the end of the type's number; the line's own id and its image are asked, `rax` = the eight bytes behind it: not another arrow line -/
  | app (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat)
  | lam (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat)
  | oth (g : Rd) (bi : BinderInfoRec) (P : List UInt8) (v3 : Nat)
  | slow (g : Rd)

/-- The reader's tables at a cut. -/
def QpCut.g : QpCut → Rd
  | .head g | .k2 g | .k3 g | .k4 g | .body g _ | .nmiss g .. | .nput g .. | .name g .. | .tmiss g .. | .type g .. | .app g .. | .lam g .. | .oth g .. | .slow g => g

/-- **The cut table of line `j`**, an arrow line, in the loop for nine digits. The state `p`, `q` is the one before the line; only the tables of texts change in it. -/
def Qpcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) : Cuts QpCut where
  lab
    | .head .. => "ps_plain__qp"
    | .k2 .. => "ps_plain__qp_k2"
    | .k3 .. => "ps_plain__qp_k3"
    | .k4 .. => "ps_plain__qp_k4"
    | .body .. => "ps_plain__qp_body"
    | .nmiss .. => "ps_plain__qp_nmiss"
    | .nput .. => "ps_plain__qp_nput"
    | .name .. => "ps_plain__qp_name"
    | .tmiss .. => "ps_plain__qp_tmiss"
    | .type .. => "ps_plain__qp_type"
    | .app .. => "ps_plain__qp_app"
    | .lam .. => "ps_plain__qp_lam"
    | .oth .. => "ps_plain__qp_oth"
    | .slow .. => "ps_plain__qp_slow"
  pre
    | .head g | .slow g => LpStW kPiW LG room dc x t 9 j p q g
    | .k2 g | .k3 g | .k4 g => fun s => LpStW kPiW LG room dc x t 9 j p q g s ∧ True ∧ KHd x j 6 7071349854538394732#64 7380917594983001705#64 s
    | .body g bi => fun s => LpStW kPiW LG room dc x t 9 j p q g s ∧ True ∧ (∀ w ∈ (piWs bi).dropLast, win x.L (off x.ls j + 6 + w.1) = w.2) ∧
        s.regs.rdx.toBitVec = lpAt x j (6 + ((biText bi).length + 29))
    | .nmiss g bi P => fun s => LpStW kPiW LG room dc x t 9 j p q g s ∧ KNm HdPi bi p P ∧ KAt x j P 16 s ∧ KMiss x j P s
    | .nput g bi P d v2 => fun s => LpStW kPiW LG room dc x t 9 j p q g s ∧ KNm HdPi bi p P ∧ KAt x j P 16 s ∧ KMiss x j P s ∧
        1 ≤ d ∧ d ≤ 7 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v2 ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 d
    | .name g bi P d v2 => fun s => LpStW kPiW LG room dc x t 9 j p q g s ∧ KNm HdPi bi p P ∧ KAt x j P 16 s ∧
        1 ≤ d ∧ d ≤ 7 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v2 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 d
    | .tmiss g bi P => fun s => LpStW kPiW LG room dc x t 9 j p q g s ∧ NameOK HdPi P bi (p.exprs.size - 1) ∧ KAt x j P 24 s ∧ KMiss x j P s
    | .type g bi P d v3 => fun s => LpStW kPiW LG room dc x t 9 j p q g s ∧ NameOK HdPi P bi (p.exprs.size - 1) ∧ KAt x j P 24 s ∧
        1 ≤ d ∧ d ≤ 9 ∧ NumAt (x.L.drop (off x.ls j + P.length)) d v3 ∧ v3 < p.exprs.size ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 d
    | .app g bi P v3 | .lam g bi P v3 | .oth g bi P v3 => fun s => LpStW kPiW LG room dc x t 9 j p q g s ∧ TypeOK HdPi P bi (p.exprs.size - 1) v3 ∧ KAt x j P 24 s ∧
        v3 < p.exprs.size ∧ s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 ∧ KEndPi x j 9 p P s
  mem i := fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) i.g s.regs.rsp.toBitVec)
  meas
    | .head .. => fun _ => 20
    | .k2 .. => fun _ => 19
    | .k3 .. => fun _ => 18
    | .k4 .. => fun _ => 17
    | .body .. => fun _ => 16
    | .nmiss .. => fun _ => 15
    | .nput .. => fun _ => 14
    | .name .. => fun _ => 13
    | .tmiss .. => fun _ => 12
    | .type .. => fun _ => 10
    | .app .. => fun _ => 9
    | .lam .. => fun _ => 8
    | .oth .. => fun _ => 7
    | .slow .. => fun _ => 1

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
