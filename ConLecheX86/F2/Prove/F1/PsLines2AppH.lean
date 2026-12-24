import ConLecheX86.F2.Prove.F1.PsLines2LineH
import ConLecheX86.F2.Prove.F1.PsLines2Cnt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- `{"app"` -/
abbrev kApp6 : List UInt8 := kApp0.take 6

/-- `P` is the line up to the end of the argument's id `a`. -/
def ArgOK (P : List UInt8) (a : Nat) : Prop := ∃ sA, P = kApp0 ++ sA ∧ NumTx sA a

/-- `P` is the line up to the end of the function's id `f`. -/
def FnOK (P : List UInt8) (a f : Nat) : Prop := ∃ sA sF, P = kApp0 ++ sA ++ kApp1 ++ sF ∧ NumTx sA a ∧ NumTx sF f

/-- `r` is the image of the id `N` of `n` digits, and the kept texts have its first digit. -/
def LiveN (n N : Nat) (r : BitVec 64) (g : Rd) : Prop :=
  ∃ d1 d2, g.off = BitVec.ofInt 32 ((n : Int) - 8) ∧ g.ie = ieW d1 ∧ g.fn = fnW d1 d2 ∧ d1 ≠ 255#8 ∧ (4 ≤ n → 10 ^ (n - 1) ≤ N) ∧ Due n N r ∧ (n = 9 → d1 = first9 N)

/-- The line's word covers the level names of both children of an application. -/
abbrev Cov2 (p : PState) (q : PImg V (withTab W)) (g : Rd) (a f : Nat) : Prop :=
  MCov q.ids p.st g.macc (exAt q.ids a).toNat ∧ MCov q.ids p.st g.macc (exAt q.ids f).toNat

section
variable (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
  (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop)

def OnH : Prop := ∀ (g : Rd) (s : MachineData), Ln LG room dc x t j p q g kApp6 s →
  Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__app_on") s T

def FnH (chk : Bool) : Prop := ∀ (g : Rd) (P : List UInt8) (a : Nat) (s : MachineData), Ln LG room dc x t j p q g P s → ArgOK P a →
  a < p.exprs.size → s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 → MCov q.ids p.st g.macc (exAt q.ids a).toNat →
  s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length) → s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 14) →
  (chk = true → Win (bytesU x.L) (off x.ls j + P.length) kApp1) →
  Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__fn") s T

def RedoH : Prop := ∀ (g : Rd) (P : List UInt8) (a : Nat) (s : MachineData), Ln LG room dc x t j p q g P s → ArgOK P a →
  s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 14) →
  Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__arg_redo") s T

def IeH : Prop := ∀ (g : Rd) (P : List UInt8) (a f : Nat) (s : MachineData), Ln LG room dc x t j p q g P s → FnOK P a f →
  a < p.exprs.size → f < p.exprs.size → s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 → s.regs.rdi.toBitVec = (exAt q.ids f).setWidth 64 →
  Cov2 p q g a f → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length) →
  Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__app_ie") s T

def RunMadeH : Prop := ∀ (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) (s : MachineData),
  LoopCore (fun _ => LG p') room dc x t j p q g s → MadeOK room x t.regs.r14.toBitVec j p q e h p' q' → MCov q.ids p'.st g.macc h → p.exprs.size < q.ids.cap →
  j + 1 < x.ls.length → Win (bytesU x.L) (off x.ls (j + 1)) kApp6 →
  s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) → s.regs.rax.toBitVec.toNat = h →
  s.regs.r10.toBitVec = g.off.signExtend 64 → MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn →
  (∃ n, 3 ≤ n ∧ n ≤ 9 ∧ LiveN n p.exprs.size s.regs.r13.toBitVec g) → CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) g.cnt →
  Satisfies (LoopMem dc x R ra t q' g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__run_made") s T

structure RunF (g : Rd) (a f : Nat) (s : MachineData) : Prop where
  core : LoopCore LG room dc x t j p q g s
  mid : MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn
  live : ∃ n, 3 ≤ n ∧ n ≤ 9 ∧ LiveN n p.exprs.size s.regs.r13.toBitVec g
  r10 : s.regs.r10.toBitVec = g.off.signExtend 64
  lt : j < x.ls.length
  step : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a)
  next : j + 1 < x.ls.length
  win : Win (bytesU x.L) (off x.ls (j + 1)) kApp6
  a_lt : a < p.exprs.size
  f_lt : f < p.exprs.size
  rsi : s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64
  rdi : s.regs.rdi.toBitVec = (exAt q.ids f).setWidth 64
  cov : Cov2 p q g a f
  rbx : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1))
  arena : q.img.top + 3 ≤ q.img.limit
  slot : q.img.tapp.count < q.img.tapp.limit
  id : p.exprs.size < q.ids.cap
  cnt : CntOK x.ls (j + 1) (q.img.top + 3) q.img.limit (q.img.tapp.limit - q.img.tapp.count - 1) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) g.cnt

/-- `ps_lines__run_old`: the unit behind the younger child is not the arena's top (`rax` = that unit). -/
def OldH : Prop := ∀ (g : Rd) (a f : Nat) (s : MachineData), RunF LG room dc x t j p q g a f s →
  s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 → s.regs.rax.toBitVec.toNat ≠ q.img.top →
  Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__run_old") s T

/-- `ps_lines__app_re`: an application line with a live image of the due id; the loop's words are somewhere in the frame `R`. -/
def ReH : Prop := ∀ (g : Rd) (s : MachineData), Ln LG room dc x t j p q g kApp6 s → (∃ n, 3 ≤ n ∧ n ≤ 9 ∧ LiveN n p.exprs.size s.regs.r13.toBitVec g) →
  Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__app_re") s T

/-- `ps_lines__carry`: the cut `carry` of the loop. -/
def CarryH : Prop := ∀ (g : Rd) (s : MachineData), StepRegs LG room dc x t j p q g s → LoopCnt x j q g → s.regs.r12 = s.regs.r13 →
  s.regs.r13.toBitVec.ult 4107282860161892352#64 = false →
  Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__carry") s T

end

end ConLecheX86.F2.Prove.F1.PsLines2
