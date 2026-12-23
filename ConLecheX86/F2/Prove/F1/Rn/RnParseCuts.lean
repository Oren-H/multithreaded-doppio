import ConLecheX86.F2.Prove.F1.Rn.RnParseFacts
import ConLecheX86.F2.Prove.F1.FrParseCallsC16
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Link.Renum (DenseAt)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.Lines (enc splitLines)
open ConLecheX86.Prove.F1.PgView (LImg)
open ConLecheX86.Prove.F1.PgLine (recOf plCode)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.RenumLines (streamR linesR)
open ConLecheX86.Prove.F1.Rn
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.FrViewC16 (FrArgs)
open ConLecheX86.F2.Prove.F1.FrParseC16 (lends_bytes_fk noro_pcells_fk)
open ConLecheX86.F2.Prove.Twin (frParseCT)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (LKeepCB lineFcB)

namespace ConLecheX86.F2.Prove.F1.Rn.RnParse

/-- `rn_parse:` the frame, the room test, the copy's registers. -/
def b0 : Program := ⸨prog|
rn_parse:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  leaq 65(%rsi), %rax
  cmpq 2168(%r14), %rax
  ja cl_exhausted
  movq 744(%r14), %rbx
  movq %rsi, %rcx
  movq %rdi, %rsi
  movq %rbx, %rdi⸩

/-- `rn_parse__copy:` one byte. -/
def b1 : Program := ⸨prog|
rn_parse__copy:
  movzbl (%rsi), %eax
  movb %al, (%rdi)
  addq $1, %rsi
  addq $1, %rdi
  subq $1, %rcx
  jne rn_parse__copy
  cmpb $10, -1(%rdi)
  je rn_parse__lf
  movb $10, (%rdi)
  addq $1, %rdi⸩

/-- `rn_parse__lf:` name 0 and level 0, the header. -/
def b2 : Program := ⸨prog|
rn_parse__lf:
  movq %rdi, %rbp
  movl $1, 54525952(%r14)
  movl $1, 58720256(%r14)
  movq %rbx, %rdi
  movl $3, %esi
  callq pg_line
  movq %rdx, %rbx⸩

/-- `rn_parse__line:` one line. -/
def b3 : Program := ⸨prog|
rn_parse__line:
  cmpq %rbp, %rbx
  je rn_parse__done
  movq %rbx, %rdi
  movl $2, %esi
  callq pg_line
  movq %rdx, %rbx
  leaq 1280(%r14), %rdi
  callq rn_line
  leaq 1280(%r14), %rdi
  callq pg_apply
  jmp rn_parse__line⸩

/-- `rn_parse__done:` the return. -/
def b4 : Program := ⸨prog|
rn_parse__done:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- The copy: the stream, with one line feed added when it does not end with one. -/
abbrev copyOf (B : List (BitVec 8)) : List (BitVec 8) := ConLecheX86.Prove.F1.FrParseC16.tailOf B 0

variable (V : Tables2) (cap : Nat) (pre : Array DeclH)

/-- The rest view of the parse state's image. -/
abbrev Wv [XHost] : RestView := (lineFcB cap).view pre

variable [XHost]

inductive Cut where
  | entry
  | copy (i : Nat) (T : List (BitVec 8))
  | lf (T : List (BitVec 8))
  | line (ls : List (List UInt8)) (o : Nat) (T : List (BitVec 8)) (p' : PState) (q' : PImg V (Wv cap pre))
      (m' : RenMap) (T3 : TabImg)

/-- The facts at every cut after the prologue: the frame, the kept registers, the call's own facts. -/
structure Reg (dc : Nat) (x : FrArgs V (Wv cap pre)) (t s : MachineData) : Prop where
  rsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64
  al : s.regs.rsp.toBitVec.toNat % 16 = 0
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  pos : 0 < x.B.length
  len : x.B.length < 2 ^ 64
  ok : POK V (Wv cap pre) x.p x.q
  dense : DenseAt x.p .start
  rB : RdOK x.base x.B.length
  r744 : RdOK (t.regs.r14.toBitVec + 744#64) 8
  r2168 : RdOK (t.regs.r14.toBitVec + 2168#64) 8
  rT : RdOK x.tb x.pb
  wT : WrOK x.tb x.pb
  acc : PAcc V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  tacc : TabAcc t.regs.r14.toBitVec
  stk : StackAt (dc + 32) t.regs.rsp.toBitVec
  hdc : dc + 40 < 2 ^ 64

/-- The memory at every cut after the prologue, relative to the cut's `rsp` `r`; TAIL as `TL`, the tables as `T3`. -/
def RnMem (dc : Nat) (x : FrArgs V (Wv cap pre)) (R : SepProp) (ra : Int64) (t : MachineData) (TL : SepProp)
    (T3 : TabImg) (q : PImg V (Wv cap pre)) (r : BitVec 64) : SepProp :=
  ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
    (((x.base ↦ᵣ x.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗
      ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ TL ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗
      (Wv cap pre).ro ∗ PCells V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q ∗
      TabCells t.regs.r14.toBitVec T3) ∗ R)

def cuts (room : Room) (dc : Nat) (x : FrArgs V (Wv cap pre)) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V cap pre) where
  lab
    | .entry => "rn_parse" | .copy .. => "rn_parse__copy" | .lf .. => "rn_parse__lf" | .line .. => "rn_parse__line"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rnParseCT V (Wv cap pre) room).args x s ∧
        (rnParseCT V (Wv cap pre) room).acc x s ∧ StackAt (dc + 32) s.regs.rsp.toBitVec ∧ dc + 40 < 2 ^ 64
    | .copy i T => fun s => Reg V cap pre dc x t s ∧ x.B.length + 65 ≤ x.pb ∧ i < x.B.length ∧
        s.regs.rbx.toBitVec = x.tb ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (x.B.length - i) ∧
        s.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 i ∧ s.regs.rdi.toBitVec = x.tb + BitVec.ofNat 64 i ∧
        T.length = x.pb ∧ T.take i = x.B.take i
    | .lf T => fun s => Reg V cap pre dc x t s ∧ x.B.length + 65 ≤ x.pb ∧ s.regs.rbx.toBitVec = x.tb ∧
        s.regs.rdi.toBitVec = x.tb + BitVec.ofNat 64 (copyOf x.B).length ∧ T.length = x.pb ∧
        T.take (copyOf x.B).length = copyOf x.B
    | .line ls o T p' q' m' T3 => fun s => Reg V cap pre dc x t s ∧
        s.regs.rbx.toBitVec = x.tb + BitVec.ofNat 64 o ∧
        s.regs.rbp.toBitVec = x.tb + BitVec.ofNat 64 (o + (enc ls).length) ∧ T.length = x.pb ∧
        o + (enc ls).length < x.pb ∧ LinesAt ls (T.drop o) ∧
        streamR (applyLineMF2 room) (x.p, .start) (splitLines (bytesU x.B)) =
          linesR (applyLineMF2 room) (p', m') ls ∧
        POK V (Wv cap pre) p' q' ∧ PAcc V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧
        Grow2 x.q.img q'.img ∧ (Wv cap pre).keep x.q.wi q'.wi ∧ IdKeep x.q.ids q'.ids ∧ TabsOK m' T3 ∧ CountsAt m' q'.ids
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 32)) (dc + 32) ∗
          ((rnParseCT V (Wv cap pre) room).pre x t.noMem ∗ R))
    | .copy _ T | .lf T => fun s =>
        Satisfies (RnMem V cap pre dc x R ra t (x.tb ↦ₛ T) zeroTabs x.q s.regs.rsp.toBitVec)
    | .line _ _ T _ q' _ T3 => fun s => Satisfies (RnMem V cap pre dc x R ra t (x.tb ↦ₛ T) T3 q' s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 * x.B.length + 10
    | .copy i _ => fun _ => x.B.length + 4 + (x.B.length - i)
    | .lf _ => fun _ => x.B.length + 3
    | .line ls .. => fun _ => ls.length

/-! ## The calls with TAIL lent -/

/-- What the caller holds of the line's bytes: read-write. -/
def rdOwn (a : PgArgs V (Wv cap pre)) (_ : MachineData) : SepProp := a.base ↦ₛ a.L

/-- What the caller passes to `pg_line` besides the lent bytes. -/
def rdQ (a : PgArgs V (Wv cap pre)) (t : MachineData) : SepProp :=
  (Wv cap pre).ro ∗ PCells V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec a.q

/-- What the caller keeps of the post of `pg_line`'s read. -/
def rdQ' (a : PgArgs V (Wv cap pre)) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ wi' : LImg, ∃∗ pl : LinePayload, ∃∗ idx : Option (IdxKey × Nat),
    ⌜lineRecord (line a.L) = some (recOf pl idx) ∧ (recOf pl idx).placed a.first = true ∧
      RecAt a.base a.L wi' pl idx ∧ POK V (Wv cap pre) a.p (withWi V a.q wi') ∧
      PAcc V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (withWi V a.q wi') ∧ LKeepCB a.q.wi wi'⌝ ∗
    PCells V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (withWi V a.q wi')

def apOwn (a : ApArgs V cap pre) (_ : MachineData) : SepProp := a.base ↦ₛ a.L

def apQ (a : ApArgs V cap pre) (t : MachineData) : SepProp :=
  PCells V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec a.q

/-- What the caller keeps of `pg_apply`'s post. -/
def apQ' (room : Room) (a : ApArgs V cap pre) (t : MachineData) (_ : MachineData) : SepProp :=
  ∃∗ p' : PState, ∃∗ q' : PImg V (Wv cap pre),
    ⌜applyLineMF2 room a.p (recOf a.pl a.idx) 1 = .ok p' ∧ POK V (Wv cap pre) p' q' ∧
      PAcc V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 a.q.img q'.img ∧
      LKeepCB a.q.wi q'.wi ∧ IdKeep a.q.ids q'.ids⌝ ∗
    PCells V (Wv cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q'

theorem lend_read {dc : Nat} (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (h : (pgReadCT V cap pre).Meets dc (Kraken.Labels.label! "pg_line")) :
    (lendC (pgReadCT V cap pre) (rdOwn V cap pre) (rdQ V cap pre) (rdQ' V cap pre)).Meets dc
      (Kraken.Labels.label! "pg_line") :=
  meets_lend h (rdOwn V cap pre) (fun a _ => a.base ↦ᵣ a.L) (rdQ V cap pre) (rdQ' V cap pre)
    (fun _ _ => lends_bytes_fk _ _) (fun _ _ => entails_refl _)
    (fun _ _ _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
      ConLecheX86.F2.Prove.F1.FrParseC16.post3_fk)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noro_pcells_fk hV _ _ _))

omit [XHost] in
theorem post2 {φ : Prop} {A D : SepProp} : ⌜φ⌝ ∗ (A ∗ D) ⊢ (⌜φ⌝ ∗ D) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  rw [sepConj_comm A D]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

theorem lend_apply {room : Room} {dc : Nat} (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (h : (pgApplyCT V cap pre room).Meets dc (Kraken.Labels.label! "pg_apply")) :
    (lendC (pgApplyCT V cap pre room) (apOwn V cap pre) (apQ V cap pre) (apQ' V cap pre room)).Meets dc
      (Kraken.Labels.label! "pg_apply") :=
  meets_lend h (apOwn V cap pre) (fun a _ => a.base ↦ᵣ a.L) (apQ V cap pre) (apQ' V cap pre room)
    (fun _ _ => lends_bytes_fk _ _) (fun _ _ => entails_refl _)
    (fun _ _ _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => post2)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (noro_pcells_fk hV _ _ _))

end ConLecheX86.F2.Prove.F1.Rn.RnParse
