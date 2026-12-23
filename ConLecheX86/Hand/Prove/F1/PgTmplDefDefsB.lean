import ConLecheX86.Hand.Prove.F1.PgTmplThmDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplInStrDefsB
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_app win_sub)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-! ## The hints member -/

/-- The JSON value of the hints `H` as the template reads it: `"opaque"`, `"abbrev"`, `{"regular":n}`. -/
def hintsJ_td : HintsRec → Json
  | .opaque => .str "opaque"
  | .abbrev => .str "abbrev"
  | .regular n => .obj [("regular", .num (n : Int))]

omit [XHost] in
/-- The hints read from the value `hintsJ_td H` are `H`. -/
theorem hints_hintsJ_td (H : HintsRec) : (hintsJ_td H).hints? = some H := by
  cases H <;> rfl

/-- The line's bytes `"opaque"` at `o`: con-leche's value reader reads the hints `opaque` up to `o + 8`, and
`skipWs` leaves the line from `o`. -/
def HJop_td : Prop :=
  ∀ {L : List (BitVec 8)} {o : Nat}, Win (bytesU L) o [34, 111, 112, 97, 113, 117, 101, 34] →
    o + 8 ≤ L.length → 0x0A#8 ∉ L.take (o + 8) →
    parseValue (line (L.drop o)) = some (hintsJ_td .opaque, line (L.drop (o + 8))) ∧
      skipWs (line (L.drop o)) = line (L.drop o)

/-- The line's bytes `"abbrev"` at `o`: con-leche's value reader reads the hints `abbrev` up to `o + 8`, and
`skipWs` leaves the line from `o`. -/
def HJab_td : Prop :=
  ∀ {L : List (BitVec 8)} {o : Nat}, Win (bytesU L) o [34, 97, 98, 98, 114, 101, 118, 34] →
    o + 8 ≤ L.length → 0x0A#8 ∉ L.take (o + 8) →
    parseValue (line (L.drop o)) = some (hintsJ_td .abbrev, line (L.drop (o + 8))) ∧
      skipWs (line (L.drop o)) = line (L.drop o)

/-- The line's bytes `{"regular":` at `o`, a number `n` from `o + 11` up to `c` and `}` at `c`: con-leche's value
reader reads the hints `regular n` up to `c + 1`, and `skipWs` leaves the line from `o`. -/
def HJreg_td : Prop :=
  ∀ {L : List (BitVec 8)} {o c n : Nat}, Win (bytesU L) o [123, 34, 114, 101, 103, 117, 108, 97, 114, 34, 58] →
    o + 11 < c → parseValue (line (L.drop (o + 11))) = some (.num (n : Int), line (L.drop c)) →
    skipWs (line (L.drop (o + 11))) = line (L.drop (o + 11)) → Win (bytesU L) c [125] →
    c + 1 ≤ L.length → 0x0A#8 ∉ L.take (c + 1) →
    parseValue (line (L.drop o)) = some (hintsJ_td (.regular n), line (L.drop (c + 1))) ∧
      skipWs (line (L.drop o)) = line (L.drop o)

/-! ## The reader's cells in the region -/

/-- LREC's 12 words: word 0 = `w0`, words 2 to 10 = `w2` to `w10`, words 1 and 11 zero. -/
def lrD_td (w0 w2 w3 w4 w5 w6 w7 w8 w9 w10 : BitVec 64) : List (BitVec 64) :=
  [w0, 0#64, w2, w3, w4, w5, w6, w7, w8, w9, w10, 0#64]

/-- The reader's cells `thmImg_th wi lr f W' n` with STRBUF's bytes `buf`. -/
def defImg_td (wi : LImg) (lr : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) (n : Nat)
    (buf : List (BitVec 8)) : LImg :=
  { thmImg_th wi lr f W' n with sbuf := buf }

theorem zimg_def_td {x : RArgs V cap pre} {t : MachineData} {wi : LImg} {lr : List (BitVec 64)}
    {f : BitVec 64} {W' : List (BitVec 64)} {n : Nat} {buf : List (BitVec 8)} (h : ZImg V cap pre x t (wiZ wi))
    (hl : lr.length = 12) (hW : W'.length = (wiZ wi).c.LA.W.length) (hn : n ≤ W'.length)
    (hf : f.toNat ≤ (wiZ wi).c.fuel.toNat) (hb : buf.length = cap) :
    ZImg V cap pre x t (defImg_td wi lr f W' n buf) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hacc, hk⟩ := zimg_thm_th (lr := lr) (f := f) h hl hW hn hf
  exact ⟨⟨h1, h2, h3, { h4 with sbuf := hb }⟩, hacc, hk⟩

/-- At a mismatch in a part: what the cut `rzf` asks of the state `s'` (the cells `thmImg_th wi lr f W' n` with
the fuel word saved at slot 32), from the region's facts at `s`. -/
theorem rzf_pre_td {dc : Nat} {x : RArgs V cap pre} {t : MachineData} {wi : LImg} {s s' : MachineData}
    (h : HC_tie dc x t wi s) (lr : List (BitVec 64)) (f : BitVec 64) {W' : List (BitVec 64)} {n : Nat}
    (hl : lr.length = 12) (hW : W'.length = (wiZ wi).c.LA.W.length) (hn : n ≤ W'.length)
    (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hbx : s'.regs.rbx = s.regs.rbx) (h12 : s'.regs.r12 = s.regs.r12) (hdf : s'.df = false) :
    FRegs V cap pre dc x t s' ∧
      ZImg V cap pre x t
        { thmImg_th wi lr f W' n with c := { (thmImg_th wi lr f W' n).c with fuel := (wiZ wi).c.fuel } } ∧
      x.fl = 0 ∧ s'.regs.rbx.toBitVec = x.base ∧ s'.regs.r12.toBitVec = 0#64 := by
  have h' := hc_mv_tie (s' := { s' with regs := { s'.regs with rbp := s.regs.rbp } }) h hsp h14 h15 hbx rfl h12 hdf
  exact ⟨h'.1, zimg_thm_th (f := (wiZ wi).c.fuel) h.2.1 hl hW hn (Nat.le_refl _), h.2.2.1, h'.2.2.2.1,
    h'.2.2.2.2.1⟩

/-- At a mismatch in a part after `ps_str`: what the cut `rzf` asks of the state `s'` (the cells
`defImg_td wi lr f W' n buf` with the fuel word saved at slot 32), from the region's facts at `s`. -/
theorem rzf_pre_tds {dc : Nat} {x : RArgs V cap pre} {t : MachineData} {wi : LImg} {s s' : MachineData}
    (h : HC_tie dc x t wi s) (lr : List (BitVec 64)) (f : BitVec 64) {W' : List (BitVec 64)} {n : Nat}
    {buf : List (BitVec 8)} (hl : lr.length = 12) (hW : W'.length = (wiZ wi).c.LA.W.length) (hn : n ≤ W'.length)
    (hb : buf.length = cap)
    (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hbx : s'.regs.rbx = s.regs.rbx) (h12 : s'.regs.r12 = s.regs.r12) (hdf : s'.df = false) :
    FRegs V cap pre dc x t s' ∧
      ZImg V cap pre x t
        { defImg_td wi lr f W' n buf with c := { (defImg_td wi lr f W' n buf).c with fuel := (wiZ wi).c.fuel } } ∧
      x.fl = 0 ∧ s'.regs.rbx.toBitVec = x.base ∧ s'.regs.r12.toBitVec = 0#64 := by
  have h' := hc_mv_tie (s' := { s' with regs := { s'.regs with rbp := s.regs.rbp } }) h hsp h14 h15 hbx rfl h12 hdf
  exact ⟨h'.1, zimg_def_td (f := (wiZ wi).c.fuel) h.2.1 hl hW hn (Nat.le_refl _) hb, h.2.2.1, h'.2.2.2.1,
    h'.2.2.2.2.1⟩

/-! ## The region's goals and the rests of the blocks -/

def G2r_td (k : Nat) (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64)
    (t : MachineData) (T : MachineState → Prop) (p : Program) (s : MachineData) (M : SepProp) : Prop :=
  wpS p (fun s' => Runs (Host.addrOf (k + ConLecheX86.Hand.Prove.F1.PgTmplCode.hEntry.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTIn.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTNum.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTConst.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTThm.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDef.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHs.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHr.length))
      s' ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    (fun a s' => Runs a s' ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    s (Satisfies M)

/-- The region's goal from a point of the block `hTDefLp`: the rest `p` of the block, from the state `s` with the
memory `M`, reaches the head's end `T` or a cut below the measure of `tdef`. -/
def G_td (k : Nat) (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (T : MachineState → Prop) (p : Program) (s : MachineData) (M : SepProp) : Prop :=
  wpS p (fun s' => Runs (Host.addrOf (k + ConLecheX86.Hand.Prove.F1.PgTmplCode.hEntry.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTIn.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTNum.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTConst.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTThm.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDef.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHs.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHr.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefLp.length)) s'
      ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    (fun a s' => Runs a s' ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    s (Satisfies M)

/-- The rest of the block `hTDefHr` after the `ps_nat` of `R` (its result in `rax`). -/
def rest2r_td : Program := ⸨prog|
  movq %rax, 64(%rbp)
  movq $2, 56(%rbp)
  cmpb $125, (%rdx)
  jne pg_line__rezero_f
  addq $1, %rdx⸩

/-- The rest of the block `hTDefLp` after its `pi_natlist` (at `,"name":`). -/
def rest3_td : Program := ⸨prog|
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 16(%rbp)
  movabsq $8751731466283721260, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpl $574235257, 7(%rdx)
  jne pg_line__rezero_f
  leaq 11(%rdx), %rdi
  leaq 72(%rbp), %rsi
  callq ps_str
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $18, 0(%rbp)
  jmp pg_line__end⸩

/-- The rest of the block `hTDefLp` after its `ps_str` (at `,"type":`). -/
def rest5_td : Program := ⸨prog|
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  callq ps_nat
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $18, 0(%rbp)
  jmp pg_line__end⸩

/-- The rest of the block `hTDefLp` after the `ps_nat` of the type (its result in `rax`, at `,"value":`). -/
def rest6_td : Program := ⸨prog|
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  callq ps_nat
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $18, 0(%rbp)
  jmp pg_line__end⸩

/-! ## The statements of the parts -/

def P2r_def : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (_hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (_hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {as : List Nat} {a c Rh : Nat} {f : BitVec 64},
    Win (bytesU x.L) 0 [123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91] → 14 < a →
    parseValue (line (x.L.drop 14)) = some (.arr (as.map NatList.numJ), line (x.L.drop a)) →
    Win (bytesU x.L) a [44, 34, 104, 105, 110, 116, 115, 34, 58] →
    Win (bytesU x.L) (a + 9) [123, 34, 114, 101, 103, 117, 108, 97, 114, 34, 58] → a + 20 < c →
    parseValue (line (x.L.drop (a + 20))) = some (.num (Rh : Int), line (x.L.drop c)) →
    skipWs (line (x.L.drop (a + 20))) = line (x.L.drop (a + 20)) →
    0x0A#8 ∉ x.L.take c → Rh < 10 ^ 19 →
    as.length ≤ wi.c.LA.W.length → f.toNat ≤ wi.c.fuel.toNat →
    s.regs.rax.toBitVec.toNat = Rh → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 c →
    G2r_td k room dc x R ra t T rest2r_td s (FMem32 V cap pre dc x R ra t (qw V cap pre x (thmImg_th wi lr0 f
      (NatList.put (wiZ wi).c.LA.W 0 as) 0)) w16 w24 (wiZ wi).c.fuel s.regs.rsp.toBitVec)

/-- **The statement of part 3** (`p3_def`): from the state `s` after the second `pi_natlist` returned (the line
`{"def":{"all":as,"hints":H,"levelParams":ps` read, `rdx` after it at `c`); LREC words 3, 4 = LISTBUF's base and
`|ps|`, words 7, 8 = `w7`, `w8` (`hCode H`, `hHeight H`), LISTBUF with `as` then `ps` put at 0 and its top `|ps|`,
the fuel word `f`, slot 32 = the fuel word at the head; the rest of the block `hTDefLp` (`rest3_td`) reaches the
head's end or a cut below `tdef`'s measure. -/
def P3_def : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (_hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {as ps : List Nat} {a b c : Nat} {Hj : Json} {H : HintsRec} {f w7 w8 : BitVec 64},
    Win (bytesU x.L) 0 [123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91] → 14 < a →
    parseValue (line (x.L.drop 14)) = some (.arr (as.map NatList.numJ), line (x.L.drop a)) →
    Win (bytesU x.L) a [44, 34, 104, 105, 110, 116, 115, 34, 58] → a + 9 < b →
    parseValue (line (x.L.drop (a + 9))) = some (Hj, line (x.L.drop b)) →
    skipWs (line (x.L.drop (a + 9))) = line (x.L.drop (a + 9)) → Hj.hints? = some H →
    Win (bytesU x.L) b [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91] → b + 15 < c →
    parseValue (line (x.L.drop (b + 15))) = some (.arr (ps.map NatList.numJ), line (x.L.drop c)) →
    0x0A#8 ∉ x.L.take c → (∀ v ∈ ps, v < 10 ^ 19) → hHeight H < 10 ^ 19 →
    as.length ≤ wi.c.LA.W.length → ps.length ≤ wi.c.LA.W.length → f.toNat ≤ wi.c.fuel.toNat →
    w7.toNat = hCode H → w8.toNat = hHeight H → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 c →
    G_td k room dc x R ra t T rest3_td s (FMem32 V cap pre dc x R ra t (qw V cap pre x (thmImg_th wi
      (lrD_td 0#64 0#64 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64 w7 w8 0#64 0#64) f
      (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length)) w16 w24 (wiZ wi).c.fuel
      s.regs.rsp.toBitVec)

/-- **The statement of part 5** (`p5_def`): from the state `s` after `ps_str` returned (the line
`{"def":{"all":as,"hints":H,"levelParams":ps,"name":N,"safety":"S"` read, `rdx` after it at `e`); LREC words 2, 3,
4 = `w2` (`N`), LISTBUF's base, `|ps|`, words 7, 8 = `w7`, `w8`, words 9, 10 = the string's pointer `ptr` and its
size, STRBUF's bytes `buf`, LISTBUF and the fuel word as in part 3; the rest of the block `hTDefLp` (`rest5_td`)
reaches the head's end or a cut below `tdef`'s measure. -/
def P5_def : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {as ps : List Nat} {a b c d e N : Nat} {Hj : Json} {H : HintsRec} {S : String} {f w2 w7 w8 ptr : BitVec 64}
    {buf : List (BitVec 8)},
    Win (bytesU x.L) 0 [123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91] → 14 < a →
    parseValue (line (x.L.drop 14)) = some (.arr (as.map NatList.numJ), line (x.L.drop a)) →
    Win (bytesU x.L) a [44, 34, 104, 105, 110, 116, 115, 34, 58] → a + 9 < b →
    parseValue (line (x.L.drop (a + 9))) = some (Hj, line (x.L.drop b)) →
    skipWs (line (x.L.drop (a + 9))) = line (x.L.drop (a + 9)) → Hj.hints? = some H →
    Win (bytesU x.L) b [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91] → b + 15 < c →
    parseValue (line (x.L.drop (b + 15))) = some (.arr (ps.map NatList.numJ), line (x.L.drop c)) →
    Win (bytesU x.L) c [44, 34, 110, 97, 109, 101, 34, 58] → c + 8 < d →
    parseValue (line (x.L.drop (c + 8))) = some (.num (N : Int), line (x.L.drop d)) →
    skipWs (line (x.L.drop (c + 8))) = line (x.L.drop (c + 8)) →
    Win (bytesU x.L) d [44, 34, 115, 97, 102, 101, 116, 121, 34, 58] → x.L[d + 10]? = some 0x22#8 → d + 10 < e →
    parseValue (line (x.L.drop (d + 10))) = some (.str S, line (x.L.drop e)) →
    0x0A#8 ∉ x.L.take e → (∀ v ∈ ps, v < 10 ^ 19) → hHeight H < 10 ^ 19 → N < 10 ^ 19 →
    S.utf8ByteSize < 2 ^ 64 → buf.length = cap →
    as.length ≤ wi.c.LA.W.length → ps.length ≤ wi.c.LA.W.length → f.toNat ≤ wi.c.fuel.toNat →
    w2.toNat = N → w7.toNat = hCode H → w8.toNat = hHeight H →
    StrAt x.base x.L (defImg_td wi (lrD_td 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64 w7 w8 ptr
      (BitVec.ofNat 64 S.utf8ByteSize)) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length buf)
      ptr S →
    s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 e →
    G_td k room dc x R ra t T rest5_td s (FMem32 V cap pre dc x R ra t (qw V cap pre x (defImg_td wi
      (lrD_td 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64 w7 w8 ptr
        (BitVec.ofNat 64 S.utf8ByteSize)) f
      (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length buf)) w16 w24 (wiZ wi).c.fuel
      s.regs.rsp.toBitVec)

/-- **The statement of part 6** (`p6_def`): from the state `s` after the `ps_nat` of the type returned `Ty` (the
line `{"def":{"all":as,"hints":H,"levelParams":ps,"name":N,"safety":"S","type":Ty` read, `rdx` after it at `g`);
the cells as in part 5; the rest of the block `hTDefLp` (`rest6_td`) reaches the head's end or a cut below
`tdef`'s measure. -/
def P6_def : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (_hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : LImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {as ps : List Nat} {a b c d e g N Ty : Nat} {Hj : Json} {H : HintsRec} {S : String} {f w2 w7 w8 ptr : BitVec 64}
    {buf : List (BitVec 8)},
    Win (bytesU x.L) 0 [123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91] → 14 < a →
    parseValue (line (x.L.drop 14)) = some (.arr (as.map NatList.numJ), line (x.L.drop a)) →
    Win (bytesU x.L) a [44, 34, 104, 105, 110, 116, 115, 34, 58] → a + 9 < b →
    parseValue (line (x.L.drop (a + 9))) = some (Hj, line (x.L.drop b)) →
    skipWs (line (x.L.drop (a + 9))) = line (x.L.drop (a + 9)) → Hj.hints? = some H →
    Win (bytesU x.L) b [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91] → b + 15 < c →
    parseValue (line (x.L.drop (b + 15))) = some (.arr (ps.map NatList.numJ), line (x.L.drop c)) →
    Win (bytesU x.L) c [44, 34, 110, 97, 109, 101, 34, 58] → c + 8 < d →
    parseValue (line (x.L.drop (c + 8))) = some (.num (N : Int), line (x.L.drop d)) →
    skipWs (line (x.L.drop (c + 8))) = line (x.L.drop (c + 8)) →
    Win (bytesU x.L) d [44, 34, 115, 97, 102, 101, 116, 121, 34, 58] → x.L[d + 10]? = some 0x22#8 → d + 10 < e →
    parseValue (line (x.L.drop (d + 10))) = some (.str S, line (x.L.drop e)) →
    Win (bytesU x.L) e [44, 34, 116, 121, 112, 101, 34, 58] → e + 8 < g →
    parseValue (line (x.L.drop (e + 8))) = some (.num (Ty : Int), line (x.L.drop g)) →
    skipWs (line (x.L.drop (e + 8))) = line (x.L.drop (e + 8)) →
    0x0A#8 ∉ x.L.take g → (∀ v ∈ ps, v < 10 ^ 19) → hHeight H < 10 ^ 19 → N < 10 ^ 19 → Ty < 10 ^ 19 →
    S.utf8ByteSize < 2 ^ 64 → buf.length = cap →
    as.length ≤ wi.c.LA.W.length → ps.length ≤ wi.c.LA.W.length → f.toNat ≤ wi.c.fuel.toNat →
    w2.toNat = N → w7.toNat = hCode H → w8.toNat = hHeight H →
    StrAt x.base x.L (defImg_td wi (lrD_td 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64 w7 w8 ptr
      (BitVec.ofNat 64 S.utf8ByteSize)) f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length buf)
      ptr S →
    s.regs.rax.toBitVec.toNat = Ty → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 g →
    G_td k room dc x R ra t T rest6_td s (FMem32 V cap pre dc x R ra t (qw V cap pre x (defImg_td wi
      (lrD_td 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64 w7 w8 ptr
        (BitVec.ofNat 64 S.utf8ByteSize)) f
      (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length buf)) w16 w24 (wiZ wi).c.fuel
      s.regs.rsp.toBitVec)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
