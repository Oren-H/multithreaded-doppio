import ConLecheX86.Hand.Prove.F1.PgTmplCode
import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplTailDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR2C16TB
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Prove.F1.PgJson
import ConLecheX86.Prove.F1.PgKeys
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLeche.Verify.Scan.Proof.Objects
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText parseNumber)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]
variable {V cap pre}

/-! ## Helpers -/

omit [XHost] in
/-- No LF among the first `c` bytes of a line: 64 bytes past `c` are still in `L` (the reader's margin). -/
theorem room_tin {L : List (BitVec 8)} {c : Nat} (hL : LineAt L) (hno : 0x0A#8 ∉ L.take c) : c + 64 < L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, -⟩ := hL
  have := cur_le_r3 heL hno
  omega

omit [XHost] in
/-- LREC's words of `wiI wi i`. -/
theorem lr_wiI_tin (wi : LImg) (i : Nat) :
    (wiI wi i).lr = [0#64, BitVec.ofNat 64 i, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] := rfl

omit [XHost] in
/-- No LF among the first `N` bytes: none among the first `M ≤ N`. -/
theorem nolf_le_tin {L : List (BitVec 8)} {M N : Nat} (h : M ≤ N) (hN : 0x0A#8 ∉ L.take N) :
    0x0A#8 ∉ L.take M := by
  intro hm
  apply hN
  have e : L.take M = (L.take N).take M := by rw [List.take_take, Nat.min_eq_left h]
  rw [e] at hm
  exact List.mem_of_mem_take hm

omit [XHost] in
/-- A byte of a window. -/
theorem win_byte_tin {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (hw : Win (bytesU L) o c) (j : Nat)
    {b : BitVec 8} (hj : c[j]? = some (UInt8.ofBitVec b)) : L[o + j]? = some b := by
  unfold Win at hw
  have h1 : ((bytesU L).drop o).take c.length = c := hw
  have hjl : j < c.length := by
    rcases Nat.lt_or_ge j c.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  have h2 : (bytesU L)[o + j]? = some (UInt8.ofBitVec b) := by
    rw [← hj, ← h1, List.getElem?_take, if_pos hjl, List.getElem?_drop]
  simp only [bytesU, List.getElem?_map] at h2
  cases hL : L[o + j]? with
  | none => rw [hL] at h2; cases h2
  | some b' =>
    rw [hL] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    have := congrArg UInt8.toBitVec h2
    simp only [UInt8.toBitVec_ofBitVec] at this
    rw [this]

omit [XHost] in
/-- A number at `a`: `skipWs` leaves the line from `a`. -/
theorem ws_num_tin {l r : List UInt8} {v : Int} (h : parseNumber l = some (v, r)) : skipWs l = l := by
  obtain ⟨s, hl, hs, -⟩ := ConLeche.Json.parseNumber_sound h
  obtain ⟨c, s', rfl, hc⟩ := numberText_head_pj hs
  subst hl
  have hw : ConLeche.Json.isWs c = false := by
    unfold ConLeche.Json.isWs
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    rcases hc with rfl | ⟨h1, h2⟩
    · decide
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro he <;> subst he <;> revert h1 <;> decide
  simp [ConLeche.Json.skipWs, hw]

omit [XHost] in
/-- A value read by `parseValue` at `a` up to `e` that is a number: `skipWs` leaves the line from `a`. -/
theorem ws_numv_tin {L : List (BitVec 8)} {a : Nat} {v : Int} {r : List UInt8}
    (h : parseNumber (line (L.drop a)) = some (v, r)) : skipWs (line (L.drop a)) = line (L.drop a) :=
  ws_num_tin h

omit [XHost] in
theorem nolf_win_tin {L : List (BitVec 8)} {o : Nat} {c : List UInt8} (h : 0x0A#8 ∉ L.take o)
    (hw : Win (bytesU L) o c) (hc : (10 : UInt8) ∉ c) : 0x0A#8 ∉ L.take (o + c.length) := by
  rw [List.take_add]
  intro hm
  rcases List.mem_append.mp hm with h1 | h1
  · exact h h1
  · apply hc
    unfold Win at hw
    rw [← hw]
    have : UInt8.ofBitVec 0x0A#8 ∈ bytesU ((L.drop o).take c.length) := List.mem_map_of_mem h1
    simpa [bytesU, List.map_take, List.map_drop] using this

/-- The lend of the line from `i`, split at `j`. -/
theorem lend_split2_tin (a : BitVec 64) (L : List (BitVec 8)) {i j : Nat} (hij : i ≤ j) (hj : j ≤ L.length) :
    ((a + BitVec.ofNat 64 i) ↦ᵣ L.drop i) =
      ((a + BitVec.ofNat 64 i) ↦ᵣ (L.drop i).take (j - i)) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  rw [lend_split_r3 (a + BitVec.ofNat 64 i) (L.drop i) (j := j - i) (by rw [List.length_drop]; omega),
    addr_add_r3, List.drop_drop, show i + (j - i) = j by omega]

omit [XHost] in
theorem addr3_tin (b : BitVec 64) {x y c z : Nat} (h : x + y + c = z) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y + BitVec.ofNat 64 c = b + BitVec.ofNat 64 z := by
  rw [← h, addr_add_r3 b x y, addr_add_r3 b (x + y) c]

/-- LREC with its first five words given, the other seven zero. -/
def lrw_tin (w0 w1 w2 w3 w4 : BitVec 64) (wi : LImg) : LImg :=
  { wi with lr := [w0, w1, w2, w3, w4, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] }

omit [XHost] in
theorem lrw_lr_tin (w0 w1 w2 w3 w4 : BitVec 64) (wi : LImg) :
    (lrw_tin w0 w1 w2 w3 w4 wi).lr = [w0, w1, w2, w3, w4, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] := rfl

set_option hygiene false in
/-- The memory of a head cut whose LREC is `lw`'s list, from the stepped memory `hm` (LREC's words at `rbp`). -/
macro "tmem_tin " lw:term : tactic => `(tactic| (
  simp only [FMem, pcells_r3, LCellsC_def, LCells_def];
  rw [$lw:term, ← h14];
  simp only [pointsToWords64_cons, pointsToWords64_nil];
  xnormt;
  rw [lrec_cells_r3 s.regs.r14.toBitVec, ← hbp]))

/-! ## The JSON of the two line forms -/

omit [XHost] in
/-- `ps_nat`'s result read at `a` (no LF before `a`): the number's `n` digits, no LF up to `a + n`, and con-leche's
value reader on the number. -/
theorem nat_facts_tin {L : List (BitVec 8)} {a n v : Nat} (ha : a ≤ L.length) (hnl : 0x0A#8 ∉ L.take a)
    (hn : n ≤ (L.drop a).length) (hlf : 0x0A#8 ∉ (L.drop a).take n)
    (hpn : parseNumber (line (L.drop a)) = some ((v : Int), (line (L.drop a)).drop n)) :
    0 < n ∧ a + n ≤ L.length ∧ 0x0A#8 ∉ L.take (a + n) ∧
      parseValue (line (L.drop a)) = some (.num (v : Int), line (L.drop (a + n))) := by
  simp only [List.length_drop] at hn
  obtain ⟨hpv, hlt⟩ := parseValue_of_number_pj hpn
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hlt
    · exact h0
  refine ⟨hpos, by omega, nolf_add_pj hnl hlf, ?_⟩
  rw [hpv, line_drop_eq_pj (by simp; omega) hlf, List.drop_drop]

omit [XHost] in
/-- The buffer size of `wiI wi i` is that of `wiZ wi`. -/
theorem xcap_wiI_tin (wi : LImg) (i : Nat) : (wiI wi i).xcap = (wiZ wi).xcap := rfl

omit [XHost] in
/-- The buffer size of `lrw_tin .. wi` is that of `wi`. -/
theorem xcap_lrw_tin (w0 w1 w2 w3 w4 : BitVec 64) (wi : LImg) : (lrw_tin w0 w1 w2 w3 w4 wi).xcap = wi.xcap := rfl

omit [XHost] in
/-- LREC's words of `wiZ wi`. -/
theorem lr_wiZ_tin (wi : LImg) :
    (wiZ wi).lr = [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] := rfl

/-- The reader's cells `wiZ wi` with LREC words 0 to 4 = `w0` to `w4` (the other seven 0) and STRBUF's bytes
`buf`. -/
def wiS_tin (wi : LImg) (w0 w1 w2 w3 w4 : BitVec 64) (buf : List (BitVec 8)) : LImg :=
  { wiZ wi with lr := [w0, w1, w2, w3, w4, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64], sbuf := buf }

omit [XHost] in
/-- LREC's words of `wiS_tin`. -/
theorem lr_wiS_tin (wi : LImg) (w0 w1 w2 w3 w4 : BitVec 64) (buf : List (BitVec 8)) :
    (wiS_tin wi w0 w1 w2 w3 w4 buf).lr = [w0, w1, w2, w3, w4, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] := rfl

omit [XHost] in
/-- The buffer size of `wiS_tin` is that of `wiZ wi`. -/
theorem xcap_wiS_tin (wi : LImg) (w0 w1 w2 w3 w4 : BitVec 64) (buf : List (BitVec 8)) :
    (wiS_tin wi w0 w1 w2 w3 w4 buf).xcap = (wiZ wi).xcap := rfl

/-- The image facts of `wiZ wi` carry to `wiS_tin` when STRBUF keeps its size. -/
theorem zimg_s_tin {x : RArgs V cap pre} {t : MachineData} {wi : LImg} {w0 w1 w2 w3 w4 : BitVec 64}
    {buf : List (BitVec 8)} (h : ZImg V cap pre x t (wiZ wi)) (hb : buf.length = cap) :
    ZImg V cap pre x t (wiS_tin wi w0 w1 w2 w3 w4 buf) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hacc, hk⟩ := h
  exact ⟨⟨h1, h2, h3, { h4 with lr := rfl, sbuf := hb }⟩, hacc, hk⟩

/-- The facts of the cut `tin` that hold all through its region (the frame, the image facts of `wiZ wi`, `first`
false, rbx at the line, r12 = 0, rbp = LREC). -/
def HC_tin (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (wi : LImg) (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ ZImg V cap pre x t (wiZ wi) ∧ x.fl = 0 ∧ s.regs.rbx.toBitVec = x.base ∧
    s.regs.r12.toBitVec = 0#64 ∧ s.regs.rbp.toBitVec = s.regs.r14.toBitVec + 1280#64

/-- The region's goal from a point of the block `hTIn`: the rest `p` of the block, from the state `s` with the
memory `M`, reaches the head's end `T` or a cut below the measure of `tin`. -/
def G_tin (k : Nat) (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (T : MachineState → Prop) (p : Program) (s : MachineData) (M : SepProp) : Prop :=
  wpS p (fun s' => Runs (Host.addrOf (k + ConLecheX86.Hand.Prove.F1.PgTmplCode.hEntry.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTIn.length)) s'
      ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    (fun a s' => Runs a s' ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    s (Satisfies M)

/-- A WP goal on a weaker memory assertion. -/
theorem wpS_ent_tin {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B : SepProp} (hAB : A ⊢ B) (h : wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies A) :=
  fun m hm => h m (Satisfies.mono hAB hm)

/-- The rest of the block `hTIn` after its second `ps_nat` call. -/
def rest2_tin : Program := ⸨prog|
  movq %rax, 16(%rbp)
  movabsq $2466321620914086444, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  leaq 8(%rdx), %rdi
  leaq 24(%rbp), %rsi
  callq ps_str
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $1, 0(%rbp)
  orl $1, %r12d
  cmpb $10, 1(%rbx)
  jne pg_line__end
  leaq 2(%rbx), %rdx
  movq %rdx, 16(%rsp)
  movq 8(%rbp), %rdi
  movq 24(%rbp), %rdx
  movq 32(%rbp), %rcx
  movq 16(%rbp), %rsi
  callq pa_nstr
  jmp pg_line__ret⸩

/-- The rest of the block `hTIn` after its `ps_str` call. -/
def rest3_tin : Program := ⸨prog|
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $1, 0(%rbp)
  orl $1, %r12d
  cmpb $10, 1(%rbx)
  jne pg_line__end
  leaq 2(%rbx), %rdx
  movq %rdx, 16(%rsp)
  movq 8(%rbp), %rdi
  movq 24(%rbp), %rdx
  movq 32(%rbp), %rcx
  movq 16(%rbp), %rsi
  callq pa_nstr
  jmp pg_line__ret⸩

variable (V cap pre) in
/-- **The statement of part 3** (`p3_tin`): from the state `s` after `ps_str` returned (the line read up to the
string `S`'s closing quote, before `c`; LREC words 1 to 4 = `I`, `P`, the string's pointer and its size, STRBUF's
bytes `buf`), the rest of the block `hTIn` (`rest3_tin`) reaches the head's end or a cut below `tin`'s measure. -/
def P3_tin : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (_hcs : CallH V cap pre dc x R ra t (AcPre4 V cap pre dc x t 1) cNStr T)
    (wi : LImg) (w16 w24 : BitVec 64) {s : MachineData} (_hc : HC_tin dc x t wi s)
    {I P a b c : Nat} {S : String} {ptr : BitVec 64} {buf : List (BitVec 8)},
    I < 10 ^ 19 → P < 10 ^ 19 → S.utf8ByteSize < 2 ^ 64 → buf.length = cap →
    Win (bytesU x.L) 0 [123, 34, 105, 110, 34, 58] → 6 < a →
    parseValue (line (x.L.drop 6)) = some (.num (I : Int), line (x.L.drop a)) →
    skipWs (line (x.L.drop 6)) = line (x.L.drop 6) →
    Win (bytesU x.L) a [44, 34, 115, 116, 114, 34, 58, 123] →
    Win (bytesU x.L) (a + 8) [34, 112, 114, 101, 34, 58] → a + 14 < b →
    parseValue (line (x.L.drop (a + 14))) = some (.num (P : Int), line (x.L.drop b)) →
    skipWs (line (x.L.drop (a + 14))) = line (x.L.drop (a + 14)) →
    Win (bytesU x.L) b [44, 34, 115, 116, 114, 34, 58] → x.L[b + 7]? = some 0x22#8 → b + 7 < c →
    parseValue (line (x.L.drop (b + 7))) = some (.str S, line (x.L.drop c)) →
    0x0A#8 ∉ x.L.take c →
    StrAt x.base x.L (wiS_tin wi 1#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr
      (BitVec.ofNat 64 S.utf8ByteSize) buf) ptr S →
    s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 c →
    G_tin k room dc x R ra t T rest3_tin s
      (FMem V cap pre dc x R ra t (qw V cap pre x (wiS_tin wi 0#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr
        (BitVec.ofNat 64 S.utf8ByteSize) buf)) w16 w24 s.regs.rsp.toBitVec)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
