import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PgObj
import X86WP.Heap.LendContract
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

/-- The lend of the line, split at an offset. -/
theorem lend_split_r5 (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

theorem addr_add_r5 (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem any_absorb_r5 {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_r5 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_r5 " ident : tactic
macro_rules
  | `(tactic| xdrop_r5 $h) => `(tactic| first | exact $h | (have h' := any_absorb_r5 $h; xdrop_r5 h'))

/-- No LF before the cursor: the cursor lies before the line's LF, 65 bytes before the end. -/
theorem cur_lt_r5 {L : List (BitVec 8)} {i : Nat} (hL : LineAt L) (hno : 0x0A#8 ∉ L.take i) :
    i + 65 ≤ L.length := by
  obtain ⟨⟨e, he, hlen⟩, -⟩ := hL
  rcases Nat.lt_or_ge e i with h | h
  · exfalso; apply hno
    rw [List.mem_iff_getElem?]
    exact ⟨e, by rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h' => absurd h h'), he]⟩
  · omega

/-- The line invariant from the cursor `c` on (as `ObjList.lineInv_drop`, from `LineAt`). -/
theorem lineInv_drop_r5 {L : List (BitVec 8)} {c : Nat} (hL : LineAt L) (hno : 0x0A#8 ∉ L.take c) :
    LineInv (L.drop c) := by
  have hce := cur_lt_r5 hL hno
  obtain ⟨⟨e, he, hlen⟩, h64⟩ := hL
  have hce' : c ≤ e := by
    rcases Nat.lt_or_ge e c with h' | h'
    · exfalso; apply hno
      rw [List.mem_iff_getElem?]
      exact ⟨e, by rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd h' h), he]⟩
    · exact h'
  refine ⟨⟨e - c, ?_, by simp; omega⟩, by simp; omega⟩
  rw [List.getElem?_drop, show c + (e - c) = e by omega, he]

theorem lr2_take_r5 (lr : List (BitVec 64)) (w : Nat) (a b : BitVec 64) :
    ((lr.set w a).set (w + 1) b).take w = lr.take w := by
  rw [List.take_set, List.take_set, List.set_eq_of_length_le (by simp; omega), List.set_eq_of_length_le (by simp; omega)]
theorem lr2_drop_r5 (lr : List (BitVec 64)) (w : Nat) (a b : BitVec 64) :
    ((lr.set w a).set (w + 1) b).drop (w + 2) = lr.drop (w + 2) := by
  rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
theorem lr2_get0_r5 (lr : List (BitVec 64)) (w : Nat) (a b : BitVec 64) (h : w + 1 < lr.length) :
    ((lr.set w a).set (w + 1) b).getD w 0#64 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
theorem lr2_get1_r5 (lr : List (BitVec 64)) (w : Nat) (a b : BitVec 64) (h : w + 1 < lr.length) :
    ((lr.set w a).set (w + 1) b).getD (w + 1) 0#64 = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; omega)]; rfl
theorem lr2_getD_r5 (lr : List (BitVec 64)) {w i : Nat} (a b : BitVec 64) (h1 : w ≠ i) (h2 : w + 1 ≠ i) :
    ((lr.set w a).set (w + 1) b).getD i 0#64 = lr.getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h2, List.getElem?_set_ne h1]

/-- A JSON array of NATs read back. -/
theorem natList_map_r5 (xs : List Nat) : (Json.arr (xs.map NatList.numJ)).natList? = some xs := by
  simp only [Json.natList?]
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.mapM_cons, ih, NatList.numJ, Json.nat?]

/-- LREC and the reader's cells after a NATLIST row: the row's two words, the fuel word, LISTBUF's words and
top. -/
def wiL_r5 (wi : LImg) (w : Nat) (ptr cnt f : BitVec 64) (xs : List Nat) : LImg :=
  { wi with
    lr := (wi.lr.set w ptr).set (w + 1) cnt
    c := { wi.c with
      fuel := f
      LA := ⟨wi.c.LA.b, NatList.put wi.c.LA.W wi.c.LA.n xs, wi.c.LA.n + xs.length⟩ } }

/-- LREC and STRBUF after a STRING row. -/
def wiS_r5 (wi : LImg) (w : Nat) (ptr cnt : BitVec 64) (buf' : List (BitVec 8)) : LImg :=
  { wi with
    lr := (wi.lr.set w ptr).set (w + 1) cnt
    sbuf := buf' }

theorem xcap_wiL_r5 (wi : LImg) (w : Nat) (ptr cnt f : BitVec 64) (xs : List Nat) :
    (wiL_r5 wi w ptr cnt f xs).xcap = wi.xcap := rfl

theorem xcap_wiS_r5 (wi : LImg) (w : Nat) (ptr cnt : BitVec 64) (buf' : List (BitVec 8)) :
    (wiS_r5 wi w ptr cnt buf').xcap = wi.xcap := rfl

theorem add88_r5 (a : BitVec 64) : a + 8#64 + 8#64 = a + 16#64 := by
  rw [BitVec.add_assoc]; rfl

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- A load from read-only bytes inside the memory assertion of a WP goal (from `PgMetaRun.wpS_rd_mt`). -/
theorem wpS_rd_r5 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

omit [XHost] in
theorem give_mem_r5 {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A give-up at `cl_reject` from a cut state `s` of `pg_line`. -/
theorem give_r5' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
/-- Read-only bytes can be lent as themselves (their read-only image is themselves). -/
theorem lends_ro_r5 (a : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    Lends (a ↦ᵣ bs) (a ↦ᵣ bs) := by
  intro h hh
  rw [pointsToBytesRO_holds hlen] at hh
  subst hh
  refine ⟨Heap.bytesK .ro a bs, Heap.empty, Heap.disjoint_empty _, (Heap.union_empty _).symm,
    Lend.Plain.of_mapped rfl, Heap.bytesK .ro a bs, (pointsToBytesRO_holds hlen).mpr rfl, ?_⟩
  have e : Lend.roImage (Heap.bytesK .ro a bs) = Heap.bytesK .ro a bs := by
    apply Heap.ext
    · funext y
      rw [Lend.roImage_phys]
      by_cases hy : (y - a).toNat < bs.length
      · simp only [Heap.bytesK, hy, ↓reduceDIte]
      · simp only [Heap.bytesK, hy, ↓reduceDIte]
    · rfl
  rw [e]
  exact ⟨fun _ _ h => h, rfl⟩

omit [XHost] in
/-- Read-only bytes of any length can be lent as themselves. -/
theorem lends_roAll_r5 (a : BitVec 64) (bs : List (BitVec 8)) : Lends (a ↦ᵣ bs) (a ↦ᵣ bs) := by
  induction bs generalizing a with
  | nil => exact Lends.emp
  | cons b bs ih =>
    have h1 := lends_ro_r5 a [b] (by simp)
    have e1 : (a ↦ᵣ [b]) = pointsTo8RO a b := by
      show pointsTo8RO a b ∗ emp = _
      rw [sepConj_emp]
    rw [e1] at h1
    exact Lends.sepConj h1 (ih (a + 1#64))

/-- What `ps_str`'s caller lends: STRBUF's base word (read-write in `LCells`, read-only for `ps_str`), STRBUF's
size word `S + 2176` (read-write in `LCellsC`, read-only for `ps_str`), the bytes from the cursor and
`ps_str__cls`. -/
def strOwn_r5 (x : PsStrC16.StrArgs) (_ : MachineData) : SepProp :=
  ((x.S + 1616#64) ↦₆₄ x.base) ∗ ((x.S + 2176#64) ↦₆₄ BitVec.ofNat 64 x.cap) ∗ (x.p ↦ᵣ x.L) ∗
    (PsStr.clsAddr ↦ᵣ PsStr.clsBytes)

/-- What `ps_str`'s caller passes besides: the slot's two words and STRBUF's bytes. -/
def strQ_r5 (x : PsStrC16.StrArgs) (_ : MachineData) : SepProp :=
  (x.sl ↦₆₄* [x.w0, x.w1]) ∗ (x.base ↦ₛ x.buf)

/-- What the caller keeps of `ps_str`'s post. -/
def strQ'_r5 (x : PsStrC16.StrArgs) (_ s : MachineData) : SepProp :=
  ∃∗ ptr : BitVec 64, ∃∗ buf' : List (BitVec 8),
    ⌜PsStrC16.StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
      ((x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))

/-- The `ps_str` contract with the lend of `strOwn_r5` (`meets_lend`). -/
def strLC_r5 : Contract PsStrC16.StrArgs := lendC PsStrC16.psStrC strOwn_r5 strQ_r5 strQ'_r5

theorem strL_r5 {dc : Nat} (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str")) :
    strLC_r5.Meets dc (Kraken.Labels.label! "ps_str") := by
  refine meets_lend hstr strOwn_r5
    (fun x _ => ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗ ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.p ↦ᵣ x.L) ∗
      (PsStrC16.clsAddr ↦ᵣ PsStr.clsBytes))
    strQ_r5 strQ'_r5 ?_ ?_ ?_ ?_
  · intro x _
    exact Lends.sepConj (Lends.pointsTo64 _ _) (Lends.sepConj (Lends.pointsTo64 _ _)
      (Lends.sepConj (lends_roAll_r5 _ _) (lends_roAll_r5 _ _)))
  · intro x t
    simp only [PsStrC16.psStrC, strQ_r5]
    xent
  · intro x t s
    simp only [PsStrC16.psStrC, strQ'_r5]
    refine Lend.post_sepExists fun ptr => Lend.post_sepExists fun buf' => ?_
    exact Entails.trans (Entails.of_eq (Q := (⌜PsStrC16.StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
      ((x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))) ∗ ((x.p ↦ᵣ x.L) ∗
      (PsStrC16.clsAddr ↦ᵣ PsStr.clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap))) (by ac_rfl))
      (sepConj_mono_right (entails_anyHeap _))
  · intro x t s
    simp only [strQ'_r5]
    exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _)
        (SepProp.NoRO.pointsToBytes _ _))

/-- A call's post with the lend's part `O` in front of two ghost values: opened. -/
theorem wpS_open2o_r5 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B O F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ C a b) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ (∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b)) ∗ F))) := by
  intro m hm
  have e0 : (A ∗ B ∗ ((O ∗ (∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b)) ∗ F)) =
      (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ (O ∗ F))) := by ac_rfl
  rw [e0] at hm
  obtain ⟨a, b, hφ, hm'⟩ := sat_open2 hm
  have e1 : (A ∗ B ∗ (C a b ∗ (O ∗ F))) = (A ∗ B ∗ ((O ∗ C a b) ∗ F)) := by ac_rfl
  rw [e1] at hm'
  exact h a b hφ m hm'

omit [XHost] in
theorem addr_one_r5 (b : BitVec 64) (x : Nat) : b + BitVec.ofNat 64 x + 1#64 = b + BitVec.ofNat 64 (x + 1) :=
  addr_add_r5 b x 1

omit [XHost] in
/-- The byte the check compared, as the list's element. -/
theorem byte_eq_r5 {L : List (BitVec 8)} {o : Nat} {b : BitVec 8} (h : o < L.length)
    (hc : wordOfBytes .W8 (List.take 1 (List.drop o L)) = b) : L[o]? = some b := by
  rw [take1_of_lt h] at hc
  have := wob8_toNat L[o]
  rw [hc] at this
  rw [List.getElem?_eq_getElem h, BitVec.eq_of_toNat_eq this.symm]

omit [XHost] in
/-- The size of a string `StrAt` places (in the line or in STRBUF) fits a word. -/
theorem strAt_size_r5 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {ptr : BitVec 64} {s : String}
    (h : StrAt base L wi ptr s) (hL : L.length < 2 ^ 64) (hsb : wi.sbuf.length = cap) (hc : cap ≤ 2 ^ 28) :
    s.utf8ByteSize < 2 ^ 64 := by
  rcases h with ⟨o, -, ho, -⟩ | ⟨-, hb⟩
  · omega
  · have h1 := congrArg List.length hb
    rw [bytes_toList_data_pj] at h1
    simp only [bytesU, List.length_map, List.length_take, hsb] at h1
    simp at h1
    omega

omit [XHost] in
/-- `str_step_pj` for the capped contract's result (`PsStrC16.StrRes`): its `StrOut` is the old contract's at
the same cursor and bytes, its `StrWhere` the old one's with STRBUF `cap` bytes (a fact not used here). -/
theorem str_step_r5 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {a : Nat} {x : PsStrC16.StrArgs}
    {rax rdx ptr : BitVec 64} {buf' : List (BitVec 8)}
    (hp : x.p = base + BitVec.ofNat 64 (a + 1)) (hL : x.L = L.drop (a + 1)) (ha : a < L.length)
    (hq : L[a]? = some 0x22#8) (hnl : 0x0A#8 ∉ L.take a) (h : PsStrC16.StrRes x rax rdx ptr buf')
    (hsb : x.base = wi.sbase) (hbuf : buf' = wi.sbuf) :
    ∃ n s, rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 s.utf8ByteSize ∧ 0 < n ∧
      a + 1 + n ≤ L.length ∧ 0x0A#8 ∉ L.take (a + 1 + n) ∧
      parseStringRest (line (L.drop (a + 1))) = some (s, line (L.drop (a + 1 + n))) ∧
      parseValue (line (L.drop a)) = some (.str s, line (L.drop (a + 1 + n))) ∧ StrAt base L wi ptr s := by
  obtain ⟨n, s, hout, hwh⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    str_out_step_pj (x := (⟨x.p, x.L, x.sl, x.w0, x.w1, x.S, x.base, x.buf⟩ : PsStr.StrArgs)) hL ha hq hnl hout
  refine ⟨n, s, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rcases hwh with ⟨hptr, -, hn, -, hby⟩ | ⟨hptr, -, hby, -⟩
  · left
    refine ⟨a + 1, by rw [hptr, hp], by omega, ?_⟩
    rw [← hL]; exact hby
  · right
    exact ⟨by rw [hptr, hsb], by rw [← hbuf]; exact hby⟩

/-! ## The image after a NATLIST row -/

omit [XHost] in
theorem lok_list_r5 {p : PState} {wi : LImg} (h : LOKc cap p wi) {w : Nat} (ptr cnt f : BitVec 64) (xs : List Nat)
    (hl : wi.c.LA.n + xs.length ≤ wi.c.LA.W.length) :
    LOKc cap p (wiL_r5 wi w ptr cnt f xs) := by
  have hpl := NatList.put_length hl
  have hb := h.areas.1.2
  have hlw := h.lw32
  have h1 : wi.c.LA.n + xs.length ≤ (NatList.put wi.c.LA.W wi.c.LA.n xs).length := by rw [hpl]; exact hl
  have h2 : wi.c.LA.b.toNat + 8 * (NatList.put wi.c.LA.W wi.c.LA.n xs).length < 2 ^ 64 := by
    rw [hpl]; exact hb
  have h3 : (NatList.put wi.c.LA.W wi.c.LA.n xs).length < 2 ^ 32 := by rw [hpl]; exact hlw
  exact { h with lr := by simp [wiL_r5, h.lr], areas := ⟨⟨h1, h2⟩, h.areas.2.1, h.areas.2.2⟩, lw32 := h3 }

theorem lacc_list_r5 {S : BitVec 64} {wi : LImg} (h : LAccC cap S wi) {w : Nat} (ptr cnt f : BitVec 64)
    (xs : List Nat) (hl : wi.c.LA.n + xs.length ≤ wi.c.LA.W.length) :
    LAccC cap S (wiL_r5 wi w ptr cnt f xs) := by
  have hpl := NatList.put_length hl
  obtain ⟨hS, ⟨h56, h64, ⟨hlw, h760⟩, hia, hra, hd⟩, hsb, hx, ho, ht, hc⟩ := h
  refine ⟨hS, ⟨h56, h64, ⟨?_, h760⟩, hia, hra, hd⟩, hsb, hx, ho, ht, hc⟩
  show WrOK wi.c.LA.b (8 * (NatList.put wi.c.LA.W wi.c.LA.n xs).length)
  rw [hpl]; exact hlw

/-! ## The image after a STRING row -/

omit [XHost] in
theorem lok_str_r5 {p : PState} {wi : LImg} (h : LOKc cap p wi) {w : Nat} (ptr cnt : BitVec 64)
    (buf' : List (BitVec 8)) (hb : buf'.length = cap) :
    LOKc cap p (wiS_r5 wi w ptr cnt buf') :=
  { h with
    lr := by simp [wiS_r5, h.lr]
    sbuf := hb }

theorem lacc_str_r5 {S : BitVec 64} {wi : LImg} (h : LAccC cap S wi) {w : Nat} (ptr cnt : BitVec 64)
    (buf' : List (BitVec 8)) :
    LAccC cap S (wiS_r5 wi w ptr cnt buf') := h

/-- `LInv` with new reader cells (`wi'`) and slot 24: the image's facts for `wi'`, DECL/BLOCK and LREC word 1
unchanged. -/
theorem linv_wi_r5 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} (h : LInv V cap pre x B S g) {wi' : LImg}
    (s24 : BitVec 64) (hok : LOKc cap x.p wi') (hacc : LAccC cap S wi') (hd : wi'.d = g.wi.d)
    (h1 : wd wi'.lr 1 = wd g.wi.lr 1) (hk : LKeepC g.wi wi' := by first | exact LKeepC.refl _ | exact ⟨⟨rfl, rfl, Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩)
    (hsb : wi'.sbase = g.wi.sbase := by exact rfl) :
    LInv V cap pre x B S { g with wi := wi', s24 := s24 } := by
  obtain ⟨⟨hi, hv, hdo, -⟩, ⟨ha1, ha2, ha3, hda, -⟩, hdl, ⟨hix, hiz⟩, hc, hnl, hkp⟩ := h
  refine ⟨⟨hi, hv, ?_, hok⟩, ⟨ha1, ha2, ha3, ?_, hacc⟩, hdl, ⟨fun a b => ?_, fun a => h1.trans (hiz a)⟩, hc,
    hnl, LKeepCB.transC hkp hk ⟨congrArg (·.db) hd, congrArg (·.bb) hd, hsb⟩⟩
  · show Decl.DeclsOK _ wi'.d
    rw [hd]; exact hdo
  · show Decl.DeclAcc _ wi'.d
    rw [hd]; exact hda
  · show (wd wi'.lr 1).toNat = _
    rw [h1]; exact hix a b

theorem obase_step_r5 {x : RArgs V cap pre} {g : LS} {o : OS} {s s' : MachineData} (h : OBase V cap pre x g o s)
    (wi' : LImg) (s24 : BitVec 64) (c' : Nat) (okvs' : List (String × Json)) (seen' : Nat)
    (st' : (okind o.k).σ) (hc1 : o.c < c') (hc2 : c' < x.L.length) (hnl : 0x0A#8 ∉ x.L.take c')
    (hw0 : PgLine.wn wi'.lr 0 = PgLine.wn g.wi.lr 0)
    (henc : OEnc o.k x.base x.L wi' wi'.lr st' seen' o.fresh)
    (hdm : decodeMembers (okind o.k).fields okvs' 0 (okind o.k).init = .ok (UInt32.ofNat seen', st'))
    (hlt : seen' < 2 ^ nrows o.k)
    (hs24 : ∀ j < nrows o.k, seen'.testBit j = true → drowVk o.k j = 4 →
      ∃ sb str rest, s24 = x.base + BitVec.ofNat 64 sb ∧ (okind o.k).get st' j = .str str ∧ sb ≤ x.L.length ∧
        0x0A#8 ∉ x.L.take sb ∧ parseStringRest (line (x.L.drop sb)) = some (str, rest))
    (hbp : s'.regs.rbp = s.regs.rbp) :
    OBase V cap pre x { g with wi := wi', s24 := s24 } ⟨o.k, o.r, o.cv, c', okvs', seen', st', o.fresh⟩ s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, -, -, -, -, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by show o.cv < c'; omega, hc2, hnl, hw0.trans h12, henc, hdm, hlt, hs24,
    by rw [hbp]; exact h17⟩

/-- The view's cells: DECL/BLOCK and the line reader's cells. -/
theorem wcells_r5 (S : BitVec 64) (wi : LImg) :
    (W cap pre).cells S wi = (Decl.DeclCells S wi.d ∗ LCellsC cap S wi) := rfl

/-- The measure goes down when the cursor moves forward. -/
theorem pm_lt_r5 {x : RArgs V cap pre} {a b r1 r2 : Nat} (hab : a < b)
    (hb : b ≤ x.L.length) (hr : r1 < 2 ^ 29) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  unfold pm K
  have h1 : x.L.length + 1 - a = (x.L.length + 1 - b) + 1 + (b - a - 1) := by omega
  rw [h1, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

omit [XHost] in
/-- Two words of a word list around index `i`, the addresses as the code computes them. -/
theorem words_two_r5 (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i + 1 < ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take i) ∗ ((a + BitVec.ofNat 64 (8 * i)) ↦₆₄ ws.getD i 0#64) ∗
      ((a + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄ ws.getD (i + 1) 0#64) ∗
      ((a + BitVec.ofNat 64 (8 * i) + 8#64 + 8#64) ↦₆₄* ws.drop (i + 2)) := by
  rw [NatList.words_at a ws i (by omega)]
  have hd : ws.drop (i + 1) = ws.getD (i + 1) 0#64 :: ws.drop (i + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  rw [hd, pointsToWords64_cons]

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r5 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (_hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-- Slot 24 of a cut's frame is writable (inside the caller's stack grant). -/
theorem slot24_r5 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr) :
    WrOK (r + 24#64) 8 := by
  have h := hstk.2.sub (dc + 32) 8 (by omega)
  have e : tr - BitVec.ofNat 64 (dc + 80) + BitVec.ofNat 64 (dc + 32) = r + 24#64 := by
    subst hsp; simp only [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  rwa [e] at h

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem pg_end_r5' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : ConLecheX86.Prove.Exit.GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨hends.trans h14 h15 hkept, hm⟩

/-- Region `oval 1` (`pg_line__onat`): `ps_nat` at the value, to `ostore` with the NAT in rax. -/
theorem r_oval1' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 1 g o j cv') := by
  xenter hk
  obtain ⟨hfr, hinv, h12, hob, hov, hvk, -, -, h13⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hj, hsj, homem, hcv, hat, hdi, hsi, hs16⟩ := hov
  have hat' := hat
  obtain ⟨hcvL, hnlcv, -⟩ := hat'
  have hcv65 := cur_lt_r5 hLA hnlcv
  simp only [FMem] at hmem ⊢
  rw [lend_split_r5 x.base x.L (j := cv') (by omega)] at hmem ⊢
  xrun hk
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 cv', x.L.drop cv'⟩ : LineArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdi, lineInv_drop_r5 hLA hnlcv⟩
  case hacc =>
    show RdOK (x.base + BitVec.ofNat 64 cv') (x.L.drop cv').length
    rw [List.length_drop]; exact hrL.sub cv' (x.L.length - cv') (by omega)
  case hstk => exact stk_call_r5 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r5' h14 h15 hkept hends (by xdrop_r5 hm')))
  case hret =>
    intro s' hres
    obtain ⟨hnr, -, -, -, -, -, -⟩ := hres
    obtain ⟨n, v, hdx, hax, hv, hn0, hnL, hnlf, hpv⟩ := nat_step_pj (L := x.L) (a := cv') (by omega) hnlcv hnr
    xrun hk
    xcut (.ostore g o j cv' (cv' + n) (.num (v : Int)) (.nat v))
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, hj, hsj, Or.inl hvk, homem,
        hcv, hat, hpv, by omega, hnL, hnlf, ?_, ?_, hax, ?_, hs16, h13⟩
      · rw [hvk]; simp [rvOf, Json.nat?]
      · intro n' hn'
        cases hn'
        exact Nat.lt_trans hv (by decide)
      · show s'.regs.rdx.toBitVec = _
        rw [← addr_add_r5]; exact hdx
    · simp only [FMem, PsNat.psNatC] at hm ⊢
      rw [lend_split_r5 x.base x.L (j := cv') (by omega)]
      xsep hm
    · exact pm_lt_r5 (by omega) hnL (by decide)

/-- Region `oval 2` (`pg_line__obool`): `pi_bool` at the value, to `ostore` with the BOOL in rax. -/
theorem r_oval2' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hbool : piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 2 g o j cv') := by
  xenter hk
  obtain ⟨hfr, hinv, h12, hob, hov, hvk, -, -, h13⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hj, hsj, homem, hcv, hat, hdi, hsi, hs16⟩ := hov
  have hat' := hat
  obtain ⟨hcvL, hnlcv, -⟩ := hat'
  have hcv65 := cur_lt_r5 hLA hnlcv
  simp only [FMem] at hmem ⊢
  rw [lend_split_r5 x.base x.L (j := cv') (by omega)] at hmem ⊢
  xrun hk
  xcallHe hbool with (⟨x.base + BitVec.ofNat 64 cv', x.L.drop cv'⟩ : LineArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [piBoolC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdi, lineInv_drop_r5 hLA hnlcv⟩
  case hacc =>
    show RdOK (x.base + BitVec.ofNat 64 cv') (x.L.drop cv').length
    rw [List.length_drop]; exact hrL.sub cv' (x.L.length - cv') (by omega)
  case hstk => exact stk_call_r5 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r5' h14 h15 hkept hends (by xdrop_r5 hm')))
  case hret =>
    intro s' hres
    obtain ⟨n, b, hdx, hax, hn0, hnL, hnlf, hpv⟩ := bool_step_pj (L := x.L) (a := cv') (by omega) hnlcv hres
    xrun hk
    xcut (.ostore g o j cv' (cv' + n) (.bool b) (.bool b))
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, hj, hsj, Or.inr (Or.inl hvk),
        homem, hcv, hat, hpv, by omega, hnL, hnlf, ?_, ?_, hax, ?_, hs16, h13⟩
      · rw [hvk]; simp [rvOf, Json.bool?]
      · intro n' hn'
        cases hn'
      · show s'.regs.rdx.toBitVec = _
        rw [← addr_add_r5]; exact hdx
    · simp only [FMem, piBoolC] at hm ⊢
      rw [lend_split_r5 x.base x.L (j := cv') (by omega)]
      xsep hm
    · exact pm_lt_r5 (by omega) hnL (by decide)

/-- Region `oval 3` (`pg_line__olist`): `pi_natlist` at the value into the row's LREC words, to `oafter`. -/
theorem r_oval3' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 3 g o j cv') := by
  xenter hk
  obtain ⟨hfr, hinv, h12, hob, hov, hvk, -, -, h13⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hj, hsj, homem, hcv, hat, hdi, hsi, hs16⟩ := hov
  have hat' := hat
  obtain ⟨hcvL, hnlcv, -⟩ := hat'
  have hcv65 := cur_lt_r5 hLA hnlcv
  have hko : IsObjKind o.k := hob.2.2.2.2.1
  obtain ⟨-, -, -, hoff, hrw, -⟩ := desc_row_pk hko hj
  have hrw' : rowWords o.k j = [drowW o.k j, drowW o.k j + 1] := by simp [rowWords, hvk]
  have hw2 : 2 ≤ drowW o.k j := (hrw _ (by rw [hrw']; simp)).1
  have hw11 : drowW o.k j + 1 < 12 := (hrw _ (by rw [hrw']; simp)).2
  have hlok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.2
  simp only [FMem, PCells, qw] at hmem ⊢
  rw [wcells_r5, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, Obj.AreaCells_def, Obj.AreaCells_def] at hmem ⊢
  rw [lend_split_r5 x.base x.L (j := cv') (by omega),
    words_two_r5 (t.regs.r14.toBitVec + 1280#64) g.wi.lr (drowW o.k j) (by rw [hlok.lr]; omega)] at hmem ⊢
  xrun hk
  xcallHe hlist with (⟨x.base + BitVec.ofNat 64 cv', x.L.drop cv',
      t.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (8 * drowW o.k j),
      g.wi.lr.getD (drowW o.k j) 0#64, g.wi.lr.getD (drowW o.k j + 1) 0#64,
      t.regs.r14.toBitVec, g.wi.c.LA.b, g.wi.c.LA.W, g.wi.c.LA.n, g.wi.c.fuel⟩ : NatList.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [NatList.natListC, NatList.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hdi, lineInv_drop_r5 hLA hnlcv, ?_, by show s.regs.r14.toBitVec = _; rw [h14], hlok.areas.1.1,
      by show 8 * g.wi.c.LA.W.length < 2 ^ 64; have := hlok.areas.1.2; omega⟩
    show s.regs.rsi.toBitVec = _
    rw [hsi, hoff, h14]
  case hacc =>
    obtain ⟨hS, ⟨-, h64, ⟨hlw, h760⟩, -⟩, -⟩ := hlacc
    refine ⟨?_, ?_, hlw, ?_, ?_, h64⟩
    · show RdOK (x.base + BitVec.ofNat 64 cv') (x.L.drop cv').length
      rw [List.length_drop]; exact hrL.sub cv' (x.L.length - cv') (by omega)
    · show WrOK (t.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (8 * drowW o.k j)) 16
      have := hS.sub (1280 + 8 * drowW o.k j) 16 (by omega)
      rwa [← addr_add_r5] at this
    · show WrOK (t.regs.r14.toBitVec + 760#64) 8
      exact h760.within (by simp)
    · show RdOK (t.regs.r14.toBitVec + 768#64) 8
      have := h760.sub 8 8 (by omega)
      rw [addr_add_r5] at this
      exact RdOK.of_wr this
  case hstk => exact stk_call_r5 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r5' h14 h15 hkept hends (by xdrop_r5 hm')))
  case hret =>
    intro s' hres
    simp only [NatList.natListC]
    refine wpS_open2 (fun xs f hφ => ?_)
    obtain ⟨n, hdx, hnL0, hnlf0, hpv0, hv19, htop, hf⟩ := hφ
    have hnL : n ≤ (x.L.drop cv').length := hnL0
    have hnlf : 0x0A#8 ∉ (x.L.drop cv').take n := hnlf0
    have hpv : parseValue (line (x.L.drop cv')) =
        some (.arr (xs.map NatList.numJ), (line (x.L.drop cv')).drop n) := hpv0
    have hnL' : cv' + n ≤ x.L.length := by
      have := hnL
      rw [List.length_drop] at this; omega
    have htop' : g.wi.c.LA.n + xs.length ≤ g.wi.c.LA.W.length := htop
    have hnlf' : 0x0A#8 ∉ x.L.take (cv' + n) := nolf_add_pj hnlcv hnlf
    have hce := cur_lt_r5 hLA hnlf'
    rw [line_drop_eq_pj (L := x.L.drop cv') hnL hnlf, List.drop_drop] at hpv
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        have := parseValue_shorter_pj hpv
        simp at this
      · exact h0
    have hxl : xs.length < 2 ^ 64 := by have := hlok.areas.1.2; omega
    have hv64 : ∀ v ∈ xs, v < 2 ^ 64 := fun v hv => Nat.lt_trans (hv19 v hv) (by decide)
    have hob' := hob
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hoenc, hodm, holt, hsrc, -⟩ := hob'
    obtain ⟨st', henc', hdm', hget', hsame', hlt'⟩ := oenc_list_po hko hj hoenc hodm holt hsj hlok.lr hvk
      (natList_map_r5 xs) hxl
      (natsAt_put_po (wi' := wiL_r5 g.wi (drowW o.k j) (g.wi.c.LA.b + BitVec.ofNat 64 (8 * g.wi.c.LA.n))
        (BitVec.ofNat 64 xs.length) f xs) htop' hv64 rfl)
      (keep_put_po g.wi.c.LA xs (g.wi.c.LA.n + xs.length) (Nat.le_add_right _ _) htop') rfl rfl
    xrun hk
    xcut (.oafter
      { g with
        wi := wiL_r5 g.wi (drowW o.k j) (g.wi.c.LA.b + BitVec.ofNat 64 (8 * g.wi.c.LA.n))
          (BitVec.ofNat 64 xs.length) f xs
        s24 := g.s24 }
      ⟨o.k, o.r, o.cv, cv' + n, o.okvs ++ [(descSpell o.k j, .arr (xs.map NatList.numJ))], o.seen ||| 2 ^ j, st',
        o.fresh⟩)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
        linv_wi_r5 hinv _ (lok_list_r5 hlok _ _ _ _ htop') (lacc_list_r5 hlacc _ _ _ _ htop') rfl ?_ (hk := ⟨⟨rfl, rfl, by show f.toNat ≤ g.wi.c.fuel.toNat; dsimp only at hf; omega⟩, rfl, rfl, rfl, rfl⟩), h12,
        obase_step_r5 hob _ _ _ _ _ _ (by omega) (by omega) hnlf' ?_ henc' hdm' hlt'
          (src_step_po hsrc (by omega) hsame') rfl, h13, homem _ _ (by omega) hnL' hnlf' hpv, ?_⟩
      · show wd ((g.wi.lr.set (drowW o.k j) _).set (drowW o.k j + 1) _) 1 = wd g.wi.lr 1
        unfold wd; rw [lr2_getD_r5 g.wi.lr (w := drowW o.k j) (i := 1) _ _ (by omega) (by omega)]
      · show PgLine.wn ((g.wi.lr.set (drowW o.k j) _).set (drowW o.k j + 1) _) 0 = PgLine.wn g.wi.lr 0
        unfold PgLine.wn PgLine.wd; rw [lr2_getD_r5 g.wi.lr (w := drowW o.k j) (i := 0) _ _ (by omega) (by omega)]
      · show s'.regs.rdx.toBitVec = _
        rw [← addr_add_r5]; exact hdx
    · simp only [FMem, PCells, qw, NatList.Cells] at hm ⊢
      rw [wcells_r5, LCellsC_def, LCells_def, Obj.ObjCells_def, Obj.AreaCells_def, Obj.AreaCells_def, Obj.AreaCells_def,
        xcap_wiL_r5]
      simp only [wiL_r5]
      rw [lend_split_r5 x.base x.L (j := cv') (by omega),
        words_two_r5 (t.regs.r14.toBitVec + 1280#64)
          ((g.wi.lr.set (drowW o.k j) (g.wi.c.LA.b + BitVec.ofNat 64 (8 * g.wi.c.LA.n))).set (drowW o.k j + 1)
            (BitVec.ofNat 64 xs.length)) (drowW o.k j)
          (by rw [List.length_set, List.length_set, hlok.lr]; omega), lr2_take_r5,
        lr2_get0_r5 g.wi.lr (drowW o.k j) _ _ (by rw [hlok.lr]; omega),
        lr2_get1_r5 g.wi.lr (drowW o.k j) _ _ (by rw [hlok.lr]; omega), lr2_drop_r5,
        NatList.put_length htop', add88_r5]
      xsep hm
    · exact pm_lt_r5 (by omega) hnL' (by decide)

/-- Region `oval 4` (`pg_line__ostr`): `"`, the body's address into slot 24, `ps_str` into the row's LREC
words, to `oafter`. -/
theorem r_oval4' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 4 g o j cv') := by
  xenter hk
  obtain ⟨hfr, hinv, h12, hob, hov, hvk, -, -, h13⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  obtain ⟨hj, hsj, homem, hcv, hat, hdi, hsi, hs16⟩ := hov
  have hat' := hat
  obtain ⟨hcvL, hnlcv, -⟩ := hat'
  have hcv65 := cur_lt_r5 hLA hnlcv
  have hL64 : x.L.length < 2 ^ 64 := hLA.2
  have hko : IsObjKind o.k := hob.2.2.2.2.1
  obtain ⟨-, -, -, hoff, hrw, -⟩ := desc_row_pk hko hj
  have hrw' : rowWords o.k j = [drowW o.k j, drowW o.k j + 1] := by simp [rowWords, hvk]
  have hw2 : 2 ≤ drowW o.k j := (hrw _ (by rw [hrw']; simp)).1
  have hw11 : drowW o.k j + 1 < 12 := (hrw _ (by rw [hrw']; simp)).2
  have hlok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hlacc : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.2
  have hstrL := strL_r5 hstr
  refine wpS_rd_r5 (a := x.base) (L := x.L) cv' .W8 (addr := s.regs.rdi.toBitVec)
    (by simp only [FMem]; xent) (by simp only [Width.bytes]; omega) hdi (fun r0 => ?_)
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hrL.sub cv' 1 (by omega)
  have hw24 : WrOK (s.regs.rsp.toBitVec + 24#64) 8 := slot24_r5 hsp hstk
  xrun hk
  · xend
    simp only [FMem] at hm
    exact give_r5' h14 h15 hdf hkept (by have h1 := give_mem_r5 hm; xdrop_r5 h1)
  rename_i hq
  have hq' : x.L[cv']? = some 0x22#8 := byte_eq_r5 hcvL hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv' + 1) := nolf_succ_pj hnlcv hq' (by decide)
  simp only [FMem, PCells, qw, wcells_r5, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def] at hmem ⊢
  rw [lend_split_r5 x.base x.L (j := cv' + 1) (by omega),
    words_two_r5 (t.regs.r14.toBitVec + 1280#64) g.wi.lr (drowW o.k j) (by rw [hlok.lr]; omega)] at hmem ⊢
  xrun hk
  xcallHe hstrL with (⟨x.base + BitVec.ofNat 64 (cv' + 1), x.L.drop (cv' + 1),
      t.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (8 * drowW o.k j),
      g.wi.lr.getD (drowW o.k j) 0#64, g.wi.lr.getD (drowW o.k j + 1) 0#64, t.regs.r14.toBitVec,
      g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [strLC_r5, lendC, strOwn_r5, strQ_r5, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, ?_, by show s.regs.r14.toBitVec = _; rw [h14], lineInv_drop_r5 hLA hnl1, hlok.sbuf, hlok.cap28⟩
    · show s.regs.rdi.toBitVec + 1#64 = _
      rw [hdi, addr_one_r5]
    · show s.regs.rsi.toBitVec = _
      rw [hsi, hoff, h14]
  case hacc =>
    have hS := hlacc.1
    refine ⟨?_, hlacc.2.2.2.2.2.2, ?_, ?_, hlacc.2.2.1, hlacc.rd_strbytes⟩
    · show RdOK (x.base + BitVec.ofNat 64 (cv' + 1)) (x.L.drop (cv' + 1)).length
      rw [List.length_drop]; exact hrL.sub (cv' + 1) (x.L.length - (cv' + 1)) (by omega)
    · exact RdOK.of_wr (hS.sub 1616 8 (by omega))
    · show WrOK (t.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (8 * drowW o.k j)) 16
      have := hS.sub (1280 + 8 * drowW o.k j) 16 (by omega)
      rwa [← addr_add_r5] at this
  case hstk => exact stk_call_r5 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r5' h14 h15 hkept hends (by xdrop_r5 hm')))
  case hret =>
    intro s' hres
    simp only [strLC_r5, lendC, strQ'_r5]
    refine wpS_open2o_r5 (fun ptr buf' hsr => ?_)
    obtain ⟨n, str, hdx, hax, hn0, hnL, hnl2, hps, hpv, hsat⟩ :=
      str_step_r5 (wi := wiS_r5 g.wi (drowW o.k j) ptr 0#64 buf') rfl rfl hcvL hq' hnlcv hsr rfl rfl
    have hsb' : buf'.length = cap := by
      obtain ⟨n', str', -, hwh⟩ := hsr
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hlok.sbuf
      · exact hb
    have hsat' : StrAt x.base x.L (wiS_r5 g.wi (drowW o.k j) ptr (BitVec.ofNat 64 str.utf8ByteSize) buf') ptr str :=
      hsat
    have hsz := strAt_size_r5 hsat' hL64 hsb' hlok.cap28
    have hce := cur_lt_r5 hLA hnl2
    have hob' := hob
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hoenc, hodm, holt, -, -⟩ := hob'
    obtain ⟨st', henc', hdm', hget', hsame', hlt'⟩ :=
      oenc_str_po (wi' := wiS_r5 g.wi (drowW o.k j) ptr (BitVec.ofNat 64 str.utf8ByteSize) buf') hko hj hoenc
        hodm holt hsj hlok.lr hvk hsz (fun _ => hsat') rfl
    have hsrc' := src_str_po (seen := o.seen) (s24 := x.base + BitVec.ofNat 64 (cv' + 1)) hko hj hvk rfl hget'
      (by omega) hnl1 hps
    xrun hk
    xcut (.oafter
      { g with
        wi := wiS_r5 g.wi (drowW o.k j) ptr (BitVec.ofNat 64 str.utf8ByteSize) buf'
        s24 := x.base + BitVec.ofNat 64 (cv' + 1) }
      ⟨o.k, o.r, o.cv, cv' + 1 + n, o.okvs ++ [(descSpell o.k j, .str str)], o.seen ||| 2 ^ j, st', o.fresh⟩)
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
        linv_wi_r5 hinv _ (lok_str_r5 hlok _ _ _ hsb') (lacc_str_r5 hlacc _ _ _) rfl ?_, h12,
        obase_step_r5 hob _ _ _ _ _ _ (by omega) (by omega) hnl2 ?_ henc' hdm' hlt' hsrc' rfl, h13,
        homem _ _ (by omega) hnL hnl2 hpv, ?_⟩
      · show wd ((g.wi.lr.set (drowW o.k j) _).set (drowW o.k j + 1) _) 1 = wd g.wi.lr 1
        unfold wd; rw [lr2_getD_r5 g.wi.lr (w := drowW o.k j) (i := 1) _ _ (by omega) (by omega)]
      · show PgLine.wn ((g.wi.lr.set (drowW o.k j) _).set (drowW o.k j + 1) _) 0 = PgLine.wn g.wi.lr 0
        unfold PgLine.wn PgLine.wd; rw [lr2_getD_r5 g.wi.lr (w := drowW o.k j) (i := 0) _ _ (by omega) (by omega)]
      · show s'.regs.rdx.toBitVec = _
        rw [← addr_add_r5]; exact hdx
    · simp only [FMem, PCells, qw, wcells_r5, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        xcap_wiS_r5]
      simp only [wiS_r5]
      simp only [strOwn_r5, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp] at hm
      rw [lend_split_r5 x.base x.L (j := cv' + 1) (by omega),
        words_two_r5 (t.regs.r14.toBitVec + 1280#64)
          ((g.wi.lr.set (drowW o.k j) ptr).set (drowW o.k j + 1) (BitVec.ofNat 64 str.utf8ByteSize)) (drowW o.k j)
          (by rw [List.length_set, List.length_set, hlok.lr]; omega), lr2_take_r5,
        lr2_get0_r5 g.wi.lr (drowW o.k j) _ _ (by rw [hlok.lr]; omega),
        lr2_get1_r5 g.wi.lr (drowW o.k j) _ _ (by rw [hlok.lr]; omega), lr2_drop_r5, add88_r5]
      have hax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 str.utf8ByteSize := hax
      rw [hax'] at hm
      rw [hdi, addr_one_r5] at hm
      xsep hm
    · exact pm_lt_r5 (by omega) hnL (by decide)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
