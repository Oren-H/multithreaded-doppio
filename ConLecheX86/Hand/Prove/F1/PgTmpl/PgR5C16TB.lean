import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PgObj
import X86WP.Heap.LendContract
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

open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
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
  · lia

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
  refine ⟨⟨e - c, ?_, by simp; lia⟩, by simp; lia⟩
  rw [List.getElem?_drop, show c + (e - c) = e by lia, he]

theorem lr2_take_r5 (lr : List (BitVec 64)) (w : Nat) (a b : BitVec 64) :
    ((lr.set w a).set (w + 1) b).take w = lr.take w := by
  rw [List.take_set, List.take_set, List.set_eq_of_length_le (by simp; lia), List.set_eq_of_length_le (by simp; lia)]
theorem lr2_drop_r5 (lr : List (BitVec 64)) (w : Nat) (a b : BitVec 64) :
    ((lr.set w a).set (w + 1) b).drop (w + 2) = lr.drop (w + 2) := by
  rw [List.drop_set_of_lt (by lia), List.drop_set_of_lt (by lia)]
theorem lr2_get0_r5 (lr : List (BitVec 64)) (w : Nat) (a b : BitVec 64) (h : w + 1 < lr.length) :
    ((lr.set w a).set (w + 1) b).getD w 0#64 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), List.getElem?_set_self (by lia)]; rfl
theorem lr2_get1_r5 (lr : List (BitVec 64)) (w : Nat) (a b : BitVec 64) (h : w + 1 < lr.length) :
    ((lr.set w a).set (w + 1) b).getD (w + 1) 0#64 = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; lia)]; rfl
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
  · lia
  · have h1 := congrArg List.length hb
    rw [bytes_toList_data_pj] at h1
    simp only [bytesU, List.length_map, List.length_take, hsb] at h1
    simp at h1
    lia

omit [XHost] in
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
    refine ⟨a + 1, by rw [hptr, hp], by lia, ?_⟩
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

/-- The view's cells: DECL/BLOCK and the line reader's cells. -/
theorem wcells_r5 (S : BitVec 64) (wi : LImg) :
    (W cap pre).cells S wi = (Decl.DeclCells S wi.d ∗ LCellsC cap S wi) := rfl

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r5 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (_hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

/-- Slot 24 of a cut's frame is writable (inside the caller's stack grant). -/
theorem slot24_r5 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr) :
    WrOK (r + 24#64) 8 := by
  have h := hstk.2.sub (dc + 32) 8 (by lia)
  have e : tr - BitVec.ofNat 64 (dc + 80) + BitVec.ofNat 64 (dc + 32) = r + 24#64 := by
    subst hsp; simp only [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rwa [e] at h

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
