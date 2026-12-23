import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PaDecl
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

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
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

omit [XHost] in
/-- At a give-up: the memory handed over is any heap, the caller's frame `R` unchanged. -/
theorem give_mem_r8 {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb_r8 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- `xdrop_r8 h`: from `h : m ⊨ anyHeap ∗ (A1 ∗ (A2 ∗ ... R))` the goal `m ⊨ anyHeap ∗ R`. -/
syntax "xdrop_r8 " ident : tactic
macro_rules
  | `(tactic| xdrop_r8 $h) => `(tactic| first | exact $h | (have h' := any_absorb_r8 $h; xdrop_r8 h'))

omit [XHost] in
theorem kept_trans_r8 {t s : MachineData} (h1 h2 : Kept t s) (c : MachineData := t) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit [XHost] in
theorem idxCode_lt_r8 (idx : Option (IdxKey × Nat)) : idxCode idx < 4 := by
  rcases idx with _ | ⟨_ | _ | _, _⟩ <;> simp [idxCode]

/-- r12d's bit 8 set: the line is the stream's first. -/
theorem first_of_r12_r8 {V : Tables2} {cap : Nat} {pre : Array DeclH} {x : RArgs V cap pre} {r : BitVec 64} {c : Nat}
    (hc : c < 4) (h : r = BitVec.ofNat 64 (c + 256 * x.fl)) (hne : (BitVec.setWidth 32 r &&& 256#32 == 0#32) = false) :
    x.first = true := by
  subst h
  unfold RArgs.fl at hne
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  revert hne
  rcases hc' with rfl | rfl | rfl | rfl <;> cases x.first <;> cases x.ro <;> decide

/-- r12d's bit 8 clear: the line is not the stream's first. -/
theorem nfirst_of_r12_r8 {V : Tables2} {cap : Nat} {pre : Array DeclH} {x : RArgs V cap pre} {r : BitVec 64} {c : Nat}
    (hc : c < 4) (h : r = BitVec.ofNat 64 (c + 256 * x.fl)) (he : BitVec.setWidth 32 r &&& 256#32 = 0#32) :
    x.first = false := by
  subst h
  unfold RArgs.fl at he
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  revert he
  rcases hc' with rfl | rfl | rfl | rfl <;> cases x.first <;> cases x.ro <;> decide

/-- r12d's bits 8 and 9 clear: neither flag is set. -/
theorem fl0_of_r12_r8 {V : Tables2} {cap : Nat} {pre : Array DeclH} {x : RArgs V cap pre} {r : BitVec 64} {c : Nat}
    (hc : c < 4) (h : r = BitVec.ofNat 64 (c + 256 * x.fl)) (he : BitVec.setWidth 32 r &&& 768#32 = 0#32) :
    x.fl = 0 := by
  subst h
  have hf := x.fl_lt
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have hf' : x.fl = 0 ∨ x.fl = 1 ∨ x.fl = 2 ∨ x.fl = 3 := by omega
  revert he
  rcases hc' with rfl | rfl | rfl | rfl <;> rcases hf' with h | h | h | h <;> rw [h] <;> decide

/-- r12d's bit 8 or 9 set: a flag is set. -/
theorem fl_of_r12_r8 {V : Tables2} {cap : Nat} {pre : Array DeclH} {x : RArgs V cap pre} {r : BitVec 64} {c : Nat}
    (hc : c < 4) (h : r = BitVec.ofNat 64 (c + 256 * x.fl)) (hne : (BitVec.setWidth 32 r &&& 768#32 == 0#32) = false) :
    x.fl ≠ 0 := by
  intro h0
  subst h
  rw [h0] at hne
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  revert hne
  rcases hc' with rfl | rfl | rfl | rfl <;> decide

omit [XHost] in
/-- Word 0 = 23: the header. -/
theorem pl_header_r8 {pl : LinePayload} (h : plCode pl = 23) : pl = .header := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]

/-- A load from read-only bytes inside the memory assertion of a WP goal. -/
theorem wpS_rd_r8 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

omit [XHost] in
theorem byte_at_r8 {L : List (BitVec 8)} {o : Nat} (h : o < L.length) :
    wordOfBytes .W8 ((L.drop o).take 1) = L[o] := by
  rw [take1_of_lt h]
  exact BitVec.eq_of_toNat_eq (wob8_toNat _)

/-- The parse state's cells with the reader's image `wi`, written out. -/
theorem pcells_qw_r8 (x : RArgs V cap pre) (B S : BitVec 64) (wi : LImg) :
    PCells V (W cap pre) B S (qw V cap pre x wi) =
      ((StoreCells2 B S x.q.img ∗ (V.cells S x.q.vi ∗ IdCells S x.q.ids)) ∗
        (ConLecheX86.Prove.F1.Decl.DeclCells S wi.d ∗ LCellsC cap S wi)) := rfl

omit [XHost] in
/-- The line's `}` after its last member: con-leche reads the line's object up to it. -/
theorem lend_close_r8 {L : List (BitVec 8)} {kvs : List (String × Json)} {c c1 : Nat} (hka : LContA L kvs c)
    (h1 : skipWs (line (L.drop c)) = line (L.drop c1)) (hb : L[c1]? = some 0x7D#8) :
    parseValue (skipWs (line L)) = some (.obj kvs, line (L.drop (c1 + 1))) := by
  have hcm := line_cons_pj hb (by decide)
  rw [show UInt8.ofBitVec 0x7D#8 = 0x7D from rfl] at hcm
  have := hka [] _ (ConLeche.Json.parseAfterMember_close (by rw [h1]; exact hcm))
  rwa [List.append_nil] at this

omit [XHost] in
theorem cls1_r8 {w : BitVec 64} (h : w.ult 3#64 = true) : (1#64 : BitVec 64) = BitVec.ofNat 64 (clsOf w.toNat) := by
  have : w.toNat < 3 := by simpa [BitVec.ult] using h
  simp [clsOf, this]

omit [XHost] in
theorem cls2_r8 {w : BitVec 64} (h3 : w.ult 3#64 = false) (h : w.ult 7#64 = true) :
    (2#64 : BitVec 64) = BitVec.ofNat 64 (clsOf w.toNat) := by
  have : w.toNat < 7 := by simpa [BitVec.ult] using h
  have : ¬ w.toNat < 3 := by simpa [BitVec.ult] using h3
  simp [clsOf, *]

omit [XHost] in
theorem cls3_r8 {w : BitVec 64} (h3 : w.ult 3#64 = false) (h7 : w.ult 7#64 = false) (h : w.ult 17#64 = true) :
    (3#64 : BitVec 64) = BitVec.ofNat 64 (clsOf w.toNat) := by
  have : w.toNat < 17 := by simpa [BitVec.ult] using h
  have : ¬ w.toNat < 3 := by simpa [BitVec.ult] using h3
  have : ¬ w.toNat < 7 := by simpa [BitVec.ult] using h7
  simp [clsOf, *]

omit [XHost] in
theorem cls24_r8 {w : BitVec 64} (h : w = 24#64) : (3#64 : BitVec 64) = BitVec.ofNat 64 (clsOf w.toNat) := by
  subst h; decide

omit [XHost] in
theorem cls0_r8 {w : BitVec 64} (h3 : w.ult 3#64 = false) (h7 : w.ult 7#64 = false) (h : w.ult 17#64 = false)
    (h24 : (w == 24#64) = false) : (0#64 : BitVec 64) = BitVec.ofNat 64 (clsOf w.toNat) := by
  have : w.toNat ≠ 24 := fun e => by
    have e' : w = 24#64 := BitVec.eq_of_toNat_eq e
    rw [e'] at h24; exact absurd h24 (by decide)
  have : ¬ w.toNat < 17 := by simpa [BitVec.ult] using h
  have : ¬ w.toNat < 3 := by simpa [BitVec.ult] using h3
  have : ¬ w.toNat < 7 := by simpa [BitVec.ult] using h7
  simp [clsOf, *]

omit [XHost] in
theorem ne0_r8 {w : BitVec 64} (h : (w == 0#64) = false) : w.toNat ≠ 0 := by
  intro h0
  have : w = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
  simp [this] at h

omit [XHost] in
/-- The lend of the line, split at an offset. -/
theorem lend_split_r8 (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r8 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (_hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

omit [XHost] in
theorem lineInv_drop_r8 {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) :
    LineInv (L.drop i) := by
  obtain ⟨⟨eL, heL, hlen⟩, hL64⟩ := h
  have hi : i ≤ eL := by
    rcases Nat.lt_or_ge eL i with hlt | hge
    · exfalso; apply hno
      have hel : eL < L.length := by omega
      rw [List.mem_iff_getElem]
      refine ⟨eL, by simp; omega, ?_⟩
      rw [List.getElem_take]
      rw [List.getElem?_eq_getElem hel] at heL; exact Option.some.inj heL
    · exact hge
  refine ⟨⟨eL - i, ?_, ?_⟩, ?_⟩
  · rw [List.getElem?_drop, show i + (eL - i) = eL by omega, heL]
  · rw [List.length_drop]; omega
  · rw [List.length_drop]; omega

omit [XHost] in
theorem addr_add_r8 (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
theorem line_len_r8 {L : List (BitVec 8)} {n : Nat} (hn : n < L.length) (hno : 0x0A#8 ∉ L.take n)
    (hlf : L[n] = 0x0A#8) : (line L).length = n := by
  rw [line_split_pj (by omega) hno, ConLecheX86.Prove.F1.line_of_lf hn hlf, List.append_nil,
    ConLecheX86.Prove.F1.bytesU_length, List.length_take]
  omega

omit [XHost] in
theorem text_r8 {L : List (BitVec 8)} {kvs : List (String × Json)} {c n : Nat}
    (hpv : parseValue (skipWs (line L)) = some (.obj kvs, line (L.drop (c + 1))))
    (hws : skipWs (line (L.drop (c + 1))) = line (L.drop n)) (hn : n < L.length) (hlf : L[n] = 0x0A#8) :
    parseText (line L) = some (.obj kvs) := by
  unfold parseText
  rw [hpv]
  simp [hws, ConLecheX86.Prove.F1.line_of_lf hn hlf]

omit [XHost] in
theorem clsOf_lt_r8 (w : Nat) : clsOf w < 4 := by
  unfold clsOf; repeat' split
  all_goals omega

omit [XHost] in
/-- r12d's low two bits against ecx: the index key's code is the class. -/
theorem idx_cls_r8 {f c d : Nat} (hc : c < 4) (hd : d < 4) (hf : f < 4)
    (h : BitVec.setWidth 32 (BitVec.ofNat 64 (c + 256 * f)) &&& 3#32 = BitVec.setWidth 32 (BitVec.ofNat 64 d)) :
    c = d := by
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  revert h
  rcases hc' with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
    rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3) with rfl | rfl | rfl | rfl <;> decide

omit [XHost] in
theorem byte_drop_r8 {L : List (BitVec 8)} {e kk : Nat} (h : e + kk < L.length) :
    wordOfBytes Width.W8 (List.take 1 (List.drop kk (List.drop e L))) = L[e + kk] := by
  rw [byte_at_r8 (by simp only [List.length_drop]; omega)]
  simp only [List.getElem_drop]

omit [XHost] in
theorem rd_drop_r8 [XHost] {p : BitVec 64} {L : List (BitVec 8)} {i : Nat} (h : RdOK p L.length) (hi : i ≤ L.length) :
    RdOK (p + BitVec.ofNat 64 i) (L.drop i).length := by
  rw [List.length_drop]; exact h.sub i (L.length - i) (by omega)

omit [XHost] in
theorem toNat_of_eq_r8 {w : BitVec 64} {n : Nat} (h : w = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : w.toNat = n := by
  rw [h, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem ne_of_beq_r8 {w : BitVec 64} {n : Nat} (h : (w == BitVec.ofNat 64 n) = false) (hn : n < 2 ^ 64) :
    w.toNat ≠ n := by
  intro h0
  have e : w = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  rw [e] at h; simp at h

omit [XHost] in
theorem lt_of_ult_r8 {w : BitVec 64} {n : Nat} (h : w.ult (BitVec.ofNat 64 n) = true) (hn : n < 2 ^ 64) :
    w.toNat < n := by
  have : w.toNat < (BitVec.ofNat 64 n).toNat := by simpa [BitVec.ult] using h
  rw [BitVec.toNat_ofNat] at this; omega

omit [XHost] in
theorem ge_of_ult_r8 {w : BitVec 64} {n : Nat} (h : w.ult (BitVec.ofNat 64 n) = false) (hn : n < 2 ^ 64) :
    n ≤ w.toNat := by
  have : ¬ w.toNat < (BitVec.ofNat 64 n).toNat := by simpa [BitVec.ult] using h
  rw [BitVec.toNat_ofNat] at this; omega

omit [XHost] in
/-- Word 0 at least 17, not 22 (an inductive), not 23 (the header), not 24 (a byte array literal): a declaration other
than an inductive. -/
theorem decl_of_code_r8 {pl : LinePayload} (h17 : 17 ≤ plCode pl) (h22 : plCode pl ≠ 22) (h23 : plCode pl ≠ 23)
    (h24 : plCode pl ≠ 24) : ∃ d, pl = .decl d := by
  cases pl <;> (try rename_i r; cases r) <;> simp_all [plCode]

omit [XHost] in
theorem decl_cv_r8 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)} {d : DeclRec}
    (h : PlAt base L wi lr (.decl d)) (h22 : plCode (.decl d) ≠ 22) : CVAt wi lr (PaDecl.recCV d) := by
  cases d with
  | ax cvF2 u => exact h.2.1
  | defn cvF2 v hh s => exact h.2.1
  | thm cvF2 v => exact h.2.1
  | opaq cvF2 v u => exact h.2.1
  | quot cvF2 k => exact h.2.1
  | ind ts cs rs => exact absurd rfl h22

omit [XHost] in
theorem utf8_len_r8 (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [bytes_toList_data_pj, Array.length_toList]
  show s.toUTF8.size = _
  rw [String.toUTF8_eq_toByteArray]; rfl

omit [XHost] in
theorem ent_of_eq_r8 {P Q : SepProp} (h : P = Q) : P ⊢ Q := by subst h; exact entails_refl _

omit [XHost] in
/-- A read-only part may be held twice. -/
theorem dup_r8 {D P X : SepProp} (hD : ROPlain D) (h1 : P ⊢ D ∗ X) (h2 : D ∗ X ⊢ P) : P ⊢ D ∗ P := by
  refine entails_trans h1 (entails_trans (sepConj_mono_left (Lend.dup hD)) ?_)
  rw [sepConj_assoc]; exact sepConj_mono_right h2

theorem wr_prefix_r8 {a : BitVec 64} {N n : Nat} (h : WrOK a N) (hn : n ≤ N) : RdOK a n :=
  RdOK.of_wr (fun j hj => h j (by omega))

omit [XHost] in
theorem bool_of_w_r8 {lw : List (BitVec 64)} {j : Nat} {u : Bool} (h : PgLine.wn lw j = u.toNat) :
    PaDecl.wd lw j = 0#64 → u = false := by
  intro hz
  cases u with
  | false => rfl
  | true =>
    exfalso
    have e : (lw.getD j 0#64).toNat = 1 := h
    have hz' : lw.getD j 0#64 = 0#64 := hz
    rw [hz'] at e; simp at e

omit [XHost] in
theorem hcode_r8 (h : HintsRec) : hCode h = Decl.hintCode (hintOf h) := by cases h <;> rfl

omit [XHost] in
theorem emp2_r8 (a : BitVec 64) : SepProp.emp ∗ SepProp.emp ⊢ (a ↦ᵣ []) := by
  rw [pointsToBytesRO_nil, emp_sepConj]
  all_goals exact entails_refl _

omit [XHost] in
theorem emp_dup_r8 (P : SepProp) : P ⊢ SepProp.emp ∗ P := by
  rw [emp_sepConj]
  all_goals exact entails_refl _

/-- Where the string of a record lies, as `pa_decl` takes it: a copy of the line's bytes (`X`, read-only, held
twice) or STRBUF's first bytes lent read-only (`Lent`). -/
theorem str_src_r8 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {ptr : BitVec 64} {s : String}
    (h : StrAt base L wi ptr s) (hsb : wi.sbuf.length = cap) (hc28 : cap ≤ 2 ^ 28) (hrL : RdOK base L.length)
    (hSW : WrOK wi.sbase cap) :
    ∃ (sb : List (BitVec 8)) (Lent X : SepProp), sb.length = s.utf8ByteSize ∧ bytesU sb = s.toUTF8.toList ∧
      RdOK ptr sb.length ∧ Lends (wi.sbase ↦ₛ wi.sbuf) Lent ∧ (Lent ∗ X ⊢ (ptr ↦ᵣ sb)) ∧
      ((base ↦ᵣ L) ⊢ X ∗ (base ↦ᵣ L)) := by
  rcases h with ⟨o, hp, hle, hb⟩ | ⟨hp, hb⟩
  · have hl : ((L.drop o).take s.utf8ByteSize).length = s.utf8ByteSize := by
      rw [List.length_take, List.length_drop]; omega
    refine ⟨(L.drop o).take s.utf8ByteSize, SepProp.emp,
      (base + BitVec.ofNat 64 o) ↦ᵣ (L.drop o).take s.utf8ByteSize, hl, hb, ?_, Lends.keep _, ?_, ?_⟩
    · rw [hp, hl]; exact hrL.sub o _ hle
    · rw [emp_sepConj, hp]
      all_goals exact entails_refl _
    · exact dup_r8 (ROPlain.pointsToBytesRO _ _) (ent_of_eq_r8 (pointsToBytesRO_window base L o _ hle))
        (ent_of_eq_r8 (pointsToBytesRO_window base L o _ hle).symm)
  · have hl : (wi.sbuf.take s.utf8ByteSize).length = s.utf8ByteSize := by
      have := congrArg List.length hb
      rw [ConLecheX86.Prove.F1.bytesU_length, utf8_len_r8] at this
      exact this
    have hn : s.utf8ByteSize ≤ wi.sbuf.length := by
      have := hl; rw [List.length_take] at this; omega
    refine ⟨wi.sbuf.take s.utf8ByteSize, wi.sbase ↦ᵣ wi.sbuf.take s.utf8ByteSize, SepProp.emp, hl, hb, ?_, ?_, ?_,
      emp_dup_r8 _⟩
    · rw [hp, hl]; exact wr_prefix_r8 hSW (by omega)
    · have e : (wi.sbase ↦ₛ wi.sbuf) = (wi.sbase ↦ₛ wi.sbuf.take s.utf8ByteSize) ∗
          ((wi.sbase + BitVec.ofNat 64 s.utf8ByteSize) ↦ₛ wi.sbuf.drop s.utf8ByteSize) := by
        conv => lhs; rw [← List.take_append_drop s.utf8ByteSize wi.sbuf]
        rw [pointsToBytes_append, List.length_take, Nat.min_eq_left hn]
      rw [e]
      have := Lends.sepConj (Lends.pointsToBytes wi.sbase (wi.sbuf.take s.utf8ByteSize) (by rw [hl]; omega))
        (Lends.keep ((wi.sbase + BitVec.ofNat 64 s.utf8ByteSize) ↦ₛ wi.sbuf.drop s.utf8ByteSize))
      rw [sepConj_emp] at this
      exact this
    · rw [sepConj_emp, hp]
      all_goals exact entails_refl _

/-- **The ghost value's record part**: the kind's words, the string's place and how `pa_decl` gets it. -/
theorem decl_ghost_r8 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {d : DeclRec}
    (h : PlAt base L wi wi.lr (.decl d)) (h22 : plCode (.decl d) ≠ 22)
    (hsb : wi.sbuf.length = cap) (hc28 : cap ≤ 2 ^ 28) (hrL : RdOK base L.length) (hSW : WrOK wi.sbase cap) :
    ∃ (sb : List (BitVec 8)) (Lent X : SepProp), PaDecl.KindOK wi.lr sb d ∧
      RdOK (PaDecl.strPtr wi.lr d) sb.length ∧ Lends (wi.sbase ↦ₛ wi.sbuf) Lent ∧
      (Lent ∗ X ⊢ (PaDecl.strPtr wi.lr d ↦ᵣ sb)) ∧ ((base ↦ᵣ L) ⊢ X ∗ (base ↦ᵣ L)) := by
  cases d with
  | ax cvF2 u =>
    obtain ⟨h0, -, h6⟩ := h
    exact ⟨[], SepProp.emp, SepProp.emp, ⟨h0, bool_of_w_r8 h6, rfl⟩, RdOK.zero _, Lends.keep _, emp2_r8 _,
      emp_dup_r8 _⟩
  | defn cvF2 v hh s =>
    obtain ⟨h0, -, h6, h7, h8, h10, hstr⟩ := h
    obtain ⟨sb, Lent, X, hl, hb, hrd, hLd, hS, hX⟩ := str_src_r8 hstr hsb hc28 hrL hSW
    refine ⟨sb, Lent, X, ⟨h0, h6, h7.trans (hcode_r8 hh), fun n hn => ?_, h10.trans hl.symm, hb⟩, hrd, hLd, hS, hX⟩
    subst hn; exact h8
  | thm cvF2 v =>
    obtain ⟨h0, -, h6⟩ := h
    exact ⟨[], SepProp.emp, SepProp.emp, ⟨h0, h6, rfl⟩, RdOK.zero _, Lends.keep _, emp2_r8 _, emp_dup_r8 _⟩
  | opaq cvF2 v u =>
    obtain ⟨h0, -, h6, h7⟩ := h
    exact ⟨[], SepProp.emp, SepProp.emp, ⟨h0, h6, bool_of_w_r8 h7, rfl⟩, RdOK.zero _, Lends.keep _, emp2_r8 _,
      emp_dup_r8 _⟩
  | quot cvF2 k =>
    obtain ⟨h0, -, h7, hstr⟩ := h
    obtain ⟨sb, Lent, X, hl, hb, hrd, hLd, hS, hX⟩ := str_src_r8 hstr hsb hc28 hrL hSW
    exact ⟨sb, Lent, X, ⟨h0, h7.trans hl.symm, hb⟩, hrd, hLd, hS, hX⟩
  | ind ts cs rs => exact absurd rfl h22

omit [XHost] in
theorem map_toNat_r8 {xs : List Nat} (h : ∀ v ∈ xs, v < 2 ^ 64) : (xs.map (BitVec.ofNat 64)).map BitVec.toNat = xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, ih (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (h v (by simp))

omit [XHost] in
/-- A word list split around the window `[o, o + n)` (`pointsToBytesRO_window`'s form for words). -/
theorem words_window_r8 (a : BitVec 64) (W : List (BitVec 64)) (o n : Nat) (h : o + n ≤ W.length) :
    (a ↦₆₄* W) = ((a + BitVec.ofNat 64 (8 * o)) ↦₆₄* ((W.drop o).take n)) ∗
      ((a ↦₆₄* W.take o) ∗ ((a + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * n)) ↦₆₄* W.drop (o + n))) := by
  have e1 : W = W.take o ++ ((W.drop o).take n ++ W.drop (o + n)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [e1]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append]
  have l12 : (W.take o).length = o := by rw [List.length_take]; omega
  have l2 : ((W.drop o).take n).length = n := by rw [List.length_take, List.length_drop]; omega
  rw [l12, l2, sepConj_left_comm]

/-- A contract at one ghost value. -/
def fixC_r8 {α : Type} (c : Contract α) (x0 : α) : Contract Unit where
  pre _ t := c.pre x0 t
  args _ t := c.args x0 t
  post _ t s := c.post x0 t s
  res _ t s := c.res x0 t s
  ends _ t a s := c.ends x0 t a s
  acc _ t := c.acc x0 t

theorem fixC_meets_r8 {α : Type} {c : Contract α} {d : Nat} {e : Int64} (h : c.Meets d e) (x0 : α) :
    (fixC_r8 c x0).Meets d e :=
  fun _ R ra t hcall hargs hacc hstk => h x0 R ra t hcall hargs hacc hstk

/-- `pa_decl`'s cells but the string. -/
def declQ_r8 (x : PaDecl.Args) (t : MachineData) : SepProp :=
  IdCells t.regs.r14.toBitVec x.m ∗ Decl.DeclCells t.regs.r14.toBitVec x.d ∗
    (t.regs.rdi.toBitVec ↦₆₄* x.lw) ∗ (PaDecl.wd x.lw 3 ↦₆₄* x.lps)

/-- `pa_decl`'s post but the string. -/
def declQ'_r8 (x : PaDecl.Args) (t : MachineData) : SepProp :=
  ∃∗ d' : Decl.DeclImg, ⌜PaDecl.DeclStep x d'⌝ ∗ (IdCells t.regs.r14.toBitVec x.m ∗
    Decl.DeclCells t.regs.r14.toBitVec d' ∗ (t.regs.rdi.toBitVec ↦₆₄* x.lw) ∗ (PaDecl.wd x.lw 3 ↦₆₄* x.lps))

/-- `pa_decl` at the ghost value `x0`, `Own` lent, `X` passed besides. -/
def declL_r8 (Own X : SepProp) (x0 : PaDecl.Args) : Contract Unit :=
  lendC (fixC_r8 PaDecl.declC x0) (fun _ _ => Own) (fun _ t => X ∗ declQ_r8 x0 t) (fun _ t _ => declQ'_r8 x0 t)

omit [XHost] in
theorem noro_w32_r8 (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem noro_declQ'_r8 (x : PaDecl.Args) (t : MachineData) : SepProp.NoRO (declQ'_r8 x t) := by
  unfold declQ'_r8
  refine SepProp.NoRO.sepExists fun d' => SepProp.NoRO.sepConj (SepProp.NoRO.pure _) ?_
  refine .sepConj ?_ (.sepConj (declCells_noRO _ _) (.sepConj (.pointsToWords64 _ _) (.pointsToWords64 _ _)))
  simp only [IdCells]
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact noro_w32_r8 _ _ | apply SepProp.NoRO.sepConj)

omit [XHost] in
theorem post_last_r8 {φ : Prop} {A B C D S : SepProp} :
    ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ S) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D)) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  have h1 : A ∗ B ∗ C ∗ D ∗ S ⊢ (A ∗ B ∗ C ∗ D) ∗ anyHeap := by
    simp only [sepConj_assoc]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (entails_anyHeap _))))
  exact entails_trans h1 (sepConj_mono_left (pure_intro hφ))

omit [XHost] in
theorem pre_str_r8 {Lent X S A B C D : SepProp} (hS : Lent ∗ X ⊢ S) :
    Lent ∗ (X ∗ (A ∗ B ∗ C ∗ D)) ⊢ A ∗ B ∗ C ∗ D ∗ S := by
  rw [← sepConj_assoc]
  refine entails_trans (sepConj_mono_left hS) ?_
  rw [sepConj_comm S (A ∗ B ∗ C ∗ D)]
  simp only [sepConj_assoc]
  all_goals exact entails_refl _

theorem declL_meets_r8 {dc : Nat} (hdecl : PaDecl.declC.Meets dc (Kraken.Labels.label! "pa_decl"))
    (Own Lent X : SepProp) (x0 : PaDecl.Args) (hL : Lends Own Lent)
    (hS : Lent ∗ X ⊢ (PaDecl.strPtr x0.lw x0.r ↦ᵣ x0.sb)) :
    (declL_r8 Own X x0).Meets dc (Kraken.Labels.label! "pa_decl") :=
  meets_lend (fixC_meets_r8 hdecl x0) (fun _ _ => Own) (fun _ _ => Lent) (fun _ t => X ∗ declQ_r8 x0 t)
    (fun _ t _ => declQ'_r8 x0 t) (fun _ _ => hL)
    (fun _ t => by simp only [fixC_r8, PaDecl.declC, declQ_r8]; exact pre_str_r8 hS)
    (fun _ t s => by
      simp only [fixC_r8, PaDecl.declC, declQ'_r8]
      exact Lend.post_sepExists fun _ => post_last_r8)
    (fun _ t _ => noro_declQ'_r8 x0 t)

omit [XHost] in
theorem sat_open1_r8 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

omit [XHost] in
theorem sat_openO_r8 {α : Type} {A B O F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((O ∗ (∃∗ a, ⌜φ a⌝ ∗ C a)) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ ((O ∗ C a) ∗ F) := by
  rw [sepConj_sepExists] at hm
  simp only [sepConj_pure_left_comm] at hm
  exact sat_open1_r8 hm

/-- `pa_decl`'s post opened under a WP judgement (the lent part `O` first). -/
theorem wpS_openO_r8 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B O F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((O ∗ C a) ∗ F)))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((O ∗ (∃∗ a, ⌜φ a⌝ ∗ C a)) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_openO_r8 hm; h a hφ m hm'

/-- A read-only part `X` held twice in the memory of a WP goal. -/
theorem wpS_ins_r8 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M P F X : SepProp} (hM : M ⊢ P ∗ F) (hF : P ∗ F ⊢ M) (hP : P ⊢ X ∗ P)
    (h : X86WP.wpS p Q E s (Satisfies (X ∗ M))) : X86WP.wpS p Q E s (Satisfies M) :=
  fun m hm => h m (Satisfies.mono (entails_trans hM (entails_trans (sepConj_mono_left hP)
    (by rw [sepConj_assoc]; exact sepConj_mono_right hF))) hm)

omit [XHost] in
/-- The frame's grant of `dc + 80` bytes below the entry `rsp` `r + 72`, as the cuts hold it. -/
theorem grant_frame_r8 (r : BitVec 64) (dc : Nat) (hd : dc + 80 < 2 ^ 64) :
    memRegion (r + 72#64 - BitVec.ofNat 64 (dc + 80)) (dc + 80) =
      memRegion (r + 64#64) 8 ∗ (memRegion (r + 56#64) 8 ∗ (memRegion (r + 48#64) 8 ∗ (memRegion (r + 40#64) 8 ∗
        (memRegion (r + 32#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 16#64) 8 ∗ (memRegion r 16 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc)))))))) := by
  rw [region_top_split (n := 8) (by omega) hd, show dc + 80 - 8 = dc + 72 by omega,
    show r + 72#64 - BitVec.ofNat 64 8 = r + 64#64 by bv_omega,
    region_top_split (r := r + 64#64) (n := 8) (by omega) (by omega), show dc + 72 - 8 = dc + 64 by omega,
    show r + 64#64 - BitVec.ofNat 64 8 = r + 56#64 by bv_omega,
    region_top_split (r := r + 56#64) (n := 8) (by omega) (by omega), show dc + 64 - 8 = dc + 56 by omega,
    show r + 56#64 - BitVec.ofNat 64 8 = r + 48#64 by bv_omega,
    region_top_split (r := r + 48#64) (n := 8) (by omega) (by omega), show dc + 56 - 8 = dc + 48 by omega,
    show r + 48#64 - BitVec.ofNat 64 8 = r + 40#64 by bv_omega,
    region_top_split (r := r + 40#64) (n := 8) (by omega) (by omega), show dc + 48 - 8 = dc + 40 by omega,
    show r + 40#64 - BitVec.ofNat 64 8 = r + 32#64 by bv_omega,
    region_top_split (r := r + 32#64) (n := 8) (by omega) (by omega), show dc + 40 - 8 = dc + 32 by omega,
    show r + 32#64 - BitVec.ofNat 64 8 = r + 24#64 by bv_omega,
    region_top_split (r := r + 24#64) (n := 8) (by omega) (by omega), show dc + 32 - 8 = dc + 24 by omega,
    show r + 24#64 - BitVec.ofNat 64 8 = r + 16#64 by bv_omega,
    region_top_split (r := r + 16#64) (n := 16) (by omega) (by omega), show dc + 24 - 16 = dc + 8 by omega,
    show r + 16#64 - BitVec.ofNat 64 16 = r by bv_omega,
    region_top_split (r := r) (n := 8) (by omega) (by omega), show dc + 8 - 8 = dc by omega]

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
