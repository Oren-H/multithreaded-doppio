import ConLecheX86.Hand.Prove.F1.PgTmplIeDefsB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR3BaseB
import ConLecheX86.F2.Prove.F1.Gap.Pg.CallId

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
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_app win_sub)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- `wiT_tie` of the reader's cells, the maps' image as it is. -/
abbrev wiT_tie (wi : GImg) (lr : List (BitVec 64)) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.wiT_tie wi.toLImg lr, wi.ids⟩

omit [XHost] in
/-- `skipWs` of a list whose head is not white space. -/
theorem skip_cons_tie {l r : List UInt8} {b : UInt8} (he : l = b :: r) (hb : ConLeche.Json.isWs b = false) :
    skipWs l = l := by
  subst he
  simp [ConLeche.Json.skipWs, List.dropWhile_cons, hb]

/-- **A key at its quote `c`** (the window `"k":`, no white space) and the value's first byte not white space:
what `lmem_key_pj` and `omem_key_pj` ask of the bytes. -/
theorem key_facts_tie {L : List (BitVec 8)} {c : Nat} {kb : List UInt8} {k : String}
    (w : Win (bytesU L) c (0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c) :
    parseStringRest (line (L.drop (c + 1))) = some (k, line (L.drop (c + kb.length + 2))) ∧
      L[c]? = some 0x22#8 ∧
      skipWs (line (L.drop (c + kb.length + 2))) = line (L.drop (c + kb.length + 2)) ∧
      L[c + kb.length + 2]? = some 0x3A#8 ∧ 0x0A#8 ∉ L.take (c + kb.length + 3) := by
  have h10' := kw10_tie h10
  have hlen := kw_len_tie kb
  have l1 := line_at_tie w h10' hlen (i := 1) (by omega) rfl (m := c + kb.length + 3) (by omega)
  have l2 := line_at_tie w h10' hlen (i := kb.length + 2) (by omega) (j := c + kb.length + 2) (by omega)
    (m := c + kb.length + 3) (by omega)
  rw [kw_drop1_tie] at l1
  rw [kw_drop2_tie] at l2
  refine ⟨?_, win_at_tie w 0 (by omega) rfl, skip_cons_tie (b := 0x3A) (by rw [l2]; rfl) (by decide),
    win_at_tie w (kb.length + 2) (by omega) (by rw [kw_get2_tie]; rfl), nolf_at_tie w h10' hno (by omega)⟩
  rw [l1, l2]
  simpa using hks (0x3A :: line (L.drop (c + kb.length + 3)))

/-- **A key at its quote `c`**: the key's member (line level). -/
theorem lmem_win_tie {L : List (BitVec 8)} {kvs : List (String × Json)} {c : Nat} {kb : List UInt8} {k : String}
    (hk : LCont L kvs c) (w : Win (bytesU L) c (0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop (c + kb.length + 3))) = line (L.drop (c + kb.length + 3)))
    (hlt : c + kb.length + 3 < L.length) :
    LMem L kvs k (c + kb.length + 3) ∧ 0x0A#8 ∉ L.take (c + kb.length + 3) := by
  obtain ⟨hs, hq, h1, hcol, hno'⟩ := key_facts_tie w h10 hks hno
  exact ⟨(lmem_key_pj hk hs hq h1 hcol hv hlt hno' ⟨by omega, by omega, by omega⟩).1, hno'⟩

/-- **A key at its quote `c`** (the payload object, its `{` at `c1`). -/
theorem omem_win_tie {L : List (BitVec 8)} {c1 : Nat} {okvs : List (String × Json)} {c : Nat} {kb : List UInt8}
    {k : String}
    (hk : OCont L c1 okvs c) (w : Win (bytesU L) c (0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop (c + kb.length + 3))) = line (L.drop (c + kb.length + 3)))
    (hlt : c + kb.length + 3 < L.length) :
    OMem L c1 okvs k (c + kb.length + 3) ∧ 0x0A#8 ∉ L.take (c + kb.length + 3) := by
  obtain ⟨hs, hq, h1, hcol, hno'⟩ := key_facts_tie w h10 hks hno
  exact ⟨(omem_key_pj hk hs hq h1 hcol hv hlt hno' ⟨by omega, by omega, by omega⟩).1, hno'⟩

/-- The separator `,` at `c` and the next key's quote after it: the bytes `comma` lemmas ask. -/
theorem comma_facts_tie {L : List (BitVec 8)} {c : Nat} {d : List UInt8} (w : Win (bytesU L) c (0x2C :: 0x22 :: d))
    (h10 : 10 ∉ d) (hno : 0x0A#8 ∉ L.take c) :
    skipWs (line (L.drop c)) = line (L.drop c) ∧ L[c]? = some 0x2C#8 ∧
      skipWs (line (L.drop (c + 1))) = line (L.drop (c + 1)) ∧ c + 1 < L.length ∧ 0x0A#8 ∉ L.take (c + 1) := by
  have h10' : 10 ∉ 0x2C :: 0x22 :: d := by simp only [List.mem_cons, not_or]; exact ⟨by decide, by decide, h10⟩
  have l0 := line_win_tie w h10'
  have l1 := line_at_tie w h10' (n := d.length + 2) (by simp) (i := 1) (by omega) rfl rfl
  have hb : L[c]? = some 0x2C#8 := win_at_tie w 0 (by omega) rfl
  have hlen := win_len_tie w (by simp)
  simp only [List.length_cons] at hlen
  refine ⟨skip_cons_tie (b := 0x2C) (by rw [l0]; rfl) (by decide), hb,
    skip_cons_tie (b := 0x22) (by rw [l1]; rfl) (by decide), by omega, nolf_succ_pj hno hb (by decide)⟩

/-- **A key after a member's value at `c`**: the window `,"k":` (no white space): the key's member (line level). -/
theorem lmem_comma_tie {L : List (BitVec 8)} {kvs : List (String × Json)} {c : Nat} {kb : List UInt8} {k : String}
    (hk : LContA L kvs c) (w : Win (bytesU L) c (0x2C :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop (c + 1 + kb.length + 3))) = line (L.drop (c + 1 + kb.length + 3)))
    (hlt : c + 1 + kb.length + 3 < L.length) :
    LMem L kvs k (c + 1 + kb.length + 3) ∧ 0x0A#8 ∉ L.take (c + 1 + kb.length + 3) := by
  obtain ⟨h0, hb, h1, hc1, hno1⟩ := comma_facts_tie w (by simpa using kw10_tie h10) hno
  exact lmem_win_tie (lconta_comma_pj hk h0 hb h1 hc1 hno1) (win_tail_tie w) h10 hks hno1 hv hlt

/-- **A key after a member's value at `c`** (the payload object): the window `,"k":`. -/
theorem omem_comma_tie {L : List (BitVec 8)} {c1 : Nat} {okvs : List (String × Json)} {c : Nat} {kb : List UInt8}
    {k : String}
    (hk : OContA L c1 okvs c) (w : Win (bytesU L) c (0x2C :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c)
    (hv : skipWs (line (L.drop (c + 1 + kb.length + 3))) = line (L.drop (c + 1 + kb.length + 3)))
    (hlt : c + 1 + kb.length + 3 < L.length) :
    OMem L c1 okvs k (c + 1 + kb.length + 3) ∧ 0x0A#8 ∉ L.take (c + 1 + kb.length + 3) := by
  obtain ⟨h0, hb, h1, hc1, hno1⟩ := comma_facts_tie w (by simpa using kw10_tie h10) hno
  exact omem_win_tie (oconta_comma_pj hk h0 hb h1 hc1 hno1) (win_tail_tie w) h10 hks hno1 hv hlt

/-- **The payload object's `{` at `c1` and its first key**: the window `{"k":`. -/
theorem omem_open_tie {L : List (BitVec 8)} {c1 : Nat} {kb : List UInt8} {k : String}
    (w : Win (bytesU L) c1 (0x7B :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r)) (hno : 0x0A#8 ∉ L.take c1)
    (hv : skipWs (line (L.drop (c1 + 1 + kb.length + 3))) = line (L.drop (c1 + 1 + kb.length + 3)))
    (hlt : c1 + 1 + kb.length + 3 < L.length) :
    OMem L c1 [] k (c1 + 1 + kb.length + 3) ∧ 0x0A#8 ∉ L.take (c1 + 1 + kb.length + 3) := by
  have w1 := win_tail_tie w
  have l1 := line_win_tie w1 (kw10_tie h10)
  have hb : L[c1]? = some 0x7B#8 := win_at_tie w 0 (by omega) rfl
  have hno1 : 0x0A#8 ∉ L.take (c1 + 1) := nolf_succ_pj hno hb (by decide)
  exact omem_win_tie (ocont_open_pj hb (skip_cons_tie (b := 0x22) (by rw [l1]; rfl) (by decide))) w1 h10 hks hno1
    hv hlt

/-- **The line's `{` at 0 and its first key**: the window `{"k":`. -/
theorem lmem_open_tie {L : List (BitVec 8)} {kb : List UInt8} {k : String}
    (w : Win (bytesU L) 0 (0x7B :: 0x22 :: kb ++ [0x22, 0x3A])) (h10 : 10 ∉ kb)
    (hks : ∀ r, parseStringRest (kb ++ 0x22 :: r) = some (k, r))
    (hv : skipWs (line (L.drop (0 + 1 + kb.length + 3))) = line (L.drop (0 + 1 + kb.length + 3)))
    (hlt : 0 + 1 + kb.length + 3 < L.length) :
    LMem L [] k (0 + 1 + kb.length + 3) ∧ 0x0A#8 ∉ L.take (0 + 1 + kb.length + 3) := by
  have w1 := win_tail_tie w
  have l0 := line_win_tie w (by simpa using kw10_tie h10)
  have l1 := line_win_tie w1 (kw10_tie h10)
  have hb : L[0]? = some 0x7B#8 := win_at_tie w 0 rfl rfl
  have hno1 : 0x0A#8 ∉ L.take (0 + 1) := nolf_succ_pj (by simp) hb (by decide)
  have h0 : skipWs (line L) = line (L.drop 0) := by
    rw [List.drop_zero]
    exact skip_cons_tie (b := 0x7B) (by rw [← List.drop_zero (l := L), l0]; rfl) (by decide)
  exact lmem_win_tie (lcont_open_pj h0 hb (skip_cons_tie (b := 0x22) (by rw [l1]; rfl) (by decide)) (by omega) hno1)
    w1 h10 hks hno1 hv hlt

/-- **The payload object's `}` at `c` and the line's `}` after it** (the window `}}`): the line member whose value
is the object stands after the object. -/
theorem lconta_close2_tie {L : List (BitVec 8)} {kvs : List (String × Json)} {k : String} {c1 : Nat}
    {okvs : List (String × Json)} {c : Nat}
    (hlm : LMem L kvs k c1) (hk : OContA L c1 okvs c) (w : Win (bytesU L) c [0x7D, 0x7D]) (hno : 0x0A#8 ∉ L.take c)
    (hc1 : c1 ≤ c) :
    LContA L (kvs ++ [(k, .obj okvs)]) (c + 1) ∧ 0x0A#8 ∉ L.take (c + 1) ∧ c + 1 < L.length ∧
      skipWs (line (L.drop (c + 1))) = line (L.drop (c + 1)) := by
  have l0 := line_win_tie w (by decide)
  have l1 := line_at_tie w (by decide) (n := 2) rfl (i := 1) (by decide) rfl rfl
  have hb : L[c]? = some 0x7D#8 := win_at_tie w 0 (by omega) rfl
  have hno1 : 0x0A#8 ∉ L.take (c + 1) := nolf_succ_pj hno hb (by decide)
  have hlen := win_len_tie w (by simp)
  simp only [List.length_cons, List.length_nil] at hlen
  have hpv := oconta_close_pj hk (skip_cons_tie (b := 0x7D) (by rw [l0]; rfl) (by decide)) hb hno1
  exact ⟨hlm _ _ (by omega) (by omega) hno1 hpv, hno1, by omega,
    skip_cons_tie (b := 0x7D) (by rw [l1]; rfl) (by decide)⟩

/-- The facts of the cut `tie` that hold all through its region (the frame, the image facts of `wiZ wi`, `first`
false, rbx at the line, r12 = 0, rbp = LREC). -/
def HC_tie (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (wi : GImg) (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ ZImg V cap pre x t (wiZ wi) ∧ x.fl = 0 ∧ s.regs.rbx.toBitVec = x.base ∧
    s.regs.r12.toBitVec = 0#64 ∧ s.regs.rbp.toBitVec = s.regs.r14.toBitVec + 1280#64

theorem hc_mv_tie {dc : Nat} {x : RArgs V cap pre} {t : MachineData} {wi : GImg} {s s' : MachineData}
    (h : HC_tie dc x t wi s) (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12 = s.regs.r12) (hdf : s'.df = false) : HC_tie dc x t wi s' := by
  obtain ⟨⟨hsp0, hal, h140, h150, -, hkept, hLA, hrL, hstk, hdc⟩, hz, hf, hbx0, h120, hbp0⟩ := h
  refine ⟨⟨by rw [hsp]; exact hsp0, by rw [hsp]; exact hal, h14.trans h140, h15.trans h150, hdf, hkept, hLA, hrL,
    hstk, hdc⟩, hz, hf, by rw [hbx]; exact hbx0, by rw [h12]; exact h120, by rw [hbp, h14]; exact hbp0⟩

/-- The image facts of `wiZ wi` with any LREC of 12 words. -/
theorem zimg_tie {x : RArgs V cap pre} {t : MachineData} {wi : GImg} {lr : List (BitVec 64)}
    (h : ZImg V cap pre x t (wiZ wi)) (hl : lr.length = 12) : ZImg V cap pre x t (wiT_tie wi lr) :=
  ⟨pok_lr_r3 h.1 hl, pacc_lr_r3 h.2.1, h.2.2⟩

/-- At a mismatch after the first LREC write: what the cut `rz` asks of the registers. -/
theorem rz_pre_tie {dc : Nat} {x : RArgs V cap pre} {t : MachineData} {wi : GImg} {s s' : MachineData}
    (h : HC_tie dc x t wi s) (lr : List (BitVec 64)) (hl : lr.length = 12) (hsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx)
    (h12 : s'.regs.r12 = s.regs.r12) (hdf : s'.df = false) :
    FRegs V cap pre dc x t s' ∧ ZImg V cap pre x t (wiT_tie wi lr) ∧ x.fl = 0 ∧
      s'.regs.rbx.toBitVec = x.base ∧ s'.regs.r12.toBitVec = 0#64 := by
  have h' := hc_mv_tie (s' := { s' with regs := { s'.regs with rbp := s.regs.rbp } }) h hsp h14 h15 hbx rfl h12 hdf
  exact ⟨h'.1, zimg_tie h.2.1 hl, h.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩

/-- The region's goal from a point of the block `hTIe`: the rest `p` of the block, from the state `s` with the
memory `M`, reaches the head's end `T` or a cut below the measure of `tie`. -/
def G_tie (k : Nat) (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (T : MachineState → Prop) (p : Program) (s : MachineData) (M : SepProp) : Prop :=
  wpS p (fun s' => Runs (Host.addrOf (k + hEntryG.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + hTInG.length +
      hTNumG.length + hTConstG.length +
      hTThmG.length + hTDefG.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHs.length + ConLecheX86.Hand.Prove.F1.PgTmplCode.hTDefHr.length + hTDefLpG.length + hTIeG.length)) s'
      ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    (fun a s' => Runs a s' ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    s (Satisfies M)

omit [XHost] in
/-- The byte a `cmpb $n` / `jb` passed (`n ≥ 33`): the line from it starts with no white space. -/
theorem byte_ws_tie {L : List (BitVec 8)} {o n : Nat} (hlt : o < L.length) (hn : 33 ≤ n) (hn8 : n < 256)
    (hc : BitVec.ult (wordOfBytes .W8 (List.take 1 (List.drop o L))) (BitVec.ofNat 8 n) = false) :
    skipWs (line (L.drop o)) = line (L.drop o) := by
  rw [ConLecheX86.Prove.F1.take1_of_lt hlt, wob8_r3] at hc
  have hge : n ≤ L[o].toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, Width.bits] at hc; omega
  have hne : L[o] ≠ 0x0A#8 := fun e => by rw [e] at hge; simp at hge; omega
  rw [line_cons_pj (List.getElem?_eq_getElem hlt) hne]
  exact skip_cons_tie rfl (isws_ge_tie (by omega))

/-! ## The words as places -/

/-- The word `w` is the place of the line's own number `n`, or lies at or above the maps' length. -/
def OwnW (wi : GImg) (κ n : Nat) (w : BitVec 64) : Prop :=
  ConLecheX86.Model.Renum.Own (farAt wi.ids.fs κ) n w.toNat ∨ wi.ids.cap ≤ w.toNat

/-- The word `w` is a place that stands for the operand `n`. -/
def StW (wi : GImg) (κ n : Nat) (w : BitVec 64) : Prop :=
  ConLecheX86.Model.Renum.Stands (renAt wi.ids.m κ) (renAt wi.ids.r κ) n w.toNat

/-- The rest of the block `hTIeG` after its call 1. -/
def rest1_tie : Program := ⸨prog|
  movq %rax, 8(%rbp)
  movabsq $4188986969628090924, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  movabsq $4189044075680375419, %rcx
  cmpq %rcx, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 16(%rdx)
  jb pg_line__rezero
  leaq 16(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 40(%rbp)
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  movl $1, %esi
  callq ps_id
  movq %rax, 16(%rbp)
  movabsq $8098989930374373932, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpw $14882, 8(%rdx)
  jne pg_line__rezero
  cmpb $33, 10(%rdx)
  jb pg_line__rezero
  leaq 10(%rdx), %rdi
  callq pi_bool
  movq %rax, 48(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-- The rest of the block `hTIeG` after its call 2. -/
def rest2_tie : Program := ⸨prog|
  movq %rax, 40(%rbp)
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  movl $1, %esi
  callq ps_id
  movq %rax, 16(%rbp)
  movabsq $8098989930374373932, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpw $14882, 8(%rdx)
  jne pg_line__rezero
  cmpb $33, 10(%rdx)
  jb pg_line__rezero
  leaq 10(%rdx), %rdi
  callq pi_bool
  movq %rax, 48(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-- The rest of the block `hTIeG` after its call 3. -/
def rest3_tie : Program := ⸨prog|
  movq %rax, 16(%rbp)
  movabsq $8098989930374373932, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpw $14882, 8(%rdx)
  jne pg_line__rezero
  cmpb $33, 10(%rdx)
  jb pg_line__rezero
  leaq 10(%rdx), %rdi
  callq pi_bool
  movq %rax, 48(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-- The rest of the block `hTIeG` after its call 4. -/
def rest4_tie : Program := ⸨prog|
  movq %rax, 48(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $48, 8(%rdx)
  jb pg_line__rezero
  leaq 8(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-- The rest of the block `hTIeG` after its call 5. -/
def rest5_tie : Program := ⸨prog|
  movq %rax, 24(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero
  cmpb $58, 8(%rdx)
  jne pg_line__rezero
  cmpb $48, 9(%rdx)
  jb pg_line__rezero
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 32(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero
  leaq 1(%rdx), %rbx
  movq $13, 0(%rbp)
  orl $3, %r12d
  jmp pg_line__end⸩

/-- **The statement of part 1** (`p1_tie`): from the state `s` after the first `ps_id` returned `I` (the line `{"ie":I` read, `rdx` after it); LREC as `pg_line__zero` left it, the rest of the block `hTIe`
(`rest1_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P1_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt code k) (room : Room) (dc : Nat)
    (_hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I a1 : Nat},
    LContA x.L [("ie", .num (I : Int))] a1 → 0x0A#8 ∉ x.L.take a1 →
    OwnW wi 3 I s.regs.rax.toBitVec → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a1 →
    G_tie k room dc x R ra t T rest1_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiZ wi)) w16 w24 s.regs.rsp.toBitVec)

/-- **The statement of part 2** (`p2_tie`): from the state `s` after `ps_id` returned `B` (the letE object `{` at `c1`, its member `body` read); LREC word 1 = `I`, the rest of the block `hTIe`
(`rest2_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P2_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt code k) (room : Room) (dc : Nat)
    (_hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I B c1 a : Nat} {w1 : BitVec 64},
    OwnW wi 3 I w1 → LMem x.L [("ie", .num (I : Int))] "letE" c1 →
    OContA x.L c1 [("body", .num (B : Int))] a → c1 ≤ a → 0x0A#8 ∉ x.L.take a →
    StW wi 3 B s.regs.rax.toBitVec → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a →
    G_tie k room dc x R ra t T rest2_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiT_tie wi (lrT_tie 0#64 w1 0#64 0#64 0#64 0#64 0#64))) w16 w24 s.regs.rsp.toBitVec)

/-- **The statement of part 3** (`p3_tie`): from the state `s` after `ps_id` returned `N` (members `body`, `name` read); LREC words 1, 5 = `I`, `B`, the rest of the block `hTIe`
(`rest3_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P3_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt code k) (room : Room) (dc : Nat)
    (_hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I B N c1 a : Nat} {w1 w5 : BitVec 64},
    OwnW wi 3 I w1 → StW wi 3 B w5 → LMem x.L [("ie", .num (I : Int))] "letE" c1 →
    OContA x.L c1 [("body", .num (B : Int)), ("name", .num (N : Int))] a → c1 ≤ a → 0x0A#8 ∉ x.L.take a →
    StW wi 1 N s.regs.rax.toBitVec → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a →
    G_tie k room dc x R ra t T rest3_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiT_tie wi (lrT_tie 0#64 w1 0#64 0#64 0#64 w5 0#64))) w16 w24 s.regs.rsp.toBitVec)

/-- **The statement of part 4** (`p4_tie`): from the state `s` after `pi_bool` returned `D` (members up to `nondep` read); LREC words 1, 2, 5 = `I`, `N`, `B`, the rest of the block `hTIe`
(`rest4_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P4_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt code k) (room : Room) (dc : Nat)
    (_hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I B N c1 a : Nat} {D : Bool} {w1 w2 w5 : BitVec 64},
    OwnW wi 3 I w1 → StW wi 1 N w2 → StW wi 3 B w5 → LMem x.L [("ie", .num (I : Int))] "letE" c1 →
    OContA x.L c1 [("body", .num (B : Int)), ("name", .num (N : Int)), ("nondep", .bool D)] a → c1 ≤ a → 0x0A#8 ∉ x.L.take a →
    s.regs.rax.toBitVec.toNat = D.toNat → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a →
    G_tie k room dc x R ra t T rest4_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiT_tie wi (lrT_tie 0#64 w1 w2 0#64 0#64 w5 0#64))) w16 w24 s.regs.rsp.toBitVec)

/-- **The statement of part 5** (`p5_tie`): from the state `s` after `ps_id` returned `Ty` (members up to `type` read); LREC words 1, 2, 5, 6 = `I`, `N`, `B`, `D`, the rest of the block `hTIe`
(`rest5_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P5_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt code k) (room : Room) (dc : Nat)
    (_hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I B N Ty c1 a : Nat} {D : Bool} {w1 w2 w5 w6 : BitVec 64},
    OwnW wi 3 I w1 → StW wi 1 N w2 → StW wi 3 B w5 → w6.toNat = D.toNat →
    LMem x.L [("ie", .num (I : Int))] "letE" c1 →
    OContA x.L c1 [("body", .num (B : Int)), ("name", .num (N : Int)), ("nondep", .bool D), ("type", .num (Ty : Int))] a → c1 ≤ a → 0x0A#8 ∉ x.L.take a →
    StW wi 3 Ty s.regs.rax.toBitVec → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a →
    G_tie k room dc x R ra t T rest5_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiT_tie wi (lrT_tie 0#64 w1 w2 0#64 0#64 w5 w6))) w16 w24 s.regs.rsp.toBitVec)

/-- **The statement of part 6** (`p6_tie`): from the state `s` after the last `ps_id` returned `Vv` (all five members read, `rdx` at the closing `}}`); LREC words 1, 2, 3, 5, 6 = `I`, `N`, `Ty`, `B`, `D`, the rest of the block `hTIe`
(`rest6_tie`) reaches the head's end or a cut below `tie`'s measure. -/
def P6_tie : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt code k) (room : Room) (dc : Nat)
    (_hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (_hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {I B N Ty Vv c1 a : Nat} {D : Bool} {w1 w2 w3 w5 w6 : BitVec 64},
    OwnW wi 3 I w1 → StW wi 1 N w2 → StW wi 3 Ty w3 → StW wi 3 B w5 → w6.toNat = D.toNat →
    LMem x.L [("ie", .num (I : Int))] "letE" c1 →
    OContA x.L c1 [("body", .num (B : Int)), ("name", .num (N : Int)), ("nondep", .bool D), ("type", .num (Ty : Int)),
        ("value", .num (Vv : Int))] a → c1 ≤ a → 0x0A#8 ∉ x.L.take a →
    StW wi 3 Vv s.regs.rax.toBitVec → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a →
    G_tie k room dc x R ra t T rest6_tie s (FMem V cap pre dc x R ra t (qw V cap pre x (wiT_tie wi (lrT_tie 0#64 w1 w2 w3 0#64 w5 w6))) w16 w24 s.regs.rsp.toBitVec)

end ConLecheX86.F2.Prove.F1.Gap.PgL
