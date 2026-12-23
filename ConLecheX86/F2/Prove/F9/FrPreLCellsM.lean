import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.FrPreLCellsM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F1.PgView (LImg LCells LCells_def LAcc)
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F0.Layout (at' cellsAt at'_add)
open ConLecheX86.Prove.F9.ClCheck (zbytes zb_region BootOK Wof)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf mapOf_is)
open ConLecheX86.Prove.F9.FrPreLCells (lrecWords zb_words lrec_words cellsAt_append' toNat_at addz rd_of_wr)

namespace ConLecheX86.F2.Prove.F9.FrPreLCellsM

/-! ## The map's numbers -/

/-- XSTK ends below the map's end. -/
theorem c_xstk {M : LMap} {L : Nat} (hM : M.Is L) : M.xstk + M.cXstk < M.endB := by
  have hE := hM.small_le_endB
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ConLecheX86.Prove.F9.FrPreLCells.c_xstk
  · have h : W_XSTK_SM + C_XSTK_SM < W_SMALL_MIN := by decide
    exact Nat.lt_of_lt_of_le h hE

/-- ORD ends below the map's end. -/
theorem c_ord {M : LMap} {L : Nat} (hM : M.Is L) : M.ord + M.cOrd < M.endB := by
  have hE := hM.small_le_endB
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ConLecheX86.Prove.F9.FrPreLCells.c_ord
  · have h : W_ORD_SM + C_ORD_SM < W_SMALL_MIN := by decide
    exact Nat.lt_of_lt_of_le h hE

/-- INDBUF starts below the map's end. -/
theorem c_ind {M : LMap} {L : Nat} (hM : M.Is L) : M.indbuf < M.endB := by
  have hE := hM.small_le_endB
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ConLecheX86.Prove.F9.FrPreLCells.c_ind
  · have h : W_INDBUF_SM < W_SMALL_MIN := by decide
    exact Nat.lt_of_lt_of_le h hE

/-- INDBUF is not at offset 0. -/
theorem c_ind0 {M : LMap} {L : Nat} (hM : M.Is L) : 0 < M.indbuf := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ConLecheX86.Prove.F9.FrPreLCells.c_ind0
  · show 0 < W_INDBUF_SM
    decide

/-- `2 ^ 28` bytes from STRBUF lie below the map's end (`PgView.LAcc` asks that span in both maps). -/
theorem c_str28 {M : LMap} {L : Nat} (hM : M.Is L) : M.strbuf + 2 ^ 28 ≤ M.endB := by
  have hE := hM.small_le_endB
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · show W_STRBUF + 2 ^ 28 ≤ W_END
    decide
  · have h : W_STRBUF_SM + 2 ^ 28 ≤ W_SMALL_MIN := by decide
    exact Nat.le_trans h hE

/-- A reader area's size is whole words. -/
theorem pbuf8 {M : LMap} {L : Nat} (hM : M.Is L) : 8 * (M.cPbuf / 8) = M.cPbuf := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · show 8 * (C_PBUF / 8) = C_PBUF
    decide
  · show 8 * (C_PBUF_SM / 8) = C_PBUF_SM
    decide

/-- ORD's size is whole words. -/
theorem ord8 {M : LMap} {L : Nat} (hM : M.Is L) : 8 * (M.cOrd / 8) = M.cOrd := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · show 8 * (C_ORD / 8) = C_ORD
    decide
  · show 8 * (C_ORD_SM / 8) = C_ORD_SM
    decide

theorem listbuf_le {M : LMap} {L : Nat} (h : M.OK L) : M.listbuf + M.cPbuf ≤ M.endB :=
  h.inside (M.listbuf, M.cPbuf) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

theorem indbuf_le {M : LMap} {L : Nat} (h : M.OK L) : M.indbuf + M.cPbuf ≤ M.endB :=
  h.inside (M.indbuf, M.cPbuf) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

theorem rulebuf_le {M : LMap} {L : Nat} (h : M.OK L) : M.rulebuf + M.cPbuf ≤ M.endB :=
  h.inside (M.rulebuf, M.cPbuf) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

/-! ## The ghost -/

/-- One reader area at `W' + w`: `M.cPbuf` bytes of zero words, top 0. -/
def areaOf (M : LMap) (W : BitVec 64) (w : Nat) : ConLecheX86.Prove.F1.Obj.Area :=
  ⟨at' W w, List.replicate (M.cPbuf / 8) 0#64, 0⟩

/-- **The entry image of the reader's cells** over the map: LREC zero, the stack-limit and fuel words, the three
areas empty at their bases, STRBUF zero, XSTK at its base and limit, the literal word 0, ORD zero; DECL/BLOCK `d`
(another row). -/
def wiOf (M : LMap) (W : BitVec 64) (d : DeclImg) : LImg where
  lr := [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
  c := ⟨at' W (W_STACK_LO + C_STACK_SLACK), 4611686018427387904#64, areaOf M W M.listbuf, areaOf M W M.indbuf,
    areaOf M W M.rulebuf⟩
  sbase := at' W M.strbuf
  sbuf := List.replicate M.cStrbuf 0#8
  xB := at' W M.xstk
  xlim := at' W (M.xstk + M.cXstk)
  lit := 0#64
  ob := at' W M.ord
  ow := List.replicate (M.cOrd / 8) 0#64
  d := d

/-! ## The footprint -/

/-- **The single words taken** over the map, offset and value. -/
def ownWords (M : LMap) (W : BitVec 64) : List (Nat × BitVec 64) :=
  [(S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK)), (S_FUEL, 4611686018427387904#64),
   (S_XSTK_TOP, at' W M.xstk), (S_XSTK_LIMIT, at' W (M.xstk + M.cXstk)), (S_LIT_RES, 0#64),
   (S_LIST_BASE, at' W M.listbuf), (S_LIST_TOP, at' W M.listbuf), (S_LIST_LIMIT, at' W (M.listbuf + M.cPbuf)),
   (S_IND_BASE, at' W M.indbuf), (S_IND_TOP, at' W M.indbuf), (S_IND_LIMIT, at' W (M.indbuf + M.cPbuf)),
   (S_RULE_BASE, at' W M.rulebuf), (S_RULE_TOP, at' W M.rulebuf), (S_RULE_LIMIT, at' W (M.rulebuf + M.cPbuf)),
   (S_ORD_BASE, at' W M.ord), (S_ORD_LIMIT, at' W (M.ord + M.cOrd)), (S_STRBUF_BASE, at' W M.strbuf)] ++
  lrecWords

/-- **The bytes taken** over the map: the single words, and the six zero runs (XSTK, INDBUF, RULEBUF, LISTBUF,
STRBUF, ORD). -/
def ownCells (M : LMap) (W : BitVec 64) : SepProp :=
  cellsAt W (ownWords M W) ∗ zbytes (at' W M.xstk) M.cXstk ∗ zbytes (at' W M.indbuf) M.cPbuf ∗
    zbytes (at' W M.rulebuf) M.cPbuf ∗ zbytes (at' W M.listbuf) M.cPbuf ∗ zbytes (at' W M.strbuf) M.cStrbuf ∗
    zbytes (at' W M.ord) M.cOrd

/-! ## Zero runs as words -/

theorem zb_pbuf {M : LMap} {L : Nat} (hM : M.Is L) (a : BitVec 64) :
    zbytes a M.cPbuf = (a ↦₆₄* List.replicate (M.cPbuf / 8) 0#64) := by
  rw [← zb_words, pbuf8 hM]

theorem zb_ord {M : LMap} {L : Nat} (hM : M.Is L) (a : BitVec 64) :
    zbytes a M.cOrd = (a ↦₆₄* List.replicate (M.cOrd / 8) 0#64) := by
  rw [← zb_words, ord8 hM]

theorem zb_str (M : LMap) (a : BitVec 64) : zbytes a M.cStrbuf = (a ↦ₛ List.replicate M.cStrbuf 0#8) := rfl

/-! ## The image's numbers -/

theorem wiOf_xB (M : LMap) (W : BitVec 64) (d : DeclImg) : (wiOf M W d).xB = at' W M.xstk := rfl
theorem wiOf_xlim (M : LMap) (W : BitVec 64) (d : DeclImg) : (wiOf M W d).xlim = at' W (M.xstk + M.cXstk) := rfl
theorem wiOf_ob (M : LMap) (W : BitVec 64) (d : DeclImg) : (wiOf M W d).ob = at' W M.ord := rfl
theorem wiOf_ow_length (M : LMap) (W : BitVec 64) (d : DeclImg) : (wiOf M W d).ow.length = M.cOrd / 8 :=
  List.length_replicate
theorem wiOf_IAb (M : LMap) (W : BitVec 64) (d : DeclImg) : (wiOf M W d).c.IA.b = at' W M.indbuf := rfl

/-- **The explicit stack's bytes are the map's**: its limit less its top, as the entry layout writes them. -/
theorem xstk_size {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (hW : W.toNat + M.endB ≤ 2 ^ 64) :
    (at' W (M.xstk + M.cXstk)).toNat - (at' W M.xstk).toNat = M.cXstk := by
  have h1 := c_xstk hM
  rw [toNat_at (by omega), toNat_at (by omega)]
  omega

theorem xcap_eq {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (d : DeclImg) (hW : W.toNat + M.endB ≤ 2 ^ 64) :
    (wiOf M W d).xcap = M.cXstk := xstk_size hM W hW

theorem lim_eq {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (w : Nat) :
    at' W w + BitVec.ofNat 64 (8 * (M.cPbuf / 8)) = at' W (w + M.cPbuf) := by
  rw [at'_add, pbuf8 hM]

theorem ordlim_eq {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) :
    at' W M.ord + BitVec.ofNat 64 (8 * (M.cOrd / 8)) = at' W (M.ord + M.cOrd) := by
  rw [at'_add, ord8 hM]

/-! ## The cells -/

variable [XHost]

omit [XHost] in
/-- **The reader's cells from their own bytes** over the map (the footprint above). -/
theorem own_lcells {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (d : DeclImg)
    (hW : W.toNat + M.endB ≤ 2 ^ 64) : ownCells M W ⊢ LCells W (wiOf M W d) := by
  rw [ownCells]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (zb_region _ _))) ?_
  rw [ownWords, cellsAt_append', lrec_words, zb_pbuf hM, zb_pbuf hM, zb_pbuf hM, zb_ord hM, zb_str]
  rw [LCells_def, ConLecheX86.Prove.F1.Obj.ObjCells_def, ConLecheX86.Prove.F1.Obj.AreaCells_def,
    ConLecheX86.Prove.F1.Obj.AreaCells_def, ConLecheX86.Prove.F1.Obj.AreaCells_def, xcap_eq hM W d hW]
  simp only [wiOf, areaOf, List.length_replicate, Nat.mul_zero, addz, lim_eq hM, ordlim_eq hM, cellsAt,
    sepConj_emp, S_STACK_LIMIT, S_FUEL, S_XSTK_TOP, S_XSTK_LIMIT, S_LIT_RES, S_LIST_BASE, S_LIST_TOP,
    S_LIST_LIMIT, S_IND_BASE, S_IND_TOP, S_IND_LIMIT, S_RULE_BASE, S_RULE_TOP, S_RULE_LIMIT, S_ORD_BASE,
    S_ORD_LIMIT, S_STRBUF_BASE, ConLecheX86.Prove.Store.LitCell]
  xent

/-! ## The image's facts -/

/-- A writable span inside `WrOK W' M.endB`. -/
theorem wr_in {M : LMap} {W : BitVec 64} (hwr : WrOK W M.endB) (o n : Nat) (h : o + n ≤ M.endB) :
    WrOK (W + BitVec.ofNat 64 o) n :=
  hwr.sub o n h

/-- **`LAcc` of the entry image** over the map: the state block and the five areas inside the writable work
region `[W', W' + M.endB)`; the read-only data's three facts are hypotheses (the text image's, not this row's).
`LAcc` is `PgView`'s, unchanged: its STRBUF span is `2 ^ 28` bytes in both maps (`c_str28`). -/
theorem lacc_wiOf {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (d : DeclImg)
    (hW : W.toNat + M.endB ≤ 2 ^ 64) (hwr : WrOK W M.endB)
    (htab : ConLecheX86.Prove.F1.PgTables.TabAcc) (hdesc : ConLecheX86.Prove.F1.Desc.DescAcc)
    (hcls : RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512) : LAcc W (wiOf M W d) := by
  have hE := hM.small_le_endB
  have c2 : W_SMALL_MIN = 14159970304 := rfl
  have h28 : (2 : Nat) ^ 28 = 268435456 := rfl
  have hok := hM.ok
  have hLB := listbuf_le hok
  have hIB := indbuf_le hok
  have hRB := rulebuf_le hok
  have hX := c_xstk hM
  have hO := c_ord hM
  have hS := c_str28 hM
  have e0 : W = W + BitVec.ofNat 64 0 := by simp
  refine ⟨?_, ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hdesc⟩, ?_, ?_, ?_, htab, hcls⟩
  · rw [e0]; exact wr_in hwr 0 4096 (by omega)
  · exact rd_of_wr (wr_in hwr 56 8 (by omega))
  · exact wr_in hwr 64 8 (by omega)
  · simp only [wiOf, areaOf, List.length_replicate]
    exact wr_in hwr M.listbuf _ (by omega)
  · exact wr_in hwr 760 16 (by omega)
  · simp only [wiOf, areaOf, List.length_replicate]
    exact wr_in hwr M.indbuf _ (by omega)
  · exact wr_in hwr 784 16 (by omega)
  · simp only [wiOf, areaOf, List.length_replicate]
    exact wr_in hwr M.rulebuf _ (by omega)
  · exact wr_in hwr 808 16 (by omega)
  · simp only [wiOf]
    exact wr_in hwr M.strbuf _ (by omega)
  · rw [xcap_eq hM W d hW]
    simp only [wiOf]
    exact wr_in hwr M.xstk _ (by omega)
  · simp only [wiOf, List.length_replicate]
    exact wr_in hwr M.ord _ (by omega)

/-! ## The no-wrap at the call -/

omit [XHost] in
/-- **The work region from `W'` does not wrap** at a call whose capped `entry_layout` returned: `W' + endB` of the
map the layout chose lies at or below `2 ^ 64`. -/
theorem noWrap_of_call (a : CallArgs) (hs : SliceOk a.work a.wlen) (hb : BootOK a)
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) : (Wof a).toNat + (mapOf a).endB ≤ 2 ^ 64 := by
  have hM := mapOf_is hok
  have hle := hM.ok.endB_le
  unfold ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK ConLecheX86.Prove.F9.ClCheck.Lof at hok
  unfold ConLecheX86.Prove.F9.ClCheck.Lof at hle
  unfold BootOK at hb
  unfold SliceOk at hs
  have hW : (Wof a).toNat = a.work.toNat + (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat := by
    show (a.work + ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat = _
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold W_SMALL_MIN at hok; omega)]
  rw [hW]; omega

end ConLecheX86.F2.Prove.F9.FrPreLCellsM
