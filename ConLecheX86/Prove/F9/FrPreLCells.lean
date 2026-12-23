import ConLecheX86.Prove.F1.PgView
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.ClPartsEL

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F1.PgView (LImg LCells LCells_def LOK LAcc)
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt at'_add words64_zero)
open ConLecheX86.Prove.F9.ClCheck (zbytes zb_region BootOK Wof Lof padOf_lt wbase_aligned)
open ConLecheX86.Check (CallArgs SliceOk)

namespace ConLecheX86.Prove.F9.FrPreLCells

/-! ## The ghost -/

/-- One reader area at `W' + w`: `C_PBUF` bytes of zero words, top 0. -/
def areaOf (W : BitVec 64) (w : Nat) : ConLecheX86.Prove.F1.Obj.Area :=
  ⟨at' W w, List.replicate (C_PBUF / 8) 0#64, 0⟩

/-- **The entry image of the reader's cells**: LREC zero, the stack-limit and fuel words, the three areas empty at
their bases, STRBUF zero, XSTK at its base and limit, the literal word 0, ORD zero; DECL/BLOCK `d` (another row). -/
def wiOf (W : BitVec 64) (d : DeclImg) : LImg where
  lr := [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]
  c := ⟨at' W (W_STACK_LO + C_STACK_SLACK), 4611686018427387904#64, areaOf W W_LISTBUF, areaOf W W_INDBUF,
    areaOf W W_RULEBUF⟩
  sbase := at' W W_STRBUF
  sbuf := List.replicate C_STRBUF 0#8
  xB := at' W W_XSTK
  xlim := at' W (W_XSTK + C_XSTK)
  lit := 0#64
  ob := at' W W_ORD
  ow := List.replicate (C_ORD / 8) 0#64
  d := d

/-! ## The footprint -/

/-- LREC's twelve zero words. -/
def lrecWords : List (Nat × BitVec 64) :=
  [(1280, 0#64), (1288, 0#64), (1296, 0#64), (1304, 0#64), (1312, 0#64), (1320, 0#64), (1328, 0#64),
   (1336, 0#64), (1344, 0#64), (1352, 0#64), (1360, 0#64), (1368, 0#64)]

/-- **The single words taken**, offset and value (the values `entry_layout` writes, the fuel word, the zero words). -/
def ownWords (W : BitVec 64) : List (Nat × BitVec 64) :=
  [(S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK)), (S_FUEL, 4611686018427387904#64),
   (S_XSTK_TOP, at' W W_XSTK), (S_XSTK_LIMIT, at' W (W_XSTK + C_XSTK)), (S_LIT_RES, 0#64),
   (S_LIST_BASE, at' W W_LISTBUF), (S_LIST_TOP, at' W W_LISTBUF), (S_LIST_LIMIT, at' W (W_LISTBUF + C_PBUF)),
   (S_IND_BASE, at' W W_INDBUF), (S_IND_TOP, at' W W_INDBUF), (S_IND_LIMIT, at' W (W_INDBUF + C_PBUF)),
   (S_RULE_BASE, at' W W_RULEBUF), (S_RULE_TOP, at' W W_RULEBUF), (S_RULE_LIMIT, at' W (W_RULEBUF + C_PBUF)),
   (S_ORD_BASE, at' W W_ORD), (S_ORD_LIMIT, at' W (W_ORD + C_ORD)), (S_STRBUF_BASE, at' W W_STRBUF)] ++
  lrecWords

/-- **The bytes taken**: the single words, and the six zero runs (XSTK, INDBUF, RULEBUF, LISTBUF, STRBUF, ORD). -/
def ownCells (W : BitVec 64) : SepProp :=
  cellsAt W (ownWords W) ∗ zbytes (at' W W_XSTK) C_XSTK ∗ zbytes (at' W W_INDBUF) C_PBUF ∗
    zbytes (at' W W_RULEBUF) C_PBUF ∗ zbytes (at' W W_LISTBUF) C_PBUF ∗ zbytes (at' W W_STRBUF) C_STRBUF ∗
    zbytes (at' W W_ORD) C_ORD

/-! ## Zero runs as words -/

theorem zb_words (a : BitVec 64) (n : Nat) : zbytes a (8 * n) = (a ↦₆₄* List.replicate n 0#64) := by
  unfold zbytes; exact (words64_zero a n).symm

/-- LREC's words: twelve single zero words are the word list. -/
theorem lrec_words (W : BitVec 64) :
    cellsAt W lrecWords =
      ((W + 1280#64) ↦₆₄* [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]) := by
  simp only [lrecWords, cellsAt, X86WP.Heap.pointsToWords64_cons,
    X86WP.Heap.pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem cellsAt_append' (S : BitVec 64) (l₁ l₂ : List (Nat × BitVec 64)) :
    cellsAt S (l₁ ++ l₂) = cellsAt S l₁ ∗ cellsAt S l₂ :=
  ConLecheX86.Prove.F0.Layout.cellsAt_append S l₁ l₂

/-! ## The numbers -/

/-- `W' + c` as a number, when it does not wrap. -/
theorem toNat_at {W : BitVec 64} {c : Nat} (h : W.toNat + c < 2 ^ 64) : (at' W c).toNat = W.toNat + c := by
  have hc : c < 2 ^ 64 := by omega
  rw [at', BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]

theorem c_xstk : W_XSTK + C_XSTK < W_END := by decide
theorem c_ord : W_ORD + C_ORD < W_END := by decide
theorem c_ind : W_INDBUF < W_END := by decide
theorem c_ind0 : 0 < W_INDBUF := by decide

theorem wiOf_xB (W : BitVec 64) (d : DeclImg) : (wiOf W d).xB = at' W W_XSTK := rfl
theorem wiOf_xlim (W : BitVec 64) (d : DeclImg) : (wiOf W d).xlim = at' W (W_XSTK + C_XSTK) := rfl
theorem wiOf_ob (W : BitVec 64) (d : DeclImg) : (wiOf W d).ob = at' W W_ORD := rfl
theorem wiOf_ow_length (W : BitVec 64) (d : DeclImg) : (wiOf W d).ow.length = C_ORD / 8 := List.length_replicate
theorem wiOf_IAb (W : BitVec 64) (d : DeclImg) : (wiOf W d).c.IA.b = at' W W_INDBUF := rfl

theorem addz (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

/-- An empty area that ends below `2 ^ 64` is well formed. -/
theorem area_ok (W : BitVec 64) (w : Nat) (h : W.toNat + w + C_PBUF < 2 ^ 64) : (areaOf W w).OK := by
  refine ⟨Nat.zero_le _, ?_⟩
  have h8 : 8 * (C_PBUF / 8) = C_PBUF := by decide
  show (at' W w).toNat + 8 * (List.replicate (C_PBUF / 8) 0#64).length < 2 ^ 64
  rw [List.length_replicate, h8, toNat_at (by omega)]
  omega

/-! ## The cells -/

variable [XHost]

/-! ## The image's facts -/

omit [XHost] in
/-- **`LOK` of the entry image**, at every parse state `startM` makes whose store has the literal flags of the
zero literal word, when DECL's block area and its declaration area do not wrap (`hbb`, `hdb`: `LOK.bb64`,
`LOK.db64`). -/
theorem lok_wiOf (W : BitVec 64) (d : DeclImg) (hW : W.toNat + W_END ≤ 2 ^ 64)
    (hbb : d.bb.toNat + 8 * d.bcap < 2 ^ 64) (hdb : d.db.toNat + 32 * d.cap < 2 ^ 64)
    (hdcap : d.cap < 2 ^ 32) {st : Store} {p : PState}
    (hs : startM st = .ok p) (hlit : LitResOK p.st 0#64) : LOK p (wiOf W d) where
  lit := hlit
  lr := rfl
  areas := by
    have h1 : W_LISTBUF + C_PBUF < W_END := by decide
    have h2 : W_INDBUF + C_PBUF < W_END := by decide
    have h3 : W_RULEBUF + C_PBUF < W_END := by decide
    exact ⟨area_ok W W_LISTBUF (by omega), area_ok W W_INDBUF (by omega), area_ok W W_RULEBUF (by omega)⟩
  sbuf := by
    show (List.replicate C_STRBUF 0#8).length = 2 ^ 28
    rw [List.length_replicate]; decide
  xle := by
    have h1 := c_xstk
    rw [wiOf_xlim, wiOf_xB, toNat_at (by omega), toNat_at (by omega)]
    omega
  ord := by
    have h1 := c_ord
    have h8 : 8 * (C_ORD / 8) = C_ORD := by decide
    rw [wiOf_ob, wiOf_ow_length, h8, toNat_at (by omega)]
    omega
  lw32 := by
    show (List.replicate (C_PBUF / 8) 0#64).length < 2 ^ 32
    rw [List.length_replicate]; decide
  nn0 := ConLecheX86.Prove.F1.PgView.startM_names hs
  ib0 := by
    have h1 := c_ind
    have h0 := c_ind0
    rw [wiOf_IAb, toNat_at (by omega)]
    omega
  bb64 := hbb
  db64 := hdb
  dcap32 := hdcap

theorem rd_of_wr {a : BitVec 64} {n : Nat} (h : WrOK a n) : RdOK a n := fun j hj => XHost.wr_rd _ (h j hj)

/-! ## The no-wrap at the call -/

omit [XHost] in
/-- **The work region from `W'` does not wrap** at a call whose region holds the boot area and `W_END` bytes. -/
theorem noWrap_of_call (a : CallArgs) (hs : SliceOk a.work a.wlen) (hb : BootOK a)
    (hok : ConLecheX86.Prove.F9.ClCheck.EL.ElOK a) : (Wof a).toNat + W_END ≤ 2 ^ 64 := by
  have hb' : (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat + 2097152 ≤ a.wlen := hb
  have hal := wbase_aligned a.work a.wlen hs (by omega)
  have hs' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hs
  have hok' : W_END ≤ a.wlen - (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat := hok
  show (a.work + ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat + W_END ≤ 2 ^ 64
  rw [hal.1]
  omega

omit [XHost] in
/-- **The work region's base is 8-aligned** at a call whose region holds the boot area (it is 2 MiB-aligned,
`wbase_aligned`). -/
theorem wal_of_call (a : CallArgs) (hs : SliceOk a.work a.wlen) (hb : BootOK a) : (Wof a).toNat % 8 = 0 := by
  have hb' : (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat + 2097152 ≤ a.wlen := hb
  have h2 := wbase_aligned a.work a.wlen hs (by omega)
  have hwa : (Wof a).toNat % 2 ^ 21 = 0 := h2.2
  omega

end ConLecheX86.Prove.F9.FrPreLCells
