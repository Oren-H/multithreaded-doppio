import ConLecheX86.Prove.F1.PgView
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F0.EntryLayoutSlices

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

theorem c_ord : W_ORD + C_ORD < W_END := by decide
theorem c_ind : W_INDBUF < W_END := by decide
theorem c_ind0 : 0 < W_INDBUF := by decide

theorem addz (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

/-! ## The cells -/

variable [XHost]

/-! ## The image's facts -/

theorem rd_of_wr {a : BitVec 64} {n : Nat} (h : WrOK a n) : RdOK a n := fun j hj => XHost.wr_rd _ (h j hj)

/-! ## The no-wrap at the call -/

omit [XHost] in
/-- **The work region's base is 8-aligned** at a call whose region holds the boot area (it is 2 MiB-aligned,
`wbase_aligned`). -/
theorem wal_of_call (a : CallArgs) (hs : SliceOk a.work a.wlen) (hb : BootOK a) : (Wof a).toNat % 8 = 0 := by
  have hb' : (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat + 2097152 ≤ a.wlen := hb
  have h2 := wbase_aligned a.work a.wlen hs (by omega)
  have hwa : (Wof a).toNat % 2 ^ 21 = 0 := h2.2
  omega

end ConLecheX86.Prove.F9.FrPreLCells
