import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.M1.Layout
import ConLecheX86.M1.LinkIntern
import X86WP.Mech.Contract
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout

namespace ConLecheX86.Prove.F0.Layout

/-- `x = min(in_len, C_INLEN_CLAMP)` (unsigned; `cmovaq`). -/
def xOf (inl : Nat) : Nat := min inl C_INLEN_CLAMP

/-- The text's log of a capacity: `min(1 + bsr(max(y, 2^mn) - 1), mx)`, i.e. `clamp(clog2 y, mn, mx)`. -/
def logOf (y mn mx : Nat) : Nat := min (Nat.log2 (max y (2 ^ mn) - 1) + 1) mx

/-- T_APP, T_LAM, T_PI, T_GEN: `y = (KFP * x) >> C_KFP_SHIFT`. -/
def lgApp (inl : Nat) : Nat := logOf (C_TAPP_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TAPP_MINLOG C_TINT_MAXLOG
def lgLam (inl : Nat) : Nat := logOf (C_TLAM_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TLAM_MINLOG C_TINT_MAXLOG
def lgPi (inl : Nat) : Nat := logOf (C_TPI_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TPI_MINLOG C_TINT_MAXLOG
def lgGen (inl : Nat) : Nat := logOf (C_TGEN_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TGEN_MINLOG C_TINT_MAXLOG

/-- The load bound of a hot table: `cap - (cap >> EL_LOAD_SHIFT)`. -/
def hotLimit (lg : Nat) : Nat := 2 ^ lg - 2 ^ lg / 2 ^ EL_LOAD_SHIFT

/-! ## 2. The 90 words the text writes (offset in S, value), in the text's order -/

abbrev at' (W : BitVec 64) (c : Nat) : BitVec 64 := W + BitVec.ofNat 64 c
/-- A number. -/
abbrev nb (v : Nat) : BitVec 64 := BitVec.ofNat 64 v

/-- One 64-bit cell per pair, at `S + offset`. -/
def cellsAt (S : BitVec 64) : List (Nat × BitVec 64) → SepProp
  | [] => emp
  | (o, v) :: r => ((S + BitVec.ofNat 64 o) ↦₆₄ v) ∗ cellsAt S r

/-- The words `cl_check`'s prologue writes before the call: the seven
saved words S+0..48, S_FUEL, S_WBASE, S_IN, S_IN_LEN, S_PINS, S_PINS_LEN, S_WORK_LEN. They stay in its frame. -/
def clOffs : List Nat :=
  [0, 8, 16, 24, 32, 40, 48, S_FUEL, S_WBASE, S_IN, S_IN_LEN, S_PINS, S_PINS_LEN, S_WORK_LEN]

/-! ## 4. The images of the EMPTY model state, and what they satisfy -/

/-- An empty hot table (4-byte slots) at `base` with `2^lg` slots, all zero, its first homes in the first `near` places. -/
def hot0 (base : BitVec 64) (lg : Nat) (near : Nat := 2 ^ lg) : HotImg := ⟨base, lg, 0, hotLimit lg, List.replicate (2 ^ lg) 0, near⟩

/-- The empty store's image: the arena (`C_ARENA_WORDS` words, all zero) at `W' + W_ARENA`, top 1, the three
hot tables empty at their bases with the capacities of section 1. -/
def img0 (W : BitVec 64) (inl : Nat) : StoreImg where
  ws := List.replicate C_ARENA_WORDS 0
  top := ARENA_TOP_INIT
  limit := C_ARENA_WORDS
  tapp := hot0 (at' W W_TAPP) (lgApp inl)
  tlam := hot0 (at' W W_TLAM) (lgLam inl)
  tpi := hot0 (at' W W_TPI) (lgPi inl)

/-- The empty T_GEN (8-byte slots, all zero). -/
def gen0 (W : BitVec 64) (inl : Nat) : GenImg :=
  ⟨at' W W_TGEN, lgGen inl, 0, hotLimit (lgGen inl), List.replicate (2 ^ lgGen inl) 0, lgGen inl⟩

/-- The empty bvar table (65,536 zero cells). -/
def bv0 (W : BitVec 64) : BvarImg := ⟨at' W W_BVAR, List.replicate 65536 0⟩

variable [XHost]

/-- Zero bytes at `W' + offset` for each area. -/
def zeroAreas (W : BitVec 64) : List (Nat × Nat) → SepProp
  | [] => emp
  | (o, n) :: r => pointsToBytes (at' W o) (List.replicate n 0) ∗ zeroAreas W r

/-! ## 5. The machine contract of `entry_layout` -/

structure Args where
  W : BitVec 64
  inl : Nat
  L : Nat
  old : Nat → BitVec 64

end ConLecheX86.Prove.F0.Layout
