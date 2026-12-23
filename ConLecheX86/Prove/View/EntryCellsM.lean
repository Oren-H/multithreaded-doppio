import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.M1.Layout

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F0.LayoutM
open ConLecheX86.Prove.View (keptWordOffs keptZeroOffs areaTail limbW)

namespace ConLecheX86.Prove.View.EntryCellsM

variable [XHost]

def keptEntry (M : LMap) (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) : KeptW where
  x :=
    { mbase := at' W M.xmap
      lg := lgx
      count := 0
      limit := 2 ^ lgx / 2
      slots := List.replicate (2 ^ lgx) 0
      rbase := at' W M.xrec
      top := 1
      recs := List.replicate (4 * M.cXrec) 0
      rlim := M.cXrec }
  p := { base := at' W M.pair, lg := lgp, ws := List.replicate (4 * 2 ^ lgp) 0 }
  rule := { base := at' W M.rulet, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  leqv := { base := at' W M.leqv, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  wb := at' W M.walk
  gen := 0
  walk := List.replicate Walk.aWords 0
  lr := 0
  irTop := 0
  irK := 0
  irOne := 0
  ilTop := 0
  ilK := 0
  lsp := lsp
  bt := bt
  bf := bf
  l := l
  lbvB := li.base
  lbv := li.ws

omit [XHost] in
@[simp] theorem keptEntry_x_n (M : LMap) (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) :
    (keptEntry M W lgx lgp lgs bt bf lsp l li).x.n = 2 ^ lgx := rfl

omit [XHost] in
@[simp] theorem keptEntry_p_n (M : LMap) (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) :
    (keptEntry M W lgx lgp lgs bt bf lsp l li).p.n = 2 ^ lgp := rfl

/-- **The fifteen written words the kept tables read, over the map**: `View.keptWords` with the four bases from
`M` and the three logs from `LayoutSpecM`'s clamps. The offsets are the same words in both maps. -/
def keptWords (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_XMAP_BASE, at' W M.xmap), (S_XMAP_MASK, nb ((2 ^ lgXM M inl - 1) * 2 ^ EL_LG_GEN)),
   (S_XMAP_SHIFT, nb (EL_SH_GEN - lgXM M inl)), (S_XMAP_LIMIT, nb (2 ^ lgXM M inl / 2)),
   (S_PAIR_BASE, at' W M.pair), (S_PAIR_MASK, nb ((2 ^ lgPairM M inl - 1) * 2 ^ EL_LG_PAIR)),
   (S_PAIR_SHIFT, nb (EL_SH_PAIR - lgPairM M inl)),
   (S_RULET_MASK, nb ((2 ^ lgSideM M inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_RULET_SHIFT, nb (EL_SH_SIDE - lgSideM M inl)),
   (S_LEQV_MASK, nb ((2 ^ lgSideM M inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_LEQV_SHIFT, nb (EL_SH_SIDE - lgSideM M inl)),
   (S_RULET_BASE, at' W M.rulet), (S_LEQV_BASE, at' W M.leqv),
   (S_XREC_BASE, at' W M.xrec), (S_XREC_TOP, nb 1), (S_WALK_BASE, at' W M.walk)]

/-- **The six zero areas the kept tables live in, over the map**: `View.keptAreas` with each base and each
capacity from `M`. The order is `otherAreas`' own, as in the old definition. -/
def keptAreas (M : LMap) : List (Nat × Nat) :=
  [(M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog)]

/-- **What the kept tables leave over, over the map**: `View.entryJunk` with each area's base and capacity from
`M` and the three logs from the map's clamps. The one half-word left (`S_IR_ONE`'s high half) is the same
offset in both maps. -/
def entryJunk (M : LMap) (S : BitVec 64) (inl : Nat) : SepProp :=
  areaTail S M.rulet (16 * 2 ^ M.sideMaxLog) (2 * 2 ^ lgSideM M inl) ∗
    areaTail S M.leqv (16 * 2 ^ M.sideMaxLog) (2 * 2 ^ lgSideM M inl) ∗
    areaTail S M.walk (C_WALK_KINDS * C_WALK_BYTES) Walk.aWords ∗
    areaTail S M.pair (32 * 2 ^ M.pairMaxLog) (4 * 2 ^ lgPairM M inl) ∗
    areaTail S M.xrec (2 ^ XR_SHIFT * M.cXrec) (4 * M.cXrec) ∗
    areaTail S M.xmap (8 * 2 ^ M.xmapMaxLog) (2 ^ lgXM M inl) ∗
    ((S + BitVec.ofNat 64 S_IR_ONE + 4#64) ↦₃₂ (0#32 : BitVec 32))

/-! ## The access facts over the map -/

/-! ## The limb space over the map -/

/-! ## From the pieces to `keptCellsW M` -/

omit [XHost] in
set_option maxRecDepth 100000 in
theorem keptCells_entry (M : LMap) {W S : BitVec 64} (hS : S = W) (inl : Nat) (bt bf B : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (hg : l.gen = 1) (li : ConLecheX86.Prove.F5.Read.LbvImg)
    (hx : lgXM M inl ≤ M.xmapMaxLog) (hp : lgPairM M inl ≤ M.pairMaxLog)
    (hs : lgSideM M inl ≤ M.sideMaxLog) :
    (cellsAt S (keptWords M W inl) ∗ cellsAt S (keptZeroOffs.map (·, 0#64)) ∗
        zeroAreas W (keptAreas M) ∗ ConLecheX86.Prove.Nat.Node.BoolCells S bt bf ∗
        ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M S) lsp ∗
        (LCells S l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 1)) ∗ ((S + 532#64) ↦₃₂ (0#32 : BitVec 32)) ∗
        ((S + 2152#64) ↦₆₄ BitVec.ofNat 64 M.cXrec) ∗ li.cells S) ⊢
      ConLecheX86.Prove.View.WholeM.keptCellsW M S B
          (keptEntry M W (lgXM M inl) (lgPairM M inl) (lgSideM M inl) bt bf lsp l li) ∗ anyHeap := by
  subst hS
  have h32 : (2 : Nat) ^ XR_SHIFT = 32 := rfl
  have hxp : 2 ^ lgXM M inl ≤ 2 ^ M.xmapMaxLog := Nat.pow_le_pow_right (by omega) hx
  have hpp : 2 ^ lgPairM M inl ≤ 2 ^ M.pairMaxLog := Nat.pow_le_pow_right (by omega) hp
  have hsp : 2 ^ lgSideM M inl ≤ 2 ^ M.sideMaxLog := Nat.pow_le_pow_right (by omega) hs
  refine Entails.trans ?_ (sepConj_mono_right (entails_anyHeap (entryJunk M S inl)))
  simp only [keptAreas, zeroAreas, keptWords, keptZeroOffs, cellsAt, List.map_cons, List.map_nil,
    sepConj_emp, entryJunk, ConLecheX86.Prove.View.WholeM.keptCellsW, XCells, PairCells, LitCell,
    DCells, keptEntry, LGCells, hg, ConLecheX86.Prove.F5.Read.LbvImg.cells,
    ConLecheX86.Prove.Nat.Node.LimbCells, ConLecheX86.Prove.Nat.Node.BoolCells, XImg.n]
  rw [area_split S M.rulet (16 * 2 ^ M.sideMaxLog) (2 * 2 ^ lgSideM M inl) (by omega),
    area_split S M.leqv (16 * 2 ^ M.sideMaxLog) (2 * 2 ^ lgSideM M inl) (by omega),
    area_split S M.walk (C_WALK_KINDS * C_WALK_BYTES) Walk.aWords
      (by simp only [C_WALK_KINDS, C_WALK_BYTES, Walk.aWords, Walk.kWords]; omega),
    area_split S M.pair (32 * 2 ^ M.pairMaxLog) (4 * 2 ^ lgPairM M inl) (by omega),
    area_split S M.xrec (2 ^ XR_SHIFT * M.cXrec) (4 * M.cXrec) (by rw [h32]; omega),
    area_split S M.xmap (8 * 2 ^ M.xmapMaxLog) (2 ^ lgXM M inl) (by omega),
    zero64_split32 (S + BitVec.ofNat 64 S_IR_ONE)]
  simp only [at', nb, ConLecheX86.Prove.View.WholeM.limbW, oRuleB, oRuleM, oRuleS, oLeqvB, oLeqvM, oLeqvS,
    S_XMAP_BASE, S_XMAP_MASK, S_XMAP_SHIFT, S_XMAP_LIMIT, S_XMAP_COUNT, S_PAIR_BASE, S_PAIR_MASK,
    EL_LG_PAIR, S_PAIR_SHIFT,
    S_RULET_MASK, S_RULET_SHIFT, S_RULET_BASE, S_LEQV_MASK, S_LEQV_SHIFT, S_LEQV_BASE,
    S_XREC_BASE, S_XREC_TOP, S_WALK_BASE, S_LIT_RES,
    S_IR_TOP, S_IR_K, S_IR_ONE, S_ILIFT_TOP, S_ILIFT_K,
    EL_LG_GEN, EL_SH_GEN, EL_SH_PAIR, EL_LG_SIDE, EL_SH_SIDE]
  exact Entails.of_eq (by ac_rfl)

end ConLecheX86.Prove.View.EntryCellsM
