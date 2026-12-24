import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.Bridge.FrPreSplit
import ConLecheX86.Prove.F9.FrPreLCells
import ConLecheX86.Prove.F9.FrPreLCellsM
import ConLecheX86.Compose.Bridge.FrPreHcells
import ConLecheX86.Compose.Bridge.FrPreHcellsM
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.Compose.Bridge.FrPreIdsM
import ConLecheX86.Compose.Values.FrPreDecl
import ConLecheX86.Prove.F9.FrPreWords
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F10.HoistSpec
import ConLecheX86.M1.Layout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas cellsAt_append cellsAt_perm zeroAreas_append carve Fits any_any)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK B mapOf mapOf_is)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells ownWords)
open ConLecheX86.Prove.F9.FrPreLCells (lrecWords)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F10.Hoist (hoistV depsA depsBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT T3 T6 takenZ taken2Z bootA fitB cellsAt_take' cellsAt_map_take
  zeroAreas_perm' cellsAt_cons' cellsAt_nil')

namespace ConLecheX86.Compose.Bridge.FrPreSplitM

def loA (M : LMap) : List (Nat × Nat) :=
  [(2490368, 147456), (W_BVAR, 4 * 65536), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES),
   (W_STACK_LO, M.stackHi - 8 - W_STACK_LO)]

/-! ## The address order at L -/

/-- Hole's first run of the SMALL map in address order: the low areas, the buffers, the side tables, WALK, XSTK,
DECL, BLOCK, ORDER, ENV, IB (which ends at `W_STACK_LO`), then the stack range without the call slot. -/
def loAS (M : LMap) : List (Nat × Nat) :=
  [(2490368, 147456), (W_BVAR, 4 * 65536), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256),
   (M.tail, M.cPbuf), (M.indbuf, M.cPbuf), (M.rulebuf, M.cPbuf), (M.listbuf, M.cPbuf), (M.strbuf, M.cStrbuf),
   (M.ord, M.cOrd), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog),
   (M.inst, 16 * 2 ^ M.sideMaxLog), (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.xstk, M.cXstk),
   (M.decl, 32 * M.cDecl), (M.block, 8 * M.cBlock), (M.order, 4 * M.cDecl), (M.env, M.cEnv), (M.ib, M.cIb),
   (W_STACK_LO, M.stackHi - 8 - W_STACK_LO)]

def loAt (L : Nat) (M : LMap) : List (Nat × Nat) := if W_END ≤ L then loA M else loAS M

/-! ## The one shape, and the one step of a taker -/

variable [XHost]

/-- Single words, zero words and zero areas (tagged), all at `W`. -/
def Cells3 (W : BitVec 64) (lw : List (Nat × BitVec 64)) (lz : List Nat) (la : List (Nat × Nat × Nat)) : SepProp :=
  cellsAt W lw ∗ cellsAt W (lz.map (·, 0#64)) ∗ zeroAreas W (la.map Prod.snd)

theorem zeroAreas_take (W : BitVec 64) (l : List (Nat × Nat × Nat)) (p : Nat × Nat × Nat → Bool) :
    zeroAreas W (l.map Prod.snd) =
      zeroAreas W ((l.filter p).map Prod.snd) ∗ zeroAreas W ((l.filter (fun x => !p x)).map Prod.snd) := by
  rw [← zeroAreas_append, ← List.map_append]
  exact zeroAreas_perm' W ((List.filter_append_perm p l).symm.map _)

/-- **A taker's step**: the part of a `Cells3` at the offsets (areas: tags) `T`, and the rest. -/
theorem take (W : BitVec 64) (lw : List (Nat × BitVec 64)) (lz : List Nat) (la : List (Nat × Nat × Nat))
    (T : List Nat) :
    Cells3 W lw lz la =
      Cells3 W (lw.filter (fun p => inT T p.1)) (lz.filter (inT T)) (la.filter (fun p => inT T p.1)) ∗
        Cells3 W (lw.filter (fun p => !inT T p.1)) (lz.filter (fun o => !inT T o))
          (la.filter (fun p => !inT T p.1)) := by
  simp only [Cells3]
  rw [cellsAt_take' W lw (fun p => inT T p.1), cellsAt_map_take W lz (inT T),
    zeroAreas_take W la (fun p => inT T p.1)]
  ac_rfl

/-! ## The whole left side in the one shape -/

def hPre (M : LMap) (W : BitVec 64) : SepProp :=
  ((W + 1608#64) ↦₆₄ (W + BitVec.ofNat 64 M.hoistix)) ∗ zbytes (W + BitVec.ofNat 64 M.hoistix) M.cHoistix

/-- The words the three takers take, in the order of `allW`, over the map; `cap` is the ids' bound. -/
def takenW (M : LMap) (W : BitVec 64) (cap : Nat) : List (Nat × BitVec 64) :=
  [(S_XSTK_TOP, at' W M.xstk), (S_XSTK_LIMIT, at' W (M.xstk + M.cXstk)),
   (S_LIST_BASE, at' W M.listbuf), (S_LIST_TOP, at' W M.listbuf), (S_LIST_LIMIT, at' W (M.listbuf + M.cPbuf)),
   (S_IND_BASE, at' W M.indbuf), (S_IND_TOP, at' W M.indbuf), (S_IND_LIMIT, at' W (M.indbuf + M.cPbuf)),
   (S_RULE_BASE, at' W M.rulebuf), (S_RULE_TOP, at' W M.rulebuf), (S_RULE_LIMIT, at' W (M.rulebuf + M.cPbuf)),
   (S_ORD_BASE, at' W M.ord), (S_ORD_LIMIT, at' W (M.ord + M.cOrd)), (S_STRBUF_BASE, at' W M.strbuf),
   (S_NMAP_BASE, at' W M.nmap), (S_LMAP_BASE, at' W M.lmap), (S_EMAP_BASE, at' W M.emap), (S_IDMAP_CAP, nb cap),
   (S_HOISTIX_BASE, at' W M.hoistix), (S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK)),
   (64, 4611686018427387904#64)]

def takenA (M : LMap) : List (Nat × Nat × Nat) :=
  [(W_XSTK, M.xstk, M.cXstk), (W_INDBUF, M.indbuf, M.cPbuf), (W_RULEBUF, M.rulebuf, M.cPbuf),
   (W_LISTBUF, M.listbuf, M.cPbuf), (W_STRBUF, M.strbuf, M.cStrbuf), (W_ORD, M.ord, M.cOrd),
   (W_NMAP, M.nmap, 4 * M.cIdmap), (W_LMAP, M.lmap, 4 * M.cIdmap), (W_EMAP, M.emap, 4 * M.cIdmap),
   (W_HOISTIX, M.hoistix, M.cHoistix)]

set_option maxRecDepth 100000 in
omit [XHost] in
/-- **The taken part IS the three premises**, over the map. -/
theorem taken_eq (M : LMap) (W : BitVec 64) (cap : Nat) :
    Cells3 W (takenW M W cap) takenZ (takenA M) = ownCells M W ∗ hPre M W ∗ (idWords M W cap ∗ idBytes M W) := by
  simp only [Cells3, takenW, takenZ, takenA, cellsAt, zeroAreas, List.map_cons, List.map_nil, sepConj_emp,
    ownCells, ownWords, lrecWords, List.cons_append, List.nil_append, hPre, idWords, idBytes, zbytes, at', nb,
    S_STACK_LIMIT, S_FUEL, S_XSTK_TOP, S_XSTK_LIMIT, S_LIT_RES, S_LIST_BASE, S_LIST_TOP, S_LIST_LIMIT,
    S_IND_BASE, S_IND_TOP, S_IND_LIMIT, S_RULE_BASE, S_RULE_TOP, S_RULE_LIMIT, S_ORD_BASE, S_ORD_LIMIT,
    S_STRBUF_BASE, S_HOISTIX_BASE, S_NMAP_BASE, S_LMAP_BASE, S_EMAP_BASE, S_IDMAP_CAP, S_NNAMES, S_NLVLS, S_NEXPRS,
    BitVec.ofNat_eq_ofNat]
  ac_rfl

/-! ## The split -/

def declPre (M : LMap) (W : BitVec 64) : SepProp :=
  ((W + 1080#64) ↦₆₄ at' W M.decl) ∗ ((W + 1088#64) ↦₆₄ 0#64) ∗ ((W + 1096#64) ↦₆₄ nb M.cDecl) ∗
    ((W + 1112#64) ↦₆₄ at' W M.block) ∗ ((W + 1120#64) ↦₆₄ 0#64) ∗ ((W + 1128#64) ↦₆₄ nb M.cBlock) ∗
    zbytes (at' W M.decl) (32 * M.cDecl) ∗ zbytes (at' W M.block) (8 * M.cBlock)

def taken2A (M : LMap) : List (Nat × Nat × Nat) :=
  [(W_DECL, M.decl, 32 * M.cDecl), (W_BLOCK, M.block, 8 * M.cBlock), (W_TAIL, M.tail, M.cPbuf)]

end ConLecheX86.Compose.Bridge.FrPreSplitM

/-! ## The axioms of what this file adds -/

/-! Axiom prints: bare in this commit; guarded from its build. -/
