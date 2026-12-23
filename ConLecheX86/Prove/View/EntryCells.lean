import ConLecheX86.Prove.View.InitWhole
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout

namespace ConLecheX86.Prove.View

def keptEntry (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) : KeptW where
  x :=
    { mbase := at' W W_XMAP
      lg := lgx
      count := 0
      limit := 2 ^ lgx / 2
      slots := List.replicate (2 ^ lgx) 0
      rbase := at' W W_XREC
      top := 1
      recs := List.replicate (4 * cXrec) 0
      rlim := cXrec }
  p := { base := at' W W_PAIR, lg := lgp, ws := List.replicate (4 * 2 ^ lgp) 0 }
  rule := { base := at' W W_RULET, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  leqv := { base := at' W W_LEQV, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  wb := at' W W_WALK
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

@[simp] theorem keptEntry_x_n (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) :
    (keptEntry W lgx lgp lgs bt bf lsp l li).x.n = 2 ^ lgx := rfl

@[simp] theorem keptEntry_p_n (W : BitVec 64) (lgx lgp lgs : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) :
    (keptEntry W lgx lgp lgs bt bf lsp l li).p.n = 2 ^ lgp := rfl

theorem keptEntryW_keptEntry (W : BitVec 64) (st : Store) (inl : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) {l : LImg} {li : ConLecheX86.Prove.F5.Read.LbvImg}
    (hlsp : lsp.length = ConLecheX86.Model.Layout.C_LIMB / 8)
    (hwfit : (at' W W_WALK).toNat + 8 * Walk.aWords ≤ 2 ^ 64)
    (hxm : (at' W W_XMAP).toNat + 8 * 2 ^ (RState.init st inl).xLog < 2 ^ 64)
    (hxr : (at' W W_XREC).toNat + 8 * (4 * cXrec) < 2 ^ 64)
    (hp : (at' W W_PAIR).toNat + 8 * (4 * 2 ^ (RState.init st inl).pairLog) < 2 ^ 64)
    (hllg : l.lg = (RState.init st inl).localLog) (hlle : l.lg ≤ 22) (hlLen : l.ws.length = 4 * 2 ^ l.lg)
    (hlwrap : l.base.toNat + 8 * l.ws.length < 2 ^ 64) (hlgen : l.gen = 1) (hlws : ∀ i, l.ws.getD i 0 = 0)
    (hbl : li.ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hbf : li.base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64) (hb0 : ∀ i, li.ws.getD i 0 = 0)
    (hal : W.toNat % 8 = 0) (hall : l.base.toNat % 8 = 0) (halbv : li.base.toNat % 8 = 0)
    (hwrapW : W.toNat + W_END ≤ 2 ^ 64) :
    KeptEntryW (RState.init st inl)
      (keptEntry W (RState.init st inl).xLog (RState.init st inl).pairLog (RState.init st inl).sideLog bt bf
        lsp l li) where
  xlg := rfl
  xcount := rfl
  xtop := rfl
  xlimit := rfl
  xslots := fun i => by simp only [keptEntry, ConLecheX86.Prove.F0.Layout.getD_replicate']; split <;> rfl
  xrecs := fun i => by simp only [keptEntry, ConLecheX86.Prove.F0.Layout.getD_replicate']; split <;> rfl
  plg := rfl
  pws := fun i => by simp only [keptEntry, ConLecheX86.Prove.F0.Layout.getD_replicate']; split <;> rfl
  rlg := rfl
  rws := fun i => by simp only [keptEntry, ConLecheX86.Prove.F0.Layout.getD_replicate']; split <;> rfl
  qlg := rfl
  qws := fun i => by simp only [keptEntry, ConLecheX86.Prove.F0.Layout.getD_replicate']; split <;> rfl
  walkLen := by simp only [keptEntry, List.length_replicate]
  walk0 := fun i => by simp only [keptEntry, ConLecheX86.Prove.F0.Layout.getD_replicate']; split <;> rfl
  gen0 := rfl
  wfit := hwfit
  lr0 := rfl
  limbLen := hlsp
  xslotsLen := by simp only [keptEntry, XImg.n, List.length_replicate]
  xrecsLen := by simp only [keptEntry, List.length_replicate]
  xrecLim := rfl
  xmwrap := by simpa only [keptEntry, List.length_replicate] using hxm
  xrwrap := by simpa only [keptEntry, List.length_replicate] using hxr
  pLen := by simp only [keptEntry, PairImg.n, List.length_replicate]
  pwrap := by simpa only [keptEntry, List.length_replicate] using hp
  rLen := by simp only [keptEntry, List.length_replicate]
  qLen := by simp only [keptEntry, List.length_replicate]
  llg := hllg
  lle := hlle
  lLen := hlLen
  lwrap := hlwrap
  lgen1 := hlgen
  lws := hlws
  lbvLen := hbl
  lbvFit := hbf
  lbv0 := hb0
  geom :=
    { align_xm := by
        rw [show (keptEntry W _ _ _ bt bf lsp l li).x.mbase = at' W W_XMAP from rfl,
          at'_toNat W W_XMAP (by simp only [W_XMAP, W_END] at hwrapW ⊢; omega)]
        simp only [W_XMAP]; omega
      align_xr := by
        rw [show (keptEntry W _ _ _ bt bf lsp l li).x.rbase = at' W W_XREC from rfl,
          at'_toNat W W_XREC (by simp only [W_XREC, W_END] at hwrapW ⊢; omega)]
        simp only [W_XREC]; omega
      align_pair := by
        rw [show (keptEntry W _ _ _ bt bf lsp l li).p.base = at' W W_PAIR from rfl,
          at'_toNat W W_PAIR (by simp only [W_PAIR, W_END] at hwrapW ⊢; omega)]
        simp only [W_PAIR]; omega
      align_rule := by
        rw [show (keptEntry W _ _ _ bt bf lsp l li).rule.base = at' W W_RULET from rfl,
          at'_toNat W W_RULET (by simp only [W_RULET, W_END] at hwrapW ⊢; omega)]
        simp only [W_RULET]; omega
      align_leqv := by
        rw [show (keptEntry W _ _ _ bt bf lsp l li).leqv.base = at' W W_LEQV from rfl,
          at'_toNat W W_LEQV (by simp only [W_LEQV, W_END] at hwrapW ⊢; omega)]
        simp only [W_LEQV]; omega
      align_loc := hall
      align_lbv := halbv
      align_walk := by
        rw [show (keptEntry W _ _ _ bt bf lsp l li).wb = at' W W_WALK from rfl,
          at'_toNat W W_WALK (by simp only [W_WALK, W_END] at hwrapW ⊢; omega)]
        simp only [W_WALK]; omega
      lg_xm := by
        show 3 ≤ (RState.init st inl).xLog
        simp only [RState.init, ConLecheX86.Model.xLogOf]; omega
      lg_pair := by
        show 1 ≤ (RState.init st inl).pairLog
        simp only [RState.init, ConLecheX86.Model.pairLogOf]; omega
      lg_rule := by
        show 2 ≤ (RState.init st inl).sideLog
        simp only [RState.init, ConLecheX86.Model.sideLogOf]; omega
      lg_leqv := by
        show 2 ≤ (RState.init st inl).sideLog
        simp only [RState.init, ConLecheX86.Model.sideLogOf]; omega
      lg_loc := by
        show 1 ≤ l.lg
        rw [hllg]
        simp only [RState.init, ConLecheX86.Model.localLogOf]; omega
      rlim_even := ⟨2 ^ 28, rfl⟩
      wrap_rule := by
        have hs : 2 ^ (RState.init st inl).sideLog ≤ 2 ^ 24 := by
          refine Nat.pow_le_pow_right (by omega) ?_
          show (RState.init st inl).sideLog ≤ 24
          simp only [RState.init, ConLecheX86.Model.sideLogOf]; omega
        rw [show (keptEntry W _ _ _ bt bf lsp l li).rule.base = at' W W_RULET from rfl,
          at'_toNat W W_RULET (by simp only [W_RULET, W_END] at hwrapW ⊢; omega)]
        simp only [keptEntry, List.length_replicate, W_RULET, W_END] at hwrapW hs ⊢
        omega
      wrap_leqv := by
        have hs : 2 ^ (RState.init st inl).sideLog ≤ 2 ^ 24 := by
          refine Nat.pow_le_pow_right (by omega) ?_
          show (RState.init st inl).sideLog ≤ 24
          simp only [RState.init, ConLecheX86.Model.sideLogOf]; omega
        rw [show (keptEntry W _ _ _ bt bf lsp l li).leqv.base = at' W W_LEQV from rfl,
          at'_toNat W W_LEQV (by simp only [W_LEQV, W_END] at hwrapW ⊢; omega)]
        simp only [keptEntry, List.length_replicate, W_LEQV, W_END] at hwrapW hs ⊢
        omega }

/-! ## The access facts -/

variable [XHost]

/-- **`keptAccW` at the entry image**: every kept area is writable because it lies below `W_END`, which lies
inside the work region, and the state block does not
wrap. The three log bounds are the layout's own (`lgX_range` and its two companions) and hold of the model's
logs as well. -/
theorem keptAccW_keptEntry {W : BitVec 64} {L : Nat} (hW : WrOK W L) (hL : W_END ≤ L)
    (hwrap : W.toNat + W_END ≤ 2 ^ 64) {S : BitVec 64} (hS : S = W) {lgx lgp lgs : Nat}
    (hx : lgx ≤ C_XMAP_MAXLOG) (hp : lgp ≤ C_PAIR_MAXLOG) (hs : lgs ≤ C_SIDE_MAXLOG)
    (bt bf : BitVec 64) (lsp : List (BitVec 64)) (l : LImg) (hl : WrOK l.base (8 * l.ws.length))
    (li : ConLecheX86.Prove.F5.Read.LbvImg) (hli : li.acc S) :
    keptAccW S W (keptEntry W lgx lgp lgs bt bf lsp l li) := by
  have hwalk : (at' W W_WALK).toNat + 8 * Walk.aWords ≤ 2 ^ 64 := by
    rw [at'_toNat W W_WALK (by simp only [W_WALK, W_END] at hwrap ⊢; omega)]
    simp only [W_WALK, W_END, Walk.aWords, Walk.kWords] at hwrap ⊢
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hl, hli⟩
  · simpa only [keptEntry, List.length_replicate] using
      wr_tab hW hL W_XMAP 8 lgx C_XMAP_MAXLOG hx (by simp only [W_XMAP, C_XMAP_MAXLOG, W_END]; omega)
  · simpa only [keptEntry, List.length_replicate] using
      wr_area hW hL W_XREC (8 * (4 * cXrec)) (by simp only [W_XREC, cXrec, W_END]; omega)
  · rw [show (keptEntry W lgx lgp lgs bt bf lsp l li).p.base = at' W W_PAIR from rfl,
      show 8 * (keptEntry W lgx lgp lgs bt bf lsp l li).p.ws.length = 32 * 2 ^ lgp by
        simp only [keptEntry, List.length_replicate]; omega]
    exact wr_tab hW hL W_PAIR 32 lgp C_PAIR_MAXLOG hp (by simp only [W_PAIR, C_PAIR_MAXLOG, W_END]; omega)
  · rw [show (keptEntry W lgx lgp lgs bt bf lsp l li).rule.base = at' W W_RULET from rfl,
      show 8 * (keptEntry W lgx lgp lgs bt bf lsp l li).rule.ws.length = 16 * 2 ^ lgs by
        simp only [keptEntry, List.length_replicate]; omega]
    exact wr_tab hW hL W_RULET 16 lgs C_SIDE_MAXLOG hs (by simp only [W_RULET, C_SIDE_MAXLOG, W_END]; omega)
  · rw [show (keptEntry W lgx lgp lgs bt bf lsp l li).leqv.base = at' W W_LEQV from rfl,
      show 8 * (keptEntry W lgx lgp lgs bt bf lsp l li).leqv.ws.length = 16 * 2 ^ lgs by
        simp only [keptEntry, List.length_replicate]; omega]
    exact wr_tab hW hL W_LEQV 16 lgs C_SIDE_MAXLOG hs (by simp only [W_LEQV, C_SIDE_MAXLOG, W_END]; omega)
  · simpa only [keptEntry, List.length_replicate] using
      wr_area hW hL W_WALK (8 * Walk.aWords)
        (by simp only [W_WALK, W_END, Walk.aWords, Walk.kWords]; omega)
  · simpa only [keptEntry, List.length_replicate] using hwalk
  · rw [hS, limbW, show W + BitVec.ofNat 64 W_LIMB = at' W W_LIMB from rfl]
    exact wr_area hW hL W_LIMB C_LIMB (by simp only [W_LIMB, C_LIMB, W_END]; omega)
  · rw [hS]; omega

/-- The offsets of `restWords` the kept tables read (`S_PAIR_MASK` and the INST words are not theirs). -/
def keptWordOffs : List Nat :=
  [S_XMAP_BASE, S_XMAP_MASK, S_XMAP_SHIFT, S_XMAP_LIMIT, S_PAIR_BASE, S_PAIR_MASK, S_PAIR_SHIFT,
   S_RULET_MASK, S_RULET_SHIFT, S_LEQV_MASK, S_LEQV_SHIFT, S_RULET_BASE, S_LEQV_BASE,
   S_XREC_BASE, S_XREC_TOP, S_WALK_BASE]

/-- Those seventeen words with their values, in `writes`' own order. -/
def keptWords (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_XMAP_BASE, at' W W_XMAP), (S_XMAP_MASK, nb ((2 ^ lgX inl - 1) * 2 ^ EL_LG_GEN)),
   (S_XMAP_SHIFT, nb (EL_SH_GEN - lgX inl)), (S_XMAP_LIMIT, nb (2 ^ lgX inl / 2)),
   (S_PAIR_BASE, at' W W_PAIR), (S_PAIR_MASK, nb ((2 ^ lgPair inl - 1) * 2 ^ EL_LG_PAIR)),
   (S_PAIR_SHIFT, nb (EL_SH_PAIR - lgPair inl)),
   (S_RULET_MASK, nb ((2 ^ lgSide inl - 1) * 2 ^ EL_LG_SIDE)), (S_RULET_SHIFT, nb (EL_SH_SIDE - lgSide inl)),
   (S_LEQV_MASK, nb ((2 ^ lgSide inl - 1) * 2 ^ EL_LG_SIDE)), (S_LEQV_SHIFT, nb (EL_SH_SIDE - lgSide inl)),
   (S_RULET_BASE, at' W W_RULET), (S_LEQV_BASE, at' W W_LEQV),
   (S_XREC_BASE, at' W W_XREC), (S_XREC_TOP, nb 1), (S_WALK_BASE, at' W W_WALK)]

omit [XHost] in
theorem restWords_kept (W : BitVec 64) (inl : Nat) :
    (restWords W inl).filter (fun p => decide (p.1 ∈ keptWordOffs)) = keptWords W inl := by rfl

omit [XHost] in
/-- **Split 1**: the kept tables' seventeen written words out of `restWords`. -/
theorem cellsAt_restWords_kept (S W : BitVec 64) (inl : Nat) :
    cellsAt S (restWords W inl) =
      cellsAt S ((restWords W inl).filter (fun p => !decide (p.1 ∈ keptWordOffs))) ∗
        cellsAt S (keptWords W inl) := by
  have h := cellsAt_filter S (restWords W inl) (fun p => decide (p.1 ∈ keptWordOffs))
  rw [restWords_kept] at h
  exact h

def keptZeroOffs : List Nat :=
  [S_IR_TOP, S_IR_K, S_IR_ONE, S_ILIFT_TOP, S_ILIFT_K, S_XMAP_COUNT, S_LIT_RES]

omit [XHost] in
set_option maxRecDepth 100000 in
theorem zeroRest_kept : zeroRest.filter (fun o => decide (o ∈ keptZeroOffs)) = keptZeroOffs := by decide

omit [XHost] in
set_option maxRecDepth 100000 in
/-- **Split 2**: those seven zero words out of `zeroRest`. -/
theorem cellsAt_zeroRest_kept (S : BitVec 64) :
    cellsAt S (zeroRest.map (·, 0#64)) =
      cellsAt S ((zeroRest.filter (fun o => !decide (o ∈ keptZeroOffs))).map (·, 0#64)) ∗
        cellsAt S (keptZeroOffs.map (·, 0#64)) := by
  rw [← cellsAt_append, ← List.map_append]
  conv => rhs; rw [← zeroRest_kept]
  exact cellsAt_perm S (((List.filter_append_perm (fun o => decide (o ∈ keptZeroOffs)) zeroRest).symm.trans
    List.perm_append_comm).map _)

omit [XHost] in
theorem cXrec_le_C_XREC : cXrec ≤ C_XREC := by decide

/-- The seven areas of `otherAreas` the kept tables live in, in `otherAreas`' own order. -/
def keptAreas : List (Nat × Nat) :=
  [(W_RULET, 16 * 2 ^ C_SIDE_MAXLOG), (W_LEQV, 16 * 2 ^ C_SIDE_MAXLOG),
   (W_WALK, C_WALK_KINDS * C_WALK_BYTES), (W_PAIR, 32 * 2 ^ C_PAIR_MAXLOG),
   (W_XREC, 2 ^ XR_SHIFT * C_XREC), (W_XMAP, 8 * 2 ^ C_XMAP_MAXLOG)]

omit [XHost] in
theorem otherAreas_kept :
    otherAreas.filter (fun p => decide (p.1 ∈ keptAreas.map Prod.fst)) = keptAreas := by rfl

omit [XHost] in
theorem zeroAreas_perm (W : BitVec 64) {l₁ l₂ : List (Nat × Nat)} (h : l₁.Perm l₂) :
    zeroAreas W l₁ = zeroAreas W l₂ := by
  induction h with
  | nil => rfl
  | cons p _ ih => obtain ⟨o, n⟩ := p; simp only [zeroAreas, ih]
  | swap p q l =>
    obtain ⟨o, n⟩ := p; obtain ⟨o', n'⟩ := q
    simp only [zeroAreas]; exact sepConj_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [XHost] in
theorem zeroAreas_filter (W : BitVec 64) (l : List (Nat × Nat)) (p : Nat × Nat → Bool) :
    zeroAreas W l = zeroAreas W (l.filter (fun x => !p x)) ∗ zeroAreas W (l.filter p) := by
  rw [← zeroAreas_append]
  exact zeroAreas_perm W ((List.filter_append_perm p l).symm.trans List.perm_append_comm)

omit [XHost] in
/-- **Split 3**: the seven kept areas out of `otherAreas`. -/
theorem zeroAreas_kept (W : BitVec 64) :
    zeroAreas W otherAreas =
      zeroAreas W (otherAreas.filter (fun p => !decide (p.1 ∈ keptAreas.map Prod.fst))) ∗
        zeroAreas W keptAreas := by
  have h := zeroAreas_filter W otherAreas (fun p => decide (p.1 ∈ keptAreas.map Prod.fst))
  rw [otherAreas_kept] at h
  exact h

/-! ## From the pieces to `keptCellsW` -/

/-- The bytes of an area above the `m` words a table uses. -/
def areaTail (W : BitVec 64) (o n m : Nat) : SepProp :=
  pointsToBytes (at' W (o + 8 * m)) (List.replicate (n - 8 * m) 0)

omit [XHost] in
/-- An area's zero bytes are a table's zero words and the tail above them. -/
theorem area_split (W : BitVec 64) (o n m : Nat) (h : 8 * m ≤ n) :
    pointsToBytes (at' W o) (List.replicate n 0)
      = (at' W o ↦₆₄* List.replicate m (0 : BitVec 64)) ∗ areaTail W o n m := by
  rw [words64_zero, areaTail, ← at'_add, ← zbytes_add, show 8 * m + (n - 8 * m) = n from by omega]

omit [XHost] in
/-- A zero 64-bit word is two zero 32-bit words (`S_IR_ONE` / `S_IR_ONE_END`). -/
theorem zero64_split32 (a : BitVec 64) :
    (a ↦₆₄ (0#64 : BitVec 64)) = (a ↦₃₂ (0#32 : BitVec 32)) ∗ ((a + 4#64) ↦₃₂ (0#32 : BitVec 32)) := by
  have h8 : unpack64 (0#64 : BitVec 64) = List.replicate 4 (0 : BitVec 8) ++ List.replicate 4 0 := by decide
  have h4 : unpack32 (0#32 : BitVec 32) = List.replicate 4 (0 : BitVec 8) := by decide
  rw [pointsTo64_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, h8, h4,
    pointsToBytes_append, List.length_replicate]

omit [XHost] in
/-- **The limb space IS the layout's share**: the two
limb words of `restWords` and the zero area `W_LIMB` ARE `LimbCells` at the layout's zero words, with NOTHING
left over - the area holds exactly `C_LIMB / 8` words (`C_LIMB = 2 ^ 31`, `EL_WORD_SHIFT = 3`), so the tail
`area_split` leaves above them is `emp`. This is what `keptCells_entry` did until the limb words became a
parameter; two readers need it on its own - the PRE side of `fr_main` (the entry's `lsp` is these zeros) and,
until the limb post lands, the composition's front half. -/
theorem limbCells_of_layout {W S : BitVec 64} (hS : S = W) :
    (cellsAt S [(S_LIMB_BASE, at' W W_LIMB), (S_LIMB_CAP, nb (C_LIMB / 2 ^ EL_WORD_SHIFT))] ∗
        zeroAreas W [(W_LIMB, C_LIMB)]) =
      ConLecheX86.Prove.Nat.Node.LimbCells S (limbW S)
        (List.replicate (ConLecheX86.Model.Layout.C_LIMB / 8) 0) := by
  subst hS
  have htail : areaTail S W_LIMB C_LIMB (C_LIMB / 2 ^ EL_WORD_SHIFT) = emp := by
    simp only [areaTail, C_LIMB, EL_WORD_SHIFT]
    rfl
  simp only [cellsAt, zeroAreas, sepConj_emp, ConLecheX86.Prove.Nat.Node.LimbCells, List.length_replicate]
  rw [area_split S W_LIMB C_LIMB (C_LIMB / 2 ^ EL_WORD_SHIFT) (by simp only [C_LIMB, EL_WORD_SHIFT]; omega),
    htail, sepConj_emp]
  simp only [at', nb, limbW, S_LIMB_BASE, S_LIMB_CAP, EL_WORD_SHIFT, C_LIMB, W_LIMB]
  ac_rfl

def entryJunk (S : BitVec 64) (inl : Nat) : SepProp :=
  areaTail S W_RULET (16 * 2 ^ C_SIDE_MAXLOG) (2 * 2 ^ lgSide inl) ∗
    areaTail S W_LEQV (16 * 2 ^ C_SIDE_MAXLOG) (2 * 2 ^ lgSide inl) ∗
    areaTail S W_WALK (C_WALK_KINDS * C_WALK_BYTES) Walk.aWords ∗
    areaTail S W_PAIR (32 * 2 ^ C_PAIR_MAXLOG) (4 * 2 ^ lgPair inl) ∗
    areaTail S W_XREC (2 ^ XR_SHIFT * C_XREC) (4 * cXrec) ∗
    areaTail S W_XMAP (8 * 2 ^ C_XMAP_MAXLOG) (2 ^ lgX inl) ∗
    ((S + BitVec.ofNat 64 S_IR_ONE + 4#64) ↦₃₂ (0#32 : BitVec 32))

omit [XHost] in
set_option maxRecDepth 100000 in
theorem keptCells_entry {W S : BitVec 64} (hS : S = W) (inl : Nat) (bt bf B : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (hg : l.gen = 1) (li : ConLecheX86.Prove.F5.Read.LbvImg)
    (hx : lgX inl ≤ C_XMAP_MAXLOG) (hp : lgPair inl ≤ C_PAIR_MAXLOG) (hs : lgSide inl ≤ C_SIDE_MAXLOG) :
    (cellsAt S (keptWords W inl) ∗ cellsAt S (keptZeroOffs.map (·, 0#64)) ∗ zeroAreas W keptAreas ∗
        ConLecheX86.Prove.Nat.Node.BoolCells S bt bf ∗
        ConLecheX86.Prove.Nat.Node.LimbCells S (limbW S) lsp ∗
        (LCells S l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 1)) ∗ ((S + 532#64) ↦₃₂ (0#32 : BitVec 32)) ∗
        ((S + 2152#64) ↦₆₄ BitVec.ofNat 64 cXrec) ∗ li.cells S) ⊢
      keptCellsW S B (keptEntry W (lgX inl) (lgPair inl) (lgSide inl) bt bf lsp l li) ∗ anyHeap := by
  subst hS
  have hxp : 2 ^ lgX inl ≤ 2 ^ C_XMAP_MAXLOG := Nat.pow_le_pow_right (by omega) hx
  have hpp : 2 ^ lgPair inl ≤ 2 ^ C_PAIR_MAXLOG := Nat.pow_le_pow_right (by omega) hp
  have hsp : 2 ^ lgSide inl ≤ 2 ^ C_SIDE_MAXLOG := Nat.pow_le_pow_right (by omega) hs
  refine Entails.trans ?_ (sepConj_mono_right (entails_anyHeap (entryJunk S inl)))
  simp only [keptAreas, zeroAreas, keptWords, keptZeroOffs, cellsAt, List.map_cons, List.map_nil,
    sepConj_emp, entryJunk, keptCellsW, XCells, PairCells, LitCell, DCells, keptEntry, LGCells, hg,
    KeptW.lbvI, ConLecheX86.Prove.F5.Read.LbvImg.cells,
    ConLecheX86.Prove.Nat.Node.LimbCells, ConLecheX86.Prove.Nat.Node.BoolCells, XImg.n]
  rw [area_split S W_RULET (16 * 2 ^ C_SIDE_MAXLOG) (2 * 2 ^ lgSide inl)
      (by simp only [C_SIDE_MAXLOG] at hsp ⊢; omega),
    area_split S W_LEQV (16 * 2 ^ C_SIDE_MAXLOG) (2 * 2 ^ lgSide inl)
      (by simp only [C_SIDE_MAXLOG] at hsp ⊢; omega),
    area_split S W_WALK (C_WALK_KINDS * C_WALK_BYTES) Walk.aWords
      (by simp only [C_WALK_KINDS, C_WALK_BYTES, Walk.aWords, Walk.kWords]; omega),
    area_split S W_PAIR (32 * 2 ^ C_PAIR_MAXLOG) (4 * 2 ^ lgPair inl)
      (by simp only [C_PAIR_MAXLOG] at hpp ⊢; omega),
    area_split S W_XREC (2 ^ XR_SHIFT * C_XREC) (4 * cXrec)
      (by simp only [C_XREC, cXrec, XR_SHIFT]; omega),
    area_split S W_XMAP (8 * 2 ^ C_XMAP_MAXLOG) (2 ^ lgX inl)
      (by simp only [C_XMAP_MAXLOG] at hxp ⊢; omega),
    zero64_split32 (S + BitVec.ofNat 64 S_IR_ONE)]
  simp only [at', nb, limbW, oRuleB, oRuleM, oRuleS, oLeqvB, oLeqvM, oLeqvS,
    S_XMAP_BASE, S_XMAP_MASK, S_XMAP_SHIFT, S_XMAP_LIMIT, S_XMAP_COUNT, S_PAIR_BASE, S_PAIR_SHIFT,
    S_RULET_MASK, S_RULET_SHIFT, S_RULET_BASE, S_LEQV_MASK, S_LEQV_SHIFT, S_LEQV_BASE,
    S_PAIR_MASK, EL_LG_PAIR,
    S_XREC_BASE, S_XREC_TOP, S_WALK_BASE, S_LIT_RES,
    S_IR_TOP, S_IR_K, S_IR_ONE, S_ILIFT_TOP, S_ILIFT_K,
    EL_LG_GEN, EL_SH_GEN, EL_SH_PAIR, EL_LG_SIDE, EL_SH_SIDE, W_LIMB]
  exact Entails.of_eq (by ac_rfl)

end ConLecheX86.Prove.View
