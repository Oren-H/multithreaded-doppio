import ConLecheX86.Prove.View.EntryCellsM
import ConLecheX86.F2.Prove.View.EntryCells
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.InitWholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F0.X2Words
import ConLecheX86.F2.Prove.Kept.SecondUse

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas getD_replicate' at'_toNat hotLimit_lt)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgPairM lgT1M lgT2M limOf limOf_eq_hotLimit wr_tabM wr_areaM)
open ConLecheX86.Prove.F0.LayoutM (lgSideM)
open ConLecheX86.F2.Prove.View (sideEntry keptZeroOffs sideCells_entry)

namespace ConLecheX86.F2.Prove.View.EntryCellsM

theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.Is.spare_le_endB {M : LMap} {L : Nat} (h : M.Is L) : 56098816 + 524288 ≤ M.endB :=
  Nat.le_trans (by decide) h.small_le_endB

variable [XHost]

def keptEntry (M : LMap) (W : BitVec 64) (lgx lgp lgs lg1 lg2 : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (mk : BitVec 64) :
    ConLecheX86.F2.Prove.View.KeptW where
  x :=
    { mbase := at' W M.xmap
      lg := lgx
      count := 0
      limit := 2 ^ lgx / 2
      slots := List.replicate (2 ^ lgx) 0
      rbase := at' W M.xrec
      top := 1
      recs := List.replicate (4 * M.cXrec) 0
      rlim := M.cXrec
      ord := some ConLecheX86.Prove.Kept.Path.turnX
      mark := mk
      base2 := at' W M.x2 }
  p := { base := at' W M.pair, lg := lgp, ws := List.replicate (4 * 2 ^ lgp) 0 }
  rule := { base := at' W M.rulet, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0, spare := List.replicate ConLecheX86.Prove.Kept.SPARE_WORDS 0 }
  leqv := { base := at' W M.leqv, lg := lgs, ws := List.replicate (2 * 2 ^ lgs) 0 }
  wb := at' W M.walk
  gen := 0
  walk := List.replicate ConLecheX86.Prove.Walk.aWords 0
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
  t1m := t1Entry (at' W M.t1m) (at' W (M.arena - T1B_BYTES)) lg1
  t2m := sideEntry ConLecheX86.Prove.Kept.Path.turn2 (at' W M.t2m) lg2
  irK48 := 0
  mem := mi

omit [XHost] in
@[simp] theorem keptEntry_x_n (M : LMap) (W : BitVec 64) (lgx lgp lgs lg1 lg2 : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (mk : BitVec 64) :
    (keptEntry M W lgx lgp lgs lg1 lg2 bt bf lsp l li mi mk).x.n = 2 ^ lgx := rfl

omit [XHost] in
@[simp] theorem keptEntry_p_n (M : LMap) (W : BitVec 64) (lgx lgp lgs lg1 lg2 : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (mk : BitVec 64) :
    (keptEntry M W lgx lgp lgs lg1 lg2 bt bf lsp l li mi mk).p.n = 2 ^ lgp := rfl

def keptWords (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_XMAP_BASE, at' W M.xmap), (S_XMAP_MASK, nb ((2 ^ lgXM M inl - 1) * 2 ^ EL_LG_GEN)),
   (S_XMAP_SHIFT, ConLecheX86.Hand.Prove.F0.X2Words.xmapWordM M inl), (S_XMAP_LIMIT, nb (2 ^ lgXM M inl / 2)),
   (S_PAIR_BASE, at' W M.pair), (S_PAIR_MASK, nb ((2 ^ lgPairM M inl - 1) * 2 ^ EL_LG_PAIR)),
   (S_PAIR_SHIFT, nb (EL_SH_PAIR - lgPairM M inl)),
   (S_RULET_MASK, nb ((2 ^ lgSideM M.toLMap inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_RULET_SHIFT, nb (EL_SH_SIDE - lgSideM M.toLMap inl)),
   (S_LEQV_MASK, nb ((2 ^ lgSideM M.toLMap inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_LEQV_SHIFT, nb (EL_SH_SIDE - lgSideM M.toLMap inl)),
   (S_RULET_BASE, at' W M.rulet), (S_LEQV_BASE, at' W M.leqv),
   (S_XREC_BASE, at' W M.xrec), (S_XREC_TOP, nb 1), (S_WALK_BASE, at' W M.walk)] ++
  ConLecheX86.F2.Prove.F0.LayoutJoinM.sideWords S_T2M_BASE S_T2M_MASK S_T2M_SHIFT S_T2M_LIMIT (at' W M.t2m)
    (lgT2M M inl) ++
  ConLecheX86.F2.Prove.F0.LayoutJoinM.sideWords S_T1M_BASE S_T1M_MASK S_T1M_SHIFT S_T1M_LIMIT (at' W M.t1m)
    (lgT1M M inl)

def keptAreas (M : LMap) : List (Nat × Nat) :=
  [(M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog)]

def entryJunk (M : LMap) (S : BitVec 64) (inl : Nat) : SepProp :=
  ConLecheX86.Prove.View.areaTail S M.rulet (16 * 2 ^ M.sideMaxLog) (2 * 2 ^ lgSideM M.toLMap inl) ∗
    ConLecheX86.Prove.View.areaTail S M.leqv (16 * 2 ^ M.sideMaxLog) (2 * 2 ^ lgSideM M.toLMap inl) ∗
    ConLecheX86.Prove.View.areaTail S M.walk (C_WALK_KINDS * C_WALK_BYTES) ConLecheX86.Prove.Walk.aWords ∗
    ConLecheX86.Prove.View.areaTail S M.pair (32 * 2 ^ M.pairMaxLog) (4 * 2 ^ lgPairM M inl) ∗
    ConLecheX86.Prove.View.areaTail S M.xrec (2 ^ XR_SHIFT * M.cXrec) (4 * M.cXrec) ∗
    ConLecheX86.Prove.View.areaTail S M.xmap (8 * 2 ^ M.xmapMaxLog) (2 ^ lgXM M inl) ∗
    ((S + BitVec.ofNat 64 S_IR_ONE + 4#64) ↦₃₂ (0#32 : BitVec 32))

/-! ## The access facts over the map -/

theorem keptAccW_keptEntry (M : LMap) {W : BitVec 64} {L : Nat} (hW : WrOK W L) (hM : M.Is L)
    (hwrap : W.toNat + M.endB ≤ 2 ^ 64) {S : BitVec 64} (hS : S = W) {lgx lgp lgs lg1 lg2 : Nat}
    (hx : lgx ≤ M.xmapMaxLog) (hp : lgp ≤ M.pairMaxLog) (hs : lgs ≤ M.sideMaxLog)
    (h1 : lg1 ≤ M.t1mMaxLog) (h2 : lg2 ≤ M.t2mMaxLog)
    (bt bf : BitVec 64) (lsp : List (BitVec 64)) (l : LImg) (hl : WrOK l.base (8 * l.ws.length))
    (li : ConLecheX86.Prove.F5.Read.LbvImg) (hli : li.acc S) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg)
    (hmi : ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc S mi) (mk : BitVec 64) :
    ConLecheX86.F2.Prove.View.WholeM.keptAccW M S (at' W M.arena) (keptEntry M W lgx lgp lgs lg1 lg2 bt bf lsp l li mi mk) := by
  have hin := hM.ok.inside
  have h32 : (2 : Nat) ^ XR_SHIFT = 32 := rfl
  have hxm : M.xmap + 8 * 2 ^ M.xmapMaxLog ≤ M.endB := hin (M.xmap, 8 * 2 ^ M.xmapMaxLog) (by simp [areas, fixedAreas])
  have hxr : M.xrec + 2 ^ XR_SHIFT * M.cXrec ≤ M.endB := hin (M.xrec, 2 ^ XR_SHIFT * M.cXrec) (by simp [areas, fixedAreas])
  rw [h32] at hxr
  have hpa : M.pair + 32 * 2 ^ M.pairMaxLog ≤ M.endB := hin (M.pair, 32 * 2 ^ M.pairMaxLog) (by simp [areas, fixedAreas])
  have hru : M.rulet + 16 * 2 ^ M.sideMaxLog ≤ M.endB := hin (M.rulet, 16 * 2 ^ M.sideMaxLog) (by simp [areas, fixedAreas])
  have hle : M.leqv + 16 * 2 ^ M.sideMaxLog ≤ M.endB := hin (M.leqv, 16 * 2 ^ M.sideMaxLog) (by simp [areas, fixedAreas])
  have hwa : M.walk + C_WALK_KINDS * C_WALK_BYTES ≤ M.endB := hin (M.walk, C_WALK_KINDS * C_WALK_BYTES) (by simp [areas, fixedAreas])
  have hliArea : M.limb + M.cLimb ≤ M.endB := hin (M.limb, M.cLimb) (by simp [areas, fixedAreas])
  have ht1 : M.t1m + XM_SLOT_BYTES * 2 ^ M.t1mMaxLog ≤ M.endB :=
    hin (M.t1m, XM_SLOT_BYTES * 2 ^ M.t1mMaxLog) (by simp [areas, fixedAreas])
  have ht2 : M.t2m + XM_SLOT_BYTES * 2 ^ M.t2mMaxLog ≤ M.endB :=
    hin (M.t2m, XM_SLOT_BYTES * 2 ^ M.t2mMaxLog) (by simp [areas, fixedAreas])
  have hslot : XM_SLOT_BYTES = 8 := rfl
  rw [hslot] at ht1 ht2
  have hwalk : (at' W M.walk).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 := by
    rw [at'_toNat W M.walk (by simp only [C_WALK_KINDS, C_WALK_BYTES] at hwa ⊢; lia)]
    simp only [C_WALK_KINDS, C_WALK_BYTES, ConLecheX86.Prove.Walk.aWords, ConLecheX86.Prove.Walk.kWords] at hwa ⊢
    lia
  refine ⟨?_, ⟨?_, wr_areaM hW hM M.x2 _ (Nat.le_of_lt hM.x2_lt_endB)⟩, ?_, ⟨?_, by rw [hS]; exact wr_areaM hW hM 56098816 524288 hM.spare_le_endB⟩, ?_, ?_, ?_, ?_, ?_, hl, hli, ?_, ?_, hmi⟩
  · simpa only [keptEntry, List.length_replicate] using
      wr_tabM hW hM M.xmap 8 lgx M.xmapMaxLog hx (by lia)
  · simpa only [keptEntry, List.length_replicate] using
      wr_areaM hW hM M.xrec (8 * (4 * M.cXrec)) (by lia)
  · rw [show (keptEntry M W lgx lgp lgs lg1 lg2 bt bf lsp l li mi mk).p.base = at' W M.pair from rfl,
      show 8 * (keptEntry M W lgx lgp lgs lg1 lg2 bt bf lsp l li mi mk).p.ws.length = 32 * 2 ^ lgp by
        simp only [keptEntry, List.length_replicate]; lia]
    exact wr_tabM hW hM M.pair 32 lgp M.pairMaxLog hp (by lia)
  · rw [show (keptEntry M W lgx lgp lgs lg1 lg2 bt bf lsp l li mi mk).rule.base = at' W M.rulet from rfl,
      show 8 * (keptEntry M W lgx lgp lgs lg1 lg2 bt bf lsp l li mi mk).rule.ws.length = 16 * 2 ^ lgs by
        simp only [keptEntry, List.length_replicate]; lia]
    exact wr_tabM hW hM M.rulet 16 lgs M.sideMaxLog hs (by lia)
  · rw [show (keptEntry M W lgx lgp lgs lg1 lg2 bt bf lsp l li mi mk).leqv.base = at' W M.leqv from rfl,
      show 8 * (keptEntry M W lgx lgp lgs lg1 lg2 bt bf lsp l li mi mk).leqv.ws.length = 16 * 2 ^ lgs by
        simp only [keptEntry, List.length_replicate]; lia]
    exact wr_tabM hW hM M.leqv 16 lgs M.sideMaxLog hs (by lia)
  · simpa only [keptEntry, List.length_replicate] using
      wr_areaM hW hM M.walk (8 * ConLecheX86.Prove.Walk.aWords)
        (by simp only [C_WALK_KINDS, C_WALK_BYTES, ConLecheX86.Prove.Walk.aWords,
          ConLecheX86.Prove.Walk.kWords] at hwa ⊢; lia)
  · simpa only [keptEntry, List.length_replicate] using hwalk
  · rw [hS, ConLecheX86.Prove.View.WholeM.limbW]
    exact wr_areaM hW hM M.limb M.cLimb (by lia)
  · rw [hS]; lia
  · have hbA : M.arena - T1B_BYTES + T1B_BYTES ≤ M.endB := hin (M.arena - T1B_BYTES, T1B_BYTES) (by simp [areas, fixedAreas])
    have ha : T1B_BYTES ≤ M.arena := by
      rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
      · decide
      · show T1B_BYTES ≤ W_ARENA_SM
        decide
    refine ⟨?_, ?_, ?_⟩
    · show WrOK (at' W M.t1m) (8 * 2 ^ lg1)
      exact wr_tabM hW hM M.t1m 8 lg1 M.t1mMaxLog h1 (by lia)
    · show W + BitVec.ofNat 64 (M.arena - T1B_BYTES) = W + BitVec.ofNat 64 M.arena - 268435456#64
      obtain ⟨n, hn⟩ : ∃ n, M.arena = n + T1B_BYTES := ⟨M.arena - T1B_BYTES, by lia⟩
      rw [hn, Nat.add_sub_cancel, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact (BitVec.add_sub_cancel _ _).symm
    · exact wr_areaM hW hM (M.arena - T1B_BYTES) (4 * bitWords) hbA
  · show WrOK (at' W M.t2m) (8 * 2 ^ lg2)
    exact wr_tabM hW hM M.t2m 8 lg2 M.t2mMaxLog h2 (by lia)

/-! ## The limb space over the map -/

theorem keptEntryW_keptEntry (M : LMap) (W : BitVec 64) (σ : RState) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) {l : LImg} {li : ConLecheX86.Prove.F5.Read.LbvImg} {mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg}
    (hlsp : lsp.length = M.cLimb / 8)
    (hwfit : (at' W M.walk).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hxm : (at' W M.xmap).toNat + 8 * 2 ^ σ.xLog < 2 ^ 64)
    (hxr : (at' W M.xrec).toNat + 8 * (4 * M.cXrec) < 2 ^ 64)
    (hp : (at' W M.pair).toNat + 8 * (4 * 2 ^ σ.pairLog) < 2 ^ 64)
    (hllg : l.lg = σ.localLog) (hlle : l.lg ≤ 22) (hlLen : l.ws.length = 4 * 2 ^ l.lg)
    (hlwrap : l.base.toNat + 8 * l.ws.length < 2 ^ 64) (hlgen : l.gen = 1) (hlws : ∀ i, l.ws.getD i 0 = 0)
    (hbl : li.ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hbf : li.base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64)
    (hb0 : ∀ i, li.ws.getD i 0 = 0)
    (halxm : (at' W M.xmap).toNat % 8 = 0) (halxr : (at' W M.xrec).toNat % 8 = 0)
    (halp : (at' W M.pair).toNat % 8 = 0) (halr : (at' W M.rulet).toNat % 8 = 0)
    (halq : (at' W M.leqv).toNat % 8 = 0) (halw : (at' W M.walk).toNat % 8 = 0)
    (hall : l.base.toNat % 8 = 0) (halbv : li.base.toNat % 8 = 0)
    (hlgx : 3 ≤ σ.xLog) (hlgp : 1 ≤ σ.pairLog) (hlgs : 2 ≤ σ.sideLog) (hlgl : 1 ≤ l.lg)
    (hxre : ∃ m, M.cXrec = 2 * m)
    (hrwrap : (at' W M.rulet).toNat + 8 * (2 * 2 ^ σ.sideLog) < 2 ^ 64)
    (hqwrap : (at' W M.leqv).toNat + 8 * (2 * 2 ^ σ.sideLog) < 2 ^ 64)
    {L2 : Lim2} {lg1 lg2 : Nat} (hlg1 : 4 ≤ lg1 ∧ lg1 ≤ 31) (hlg2 : 4 ≤ lg2 ∧ lg2 ≤ 31)
    (hlim1 : limOf lg1 = L2.t1) (hlim2 : limOf lg2 = L2.t2)
    (hal1 : (at' W M.t1m).toNat % 8 = 0) (hal2 : (at' W M.t2m).toNat % 8 = 0)
    (hw1 : (at' W M.t1m).toNat + 8 * 2 ^ lg1 < 2 ^ 64) (hw2 : (at' W M.t2m).toNat + 8 * 2 ^ lg2 < 2 ^ 64)
    (hhr : ConLecheX86.F2.Prove.Kept.PairHome.HRel mi.fr.home ∅) (hhn : mi.fr.home.num = 1) (hln : mi.fr.len = 0#32) (mk : BitVec 64) :
    ConLecheX86.F2.Prove.ViewM.KeptEntryW M L2 σ
      (keptEntry M W σ.xLog σ.pairLog σ.sideLog lg1 lg2 bt bf lsp l li mi mk) where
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
  xsh := rfl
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
  t1count := rfl
  t1slots := fun i => by simp only [keptEntry, t1Entry, sideEntry, getD_replicate']; split <;> rfl
  t1len := by simp only [keptEntry, t1Entry, sideEntry, SideImg.n, List.length_replicate]
  t1lg := hlg1
  t1limLt := by
    show limOf lg1 < 2 ^ lg1
    rw [limOf_eq_hotLimit]; exact hotLimit_lt _ (by lia)
  t1wrap := by simpa only [keptEntry, t1Entry, sideEntry, List.length_replicate] using hw1
  t1lim := hlim1
  t2count := rfl
  t2slots := fun i => by simp only [keptEntry, sideEntry, getD_replicate']; split <;> rfl
  t2len := by simp only [keptEntry, sideEntry, SideImg.n, List.length_replicate]
  t2lg := hlg2
  t2limLt := by
    show limOf lg2 < 2 ^ lg2
    rw [limOf_eq_hotLimit]; exact hotLimit_lt _ (by lia)
  t2wrap := by simpa only [keptEntry, sideEntry, List.length_replicate] using hw2
  t2lim := hlim2
  t1sh := rfl
  t1bits := List.length_replicate
  t2sh := rfl
  homeRel := hhr
  homeNum := hhn
  lenW := hln
  x2none := rfl
  x2wake := rfl
  rsLen := List.length_replicate.trans ConLecheX86.Prove.Kept.SPARE_WORDS_eq
  rs0 := fun i => by simp only [keptEntry, ConLecheX86.Prove.F0.Layout.getD_replicate']; split <;> rfl
  geom :=
    { align_xm := halxm
      align_xr := halxr
      align_pair := halp
      align_rule := halr
      align_leqv := halq
      align_loc := hall
      align_lbv := halbv
      align_walk := halw
      lg_xm := hlgx
      lg_pair := hlgp
      lg_rule := hlgs
      lg_leqv := hlgs
      lg_loc := hlgl
      rlim_even := hxre
      wrap_rule := by simpa only [keptEntry, List.length_replicate] using hrwrap
      wrap_leqv := by simpa only [keptEntry, List.length_replicate] using hqwrap
      align_t1m := hal1
      align_t2m := hal2
      lg_t1m := Nat.le_trans (by decide) hlg1.1
      lg_t2m := Nat.le_trans (by decide) hlg2.1 }

/-! ## From the pieces to `keptCellsW M` -/

omit [XHost] in
set_option maxRecDepth 100000 in
theorem keptCells_entry (M : LMap) {W S : BitVec 64} (hS : S = W) (inl : Nat) (bt bf B : BitVec 64)
    (lsp : List (BitVec 64)) (l : LImg) (hg : l.gen = 1) (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg)
    (hx : lgXM M inl ≤ M.xmapMaxLog) (hp : lgPairM M inl ≤ M.pairMaxLog)
    (hs : lgSideM M.toLMap inl ≤ M.sideMaxLog) :
    (cellsAt S (keptWords M W inl) ∗ cellsAt S (keptZeroOffs.map (·, 0#64)) ∗
        zeroAreas W (keptAreas M) ∗ ConLecheX86.Prove.Nat.Node.BoolCells S bt bf ∗
        ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) lsp ∗
        (LCells S l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 1)) ∗ ((S + 532#64) ↦₃₂ (0#32 : BitVec 32)) ∗
        ((S + 2152#64) ↦₆₄ BitVec.ofNat 64 M.cXrec) ∗ li.cells S ∗
        (at' W M.t2m ↦₆₄* List.replicate (2 ^ lgT2M M inl) 0) ∗
        (at' W M.t1m ↦₆₄* List.replicate (2 ^ lgT1M M inl) 0) ∗
        X86WP.Heap.pointsToWords32 (at' W (M.arena - T1B_BYTES)) (List.replicate bitWords 0#32) ∗
        ConLecheX86.F2.Prove.Kept.MemoTable.tblAll S mi ∗ ConLecheX86.F2.Prove.Kept.SecondX.X2Held S (at' W M.x2) ∅ ∗
        ((S + 56098816#64) ↦₆₄* List.replicate ConLecheX86.Prove.Kept.SPARE_WORDS 0#64)) ⊢
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B
          (keptEntry M W (lgXM M inl) (lgPairM M inl) (lgSideM M.toLMap inl) (lgT1M M inl) (lgT2M M inl)
            bt bf lsp l li mi (ConLecheX86.Hand.Prove.F0.X2Words.xmapWordM M inl)) ∗ anyHeap := by
  subst hS
  have h32 : (2 : Nat) ^ XR_SHIFT = 32 := rfl
  have hxp : 2 ^ lgXM M inl ≤ 2 ^ M.xmapMaxLog := Nat.pow_le_pow_right (by lia) hx
  have hpp : 2 ^ lgPairM M inl ≤ 2 ^ M.pairMaxLog := Nat.pow_le_pow_right (by lia) hp
  have hsp : 2 ^ lgSideM M.toLMap inl ≤ 2 ^ M.sideMaxLog := Nat.pow_le_pow_right (by lia) hs
  refine Entails.trans ?_ (sepConj_mono_right (entails_anyHeap (entryJunk M S inl)))
  simp only [keptAreas, zeroAreas, keptWords, keptZeroOffs, cellsAt, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, ConLecheX86.F2.Prove.F0.LayoutJoinM.sideWords,
    sepConj_emp, X86WP.Heap.pointsToWords64_nil, entryJunk, ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.irTailW, XCells, PairCells, LitCell,
    DCells, keptEntry, LGCells, hg, ConLecheX86.F2.Prove.View.KeptW.lbvI, ConLecheX86.Prove.F5.Read.LbvImg.cells,
    t1Cells_entry, T2MCells, sideCells_entry,
    ConLecheX86.Prove.Nat.Node.LimbCells, ConLecheX86.Prove.Nat.Node.BoolCells, XImg.n]
  rw [ConLecheX86.Prove.View.area_split S M.rulet (16 * 2 ^ M.sideMaxLog) (2 * 2 ^ lgSideM M.toLMap inl)
      (by lia),
    ConLecheX86.Prove.View.area_split S M.leqv (16 * 2 ^ M.sideMaxLog) (2 * 2 ^ lgSideM M.toLMap inl)
      (by lia),
    ConLecheX86.Prove.View.area_split S M.walk (C_WALK_KINDS * C_WALK_BYTES) ConLecheX86.Prove.Walk.aWords
      (by simp only [C_WALK_KINDS, C_WALK_BYTES, ConLecheX86.Prove.Walk.aWords, ConLecheX86.Prove.Walk.kWords]; lia),
    ConLecheX86.Prove.View.area_split S M.pair (32 * 2 ^ M.pairMaxLog) (4 * 2 ^ lgPairM M inl) (by lia),
    ConLecheX86.Prove.View.area_split S M.xrec (2 ^ XR_SHIFT * M.cXrec) (4 * M.cXrec) (by rw [h32]; lia),
    ConLecheX86.Prove.View.area_split S M.xmap (8 * 2 ^ M.xmapMaxLog) (2 ^ lgXM M inl) (by lia),
    ConLecheX86.Prove.View.zero64_split32 (S + BitVec.ofNat 64 S_IR_ONE)]
  simp only [at', nb, ConLecheX86.Prove.View.WholeM.limbW, ConLecheX86.Prove.View.oRuleB,
    ConLecheX86.Prove.View.oRuleM, ConLecheX86.Prove.View.oRuleS, ConLecheX86.Prove.View.oLeqvB,
    ConLecheX86.Prove.View.oLeqvM, ConLecheX86.Prove.View.oLeqvS,
    S_XMAP_BASE, S_XMAP_MASK, S_XMAP_SHIFT, S_XMAP_LIMIT, S_XMAP_COUNT, S_PAIR_BASE, S_PAIR_MASK,
    EL_LG_PAIR, S_PAIR_SHIFT,
    S_RULET_MASK, S_RULET_SHIFT, S_RULET_BASE, S_LEQV_MASK, S_LEQV_SHIFT, S_LEQV_BASE,
    S_XREC_BASE, S_XREC_TOP, S_WALK_BASE, S_LIT_RES,
    S_IR_TOP, S_IR_K, S_IR_ONE, S_ILIFT_TOP, S_ILIFT_K, S_IR_K48,
    S_T2M_BASE, S_T2M_MASK, S_T2M_SHIFT, S_T2M_COUNT, S_T2M_LIMIT,
    S_T1M_BASE, S_T1M_MASK, S_T1M_SHIFT, S_T1M_COUNT, S_T1M_LIMIT,
    EL_LG_GEN, EL_SH_GEN, EL_SH_PAIR, EL_LG_SIDE, EL_SH_SIDE]
  generalize X86WP.Heap.pointsToWords32 (S + BitVec.ofNat 64 (M.arena - T1B_BYTES)) (List.replicate bitWords 0#32) = Tb
  exact Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Prove.View.EntryCellsM
