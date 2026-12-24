import ConLecheX86.Prove.View.EntryInit
import ConLecheX86.F2.Compose.FrPost.PureWM
import ConLecheX86.F2.Compose.FrPost.FrameM
import ConLecheX86.F2.Prove.View.InitEnvOK
import ConLecheX86.F2.Prove.View.InitWholeM
import ConLecheX86.F2.Prove.View.EntryMore
import ConLecheX86.F2.Prove.View.EntryCellsM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F9.ClEnvGeomM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model (RState Store EnvV EnvT Wk WkOK EnvOK Handle Slot MemoSet Memo)
open ConLeche (Env)
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 StoreAcc2)
open ConLecheX86.Prove.F0.Layout (at' at'_toNat)
open ConLecheX86.F2.Model.Layout
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small initAt xLogAt pairLogAt sideLogAt full_logsOK
  small_logsOK initAt_xLog_le initAt_pairLog_le initAt_sideLog_le)
open ConLecheX86.F2.Compose.FrPost.FrameM (envEntryM)

namespace ConLecheX86.F2.Compose.FrPostM

theorem envEntryW_envEntry {M : LMap} {L : Nat} {W : BitVec 64} (hM : M.Is L)
    (hwrap : W.toNat + M.endB ≤ 2 ^ 64) : ConLecheX86.Prove.View.EnvEntryW (envEntryM M W) where
  et1 := rfl
  et_le := by
    simp only [envEntryM, List.length_replicate]
    rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · decide
    · simp only [small]; decide
  ews_cap := by
    simp only [envEntryM, List.length_replicate]
    rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · decide
    · simp only [small]; decide
  off0 := rfl
  n0 := rfl
  mws0 := by simp only [envEntryM]; rfl
  rt0 := rfl
  ows_len := by simp only [envEntryM, List.length_replicate]; decide
  rws_len := by simp only [envEntryM, List.length_replicate]; decide
  eb_geom := by
    have hin := hM.ok.inside (M.env, M.cEnv) (by simp [ConLecheX86.F2.Prove.F0.LayoutMap.areas,
      ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas])
    have hpos : 0 < M.env ∧ M.env < M.endB := by
      rcases hM with ⟨rfl, -⟩ | ⟨rfl, hL, hL'⟩
      · exact ⟨by decide, by decide⟩
      · refine ⟨by simp only [small]; decide, ?_⟩
        have := (ConLecheX86.F2.Prove.F0.LayoutMap.small_is (L := L) hL hL').small_le_endB
        have c : (small L).env < W_SMALL_MIN := by simp only [small]; decide
        omega
    simp only [envEntryM, List.length_replicate]
    exact ConLecheX86.Prove.F9.ClEnvGeomM.area_geom_le hwrap hpos.1 hpos.2 (by simp at hin; omega)
  rb_geom := by
    have hlo := hM.small_le_endB
    have c : W_OVLREC + C_OVLREC < W_SMALL_MIN := by decide
    simp only [envEntryM, List.length_replicate]
    exact ConLecheX86.Prove.F9.ClEnvGeomM.area_geom hwrap (by decide) (by omega)
  ob_geom := by
    have hlo := hM.small_le_endB
    have c : W_OVL + 8 * (2 * C_OVL) < W_SMALL_MIN := by decide
    simp only [envEntryM, List.length_replicate]
    exact ConLecheX86.Prove.F9.ClEnvGeomM.area_geom hwrap (by decide) (by omega)
  rb_eb := by
    have e : ∀ a b : BitVec 64, (W + a) - (W + b) = a - b := by intro a b; bv_omega
    simp only [envEntryM, at']
    rw [e]
    rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · decide
    · simp only [small]; decide
  w0 := by simp only [envEntryM]; exact ConLecheX86.Prove.View.u32At_replicate_zero _ _ _

variable [XHost]

theorem envAcc_envEntry {M : LMap} {W : BitVec 64} {L : Nat} (hW : WrOK W L) (hM : M.Is L) :
    ConLecheX86.Prove.Env.EnvAcc (envEntryM M W) := by
  have hlo := hM.small_le_endB
  have henv := hM.ok.inside (M.env, M.cEnv) (by simp [ConLecheX86.F2.Prove.F0.LayoutMap.areas,
    ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas])
  simp only at henv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [envEntryM, List.length_replicate]
  · exact ConLecheX86.F2.Prove.F0.LayoutM.wr_areaM hW hM M.env (8 * (M.cEnv / 8)) (by omega)
  · refine ConLecheX86.F2.Prove.F0.LayoutM.wr_areaM hW hM W_OVL (8 * (2 * C_OVL)) ?_
    have c : W_OVL + 8 * (2 * C_OVL) ≤ W_SMALL_MIN := by decide
    omega
  · refine ConLecheX86.F2.Prove.F0.LayoutM.wr_areaM hW hM W_OVLMAP (8 * 2 ^ C_OVLMAP_LOG) ?_
    have c : W_OVLMAP + 8 * 2 ^ C_OVLMAP_LOG ≤ W_SMALL_MIN := by decide
    omega
  · refine ConLecheX86.F2.Prove.F0.LayoutM.wr_areaM hW hM W_OVLREC (8 * (C_OVLREC / 8)) ?_
    have c : W_OVLREC + C_OVLREC ≤ W_SMALL_MIN := by decide
    omega

omit [XHost] in
/-- **Both maps clamp their table logs**. -/
theorem logsOK_of_is {M : LMap} {L : Nat} (hM : M.Is L) : M.LogsOK := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact full_logsOK
  · exact small_logsOK L

omit [XHost] in
/-- T1M's entry log is at most the map's largest (`logOf` clamps with `min`). -/
theorem lgT1M_le (M : LMap) (inl : Nat) : ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ≤ M.t1mMaxLog := by
  simp only [ConLecheX86.F2.Prove.F0.LayoutM.lgT1M, ConLecheX86.Prove.F0.Layout.logOf]
  exact Nat.min_le_right _ _

omit [XHost] in
/-- T2M's entry log is at most the map's largest. -/
theorem lgT2M_le (M : LMap) (inl : Nat) : ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ≤ M.t2mMaxLog := by
  simp only [ConLecheX86.F2.Prove.F0.LayoutM.lgT2M, ConLecheX86.Prove.F0.Layout.logOf]
  exact Nat.min_le_right _ _

/-- **`WholeAcc M` at the entry ghost, at the map's arena base**: `WholeAcc M S B` reads `B` in `StoreAcc2 B S x.img` and at T1M's bits, right below the arena. -/
theorem wholeAcc_entry_at {M : LMap} {W S B : BitVec 64} {L : Nat} {st : Store} {inl : Nat} {img : StoreImg2}
    {tv} {hs : List (BitVec 32)} {bt bf : BitVec 64} {lsp : List (BitVec 64)}
    {l : ConLecheX86.Prove.Kept.LImg} {li : ConLecheX86.Prove.F5.Read.LbvImg} {mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg}
    (hS : S = W) (hW : WrOK W L) (hM : M.Is L) (hwrap : W.toNat + M.endB ≤ 2 ^ 64)
    (hl : WrOK l.base (8 * l.ws.length)) (hli : li.acc S) (hmi : ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc S mi)
    (hB : B = at' W M.arena) (hsa : StoreAcc2 B S img) (hta : ConLecheX86.F2.Prove.View.wT.acc S tv) :
    ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B (wEntryM M W img tv hs st inl bt bf lsp l li mi) :=
  ⟨hsa, hta, envAcc_envEntry hW hM, hB ▸
    ConLecheX86.F2.Prove.View.EntryCellsM.keptAccW_keptEntry M hW hM hwrap hS
      (initAt_xLog_le (logsOK_of_is hM) st inl) (initAt_pairLog_le (logsOK_of_is hM) st inl)
      (initAt_sideLog_le (logsOK_of_is hM) st inl) (lgT1M_le M inl) (lgT2M_le M inl)
      bt bf lsp l hl li hli mi hmi⟩

/-- **`WholeRep M L2` at the entry ghost**. -/
theorem wholeRep_entry {M : LMap} {L : Nat} (hR : ConLecheX86.F2.Prove.ViewM.KeptOKWEntryM M)
    {L2 : ConLecheX86.Model.Lim2} {W : BitVec 64} {st : Store} {inl : Nat}
    {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2} {wk : Wk} {img : StoreImg2} {tv}
    {hs : List (BitVec 32)} {bt bf : BitVec 64} {lsp : List (BitVec 64)}
    {l : ConLecheX86.Prove.Kept.LImg} {li : ConLecheX86.Prove.F5.Read.LbvImg} {mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg}
    (hrs : σ.rs = initAt M st inl)
    (hfv : ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ = EnvV.ofT EnvT.empty wk)
    (hso : StoreImgOK2 st img) (htv : ConLecheX86.F2.Prove.View.wT.ok st img tv)
    (hh : ConLecheX86.Prove.View.hOKW (EnvV.ofT EnvT.empty wk) st hs)
    (hwk : WkOK st wk) (hdecl : ∀ h, st.declOf h = 0)
    (hflags : ∀ h n, st.decodeN h = some n →
      ConLecheX86.Prove.Store.u64At img.us (h + 4) =
        BitVec.ofNat 64 ((ConLecheX86.Link.flagOf n).toNat * 2 ^ 32))
    (hw2 : ∀ h, ((∃ e, st.node? h = some (.e e)) ∨ (∃ l, st.node? h = some (.l l))) → st.smallAt h = false →
      img.us.getD (h + 4) 0 = 0 ∧ img.us.getD (h + 5) 0 = 0)
    (hw3 : ∀ h, (∃ n ls, st.node? h = some (.e (.const n ls))) →
      img.us.getD (h + 6) 0 = 0 ∧ img.us.getD (h + 7) 0 = 0)
    (hlsp : lsp.length = M.cLimb / 8)
    (hMis : M.Is L) (hwrap : W.toNat + M.endB ≤ 2 ^ 64)
    (hwfit : (at' W M.walk).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hxm : (at' W M.xmap).toNat + 8 * 2 ^ (initAt M st inl).xLog < 2 ^ 64)
    (hxr : (at' W M.xrec).toNat + 8 * (4 * M.cXrec) < 2 ^ 64)
    (hpw : (at' W M.pair).toNat + 8 * (4 * 2 ^ (initAt M st inl).pairLog) < 2 ^ 64)
    (hllg : l.lg = (initAt M st inl).localLog) (hlle : l.lg ≤ 22)
    (hlLen : l.ws.length = 4 * 2 ^ l.lg) (hlwrap : l.base.toNat + 8 * l.ws.length < 2 ^ 64)
    (hlgen : l.gen = 1) (hlws : ∀ i, l.ws.getD i 0 = 0)
    (hbl : li.ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hbf : li.base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64)
    (hb0 : ∀ i, li.ws.getD i 0 = 0)
    (hrw : (at' W M.rulet).toNat + 8 * (2 * 2 ^ (initAt M st inl).sideLog) < 2 ^ 64)
    (hqw : (at' W M.leqv).toNat + 8 * (2 * 2 ^ (initAt M st inl).sideLog) < 2 ^ 64)
    (hal : W.toNat % 8 = 0) (hall : l.base.toNat % 8 = 0) (halbv : li.base.toNat % 8 = 0)
    (hlg1 : 4 ≤ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ∧ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ≤ 31)
    (hlg2 : 4 ≤ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ∧ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ≤ 31)
    (hlim1 : ConLecheX86.F2.Prove.F0.LayoutM.limOf (ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl) = L2.t1)
    (hlim2 : ConLecheX86.F2.Prove.F0.LayoutM.limOf (ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl) = L2.t2)
    (hal1 : (at' W M.t1m).toNat % 8 = 0) (hal2 : (at' W M.t2m).toNat % 8 = 0)
    (hw1 : (at' W M.t1m).toNat + 8 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl < 2 ^ 64)
    (hw2' : (at' W M.t2m).toNat + 8 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl < 2 ^ 64)
    (hhr : ConLecheX86.F2.Prove.Kept.PairHome.HRel mi.fr.home ∅) (hhn : mi.fr.home.num = 1)
    (hMore : ConLecheX86.F2.Prove.View.WholeM.KeptMore M (EnvV.ofT EnvT.empty wk)
      (wEntryM M W img tv hs st inl bt bf lsp l li mi).kept (initAt M st inl)) :
    ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ)
      (wEntryM M W img tv hs st inl bt bf lsp l li mi) σ.rs := by
  rw [hrs, hfv]
  have henv := ConLecheX86.F2.Prove.View.envOKWEntry wk st img (envEntryM M W) hso hwk hdecl hflags
    (envEntryW_envEntry hMis hwrap)
  have hovl : (EnvV.ofT EnvT.empty wk).ovl.length ≤ ConLecheX86.Model.Layout.C_OVL := by
    have h := henv.rep.n_le
    rw [henv.rep.ovl_len]
    simp only [ConLecheX86.Model.Layout.C_OVL, ConLecheX86.Prove.Env.COVL] at h ⊢
    omega
  have hoff : M.xmap % 8 = 0 ∧ M.xrec % 8 = 0 ∧ M.pair % 8 = 0 ∧ M.rulet % 8 = 0 ∧ M.leqv % 8 = 0 ∧
      M.walk % 8 = 0 ∧ (∃ m, M.cXrec = 2 * m) ∧ M.xmap < M.endB ∧ M.xrec < M.endB ∧ M.pair < M.endB ∧
      M.rulet < M.endB ∧ M.leqv < M.endB ∧ M.walk < M.endB := by
    rcases hMis with ⟨rfl, _⟩ | ⟨rfl, hsm, _⟩
    · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ⟨full.cXrec / 2, by decide⟩,
        by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨C_XREC_SM / 2, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [small, W_XMAP_SM, W_XREC_SM, W_PAIR_SM, W_RULET_SM, W_LEQV_SM, W_WALK_SM,
          W_ARENA_SM, C_XREC_SM]; try omega)
  have hat : ∀ o : Nat, o % 8 = 0 → o < M.endB → (at' W o).toNat % 8 = 0 := by
    intro o ho hoE
    rw [at'_toNat W o (by omega)]
    omega
  have halxm := hat M.xmap hoff.1 hoff.2.2.2.2.2.2.2.1
  have halxr := hat M.xrec hoff.2.1 hoff.2.2.2.2.2.2.2.2.1
  have halp := hat M.pair hoff.2.2.1 hoff.2.2.2.2.2.2.2.2.2.1
  have halr := hat M.rulet hoff.2.2.2.1 hoff.2.2.2.2.2.2.2.2.2.2.1
  have halq := hat M.leqv hoff.2.2.2.2.1 hoff.2.2.2.2.2.2.2.2.2.2.2.1
  have halw := hat M.walk hoff.2.2.2.2.2.1 hoff.2.2.2.2.2.2.2.2.2.2.2.2
  have hxre := hoff.2.2.2.2.2.2.1
  have hlgx : 3 ≤ (initAt M st inl).xLog := by
    show 3 ≤ xLogAt M.xmapMaxLog inl
    simp only [xLogAt, C_XMAP_MINLOG]; omega
  have hlgp : 1 ≤ (initAt M st inl).pairLog := by
    show 1 ≤ pairLogAt M.pairMaxLog inl
    simp only [pairLogAt, C_PAIR_MINLOG]; omega
  have hlgs : 2 ≤ (initAt M st inl).sideLog := by
    show 2 ≤ sideLogAt M.sideMaxLog inl
    simp only [sideLogAt, C_SIDE_MINLOG]; omega
  have hlgl : 1 ≤ l.lg := by
    rw [hllg]
    show 1 ≤ ConLecheX86.Model.localLogOfF2 inl
    simp only [ConLecheX86.Model.localLogOfF2]; omega
  exact ⟨hso, htv, henv, hh,
    hR L2 _ st inl img _ hovl hso hw2 hw3
      (ConLecheX86.F2.Prove.View.EntryCellsM.keptEntryW_keptEntry M W (initAt M st inl) bt bf lsp hlsp hwfit
        hxm hxr hpw hllg hlle hlLen hlwrap hlgen hlws hbl hbf hb0
        halxm halxr halp halr halq halw hall halbv hlgx hlgp hlgs hlgl hxre hrw hqw
        hlg1 hlg2 hlim1 hlim2 hal1 hal2 hw1 hw2' hhr hhn), hMore⟩

theorem pureW_entry {L2 : ConLecheX86.Model.Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2) {M : LMap}
    {W S B : BitVec 64} {st : Store} {inl : Nat} {img : StoreImg2} {tv}
    {hs : List (BitVec 32)} {bt bf : BitVec 64} {lsp : List (BitVec 64)}
    {l : ConLecheX86.Prove.Kept.LImg} {li : ConLecheX86.Prove.F5.Read.LbvImg} {mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg}
    {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2}
    (lim : BitVec 64) (phi : Nat) (o : O.O)
    (hrep : ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ)
      (wEntryM M W img tv hs st inl bt bf lsp l li mi) σ.rs)
    (hacc : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
      ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B (wEntryM M W img tv hs st inl bt bf lsp l li mi))
    (hphi : phi ≤ ConLecheX86.Prove.F7.fuelTop)
    (hhs : 8192 + 4 * hs.length ≤ M.endB)
    (hz : ConLecheX86.Prove.Store.TabsZeroOK2 img tv.gen) (hc : σ.rs.store.ctx = []) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ
      ⟨wEntryM M W img tv hs st inl bt bf lsp l li mi, lim, phi, o⟩ :=
  ⟨hrep, hacc, hphi, hhs, hz, hc⟩

omit [XHost] in
theorem initAt_memos {M : LMap} {st : Store} {inl : Nat} (e : Bool) (sl : Slot) (key : Handle) :
    (((initAt M st inl).memos e).get sl).get? key = none := by
  cases e <;> cases sl <;>
    simp only [RState.memos, MemoSet.get, RState.getU, initAt, Memo.get?_empty,
      ConLecheX86.Prove.View.empty_xrec] <;>
    rfl

omit [XHost] in
theorem initAt_lsimp {M : LMap} {st : Store} {inl : Nat} (u : Handle) :
    (initAt M st inl).lsimp.get? u = none := by simp [initAt, Memo.get?_empty]

omit [XHost] in
theorem initAt_constTy {M : LMap} {st : Store} {inl : Nat} (h : Handle) :
    (initAt M st inl).constTy.get? h = none := by simp [initAt, Memo.get?_empty]

omit [XHost] in
theorem initAt_constVal {M : LMap} {st : Store} {inl : Nat} (h : Handle) :
    (initAt M st inl).constVal.get? h = none := by simp [initAt, Memo.get?_empty]

omit [XHost] in
theorem initAt_ruleC {M : LMap} {st : Store} {inl : Nat} (i : Nat) :
    (initAt M st inl).ruleC[i]? = none := by simp [initAt]

omit [XHost] in
theorem initAt_ruleBody {M : LMap} {st : Store} {inl : Nat} (key : Handle × Handle × Handle) :
    (initAt M st inl).ruleBody.get? key = none := by
  simp only [RState.ruleBody, initAt_ruleC]

omit [XHost] in
theorem initAt_maxNatSize {M : LMap} {st : Store} {inl : Nat} :
    (initAt M st inl).maxNatSize = ConLeche.Cached.maxNatSizeDefault := rfl

omit [XHost] in
theorem keptMore_initAt {M : LMap} {fe : EnvV} {k : ConLecheX86.F2.Prove.View.KeptW} {st : Store} {inl : Nat}
    {env : Env} {pb xb xl ab hb : BitVec 64}
    (hwb : k.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hlsp : k.lsp.length = ConLecheX86.Model.Layout.C_LIMB / 8)
    (hbools : ∃ nil : Handle, st.node? nil = some (.ls []) ∧
      st.node? k.bt.toNat = some (.e (.const (fe.wk.get .boolTrueName) nil)) ∧
      st.node? k.bf.toNat = some (.e (.const (fe.wk.get .boolFalseName) nil)))
    (hdecl : ∀ h, st.declOf h = 0)
    (hnat : st.natRes = false) (hstr : st.strRes = (false, false))
    (hlr : k.lr.toNat % 2 ^ 8 = 0)
    (hctx : st.ctx = []) (hok : EnvOK st fe.base env) (hwk : WkOK st fe.wk)
    (hres : ConLecheX86.Model.Store.ResOK env st)
    (hmz : k.mem.ws = List.replicate k.mem.ws.length 0) (hmz2 : k.mem.ws2 = List.replicate k.mem.ws2.length 0)
    (hmz3 : k.mem.ws3 = List.replicate ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS 0)
    (hmg : ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom k.mem) (hmf : k.mem.fr = ConLecheX86.F2.Prove.Kept.MemoTable.frEntry pb xb xl ab hb)
    (hpb : pb.toNat + 8 * ConLecheX86.Hand.Kept.FrPwm.PWM_WORDS < 2 ^ 64) (hab : ab.toNat + 33554432 < 2 ^ 64) (hxr : xl.toNat - xb.toNat = M.cXstk) :
    ConLecheX86.F2.Prove.View.KeptMore fe k (initAt M st inl) :=
  ConLecheX86.F2.Prove.View.keptMore_entry (env := env) (fun e sl key => initAt_memos e sl key) (fun p => by simp only [RState.getW, initAt, ConLecheX86.Prove.View.empty_xrec]; rfl)
    (fun u => initAt_lsimp u) (fun h => initAt_constTy h) (fun h => initAt_constVal h)
    (fun key => initAt_ruleBody key) hwb hlsp initAt_maxNatSize hbools hdecl hnat hstr hlr hctx hok hwk hres
    ⟨⟨ConLecheX86.F2.Prove.Kept.MemoTable.TblOK.replicate hmz hmz2 hmz3 hmg, by
      rw [hmz2]
      exact ConLecheX86.F2.Prove.Kept.MemoTable.LrInv.zero _ _⟩, by
      rw [hmf]
      exact ConLecheX86.F2.Prove.Kept.MemoTable.FrOK.entry hpb hab _ _
        (by rw [hxr]; exact ConLecheX86.F2.Prove.F0.LayoutMap.initAt_hm M st inl)
        (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_strict M st inl) (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_opened M st inl)
        (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_lows M st inl)⟩

/-- **`WholeRep M L2` at the entry ghost with `KeptMore M` discharged**. -/
theorem wholeRep_entry_of_store {M : LMap} {L : Nat} (hR : ConLecheX86.F2.Prove.ViewM.KeptOKWEntryM M)
    {L2 : ConLecheX86.Model.Lim2} {W : BitVec 64} {st : Store} {inl : Nat}
    {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2} {wk : Wk} {img : StoreImg2} {tv}
    {hs : List (BitVec 32)} {bt bf : BitVec 64} {lsp : List (BitVec 64)}
    {l : ConLecheX86.Prove.Kept.LImg} {li : ConLecheX86.Prove.F5.Read.LbvImg} {mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg} {env : Env}
    {pb xb xl ab hb : BitVec 64}
    (hrs : σ.rs = initAt M st inl)
    (hfv : ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ = EnvV.ofT EnvT.empty wk)
    (hso : StoreImgOK2 st img) (htv : ConLecheX86.F2.Prove.View.wT.ok st img tv)
    (hh : ConLecheX86.Prove.View.hOKW (EnvV.ofT EnvT.empty wk) st hs)
    (hwk : WkOK st wk) (hdecl : ∀ h, st.declOf h = 0)
    (hflags : ∀ h n, st.decodeN h = some n →
      ConLecheX86.Prove.Store.u64At img.us (h + 4) =
        BitVec.ofNat 64 ((ConLecheX86.Link.flagOf n).toNat * 2 ^ 32))
    (hw2 : ∀ h, ((∃ e, st.node? h = some (.e e)) ∨ (∃ l, st.node? h = some (.l l))) → st.smallAt h = false →
      img.us.getD (h + 4) 0 = 0 ∧ img.us.getD (h + 5) 0 = 0)
    (hw3 : ∀ h, (∃ n ls, st.node? h = some (.e (.const n ls))) →
      img.us.getD (h + 6) 0 = 0 ∧ img.us.getD (h + 7) 0 = 0)
    (hlsp : lsp.length = M.cLimb / 8)
    (hMis : M.Is L) (hwrap : W.toNat + M.endB ≤ 2 ^ 64)
    (hwfit : (at' W M.walk).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hxm : (at' W M.xmap).toNat + 8 * 2 ^ (initAt M st inl).xLog < 2 ^ 64)
    (hxr : (at' W M.xrec).toNat + 8 * (4 * M.cXrec) < 2 ^ 64)
    (hpw : (at' W M.pair).toNat + 8 * (4 * 2 ^ (initAt M st inl).pairLog) < 2 ^ 64)
    (hllg : l.lg = (initAt M st inl).localLog) (hlle : l.lg ≤ 22)
    (hlLen : l.ws.length = 4 * 2 ^ l.lg) (hlwrap : l.base.toNat + 8 * l.ws.length < 2 ^ 64)
    (hlgen : l.gen = 1) (hlws : ∀ i, l.ws.getD i 0 = 0)
    (hbl : li.ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hbf : li.base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64)
    (hb0 : ∀ i, li.ws.getD i 0 = 0)
    (hrw : (at' W M.rulet).toNat + 8 * (2 * 2 ^ (initAt M st inl).sideLog) < 2 ^ 64)
    (hqw : (at' W M.leqv).toNat + 8 * (2 * 2 ^ (initAt M st inl).sideLog) < 2 ^ 64)
    (hal : W.toNat % 8 = 0) (hall : l.base.toNat % 8 = 0) (halbv : li.base.toNat % 8 = 0)
    (hlg1 : 4 ≤ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ∧ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ≤ 31)
    (hlg2 : 4 ≤ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ∧ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ≤ 31)
    (hlim1 : ConLecheX86.F2.Prove.F0.LayoutM.limOf (ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl) = L2.t1)
    (hlim2 : ConLecheX86.F2.Prove.F0.LayoutM.limOf (ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl) = L2.t2)
    (hal1 : (at' W M.t1m).toNat % 8 = 0) (hal2 : (at' W M.t2m).toNat % 8 = 0)
    (hw1 : (at' W M.t1m).toNat + 8 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl < 2 ^ 64)
    (hw2' : (at' W M.t2m).toNat + 8 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl < 2 ^ 64)
    (hbools : ∃ nil : Handle, st.node? nil = some (.ls []) ∧
      st.node? bt.toNat = some (.e (.const ((EnvV.ofT EnvT.empty wk).wk.get .boolTrueName) nil)) ∧
      st.node? bf.toNat = some (.e (.const ((EnvV.ofT EnvT.empty wk).wk.get .boolFalseName) nil)))
    (hnat : st.natRes = false) (hstr : st.strRes = (false, false))
    (hctx : st.ctx = []) (hok : EnvOK st (EnvV.ofT EnvT.empty wk).base env)
    (hres : ConLecheX86.Model.Store.ResOK env st)
    (hmz : mi.ws = List.replicate mi.ws.length 0) (hmz2 : mi.ws2 = List.replicate mi.ws2.length 0)
    (hmz3 : mi.ws3 = List.replicate ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS 0)
    (hmg : ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom mi) (hmf : mi.fr = ConLecheX86.F2.Prove.Kept.MemoTable.frEntry pb xb xl ab hb)
    (hpb : pb.toNat + 8 * ConLecheX86.Hand.Kept.FrPwm.PWM_WORDS < 2 ^ 64) (hab : ab.toNat + 33554432 < 2 ^ 64) (hxsz : xl.toNat - xb.toNat = M.cXstk)
    (hhb : hb.toNat + 8 * ConLecheX86.Hand.Kept.FrHome.HOME_WORDS < 2 ^ 64) :
    ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ)
      (wEntryM M W img tv hs st inl bt bf lsp l li mi) σ.rs :=
  wholeRep_entry hR hrs hfv hso htv hh hwk hdecl hflags hw2 hw3 hlsp hMis hwrap hwfit hxm hxr hpw
    hllg hlle hlLen hlwrap hlgen hlws hbl hbf hb0 hrw hqw hal hall halbv
    hlg1 hlg2 hlim1 hlim2 hal1 hal2 hw1 hw2' (by rw [hmf]; exact ConLecheX86.Hand.Kept.FrHome.entry_rel hhb) (by rw [hmf]; rfl)
    (ConLecheX86.F2.Prove.View.WholeM.keptMore_ofOld (ConLecheX86.Model.Layout.C_LIMB / 8)
      (keptMore_initAt (env := env) hwfit List.length_replicate hbools hdecl hnat hstr rfl hctx hok hwk hres hmz hmz2 hmz3 hmg hmf hpb hab hxsz)
      hlsp)

end ConLecheX86.F2.Compose.FrPostM
