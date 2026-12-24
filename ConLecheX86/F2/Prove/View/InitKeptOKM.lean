import ConLecheX86.F2.Prove.View.InitKeptOK
import ConLecheX86.F2.Prove.View.InitWholeM

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.F0

namespace ConLecheX86.F2.Prove.ViewM

open ConLecheX86.Prove.View (occ_of_zero XInv.init ruleCellOf_of_zero leqvCellOf_of_zero LeqvVals.init
  stampsLe_init lbvOK_of_zero IsConstN IsLevelN)

/-! ## The map's capacities -/

theorem caps_of_is {M : LayoutMap.LMap} {L : Nat} (h : M.Is L) :
    1 ≤ M.cXrec ∧ M.cXrec ≤ ConLecheX86.Prove.Kept.cXrec ∧
      M.xmapMaxLog ≤ ConLecheX86.F2.Model.Layout.C_XMAP_MAXLOG ∧
      M.pairMaxLog ≤ ConLecheX86.F2.Model.Layout.C_PAIR_MAXLOG ∧
      M.sideMaxLog ≤ ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _, _⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by show 1 ≤ ConLecheX86.F2.Model.Layout.C_XREC_SM; decide,
      by show ConLecheX86.F2.Model.Layout.C_XREC_SM ≤ ConLecheX86.Prove.Kept.cXrec; decide,
      by show ConLecheX86.F2.Model.Layout.C_XMAP_MAXLOG_SM ≤ ConLecheX86.F2.Model.Layout.C_XMAP_MAXLOG; decide,
      by show ConLecheX86.F2.Model.Layout.C_PAIR_MAXLOG_SM ≤ ConLecheX86.F2.Model.Layout.C_PAIR_MAXLOG; decide,
      by show ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG_SM ≤ ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG; decide⟩

/-! ## The three clamped sizes at the map -/

theorem xLog_le {M : LayoutMap.LMap} (hxm : M.xmapMaxLog ≤ ConLecheX86.F2.Model.Layout.C_XMAP_MAXLOG)
    (st : Store) (inl : Nat) : (LayoutMap.initAt M st inl).xLog ≤ 31 := by
  have h1 : ConLecheX86.F2.Model.Layout.C_XMAP_MINLOG = 24 := rfl
  have h2 : ConLecheX86.F2.Model.Layout.C_XMAP_MAXLOG = 31 := rfl
  simp only [LayoutMap.initAt, LayoutMap.xLogAt]
  lia

theorem pairLog_le {M : LayoutMap.LMap} (hpm : M.pairMaxLog ≤ ConLecheX86.F2.Model.Layout.C_PAIR_MAXLOG)
    (st : Store) (inl : Nat) : (LayoutMap.initAt M st inl).pairLog ≤ 26 := by
  have h1 : ConLecheX86.F2.Model.Layout.C_PAIR_MINLOG = 16 := rfl
  have h2 : ConLecheX86.F2.Model.Layout.C_PAIR_MAXLOG = 26 := rfl
  simp only [LayoutMap.initAt, LayoutMap.pairLogAt]
  lia

theorem sideLog_le {M : LayoutMap.LMap} (hsm : M.sideMaxLog ≤ ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG)
    (st : Store) (inl : Nat) : (LayoutMap.initAt M st inl).sideLog ≤ 56 := by
  have h1 : ConLecheX86.F2.Model.Layout.C_SIDE_MINLOG = 10 := rfl
  have h2 : ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG = 24 := rfl
  simp only [LayoutMap.initAt, LayoutMap.sideLogAt]
  lia

theorem xLog_ge {M : LayoutMap.LMap} (st : Store) (inl : Nat) :
    16 ≤ (LayoutMap.initAt M st inl).xLog := by
  have h1 : ConLecheX86.F2.Model.Layout.C_XMAP_MINLOG = 24 := rfl
  simp only [LayoutMap.initAt, LayoutMap.xLogAt]
  lia

theorem sideLog_ge {M : LayoutMap.LMap} (st : Store) (inl : Nat) :
    10 ≤ (LayoutMap.initAt M st inl).sideLog := by
  have h1 : ConLecheX86.F2.Model.Layout.C_SIDE_MINLOG = 10 := rfl
  simp only [LayoutMap.initAt, LayoutMap.sideLogAt]
  lia

/-! ## The four shape records at the map -/

theorem XOK.initAt {M : LayoutMap.LMap} {st : Store} {inl : Nat} {t : XImg}
    (hxc1 : 1 ≤ M.cXrec) (hxc2 : M.cXrec ≤ ConLecheX86.Prove.Kept.cXrec)
    (hxm : M.xmapMaxLog ≤ ConLecheX86.F2.Model.Layout.C_XMAP_MAXLOG)
    (hlg : t.lg = (LayoutMap.initAt M st inl).xLog) (hcount : t.count = 0)
    (htop : t.top = t.count + 1) (hlimit : t.limit = 2 ^ (LayoutMap.initAt M st inl).xLog / 2)
    (hz : ∀ i, t.slots.getD i 0#64 = 0#64) (hslen : t.slots.length = t.n)
    (hrlen : t.recs.length = 4 * M.cXrec) (hrlim : t.rlim = M.cXrec)
    (hmwrap : t.mbase.toNat + 8 * t.slots.length < 2 ^ 64)
    (hrwrap : t.rbase.toNat + 8 * t.recs.length < 2 ^ 64) (hsh : t.ord = some ConLecheX86.Prove.Kept.Path.turnX := by rfl) : XOK t where
  lg_pos := by have := xLog_ge (M := M) st inl; lia
  lg_le := by have := xLog_le hxm st inl; lia
  len := hslen
  count := by rw [hcount, occ_of_zero hz]
  limit := by lia
  limit_lt := by
    have hge := xLog_ge (M := M) st inl
    have hn : t.n = 2 ^ (LayoutMap.initAt M st inl).xLog := by
      rw [show t.n = 2 ^ t.lg from rfl, hlg]
    rw [hlimit, hn]
    exact Nat.div_lt_self (Nat.two_pow_pos _) (by lia)
  idx i _ hne := absurd (show t.slot i = 0#64 from hz i) hne
  top_pos := by lia
  top_le := by lia
  rlim_le := by lia
  rlen := by rw [hrlim]; exact hrlen
  mwrap := hmwrap
  rwrap := hrwrap
  ord := hsh
  key i _ hne := absurd (show t.slot i = 0#64 from hz i) hne

theorem PairOK.initAt {M : LayoutMap.LMap} {st : Store} {inl : Nat} {p : PairImg}
    (hpm : M.pairMaxLog ≤ ConLecheX86.F2.Model.Layout.C_PAIR_MAXLOG)
    (hlg : p.lg = (LayoutMap.initAt M st inl).pairLog)
    (hlen : p.ws.length = 4 * p.n) (hwrap : p.base.toNat + 8 * p.ws.length < 2 ^ 64) : PairOK p where
  lg_le := by have := pairLog_le hpm st inl; lia
  len := hlen
  wrap := hwrap

theorem DOK.initAt {M : LayoutMap.LMap} {st : Store} {inl : Nat} {t : DImg}
    (hsm : M.sideMaxLog ≤ ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG)
    (hlg : t.lg = (LayoutMap.initAt M st inl).sideLog)
    (hlen : t.ws.length = 2 * 2 ^ t.lg) : DOK t where
  lg_pos := by have := sideLog_ge (M := M) st inl; lia
  lg_le := by have := sideLog_le hsm st inl; lia
  len := hlen

/-! ## The relations at the map -/

theorem T12Rel.initAt {M : LayoutMap.LMap} {L2 : Lim2} {st : Store} {inl : Nat} {us : List (BitVec 32)}
    {t1m t2m : SideImg}
    (hz4 : ∀ h, IsE st h → st.smallAt h = false → us.getD (h + 4) 0#32 = 0#32)
    (hz5 : ∀ h, IsE st h → st.smallAt h = false → us.getD (h + 5) 0#32 = 0#32)
    (hs1 : SideView st (fun _ => none) t1m) (hs2 : SideView st (fun _ => none) t2m)
    (hc1 : t1m.count = 0) (hc2 : t2m.count = 0) (hl1 : t1m.limit = L2.t1) (hl2 : t2m.limit = L2.t2)
    (hok1 : T1OK t1m) (hsh2 : t2m.ord = some ConLecheX86.Prove.Kept.Path.turn2) :
    ConLecheX86.F2.Prove.Kept.T12Rel L2 (LayoutMap.initAt M st inl) us t1m t2m where
  t1ok := hok1
  sh2 := hsh2
  t1 h hh hs := by
    rw [hz4 h hh hs]
    exact Memo.get?_empty
  t2 h hh hs := by
    rw [ConLecheX86.F2.Prove.Kept.w2hi_zero (st := (LayoutMap.initAt M st inl).store) (hz5 h hh hs)]
    exact Memo.get?_empty
  pl := fun p v h => by simp [LayoutMap.initAt] at h
  side1 := by simpa [LayoutMap.initAt, Memo.get?_empty] using hs1
  side2 := by simpa [LayoutMap.initAt, Memo.get?_empty] using hs2
  cnt1 := by
    rw [hc1]; simp only [RState.cnt1, LayoutMap.initAt, Memo.smallCount]
    first
    | simp [Std.HashMap.filter_empty]
    | exact (Nat.le_zero.mp (Std.HashMap.size_filter_le_size.trans (by simp))).symm
    | exact (Nat.le_zero.mp (Std.HashMap.size_empty ▸ Std.HashMap.size_filter_le_size)).symm
    | (have h0 := @Std.HashMap.size_filter_le_size; simp_all)
  cnt2 := by
    rw [hc2]; simp only [RState.cnt2, LayoutMap.initAt, Memo.smallCount]
    first
    | simp [Std.HashMap.filter_empty]
    | exact (Nat.le_zero.mp (Std.HashMap.size_filter_le_size.trans (by simp))).symm
    | exact (Nat.le_zero.mp (Std.HashMap.size_empty ▸ Std.HashMap.size_filter_le_size)).symm
    | (have h0 := @Std.HashMap.size_filter_le_size; simp_all)
  lim1 := hl1
  lim2 := hl2
  t1dom h hs := by simp [LayoutMap.initAt, Memo.get?_empty] at hs
  t2dom h hs := by simp [LayoutMap.initAt, Memo.get?_empty] at hs

theorem KRel.initAt {M : LayoutMap.LMap} {L2 : Lim2} {st : Store} {inl : Nat} {us : List (BitVec 32)}
    {t1m t2m : SideImg} {t : XImg} {p : PairImg} {h : ConLecheX86.F2.Prove.Kept.PairHome.HImg}
    (hz4 : ∀ h, IsE st h → st.smallAt h = false → us.getD (h + 4) 0#32 = 0#32)
    (hz5 : ∀ h, IsE st h → st.smallAt h = false → us.getD (h + 5) 0#32 = 0#32)
    (hs1 : SideView st (fun _ => none) t1m) (hs2 : SideView st (fun _ => none) t2m)
    (hc1 : t1m.count = 0) (hc2 : t2m.count = 0) (hl1 : t1m.limit = L2.t1) (hl2 : t2m.limit = L2.t2)
    (hok1 : T1OK t1m) (hsh2 : t2m.ord = some ConLecheX86.Prove.Kept.Path.turn2)
    (hxok : XOK t) (hxinv : XInv t) (hxz : ∀ i, i < t.n → t.slot i = 0#64)
    (hxlg : t.lg = (LayoutMap.initAt M st inl).xLog)
    (hxlim : t.limit = 2 ^ (LayoutMap.initAt M st inl).xLog / 2) (hxcount : t.count = 0)
    (hxtop : t.top = 1) (hxrlim : t.rlim = M.cXrec)
    (hpok : PairOK p) (hrel : ConLecheX86.F2.Prove.Kept.PairHome.HRel h ∅) (hnum : h.num = 1)
    (hplg : p.lg = (LayoutMap.initAt M st inl).pairLog) (hpz : ∀ j, j < 4 * p.n → p.word j = 0#64)
    (hm2 : t.m2 = ∅) (hoff : t.off2 = false) :
    ConLecheX86.F2.Prove.Kept.KRel L2 (LayoutMap.initAt M st inl) us t1m t2m t p h :=
  ConLecheX86.F2.Prove.Kept.KRel.of_empty (T12Rel.initAt hz4 hz5 hs1 hs2 hc1 hc2 hl1 hl2 hok1 hsh2) rfl rfl hm2 hoff hxok hxinv hxz
    hxlg hxlim hxcount hxtop hxrlim rfl hpok hrel hnum (Nat.zero_le _) hplg hpz

theorem T89Rel.initAt {M : LayoutMap.LMap} {st : Store} {inl : Nat} {us : List (BitVec 32)}
    (hz : ∀ h, IsConstN st h → us.getD (h + 6) 0#32 = 0#32 ∧ us.getD (h + 7) 0#32 = 0#32) :
    ConLecheX86.F2.Prove.View.T89Rel (LayoutMap.initAt M st inl) us where
  ty h hh := by rw [(hz h hh).1]; exact Memo.get?_empty
  val h hh := by rw [(hz h hh).2]; exact Memo.get?_empty
  tydom h hs := by simp [LayoutMap.initAt, Memo.get?_empty] at hs
  valdom h hs := by simp [LayoutMap.initAt, Memo.get?_empty] at hs

theorem T11Rel.initAt {M : LayoutMap.LMap} {st : Store} {inl : Nat} {us : List (BitVec 32)}
    (hz : ∀ h, IsLevelN st h → us.getD (h + 4) 0#32 = 0#32) :
    ConLecheX86.F2.Prove.View.T11Rel (LayoutMap.initAt M st inl) us where
  simp h hh := by rw [hz h hh]; exact Memo.get?_empty
  dom h hs := by simp [LayoutMap.initAt, Memo.get?_empty] at hs
  lnz _ := Memo.get?_empty

theorem SideRel.initAt {M : LayoutMap.LMap} {st : Store} {inl : Nat} {r q : DImg}
    (hsm : M.sideMaxLog ≤ ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG)
    (hrlg : r.lg = (LayoutMap.initAt M st inl).sideLog)
    (hqlg : q.lg = (LayoutMap.initAt M st inl).sideLog) (hrlen : r.ws.length = 2 * 2 ^ r.lg)
    (hqlen : q.ws.length = 2 * 2 ^ q.lg) (hrz : ∀ i, r.ws.getD i 0#64 = 0#64)
    (hqz : ∀ i, q.ws.getD i 0#64 = 0#64) (hsl : r.spare.length = 65536) (hsz : ∀ i, r.spare.getD i 0#64 = 0#64) :
    ConLecheX86.Prove.View.SideRel (LayoutMap.initAt M st inl) r q where
  spare := ConLecheX86.Prove.View.SpareRel.of_empty rfl hsl hsz
  rlg := hrlg
  qlg := hqlg
  rshape := DOK.initAt hsm hrlg hrlen
  qshape := DOK.initAt hsm hqlg hqlen
  rule i := by
    rw [ruleCellOf_of_zero hrz i, ite_self]
    exact Std.HashMap.getElem?_empty
  leqv i := by
    rw [leqvCellOf_of_zero hqz i, ite_self]
    exact Std.HashMap.getElem?_empty

theorem locRel_initAt {M : LayoutMap.LMap} {st : Store} {inl : Nat} {l : LImg}
    (hlg : l.lg = (LayoutMap.initAt M st inl).localLog)
    (hle : l.lg ≤ 22) (hlen : l.ws.length = 4 * 2 ^ l.lg) (hwrap : l.base.toNat + 8 * l.ws.length < 2 ^ 64)
    (hgen : l.gen = 1) (hz : ∀ i, l.ws.getD i 0#64 = 0#64) : LocRel (LayoutMap.initAt M st inl) l where
  ok := ⟨hle, hlen, by rw [hgen]; decide, hwrap⟩
  lg := hlg
  gen := hgen
  gen_lt := by show 1 < 2 ^ 29; decide
  gen_pos := Nat.le_refl 1
  sets j _ := by
    rw [LImg.decSet, if_pos ⟨hz _, hz _⟩]
    exact Std.HashMap.getElem?_empty
  big _ _ := Std.HashMap.getElem?_empty

/-! ## The target -/

theorem keptOKW_entry_ofM {M : LayoutMap.LMap} {L2 : Lim2} (fe : EnvV) {st : Store} {inl : Nat}
    {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    (hxc1 : 1 ≤ M.cXrec) (hxc2 : M.cXrec ≤ ConLecheX86.Prove.Kept.cXrec)
    (hxm : M.xmapMaxLog ≤ ConLecheX86.F2.Model.Layout.C_XMAP_MAXLOG)
    (hpm : M.pairMaxLog ≤ ConLecheX86.F2.Model.Layout.C_PAIR_MAXLOG)
    (hsm : M.sideMaxLog ≤ ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG)
    (hw2 : ∀ h, ((∃ e, st.node? h = some (.e e)) ∨ (∃ l, st.node? h = some (.l l))) → st.smallAt h = false →
      img.us.getD (h + 4) 0 = 0 ∧ img.us.getD (h + 5) 0 = 0)
    (hw3 : ∀ h, (∃ n ls, st.node? h = some (.e (.const n ls))) →
      img.us.getD (h + 6) 0 = 0 ∧ img.us.getD (h + 7) 0 = 0)
    (xlg : k.x.lg = (LayoutMap.initAt M st inl).xLog) (xcount : k.x.count = 0)
    (xtop : k.x.top = k.x.count + 1)
    (xlimit : k.x.limit = 2 ^ (LayoutMap.initAt M st inl).xLog / 2)
    (xslots : ∀ i, k.x.slots.getD i 0#64 = 0#64)
    (xslen : k.x.slots.length = k.x.n) (xrlen : k.x.recs.length = 4 * M.cXrec)
    (xrlim : k.x.rlim = M.cXrec)
    (xmwrap : k.x.mbase.toNat + 8 * k.x.slots.length < 2 ^ 64)
    (xrwrap : k.x.rbase.toNat + 8 * k.x.recs.length < 2 ^ 64)
    (xsh : k.x.ord = some ConLecheX86.Prove.Kept.Path.turnX)
    (plg : k.p.lg = (LayoutMap.initAt M st inl).pairLog) (pws : ∀ i, k.p.ws.getD i 0#64 = 0#64)
    (plen : k.p.ws.length = 4 * k.p.n) (pwrap : k.p.base.toNat + 8 * k.p.ws.length < 2 ^ 64)
    (rlg : k.rule.lg = (LayoutMap.initAt M st inl).sideLog) (rws : ∀ i, k.rule.ws.getD i 0#64 = 0#64)
    (rlen : k.rule.ws.length = 2 * 2 ^ k.rule.lg)
    (qlg : k.leqv.lg = (LayoutMap.initAt M st inl).sideLog) (qws : ∀ i, k.leqv.ws.getD i 0#64 = 0#64)
    (qlen : k.leqv.ws.length = 2 * 2 ^ k.leqv.lg)
    (walkLen : k.walk.length = ConLecheX86.Prove.Walk.aWords) (walk0 : ∀ i, k.walk.getD i 0#64 = 0#64)
    (gen0 : k.gen = 0)
    (llg : k.l.lg = (LayoutMap.initAt M st inl).localLog) (lle : k.l.lg ≤ 22)
    (lLen : k.l.ws.length = 4 * 2 ^ k.l.lg)
    (lwrap : k.l.base.toNat + 8 * k.l.ws.length < 2 ^ 64) (lgen1 : k.l.gen = 1)
    (lws : ∀ i, k.l.ws.getD i 0#64 = 0#64) (hovl : fe.ovl.length ≤ C_OVL)
    (lbvLen : k.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (lbvFit : k.lbvB.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64)
    (lbv0 : ∀ i, k.lbv.getD i 0#64 = 0#64)
    (t1count : k.t1m.count = 0) (t1slots : ∀ i, k.t1m.slots.getD i 0 = 0) (t1len : k.t1m.slots.length = k.t1m.n)
    (t1lg : 4 ≤ k.t1m.lg ∧ k.t1m.lg ≤ 31) (t1limLt : k.t1m.limit < k.t1m.n)
    (t1wrap : k.t1m.base.toNat + 8 * k.t1m.slots.length < 2 ^ 64) (t1lim : k.t1m.limit = L2.t1)
    (t2count : k.t2m.count = 0) (t2slots : ∀ i, k.t2m.slots.getD i 0 = 0) (t2len : k.t2m.slots.length = k.t2m.n)
    (t2lg : 4 ≤ k.t2m.lg ∧ k.t2m.lg ≤ 31) (t2limLt : k.t2m.limit < k.t2m.n)
    (t2wrap : k.t2m.base.toNat + 8 * k.t2m.slots.length < 2 ^ 64) (t2lim : k.t2m.limit = L2.t2)
    (t1sh : k.t1m.ord = some ConLecheX86.Prove.Kept.Path.turn1) (t1bits : k.t1m.bits.length = bitWords) (t2sh : k.t2m.ord = some ConLecheX86.Prove.Kept.Path.turn2)
    (hgeom : ConLecheX86.F2.Prove.View.KeptGeomOK k.x k.p k.rule k.leqv k.l k.lbvB k.wb k.t1m k.t2m)
    (hhr : ConLecheX86.F2.Prove.Kept.PairHome.HRel k.mem.fr.home ∅) (hhn : k.mem.fr.home.num = 1)
    (hm2 : k.x.m2 = ∅) (hoff : k.x.off2 = false) (hln : k.mem.fr.len = BitVec.ofNat 32 fe.ovl.length) (hsl : k.rule.spare.length = 65536) (hsz : ∀ i, k.rule.spare.getD i 0#64 = 0#64) :
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe img k (LayoutMap.initAt M st inl) where
  krel := KRel.initAt
    (fun h hh hs => (hw2 h (Or.inl hh) hs).1) (fun h hh hs => (hw2 h (Or.inl hh) hs).2)
    (ConLecheX86.F2.Prove.View.sideView_entry t1count t1slots t1len ⟨by lia, t1lg.2⟩ t1limLt t1wrap)
    (ConLecheX86.F2.Prove.View.sideView_entry t2count t2slots t2len ⟨by lia, t2lg.2⟩ t2limLt t2wrap)
    t1count t2count t1lim t2lim
    (T1OK.empty (ConLecheX86.F2.Prove.View.sideView_entry (st := st) t1count t1slots t1len ⟨by lia, t1lg.2⟩ t1limLt t1wrap).ok t1sh t1bits (fun i _ => t1slots i)) t2sh
    (XOK.initAt hxc1 hxc2 hxm xlg xcount xtop xlimit xslots xslen xrlen xrlim xmwrap xrwrap xsh)
    (XInv.init xslots) (fun i _ => xslots i) xlg xlimit xcount (by lia) xrlim
    (PairOK.initAt hpm plg plen pwrap) hhr hhn plg (fun j _ => pws j) hm2 hoff
  t89 := T89Rel.initAt hw3
  t11 := T11Rel.initAt (fun h hh => (hw2 h (Or.inr hh) (ConLecheX86.F2.Prove.View.smallAt_of_level hh)).1)
  side := SideRel.initAt hsm rlg qlg rlen qlen rws qws hsl hsz
  leqvVals := LeqvVals.init qws
  inst _ := Memo.get?_empty
  walkLen := walkLen
  stamps := stampsLe_init gen0 walk0
  lrel := locRel_initAt llg lle lLen lwrap lgen1 lws
  lbound := by rw [lgen1]; simp only [LM_GEN_LIMIT, C_OVL] at hovl ⊢; lia
  hbound := ⟨by rw [hhn]; simp only [ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT, C_OVL] at hovl ⊢; lia, hovl, hln⟩
  lbvLen := lbvLen
  lbvFit := lbvFit
  lbvOK := lbvOK_of_zero lbv0 _
  geom := hgeom

theorem keptOKWEntryM_of {M : LayoutMap.LMap} (hxc1 : 1 ≤ M.cXrec)
    (hxc2 : M.cXrec ≤ ConLecheX86.Prove.Kept.cXrec)
    (hxm : M.xmapMaxLog ≤ ConLecheX86.F2.Model.Layout.C_XMAP_MAXLOG)
    (hpm : M.pairMaxLog ≤ ConLecheX86.F2.Model.Layout.C_PAIR_MAXLOG)
    (hsm : M.sideMaxLog ≤ ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG) :
    KeptOKWEntryM M := fun _L2 fe _st _inl _img _k hovl _ hw2 hw3 hK =>
  keptOKW_entry_ofM fe hxc1 hxc2 hxm hpm hsm hw2 hw3
    hK.xlg hK.xcount hK.xtop hK.xlimit (fun i => hK.xslots i)
    hK.xslotsLen hK.xrecsLen hK.xrecLim hK.xmwrap hK.xrwrap hK.xsh
    hK.plg (fun i => hK.pws i) hK.pLen hK.pwrap
    hK.rlg (fun i => hK.rws i) hK.rLen
    hK.qlg (fun i => hK.qws i) hK.qLen
    hK.walkLen (fun i => hK.walk0 i) hK.gen0
    hK.llg hK.lle hK.lLen hK.lwrap hK.lgen1 (fun i => hK.lws i) (by rw [hovl]; exact Nat.zero_le _)
    hK.lbvLen hK.lbvFit (fun i => hK.lbv0 i)
    hK.t1count hK.t1slots hK.t1len hK.t1lg hK.t1limLt hK.t1wrap hK.t1lim
    hK.t2count hK.t2slots hK.t2len hK.t2lg hK.t2limLt hK.t2wrap hK.t2lim
    hK.t1sh hK.t1bits hK.t2sh
    hK.geom hK.homeRel hK.homeNum hK.x2none hK.x2wake (by rw [hK.lenW, hovl]; rfl) hK.rsLen (fun i => hK.rs0 i)

theorem keptOKWEntryM_of_is {M : LayoutMap.LMap} {L : Nat} (h : M.Is L) : KeptOKWEntryM M :=
  keptOKWEntryM_of (caps_of_is h).1 (caps_of_is h).2.1 (caps_of_is h).2.2.1 (caps_of_is h).2.2.2.1
    (caps_of_is h).2.2.2.2

end ConLecheX86.F2.Prove.ViewM
