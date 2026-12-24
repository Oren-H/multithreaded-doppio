import ConLecheX86.F2.Prove.F9.FrPreLCellsM
import ConLecheX86.F2.Compose.FrPost.CellsHalfJ5
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.Prove.F0.LayoutFacts
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.F2.Compose.FrPost.FrontGrows
import ConLecheX86.F2.Compose.FrPost.BiStore
import ConLecheX86.F2.Compose.FrPost.PureWM
import ConLecheX86.Hand.Prove.F0.LogOf
import ConLecheX86.F2.Compose.FrPost.PureWMEntry
import ConLecheX86.F2.Compose.FrPost.HalfM
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Prove.View.InitWholeM
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F0.LayoutSpecM

open Kraken.X64

namespace ConLecheX86.F2.Compose.FrPost.PureTopJ5

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap initAt)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)

variable [XHost]

/-- **The map's geometry at the work base** that `wholeRep_entry_of_store` and `wholeAcc_entry_at` ask for,
at the entry tables `lZ M a` and `liZ M a`: the six kept areas' no-wrap, T15's and LBV's no-wrap and
alignment, T15's write permission and LBV's access. -/
def GeomJ5 (M : LMap) (a : CallArgs) (st : ConLecheX86.Model.Store) : Prop :=
  (at' (Wof a) M.walk).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 ∧
  (at' (Wof a) M.xmap).toNat + 8 * 2 ^ (initAt M st a.b.size).xLog < 2 ^ 64 ∧
  (at' (Wof a) M.xrec).toNat + 8 * (4 * M.cXrec) < 2 ^ 64 ∧
  (at' (Wof a) M.pair).toNat + 8 * (4 * 2 ^ (initAt M st a.b.size).pairLog) < 2 ^ 64 ∧
  (at' (Wof a) M.rulet).toNat + 8 * (2 * 2 ^ (initAt M st a.b.size).sideLog) < 2 ^ 64 ∧
  (at' (Wof a) M.leqv).toNat + 8 * (2 * 2 ^ (initAt M st a.b.size).sideLog) < 2 ^ 64 ∧
  (lZ M a).base.toNat + 8 * (lZ M a).ws.length < 2 ^ 64 ∧
  (liZ M a).base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64 ∧
  (lZ M a).base.toNat % 8 = 0 ∧ (liZ M a).base.toNat % 8 = 0 ∧
  WrOK (lZ M a).base (8 * (lZ M a).ws.length) ∧ (liZ M a).acc (Wof a)

theorem lgLocal_eqJ5F2 (inl : Nat) :
    ConLecheX86.F2.Prove.F0.LayoutJoinM.lgLocal inl = ConLecheX86.Model.localLogOfF2 inl := by
  rw [ConLecheX86.F2.Prove.F0.LayoutJoinM.lgLocal, ConLecheX86.Model.localLogOfF2,
    ConLecheX86.F2.Model.Layout.C_LOCAL_DIVLOG, ConLecheX86.F2.Model.Layout.C_LOCAL_MINLOG,
    ConLecheX86.F2.Model.Layout.C_LOCAL_MAXLOG]
  exact ConLecheX86.Prove.View.logOf_eq_clamp (by omega) (by omega) (by omega) inl

theorem lZ_lg_eqJ5F2 (M : LMap) (a : CallArgs) (st : ConLecheX86.Model.Store) :
    (lZ M a).lg = (initAt M st a.b.size).localLog :=
  lgLocal_eqJ5F2 a.b.size

theorem lZ_lg_leJ5F2 (M : LMap) (a : CallArgs) : (lZ M a).lg ≤ 22 := by
  show ConLecheX86.F2.Prove.F0.LayoutJoinM.lgLocal a.b.size ≤ 22
  rw [lgLocal_eqJ5F2, ConLecheX86.Model.localLogOfF2]
  omega

theorem lZ_ws_lengthJ5F2 (M : LMap) (a : CallArgs) : (lZ M a).ws.length = 4 * 2 ^ (lZ M a).lg := by
  simp [lZ]

theorem lZ_ws_zeroJ5F2 (M : LMap) (a : CallArgs) (i : Nat) : (lZ M a).ws.getD i 0 = 0 := by
  simp only [lZ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem liZ_ws_lengthJ5F2 (M : LMap) (a : CallArgs) :
    (liZ M a).ws.length = ConLecheX86.Prove.F5.Read.lbvWords := by
  simp [liZ]

theorem liZ_ws_zeroJ5F2 (M : LMap) (a : CallArgs) (i : Nat) : (liZ M a).ws.getD i 0 = 0 := by
  simp only [liZ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem flagWord_of_halvesJ5 {us : List (BitVec 32)} {j f : Nat} (hf : f < 2 ^ 32)
    (h0 : us.getD j 0 = 0) (h1 : us.getD (j + 1) 0 = BitVec.ofNat 32 f) :
    ConLecheX86.Prove.Store.u64At us j = BitVec.ofNat 64 (f * 2 ^ 32) := by
  unfold ConLecheX86.Prove.Store.u64At
  rw [h0, h1]
  have h64 : f * 2 ^ 32 < 2 ^ 64 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add]]
    exact Nat.mul_lt_mul_of_pos_right hf (Nat.two_pow_pos 32)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt h64,
    Nat.shiftLeft_eq]
  simp

/-- **`hpure` at a free map**: `PureW` of the map's whole view at the map's junction ghost `g0OfM`, at any
model state `σ` whose reduction state is the map's entry state (`hrs`), and at any image `mi` of the kept memo tables
whose three tables are zero words (`hmz`, `hmz2`, `hmz3`) with their geometry (`hmg`), whose free range's tenants are at their
entry image (`hmf`), and with the field's access facts (`hmi`). -/
theorem pureW_topJ5 {L2 : ConLecheX86.Model.Lim2} {M : LMap} {L : Nat} (hM : M.Is L)
    (hR : ConLecheX86.F2.Prove.ViewM.KeptOKWEntryM M)
    {H : ConLecheX86.F2.Prove.F10.Prep.HoistSpec} {room : ConLecheX86.Model.Parse.Room}
    {preB : List (BitVec 8)} {cap : Nat} (a : CallArgs)
    (x : ConLecheX86.F2.Prove.F10.FrMainC16.Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf) H)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf) H)
    (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2) (wk : ConLecheX86.Model.Wk) (pins : BitVec 64)
    (cg : ConLecheX86.Compose.OuterCap.CapG) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) {gE : ConLecheX86.Prove.Store.GenImg}
    (hrs : σ.rs = initAt M g.p3.st a.b.size)
    (hfv : ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ = ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty wk)
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB x g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
    (hgr : g.rN.st.WF ∧ ConLecheX86.Link.Kept.Grows (ConLecheX86.Model.Store.empty2 cap) g.rN.st)
    (hh : ConLecheX86.Prove.View.hOKW (ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty wk) g.rN.st g.hs)
    (hwk : ConLecheX86.Model.WkOK g.rN.st wk)
    (hbl0 : ∃ nil : ConLecheX86.Model.Handle, g.rN.st.node? nil = some (.ls []) ∧
      g.rN.st.node? (ConLecheX86.Prove.F10.BiInit.boolW g.hs 67).toNat =
        some (.e (.const ((ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty wk).wk.get .boolTrueName) nil)) ∧
      g.rN.st.node? (ConLecheX86.Prove.F10.BiInit.boolW g.hs 68).toNat =
        some (.e (.const ((ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty wk).wk.get .boolFalseName) nil)))
    (hzE : ConLecheX86.Prove.Store.TabsZeroOK2 x.bi.img gE)
    (hfuel : x.wi.c.fuel.toNat ≤ ConLecheX86.Prove.F7.fuelTop)
    (hBM : ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a = at' (Wof a) M.arena)
    (hW : (Wof a).toNat + M.endB ≤ 2 ^ 64) (hal : (Wof a).toNat % 8 = 0) (hWr : WrOK (Wof a) L)
    (hgeo : GeomJ5 M a g.p3.st)
    (hlg1 : 4 ≤ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M a.b.size ∧
      ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M a.b.size ≤ 31)
    (hlg2 : 4 ≤ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M a.b.size ∧
      ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M a.b.size ≤ 31)
    (hlim1 : ConLecheX86.F2.Prove.F0.LayoutM.limOf (ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M a.b.size) = L2.t1)
    (hlim2 : ConLecheX86.F2.Prove.F0.LayoutM.limOf (ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M a.b.size) = L2.t2)
    (hal1 : (at' (Wof a) M.t1m).toNat % 8 = 0) (hal2 : (at' (Wof a) M.t2m).toNat % 8 = 0)
    (hw1 : (at' (Wof a) M.t1m).toNat + 8 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M a.b.size < 2 ^ 64)
    (hw2 : (at' (Wof a) M.t2m).toNat + 8 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M a.b.size < 2 ^ 64)
    (hmz : mi.ws = List.replicate mi.ws.length 0) (hmz2 : mi.ws2 = List.replicate mi.ws2.length 0)
    (hmz3 : mi.ws3 = List.replicate ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS 0)
    (hmg : ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom mi) (hmf : mi.fr = ConLecheX86.F2.Prove.Kept.MemoTable.frEntry (at' (Wof a) M.pwm) (at' (Wof a) M.xstk)
      (at' (Wof a) (M.xstk + M.cXstk)) (at' (Wof a) M.ask) (at' (Wof a) M.pair2))
    (hmi : ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc (Wof a) mi) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (ConLecheX86.F2.Compose.FrPostM.OFM M L) M (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) σ
      (ConLecheX86.F2.Compose.FrPostM.g0OfM M L (Wof a) a.b.size g.p3.st g.img g.vi.1 g.vi.2 g.hs g.wi pins
        (lZ M a) (liZ M a) mi cg) := by
  obtain ⟨hwfit, hxm, hxr, hpw, hrw, hqw, hlwrap, hbf, hall, halbv, hlWr, hliacc⟩ := hgeo
  obtain ⟨-, h0, h1, h2, h3, -, -, himg, hview, -, hsa, hta, -, -, hH, -, hkeep, -, hgm⟩ := hg
  have hP3 : ConLecheX86.Link.Kept.Grows g.rN.st g.p3.st :=
    (ConLecheX86.F2.Compose.FrPost.Grows.frontGrows hgr.1 h0 h1 h2 h3).2
  have hhok := ConLecheX86.Compose.FrPost.Grows.hOKW_p3 hP3 hh
  have hwkok := ConLecheX86.Compose.FrPost.Grows.wkOK_p3 hP3 hwk
  have hbl := ConLecheX86.Compose.FrPost.Grows.bools_p3 hP3 hbl0
  have hnt : g.p3.st.natRes = false :=
    ConLecheX86.Compose.FrPost.Grows.natRes_p3 hP3 (hgr.2.natRes.trans rfl)
  have hst : g.p3.st.strRes = (false, false) :=
    ConLecheX86.Compose.FrPost.Grows.strRes_p3 hP3 (hgr.2.strRes.trans rfl)
  obtain ⟨env, hokE, hresE⟩ := ConLecheX86.F2.Compose.FrPost.biStore_env_of_grows wk (hgr.2.trans hP3)
  have hgok : ConLecheX86.Prove.Store.GenOKx g.p3.st g.vi.1.gen := hview.1.1.2.1
  have hz0 : ConLecheX86.Prove.Store.TabsZeroOK2 g.img g.vi.1.gen :=
    ConLecheX86.Prove.Store.TabsZeroOK2.of_geom_gen hzE hgm.tabs hgok.lg_ge3 hgok.al8 hgok.nowrap
  have hphi : g.wi.c.fuel.toNat ≤ ConLecheX86.Prove.F7.fuelTop := Nat.le_trans hkeep.1.2.2 hfuel
  have hhs : 8192 + 4 * g.hs.length ≤ M.endB := by
    have hlen : g.hs.length = 4096 := hH.1
    have he := hM.small_le_endB
    have c : ConLecheX86.F2.Model.Layout.W_SMALL_MIN = 14159970304 := rfl
    rw [hlen]
    omega
  have hpbJ5 : (at' (Wof a) M.pwm).toNat + 8 * ConLecheX86.Hand.Kept.FrPwm.PWM_WORDS < 2 ^ 64 := by
    have hp : M.pwm + ConLecheX86.Hand.Kept.FrPwm.C_PWM_BYTES < M.endB := hM.pwm_lt_endB
    rw [← ConLecheX86.Hand.Kept.FrPwm.pwm_bytes,
      ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) M.pwm (by omega)]
    omega
  have hhbJ5 : (at' (Wof a) M.pair2).toNat + 8 * ConLecheX86.Hand.Kept.FrHome.HOME_WORDS < 2 ^ 64 := by
    have hp := hM.pair2_lt_endB
    rw [ConLecheX86.Hand.Kept.FrHome.home_bytes] at hp
    rw [ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) M.pair2 (by omega)]
    omega
  have habJ5 : (at' (Wof a) M.ask).toNat + 33554432 < 2 ^ 64 := by
    have hp : M.ask + 33554432 < M.endB := hM.ask_lt_endB
    rw [ConLecheX86.Prove.F0.Layout.at'_toNat (Wof a) M.ask (by omega)]
    omega
  unfold ConLecheX86.F2.Compose.FrPostM.g0OfM
  refine ConLecheX86.F2.Compose.FrPostM.pureW_entry _ _ _ _ ?_ ?_ hphi hhs hz0
    (by rw [hrs]; exact (hgr.2.trans hP3).ext.ctx.trans rfl)
  · exact ConLecheX86.F2.Compose.FrPostM.wholeRep_entry_of_store hR (env := env) (hrs := hrs) (hfv := hfv)
      (hso := himg.st) (htv := hview.1.1) (hh := hhok) (hwk := hwkok) (hdecl := hview.2.2.2.2.1)
      (hflags := fun h n hd => flagWord_of_halvesJ5
        (Nat.lt_of_lt_of_le (ConLecheX86.Link.flagOf n).toNat_lt (by decide))
        (hview.2.1.1 h n hd).1 (hview.2.1.1 h n hd).2) (hw2 := hview.2.2.1) (hw3 := hview.2.2.2.1) (hlsp := hview.1.2)
      (hMis := hM) (hwrap := hW) (hwfit := hwfit) (hxm := hxm) (hxr := hxr) (hpw := hpw)
      (hllg := lZ_lg_eqJ5F2 M a g.p3.st) (hlle := lZ_lg_leJ5F2 M a)
      (hlLen := lZ_ws_lengthJ5F2 M a) (hlwrap := hlwrap) (hlgen := rfl)
      (hlws := lZ_ws_zeroJ5F2 M a) (hbl := liZ_ws_lengthJ5F2 M a) (hbf := hbf)
      (hb0 := liZ_ws_zeroJ5F2 M a) (hrw := hrw) (hqw := hqw) (hal := hal) (hall := hall)
      (halbv := halbv) (hlg1 := hlg1) (hlg2 := hlg2) (hlim1 := hlim1) (hlim2 := hlim2) (hal1 := hal1)
      (hal2 := hal2) (hw1 := hw1) (hw2' := hw2)
      (hbools := hbl) (hnat := hnt) (hstr := hst) (hctx := (hgr.2.trans hP3).ext.ctx.trans rfl) (hok := hokE) (hres := hresE)
      (hmz := hmz) (hmz2 := hmz2) (hmz3 := hmz3) (hmg := hmg) (hmf := hmf) (hpb := hpbJ5) (hab := habJ5)
      (hxsz := ConLecheX86.F2.Prove.F9.FrPreLCellsM.xstk_size hM (Wof a) hW) (hhb := hhbJ5)
  · intro _
    exact ConLecheX86.F2.Compose.FrPostM.wholeAcc_entry_at rfl hWr hM hW hlWr hliacc hmi hBM hsa hta.1

/-! ## The side tables' eight facts at the entry, from the map -/

/-- **T1M's and T2M's logs, alignment and no-wrap at the work base**, from the map's premise and the work region's
two facts: the six geometric premises `hlg1 hlg2 hal1 hal2 hw1 hw2` of `pureW_topJ5`, at any input length. -/
theorem t12_of_is {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (inl : Nat)
    (hW : W.toNat + M.endB ≤ 2 ^ 64) (hal : W.toNat % 8 = 0) :
    (4 ≤ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ∧ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ≤ 31) ∧
    (4 ≤ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ∧ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ≤ 31) ∧
    (at' W M.t1m).toNat % 8 = 0 ∧ (at' W M.t2m).toNat % 8 = 0 ∧
    (at' W M.t1m).toNat + 8 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl < 2 ^ 64 ∧
    (at' W M.t2m).toNat + 8 * 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl < 2 ^ 64 := by
  have key : M.t1m % 8 = 0 ∧ M.t2m % 8 = 0 ∧ M.t1m + 8 * 2 ^ M.t1mMaxLog < M.endB ∧
      M.t2m + 8 * 2 ^ M.t2mMaxLog < M.endB ∧ 4 ≤ ConLecheX86.F2.Model.Layout.C_T2M_MINLOG ∧
      4 ≤ M.t1mMaxLog ∧ 4 ≤ M.t2mMaxLog ∧ M.t1mMaxLog ≤ 31 ∧ M.t2mMaxLog ≤ 31 := by
    have hS := hM.small_le_endB
    rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · decide
    ·
      have hc : (ConLecheX86.F2.Prove.F0.LayoutMap.small L).t1m % 8 = 0 ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).t2m % 8 = 0 ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).t1m +
              8 * 2 ^ (ConLecheX86.F2.Prove.F0.LayoutMap.small L).t1mMaxLog < ConLecheX86.F2.Model.Layout.W_SMALL_MIN ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).t2m +
              8 * 2 ^ (ConLecheX86.F2.Prove.F0.LayoutMap.small L).t2mMaxLog < ConLecheX86.F2.Model.Layout.W_SMALL_MIN ∧
          4 ≤ ConLecheX86.F2.Model.Layout.C_T2M_MINLOG ∧
          4 ≤ (ConLecheX86.F2.Prove.F0.LayoutMap.small L).t1mMaxLog ∧
          4 ≤ (ConLecheX86.F2.Prove.F0.LayoutMap.small L).t2mMaxLog ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).t1mMaxLog ≤ 31 ∧
          (ConLecheX86.F2.Prove.F0.LayoutMap.small L).t2mMaxLog ≤ 31 := by
        simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small]
        decide
      omega
  obtain ⟨a1, a2, e1, e2, m3, m1, m2, x1, x2⟩ := key
  have q1 : ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ≤ M.t1mMaxLog := ConLecheX86.Hand.Prove.F0.LogOf.logOf_le _ _ _
  have q2 : ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ≤ M.t2mMaxLog := ConLecheX86.Hand.Prove.F0.LogOf.logOf_le _ _ _
  have g1 := ConLecheX86.Hand.Prove.F0.LogOf.logOf_ge_min
    (ConLecheX86.Prove.F0.Layout.xOf inl / 2 ^ ConLecheX86.F2.Model.Layout.C_T2M_DIVLOG)
    ConLecheX86.F2.Model.Layout.C_T2M_MINLOG M.t1mMaxLog (by omega)
  have g2 := ConLecheX86.Hand.Prove.F0.LogOf.logOf_ge_min
    (ConLecheX86.Prove.F0.Layout.xOf inl / 2 ^ ConLecheX86.F2.Model.Layout.C_T2M_DIVLOG)
    ConLecheX86.F2.Model.Layout.C_T2M_MINLOG M.t2mMaxLog (by omega)
  have p1 : 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ≤ 2 ^ M.t1mMaxLog := Nat.pow_le_pow_right (by omega) q1
  have p2 : 2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ≤ 2 ^ M.t2mMaxLog := Nat.pow_le_pow_right (by omega) q2
  have l1 : 4 ≤ ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl :=
    Nat.le_trans (Nat.le_min.mpr ⟨m3, m1⟩) g1
  have l2 : 4 ≤ ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl :=
    Nat.le_trans (Nat.le_min.mpr ⟨m3, m2⟩) g2
  rw [ConLecheX86.Prove.F0.Layout.at'_toNat W M.t1m (by omega),
    ConLecheX86.Prove.F0.Layout.at'_toNat W M.t2m (by omega)]
  refine ⟨⟨l1, by omega⟩, ⟨l2, by omega⟩, by omega, by omega, by omega, by omega⟩

/-- **`pureW_topJ5` at the map's own side-table limits** `L2 := M.lim2 a.b.size` (`LayoutSpecM`, the two limits the
text writes): the eight side-table premises are paid by `t12_of_is` and `rfl`; the rest is `pureW_topJ5`'s. -/
theorem pureW_topJ5_lim2 {M : LMap} {L : Nat} (hM : M.Is L)
    (hR : ConLecheX86.F2.Prove.ViewM.KeptOKWEntryM M)
    {H : ConLecheX86.F2.Prove.F10.Prep.HoistSpec} {room : ConLecheX86.Model.Parse.Room}
    {preB : List (BitVec 8)} {cap : Nat} (a : CallArgs)
    (x : ConLecheX86.F2.Prove.F10.FrMainC16.Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf) H)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
      (ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf) H)
    (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St (M.lim2 a.b.size)) (wk : ConLecheX86.Model.Wk) (pins : BitVec 64)
    (cg : ConLecheX86.Compose.OuterCap.CapG) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) {gE : ConLecheX86.Prove.Store.GenImg}
    (hrs : σ.rs = initAt M g.p3.st a.b.size)
    (hfv : ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ = ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty wk)
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB x g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
    (hgr : g.rN.st.WF ∧ ConLecheX86.Link.Kept.Grows (ConLecheX86.Model.Store.empty2 cap) g.rN.st)
    (hh : ConLecheX86.Prove.View.hOKW (ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty wk) g.rN.st g.hs)
    (hwk : ConLecheX86.Model.WkOK g.rN.st wk)
    (hbl0 : ∃ nil : ConLecheX86.Model.Handle, g.rN.st.node? nil = some (.ls []) ∧
      g.rN.st.node? (ConLecheX86.Prove.F10.BiInit.boolW g.hs 67).toNat =
        some (.e (.const ((ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty wk).wk.get .boolTrueName) nil)) ∧
      g.rN.st.node? (ConLecheX86.Prove.F10.BiInit.boolW g.hs 68).toNat =
        some (.e (.const ((ConLecheX86.Model.EnvV.ofT ConLecheX86.Model.EnvT.empty wk).wk.get .boolFalseName) nil)))
    (hzE : ConLecheX86.Prove.Store.TabsZeroOK2 x.bi.img gE)
    (hfuel : x.wi.c.fuel.toNat ≤ ConLecheX86.Prove.F7.fuelTop)
    (hBM : ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a = at' (Wof a) M.arena)
    (hW : (Wof a).toNat + M.endB ≤ 2 ^ 64) (hal : (Wof a).toNat % 8 = 0) (hWr : WrOK (Wof a) L)
    (hgeo : GeomJ5 M a g.p3.st)
    (hmz : mi.ws = List.replicate mi.ws.length 0) (hmz2 : mi.ws2 = List.replicate mi.ws2.length 0)
    (hmz3 : mi.ws3 = List.replicate ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS 0)
    (hmg : ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom mi) (hmf : mi.fr = ConLecheX86.F2.Prove.Kept.MemoTable.frEntry (at' (Wof a) M.pwm) (at' (Wof a) M.xstk)
      (at' (Wof a) (M.xstk + M.cXstk)) (at' (Wof a) M.ask) (at' (Wof a) M.pair2))
    (hmi : ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc (Wof a) mi) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (ConLecheX86.F2.Compose.FrPostM.OFM M L) M (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) σ
      (ConLecheX86.F2.Compose.FrPostM.g0OfM M L (Wof a) a.b.size g.p3.st g.img g.vi.1 g.vi.2 g.hs g.wi pins
        (lZ M a) (liZ M a) mi cg) := by
  obtain ⟨hlg1, hlg2, hal1, hal2, hw1, hw2⟩ := t12_of_is hM (Wof a) a.b.size hW hal
  exact pureW_topJ5 hM hR a x g σ wk pins cg mi hrs hfv hg hgr hh hwk hbl0 hzE hfuel hBM hW hal hWr hgeo
    hlg1 hlg2 rfl rfl hal1 hal2 hw1 hw2 hmz hmz2 hmz3 hmg hmf hmi

end ConLecheX86.F2.Compose.FrPost.PureTopJ5
