import ConLecheX86.F2.Compose.Bridge.KeptSeen
import ConLecheX86.F2.Compose.Bridge.XGetQ

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7.Infer.Entry
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

theorem putW_eq (s : RState) (h v : Handle) : s.putWRaw h v = { s with xrec := (s.putWRaw h v).xrec } := ConLecheX86.Link.RState.xPut_eq s h _

theorem putW_store (s : RState) (h v : Handle) : (s.putWRaw h v).store = s.store := by rw [putW_eq]

/-- The write keeps every stored answer live. -/
theorem memoLive_putW {s : RState} (hl : MemoLive s) {h v : Handle} (hh : LiveE s.store h)
    (hv : ∀ f a, s.store.viewE? h = some (.app f a) → (∃ ty b, s.store.viewE? v = some (.lam ty b)) ∧ s.store.lbr v = 0) : MemoLive (s.putWRaw h v) := by
  rw [memoLive_iff] at hl ⊢
  refine ⟨fun e sl k w hg => ?_, hl.2.putW hh hv⟩
  rw [putW_store]
  exact hl.1 e sl k w (ConLecheX86.Link.RState.getU_putWRaw hg)

theorem PairRel.putW {s : RState} {p : PairImg} {q : ConLecheX86.F2.Prove.Kept.PairHome.HImg} (hr : PairRel s p q) (h v : Handle) : PairRel (s.putWRaw h v) p q := by
  rw [putW_eq]
  exact hr.congr rfl rfl rfl

/-- The model's put behind the refresh. -/
def putWant (s1 : RState) (h v : Handle) : RState := if s1.store.resBit h then s1.putWRaw h v else s1

theorem putWant_store (s : RState) (h v : Handle) : (putWant s h v).store = s.store := by
  unfold putWant; split
  · exact putW_store _ _ _
  · rfl

theorem freshH_run {fe : EnvV} {k : Handle} {s s1 : RState} (h : s.freshFor fe k = some s1) : freshH fe k s = .ok ((), s1) := by
  unfold freshH
  show (match s.freshFor fe k with | some s' => set s' | none => throw .exhausted : RM Unit) s = _
  rw [h]; rfl

theorem runFresh {fe : EnvV} {k : Handle} {s s1 : RState} {α : Type} {f : Unit → RM α} (h : s.freshFor fe k = some s1) : (freshH fe k >>= f) s = f () s1 := by
  show (freshH fe k s >>= fun q => f q.1 q.2) = _
  rw [freshH_run h]; rfl

theorem both_lt (t : XImg) (e : Bool) {k : Nat} (hk : k ≠ 0) (h : Nat) : t.both e k h < 2 ^ 32 := by
  have h1 : t.one k h < 2 ^ 32 := by
    unfold XImg.one
    split
    · decide
    · unfold ConLecheX86.Prove.Kept.XImg.recAt X86WP.Heap.fld
      exact Nat.mod_lt _ (by decide)
  have h2 : t.two e k h < 2 ^ 32 := by
    unfold XImg.two
    rw [ite_eq_right hk, ite_self]
    decide
  unfold XImg.both
  split
  · exact h1
  · exact h2

theorem dec32_getD (n : Nat) : (dec32 n).getD 0 = n := by
  unfold dec32; split
  · rename_i h; exact h.symm
  · rfl

variable {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2} [XHost]

/-- **`kr_x_get` at memo 4 meets its knot form.** -/
theorem wantGetK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {ng : Nat} (hng : 72 ≤ ng)
    (h : ConLecheX86.Prove.Kept.XGet.xGetNC.Meets 72 (Kraken.Labels.label! "kr_x_get")) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.wantGetK V ng).Meets 0 (Kraken.Labels.label! "kr_x_get") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi', hlive⟩, hrep, -, -, -, hneed⟩ := hargs
  have hneed' : y.lo.toNat + ng ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hovl := ovl_n_iff K F hrep
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨-, -, -, -, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨⟨hS, -, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hm, ⟨hrb, hb2⟩, -, -, hwl, -, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  have hans : ConLecheX86.Prove.Kept.XGet.ansN (xArgs K F y.x y.e 4 y.a) = (if y.e || !y.fe.ovl.isEmpty then none else y.σ.getW y.a).getD 0 := by
    cases he : y.e with
    | true =>
      rw [ConLecheX86.Prove.Kept.XGet.ansN_eq (fun h => by cases h.1)]
      rfl
    | false =>
      rw [ConLecheX86.Prove.Kept.XGet.ansN_want rfl rfl]
      show (if (F.ovl y.x.tv y.x.env).toNat = 0 then _ else 0) = _
      by_cases hz : (F.ovl y.x.tv y.x.env).toNat = 0
      · rw [ite_eq_left hz, hovl.mp hz]
        show _ = (y.σ.getW y.a).getD 0
        rw [XRel.getW hkr.x hh32]
        exact (dec32_getD _).symm
      · have h1 : y.fe.ovl.isEmpty = false := by
          cases h2 : y.fe.ovl.isEmpty with
          | false => rfl
          | true => exact absurd (hovl.mpr h2) hz
        rw [ite_eq_right hz, h1]; rfl
  have hlt : (if y.e || !y.fe.ovl.isEmpty then none else y.σ.getW y.a).getD 0 < 2 ^ 32 := by
    rw [← hans]
    cases he : y.e with
    | true => rw [ConLecheX86.Prove.Kept.XGet.ansN_eq (fun h => by cases h.1)]; exact (by decide : 0 < 2 ^ 32)
    | false =>
      rw [ConLecheX86.Prove.Kept.XGet.ansN_want rfl rfl]
      split
      · exact both_lt _ _ (by decide) _
      · decide
  refine ⟨(xArgs K F y.x y.e 4 y.a, y.lo), xFrame K F y.S y.B y.x y.lim y.φ emp, ?_,
    ⟨⟨hkr.x.ok, hlr.ok, hdi, hh32, by rw [hsi'], (ovl_len K F hrep).1⟩, show y.lo.toNat + 72 ≤ _ by lia⟩,
    ⟨⟨by rw [h14]; exact RdOK.of_wr hS, RdOK.of_wr hm, RdOK.of_wr hrb, RdOK.of_wr hwl, RdOK.of_wr hb2⟩, hstk⟩, ?_, fun _ h => h, fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (ConLecheX86.Prove.Kept.XGet.cells t.noMem.regs.r14.toBitVec (xArgs K F y.x y.e 4 y.a) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, pre_x K F y.S y.B y.x y.lim y.φ y.e 4 y.a _ (ovl_len K F hrep).2, getQ_area, sepConj_assoc _ (memRegion _ _)]
    exact SepProp.entails_refl _
  · intro s
    show ((⌜s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.Kept.XGet.ansN (xArgs K F y.x y.e 4 y.a)⌝ ∗
      ConLecheX86.Prove.Kept.XGet.cells t.noMem.regs.r14.toBitVec (xArgs K F y.x y.e 4 y.a)) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
        xFrame K F y.S y.B y.x y.lim y.φ emp ⊢ _
    rw [sepConj_assoc _ (memRegion _ _), ← getQ_area]
    rw [h14, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    refine Entails.sepExists_right (if y.e || !y.fe.ovl.isEmpty then none else y.σ.getW y.a) (Entails.sepExists_right y.σ
      (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨rfl, ⟨hr.trans hans, hlt⟩, hrep, kgeom_refl _, ext_refl _, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    rw [pre_x K F y.S y.B y.x y.lim y.φ y.e 4 y.a _ (ovl_len K F hrep).2]
    exact SepProp.entails_refl _

/-! ## The put -/

omit [XHost] in
/-- **The put at memo 4 is the model's** outside a phase in the plain tower: the refresh, then at a set bit the write of slot 6. -/
theorem link_w_put {x : ConLecheX86.F2.Prove.Kept.XPut.Args} {s : RState} {t1m t2m : SideImg} {p : PairImg} {q : ConLecheX86.F2.Prove.Kept.PairHome.HImg} {st' : Store} {img' : StoreImg2}
    (hr : KRel L2 s x.fx.img.us t1m t2m x.t p q) (hst : s.store = x.fx.st) (hok : ConLecheX86.F2.Prove.Kept.TypePut.FreshOK x.fx) (hh : x.fx.h = x.h)
    (hk : x.sl = some 6) (he : x.e = false) (hh32 : x.h < 2 ^ 32) (hv0 : x.v ≠ 0) (hv : x.v < 2 ^ 32) (hpost : ConLecheX86.F2.Prove.Kept.XPut.PostN x st' img') :
    ∃ s1, s.freshFor x.fx.V x.h = some s1 ∧ (putWant s1 x.h x.v).store = st' ∧
      KRel L2 (putWant s1 x.h x.v) img'.us t1m t2m (ConLecheX86.F2.Prove.Kept.XPut.xAfterN x img') p q := by
  obtain ⟨hsi, hd, -, -⟩ := hok
  rw [hh] at hd
  have h0 : x.h ≠ 0 := by have := two_le_of_isE hsi.wf2 (isE_of_decode hd); lia
  have hres := ConLecheX86.F2.Prove.Kept.nres_eq_res hsi hd
  have hxa : ConLecheX86.F2.Prove.Kept.XPut.xAfterN x img' = if ConLecheX86.F2.Prove.Kept.nres img'.us x.h then x.t else x.t.putK 6 x.h x.v := by
    unfold ConLecheX86.F2.Prove.Kept.XPut.xAfterN; rw [hk]
  have hw : ∀ {s1 : RState} {us : List (BitVec 32)}, KRel L2 s1 us t1m t2m x.t p q → KRel L2 (s1.putWRaw x.h x.v) us t1m t2m (x.t.putK 6 x.h x.v) p q := fun {s1 us} hr1 =>
    ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.congr hr1.t12 (by rw [putW_eq]) (by rw [putW_eq]) (putW_store _ _ _) (by rw [putW_eq]),
      XRel.putWRaw hr1.x hh32 h0 hv0 hv, PairRel.putW hr1.pair _ _⟩
  unfold ConLecheX86.F2.Prove.Kept.XPut.PostN at hpost
  rw [hk] at hpost
  dsimp only at hpost
  rw [hxa]
  cases hn : ConLecheX86.F2.Prove.Kept.nres x.fx.img.us x.h
  · rw [hn] at hpost
    simp only [Bool.false_eq_true, ↓reduceIte] at hpost
    obtain ⟨rfl, rfl⟩ := hpost
    have hb : s.store.resBit x.h = true := by rw [hst]; rw [hn] at hres; simpa using hres.symm
    refine ⟨s, freshFor_set hb, by rw [putWant_store]; exact hst, ?_⟩
    rw [hn]
    unfold putWant
    rw [ite_eq_left hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hw hr
  · rw [hn] at hpost
    simp only [↓reduceIte] at hpost
    obtain ⟨hfs, hok1, hfw⟩ := hpost
    have hb : s.store.resBit x.h = false := by rw [hst]; rw [hn] at hres; simpa using hres.symm
    have hfs' : ConLecheX86.Prove.Kept.Fresh.freshStore s.store x.fx.V x.h = some st' := by rw [hst, ← hh]; exact hfs
    have hr1 : KRel L2 { s with store := st' } img'.us t1m t2m x.t p q :=
      hr.fresh (by rw [hst]; exact hsi.wf2) hfs' (by rw [hst]; exact hfw.2)
    have hd1 : (st'.decodeE x.h).isSome := by rw [decode_fresh hfs]; exact hd
    have hres1 := ConLecheX86.F2.Prove.Kept.nres_eq_res hok1 hd1
    refine ⟨{ s with store := st' }, freshFor_clear hb hfs', putWant_store _ _ _, ?_⟩
    unfold putWant
    show KRel L2 (if st'.resBit x.h then _ else _) _ _ _ _ _ _
    rw [show st'.resBit x.h = !ConLecheX86.F2.Prove.Kept.nres img'.us x.h by rw [hres1, Bool.not_not]]
    cases ConLecheX86.F2.Prove.Kept.nres img'.us x.h
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact hw hr1
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hr1

/-- **`kr_x_put` at memo 4 meets its knot form.** -/
theorem wantPutK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 72 ≤ np)
    (h : ConLecheX86.F2.Prove.Kept.XPut.xPutNC.Meets 72 (Kraken.Labels.label! "kr_x_put")) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.wantPutK V np).Meets 0 (Kraken.Labels.label! "kr_x_put") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi', hdx, hla, hlv, hhl⟩, hrep, -, -, hslack, hneed⟩ := hargs
  have hovl := ovl_n_iff K F hrep
  obtain ⟨hsok, htok, henv, hhok, hkept⟩ := id hrep
  obtain ⟨hfo, hname⟩ := F.ok hsok htok henv
  obtain ⟨hfl0, hfl1⟩ := F.litOK hsok hkept
  obtain ⟨hne0, -, hcap, hl1, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hla
  obtain ⟨hvne0, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hlv
  obtain ⟨⟨hSA, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hwm, ⟨hwr, hw2⟩, -, -, hwl, -, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hneed' : y.lo.toNat + np ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hR72 : y.lo.toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat := by lia
  let fx : FArgs := ⟨y.σ.store, y.x.img, y.fe, F.ovl y.x.tv y.x.env, F.lit y.x.kept, y.lim, y.lo, y.a.a⟩
  have hfok : ConLecheX86.F2.Prove.Kept.TypePut.FreshOK fx :=
    ⟨hsok, ConLecheX86.Link.decodeE_isSome_of_view hsok.wf2.toWF (Option.get_mem hla), hfo, hfl0, hfl1,
      fun h0 => (envV_ovl_nil h0) ▸ hname, by show y.lo.toNat + 16 ≤ y.lim.toNat; unfold cStackSlack at hslack; lia⟩
  let xa : ConLecheX86.F2.Prove.Kept.XPut.Args := ⟨fx, K.xi y.x.kept, y.e, y.a.a, 4, y.a.b, K.li y.x.kept, t.noMem.regs.rdx.toBitVec⟩
  have hargsC : ConLecheX86.F2.Prove.Kept.XPut.xPutNC.args xa t.noMem :=
    ⟨hdi, rfl, hl1, hcap, by rw [hsi'], by rw [hdx]; exact Nat.mod_eq_of_lt hv32, hfok, hkr.x.ok, (K.lrel hkept).ok, rfl, hR72⟩
  refine ⟨(xa, t.noMem.regs.rsp.toBitVec - 72#64), putFrameX K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept), ?_, ⟨hargsC, ?_⟩,
    ⟨⟨by rw [h15, h14]; exact hSA, StackArea.below hstk hR72, hwm, hwr, hwl⟩, stackArea_top hstk hR72⟩, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      ((fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx fx.img (t.noMem.regs.rsp.toBitVec - 56#64) ∗
        (XCells t.noMem.regs.r14.toBitVec (K.xi y.x.kept) ∗
          ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e ∗
            (LCells t.noMem.regs.r14.toBitVec (K.li y.x.kept) ∗
              ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li y.x.kept).gen)))) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat)) ∗
        putFrameX K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept)
    rw [h14, h15, pre_putX K F y.S y.B y.x y.lim y.φ y.e fx rfl _ (F.litCells y.S y.B y.x.kept) rfl _ hR72]
    exact SepProp.entails_refl _
  · show (t.noMem.regs.rsp.toBitVec - 72#64).toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat
    generalize t.noMem.regs.rsp.toBitVec = R at hR72 ⊢
    have hr := R.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  · intro s
    show ((∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜ConLecheX86.F2.Prove.Kept.XPut.PostN xa st' img'⌝ ∗
        (fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx img' (t.noMem.regs.rsp.toBitVec - 56#64) ∗
          (XCells t.noMem.regs.r14.toBitVec (ConLecheX86.F2.Prove.Kept.XPut.xAfterN xa img') ∗
            ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e ∗
              (LCells t.noMem.regs.r14.toBitVec (ConLecheX86.F2.Prove.Kept.XPut.lAfterN xa img') ∗
                ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li y.x.kept).gen))))) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat)) ∗
        putFrameX K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept) ⊢ _
    rw [h14, h15]
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hpost => ?_
    have hway : (xa.sl = none ∧ (y.e || !y.fe.ovl.isEmpty) = true) ∨ (xa.sl = some 6 ∧ y.e = false ∧ fx.ovl = 0#64) := by
      cases he : y.e with
      | true =>
        refine .inl ⟨?_, rfl⟩
        rw [ConLecheX86.F2.Prove.Kept.XPut.Args.sl_eq (fun h => by have h1 : y.e = false := h.1; rw [he] at h1; cases h1)]
        show XImg.xslot y.e 4 = none
        rw [he]; rfl
      | false =>
        have hsl := ConLecheX86.F2.Prove.Kept.XPut.Args.sl_want (x := xa) he rfl
        by_cases hz : fx.ovl = 0#64
        · exact .inr ⟨by rw [hsl, ite_eq_left hz], rfl, hz⟩
        · have h1 : y.fe.ovl.isEmpty = false := by
            cases h2 : y.fe.ovl.isEmpty with
            | false => rfl
            | true => exact absurd (BitVec.eq_of_toNat_eq (hovl.mpr h2)) hz
          exact .inl ⟨by rw [hsl, ite_eq_right hz], by rw [h1]; rfl⟩
    rcases hway with ⟨hk, hc⟩ | ⟨hk, he, hz⟩
    · have hp := hpost
      unfold ConLecheX86.F2.Prove.Kept.XPut.PostN at hp
      rw [hk] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hxa := ConLecheX86.F2.Prove.Kept.XPut.xAfterN_none (x := xa) (img' := fx.img) hk
      have hlaf := ConLecheX86.F2.Prove.Kept.XPut.lAfterN_none (x := xa) (img' := fx.img) hk
      refine Entails.sepExists_right () (Entails.sepExists_right y.σ
        (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
      refine Entails.pure_right ⟨?_, trivial, hrep, kgeom_refl _, ext_refl _, Nat.le_refl _,
        ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
      · show wantPut1H y.e y.fe y.a.a y.a.b y.σ = .ok ((), y.σ)
        unfold wantPut1H; rw [ite_eq_left hc]; rfl
      · rw [hxa, hlaf]
        show _ ⊢ (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))
        rw [pre_putX K F y.S y.B y.x y.lim y.φ y.e fx rfl _ (F.litCells y.S y.B y.x.kept) rfl _ hR72, ← sepConj_assoc]
        exact SepProp.entails_refl _
    · have h1 : y.fe.ovl.isEmpty = true := hovl.mp (by show fx.ovl.toNat = 0; rw [hz]; rfl)
      obtain ⟨s1, hf1, hst', hkr'⟩ := link_w_put (x := xa) hkr rfl hfok rfl hk he ha32 hvne0 hv32 hpost
      have hs1 := freshFor_shape hf1
      have hst1 : s1.store = st' := by rw [← hst', putWant_store]
      have hpst : StorePut y.σ.store st' y.x.img img' ∧ StoreImgOK2 st' img' := by
        have hp := hpost
        unfold ConLecheX86.F2.Prove.Kept.XPut.PostN at hp
        rw [hk] at hp
        dsimp only at hp
        split at hp
        · obtain ⟨hs, hok1, himg1, hw⟩ := hp
          exact ⟨⟨ConLecheX86.Prove.Kept.Fresh.freshStore_res hs, himg1, putWords_of_freshW hw⟩, hok1⟩
        · obtain ⟨rfl, rfl⟩ := hp; exact ⟨storePut_refl _ _, hsok⟩
      obtain ⟨hsp, hsok'⟩ := hpst
      have hsp' : StorePut y.σ.store (putWant s1 y.a.a y.a.b).store y.x.img img' := by rw [hst']; exact hsp
      have hext : y.σ.store.Ext s1.store := by rw [hst1]; exact ext_of_res hsp.1
      have hml1 : MemoLive s1 := by
        have h2 := (memoLive_iff _).mp (K.live hkept)
        refine (memoLive_iff _).mpr ?_
        rw [hs1]
        exact live'_store h2 hext
      have hlive' : MemoLive (putWant s1 y.a.a y.a.b) := by
        unfold putWant; split
        · obtain ⟨e1, -⟩ := ConLecheX86.Prove.F7.viewE_stays hext hla
          refine memoLive_putW hml1 (LiveE.ext hext hla) fun f a hv1 => ?_
          obtain ⟨⟨ty, b, h2⟩, h3⟩ := hhl f a (e1 ▸ hv1)
          obtain ⟨e2, e3⟩ := ConLecheX86.Prove.F7.viewE_stays hext hlv
          exact ⟨⟨ty, b, e2.trans h2⟩, e3.trans h3⟩
        · exact hml1
      have hpwx : putWant s1 y.a.a y.a.b = { s1 with xrec := (putWant s1 y.a.a y.a.b).xrec, xrec2 := (putWant s1 y.a.a y.a.b).xrec2 } := by
        unfold putWant; split
        · have h2 : (s1.putWRaw y.a.a y.a.b).xrec2 = s1.xrec2 := by rw [putW_eq]
          rw [h2]; exact putW_eq _ _ _
        · rfl
      have hshape : putWant s1 y.a.a y.a.b = { y.σ with store := (putWant s1 y.a.a y.a.b).store, xrec := (putWant s1 y.a.a y.a.b).xrec, xrec2 := (putWant s1 y.a.a y.a.b).xrec2 } := by
        rw [putWant_store]
        refine hpwx.trans ?_
        generalize (putWant s1 y.a.a y.a.b).xrec = X
        generalize (putWant s1 y.a.a y.a.b).xrec2 = X2
        conv => lhs; rw [hs1]
      have hgx : (ConLecheX86.F2.Prove.Kept.XPut.xAfterN xa img').mbase = xa.t.mbase ∧ (ConLecheX86.F2.Prove.Kept.XPut.xAfterN xa img').slots.length = xa.t.slots.length ∧
          ((ConLecheX86.F2.Prove.Kept.XPut.xAfterN xa img').rbase, (ConLecheX86.F2.Prove.Kept.XPut.xAfterN xa img').base2) = (xa.t.rbase, xa.t.base2) ∧ (ConLecheX86.F2.Prove.Kept.XPut.xAfterN xa img').recs.length = xa.t.recs.length := by
        unfold ConLecheX86.F2.Prove.Kept.XPut.xAfterN
        split
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · exact ConLecheX86.Compose.Bridge.Kept.putK_geom _ _ _ _
      obtain ⟨g1, g2, g3, g4⟩ := hgx
      have hla' : ConLecheX86.F2.Prove.Kept.XPut.lAfterN xa img' = K.li y.x.kept := ConLecheX86.F2.Prove.Kept.XPut.lAfterN_out (x := xa) (img' := img') hk hz
      have hlrel' : LocRel (putWant s1 y.a.a y.a.b) (K.li y.x.kept) := LocRel.of_eq (K.lrel hkept) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
      have hllive' : LocLive (putWant s1 y.a.a y.a.b) := LocLive.of_loc (K.llive hkept) (by rw [hshape]) (by rw [putWant_store]; exact hext)
      obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1, ht2, hrest⟩ :=
        K.back hkept hsok ⟨hsp', by rw [hshape]⟩ hkr' hlrel' hlive' hllive'
          (by rw [putWant_store]; exact ConLecheX86.Prove.View.RBase.freshFor hsok.wf2.toWF (K.rbase hkept) rfl rfl hfok.2.1 hf1)
          g1 g2 g3 g4 rfl rfl rfl rfl (K.hbound hkept).1 rfl rfl rfl rfl rfl rfl
      have hsok'' : StoreImgOK2 (putWant s1 y.a.a y.a.b).store img' := by rw [hst']; exact hsok'
      have hext' : y.σ.store.Ext (putWant s1 y.a.a y.a.b).store := by rw [putWant_store]; exact hext
      refine Entails.sepExists_right () (Entails.sepExists_right (putWant s1 y.a.a y.a.b)
        (Entails.sepExists_right ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ (Entails.sepExists_right y.φ ?_)))
      refine Entails.pure_right ⟨?_, trivial,
        ⟨hsok'', L.t_put htok hsok hsok'' hsp', L.env_put henv hsok hsok'' hsp', V.h_step hhok hext', hk'ok⟩,
        ⟨geom_of_put hsp, V.tGeom_refl _, rfl, rfl, hgeom⟩, hext', Nat.le_refl _, storePut_pads hsp'⟩ ?_
      · show wantPut1H y.e y.fe y.a.a y.a.b y.σ = .ok ((), putWant s1 y.a.a y.a.b)
        have hc : (y.e || !y.fe.ovl.isEmpty) = false := by rw [he, h1]; rfl
        have hf2 : y.σ.freshFor y.fe y.a.a = some s1 := hf1
        unfold wantPut1H
        rw [ite_eq_right (by rw [hc]; decide)]
        show (freshH y.fe y.a.a >>= _) y.σ = _
        exact runFresh hf2
      · show _ ⊢ (ConLecheX86.F2.Prove.F7.KCells V y.S y.B ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))
        rw [hla', pre_putX K F y.S y.B ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ y.lim y.φ y.e fx rfl _
          ((hrest y.S y.B).trans (F.litCells y.S y.B y.x.kept)) rfl _ hR72, ← sepConj_assoc]
        unfold putFrameX
        dsimp only
        rw [hxi, hpi, hhi, hli, ht1, ht2]
        exact SepProp.entails_refl _

end ConLecheX86.F2.Compose.Bridge.Kept
