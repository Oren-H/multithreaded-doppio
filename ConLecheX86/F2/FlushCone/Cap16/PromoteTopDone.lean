import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.PromoteUnits
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.PadsN2
import ConLecheX86.F2.Store.TiledEnd2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.FlushCone.Cap16.PromoteEnvOK
import ConLecheX86.FlushCone.Cap16.PromoteTopDone

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvAcc CRecOK KindAt kindOf c5Of tableAt
  tableOfK)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)
open ConLecheX86.Model.Cap16 (promoteRoots Spec spec_of_denote denoteAgree_low NodesAgree
  nodesAgree_of_pos)

namespace ConLecheX86.F2.Prove.Cap16.Top.Done115

open ConLecheX86.Prove.Cap16 (PromoTopCell ZoneCells ScanCell O_ENV_SCAN)
open ConLecheX86.Prove.Cap16.Top (code Cut frame Saved)
open ConLecheX86.Prove.Cap16.Top.Done115 (ckind kindOf_of_kindAt ckind_mapH filterMap_congr' envT_ext resOK_cut declRes_cut litRes_cut name_mem_hs renAt_of_agree stack_frame40 stack_frame40')
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote

variable [XHost]

/-! ## The two premises -/

def LowSplit {V : Tables2} (x : PromoArgs2 V) : Prop :=
  (∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → ∀ h ∈ CInfoH.hs c, h < x.sb → h < x.P) ∧
    (∀ (j : Nat) (tb : ProjTableH), x.fe.base.tables[j]? = some tb → ∀ h ∈ ProjTableH.hs tb,
      h < x.sb → h < x.P)

def C5Eq {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) : Prop :=
  ∀ (k o : Nat), x.e.off[k]? = some o → c5Of gh.e.ews o = c5Of x.e.ews o

/-! ## What the post asks, at five witnesses -/

/-- The pure part of `capPromoteC.post` at the witnesses (its text, with `S` for the state block). -/
def PostPure {V : Tables2} (x : PromoArgs2 V) (S : BitVec 64) (img' : StoreImg2) (vi' : V.Img) (e' : EnvImg)
    (st2 : Store) (rho : Handle → Handle) : Prop :=
  ConLecheX86.Cap16.capPromote_denote x.st st2 x.sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots x.fe.base.consts.toList x.fe.base.tables.toList) ∧
    ConLecheX86.Model.Cap16.Spec x.sb x.P x.pl x.st x.fe.base.consts.toList x.fe.base.tables.toList st2
      (x.fe.base.mapH rho).consts.toList (x.fe.base.mapH rho).tables.toList ∧
    EnvRep st2 ⟨x.fe.base.mapH rho, [], x.fe.wk⟩ img' e' ∧ EnvGeom x.e e' ∧ e'.et = x.e.et ∧
    V.ok st2 img' vi' ∧ V.acc S vi' ∧ LitResOK st2 x.lr ∧
    ArenaOK2 st2 img'.us ∧ PayloadOK2 st2 img'.us ∧
    img'.top = BitVec.ofNat 64 st2.top ∧ img'.limit = BitVec.ofNat 64 x.pl ∧
    img'.tapp.base = x.img.tapp.base ∧ img'.tlam.base = x.img.tlam.base ∧
    img'.tpi.base = x.img.tpi.base ∧
    img'.tapp.lg = x.img.tapp.lg ∧ img'.tlam.lg = x.img.tlam.lg ∧
    img'.tpi.lg = x.img.tpi.lg ∧ img'.fl = x.img.fl ∧ img'.old = x.img.old ∧
    x.P ≤ st2.top ∧ (∀ h, h < x.P → st2.node? h = x.st.node? h) ∧ st2.top ≤ x.pl ∧
    (∀ env : ConLeche.Env, ConLecheX86.Model.Store.ResOK env x.st →
      ConLecheX86.Model.EnvOK x.st x.fe.base env →
      ConLecheX86.Model.Store.ResOK env st2 ∧ ConLecheX86.Model.EnvOK st2 (x.fe.base.mapH rho) env) ∧
    Packed2 st2 img'.us ∧ st2.cap = x.pl ∧
    StoreImgOK2 st2 img' ∧
    (∀ j, j < x.P → img'.us.getD j 0 = x.img.us.getD j 0) ∧
    (∀ n, n < x.P → st2.declOf n = x.st.declOf n) ∧
    CacheZero2 st2 img'.us x.P ∧
    ((st2.top < x.pl → img'.us.getD st2.top 0 = 0) ∧ (st2.top + 1 < x.pl → img'.us.getD (st2.top + 1) 0 = 0))

/-- The cells of `capPromoteC.post` at the witnesses. -/
abbrev PostCells {V : Tables2} (x : PromoArgs2 V) (t : MachineData) (img' : StoreImg2) (vi' : V.Img)
    (e' : EnvImg) (st2 : Store) (sus : List (BitVec 32)) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
    V.cells t.regs.r14.toBitVec vi' ∗ LitCell t.regs.r14.toBitVec x.lr ∗
    EnvCells t.regs.r14.toBitVec e' ∗
    PromoTopCell t.regs.r14.toBitVec st2.top ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
    ScanCell t.regs.r14.toBitVec e' e'.et ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
    StackCells x.lo t.regs.rsp.toBitVec ∗ ScratchCells2 t.regs.r15.toBitVec x.pl sus

/-! ## The model side: the records and the tables at the done cut -/

omit [XHost] in
/-- Every constant of a represented view has a record, inside ENV. -/
theorem const_off {st : Store} {Vv : EnvV} {img : StoreImg2} {e : EnvImg} (hR : EnvRep st Vv img e)
    {k : Nat} {c : CInfoH} (hc : Vv.base.consts[k]? = some c) :
    ∃ o, e.off[k]? = some o ∧ o + 6 ≤ e.et := by
  have hk : k < e.off.length := by
    rw [hR.off_len]; exact (Array.getElem?_eq_some_iff.mp hc).1
  exact ⟨e.off[k], List.getElem?_eq_getElem hk, (hR.crec k c _ hc (List.getElem?_eq_getElem hk)).1⟩

omit [XHost] in
/-- Every table of a represented view is the table of an IND record with `c5 ≠ 0`. -/
theorem table_of_mem {st : Store} {Vv : EnvV} {img : StoreImg2} {e : EnvImg} (hR : EnvRep st Vv img e)
    {tb : ProjTableH} (htb : tb ∈ Vv.base.tables.toList) :
    ∃ (k : Nat) (c : CInfoH) (o : Nat), Vv.base.consts[k]? = some c ∧ e.off[k]? = some o ∧ o + 6 ≤ e.et ∧
      kindOf e.ews o = 4 ∧ c5Of e.ews o ≠ 0 ∧ tb = tableAt e.ews (c5Of e.ews o) c := by
  rw [hR.tables] at htb
  obtain ⟨k, hkr, hkt⟩ := List.mem_filterMap.mp htb
  have hk' : k < Vv.base.consts.size := List.mem_range.mp hkr
  obtain ⟨c, hc⟩ : ∃ c, Vv.base.consts[k]? = some c := ⟨_, Array.getElem?_eq_getElem hk'⟩
  obtain ⟨o, ho, ho6⟩ := const_off hR hc
  simp only [tableOfK, hc, ho] at hkt
  by_cases hcond : kindOf e.ews o = 4 ∧ c5Of e.ews o ≠ 0
  · rw [if_pos hcond] at hkt
    exact ⟨k, c, o, hc, ho, ho6, hcond.1, hcond.2, (Option.some.inj hkt).symm⟩
  · rw [if_neg hcond] at hkt
    cases hkt

theorem view_eq {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hR0 : EnvRep x.st x.fe x.img x.e)
    (hinv : Inv x gh (fun _ c => c) (fun _ => [])) (hi : gh.i = x.e.et) (hc5 : C5Eq x gh) :
    gh.V = x.fe.base.mapH gh.rho := by
  have hsz : gh.V.consts.size = x.fe.base.consts.size := by
    have h1 : gh.e.off.length = gh.V.consts.size := hinv.rep.off_len
    rw [hinv.off, hR0.off_len] at h1
    exact h1.symm
  have row : ∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → ∃ o, x.e.off[k]? = some o ∧ o + 6 ≤ x.e.et ∧
      gh.V.consts[k]? = some (CInfoH.mapH gh.rho c) := by
    intro k c hc
    obtain ⟨o, ho, ho6⟩ := const_off hR0 hc
    refine ⟨o, ho, ho6, ?_⟩
    rw [hinv.view_below k o ho (by lia), hc]
    rfl
  have hc' : gh.V.consts = (x.fe.base.mapH gh.rho).consts := by
    apply Array.ext_getElem?
    intro k
    show gh.V.consts[k]? = (x.fe.base.consts.map (CInfoH.mapH gh.rho))[k]?
    rw [Array.getElem?_map]
    cases hc : x.fe.base.consts[k]? with
    | some c =>
      obtain ⟨o, ho, ho6, hg⟩ := row k c hc
      rw [hg]
      rfl
    | none =>
      have hk : x.fe.base.consts.size ≤ k := Array.getElem?_eq_none_iff.mp hc
      exact (Array.getElem?_eq_none_iff.mpr (by lia) : gh.V.consts[k]? = none)
  have ht' : gh.V.tables = (x.fe.base.mapH gh.rho).tables := by
    apply Array.ext'
    have h1 : gh.V.tables.toList = (List.range gh.V.consts.size).filterMap
        (tableOfK ⟨gh.V, [], x.fe.wk⟩ gh.e.ews gh.e.off) := hinv.rep.tables
    have h0 : x.fe.base.tables.toList = (List.range x.fe.base.consts.size).filterMap
        (tableOfK x.fe x.e.ews x.e.off) := hR0.tables
    have e2 : (x.fe.base.mapH gh.rho).tables.toList =
        x.fe.base.tables.toList.map (ProjTableH.mapH gh.rho) := Array.toList_map
    rw [e2, h1, h0, List.map_filterMap, hsz]
    refine filterMap_congr' (fun k hk => ?_)
    have hk' : k < x.fe.base.consts.size := List.mem_range.mp hk
    obtain ⟨c, hc⟩ : ∃ c, x.fe.base.consts[k]? = some c := ⟨_, Array.getElem?_eq_getElem hk'⟩
    obtain ⟨o, ho, ho6, hg⟩ := row k c hc
    have hog : gh.e.off[k]? = some o := by rw [hinv.off]; exact ho
    have hkind : kindOf gh.e.ews o = kindOf x.e.ews o := by
      rw [kindOf_of_kindAt (hinv.rep.crec k _ o hg hog).2.2.2.2,
        kindOf_of_kindAt (hR0.crec k c o hc ho).2.2.2.2, ckind_mapH]
    have h5 := hc5 k o ho
    simp only [tableOfK, hg, hog, hc, ho]
    rw [hkind, h5]
    by_cases hcond : kindOf x.e.ews o = 4 ∧ c5Of x.e.ews o ≠ 0
    · have hT := (hinv.tab_below k c o hc ho (by lia) hcond.1 hcond.2).2.2
      rw [h5] at hT
      simp only [if_pos hcond, Option.map_some]
      exact congrArg some hT
    · simp only [if_neg hcond, Option.map_none]
  exact envT_ext hc' ht'

theorem done_key {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    (hinv : Inv x gh (fun _ c => c) (fun _ => [])) (hi : gh.i = x.e.et)
    (hZ : ZoneOK2 x) (hEB : EnvAtBoundary2 x) (hlow : LowSplit x) :
    ConLecheX86.Cap16.capPromote_denote x.st gh.st x.sb gh.st.top gh.rho
        (promoteRoots x.fe.base.consts.toList x.fe.base.tables.toList) ∧
      ∀ h, promoteRoots x.fe.base.consts.toList x.fe.base.tables.toList h →
        ConLecheX86.Cap16.denoteAgree x.st gh.st h (gh.rho h) ∧ gh.rho h < gh.st.top := by
  have hR0 := hEB.rep
  have hD : ConLecheX86.Cap16.capPromote_denote x.st gh.st x.sb gh.st.top gh.rho
      (promoteRoots x.fe.base.consts.toList x.fe.base.tables.toList) := by
    intro r hr
    rcases hr with ⟨c, hcm, hrc⟩ | ⟨tb, htm, hrt⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hcm
      rw [Array.getElem?_toList] at hk
      obtain ⟨o, ho, ho6⟩ := const_off hR0 hk
      exact hinv.renamed_below k c o hk ho (by lia) r hrc
    · obtain ⟨k, c, o, hc, ho, ho6, h4, h5, rfl⟩ := table_of_mem hR0 htm
      exact hinv.tab_ren k c o hc ho (Or.inl (by lia)) h4 h5 r hrt
  have hsplit : ∀ h, promoteRoots x.fe.base.consts.toList x.fe.base.tables.toList h →
      x.sb ≤ h ∨ h < x.P := by
    intro h hr
    by_cases hsb : x.sb ≤ h
    · exact Or.inl hsb
    · refine Or.inr ?_
      have hlt : h < x.sb := Nat.lt_of_not_le hsb
      rcases hr with ⟨c, hcm, hrc⟩ | ⟨tb, htm, hrt⟩
      · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hcm
        rw [Array.getElem?_toList] at hk
        exact hlow.1 k c hk h hrc hlt
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp htm
        rw [Array.getElem?_toList] at hj
        exact hlow.2 j tb hj h hrt hlt
  have hnodes : NodesAgree x.st gh.st x.P :=
    nodesAgree_of_pos hZ.wf hinv.wf (fun h h1 hlt => hinv.keeps_low h h1 hlt) hinv.src_agree.2
  have hgrows : x.P ≤ gh.st.top := by
    have h1 := hinv.grow.top
    rw [hinv.img_top] at h1
    exact h1
  have hpb : x.P ≤ x.sb := Nat.le_trans hZ.zone hZ.below_scratch
  refine ⟨hD, fun h hr => ?_⟩
  rcases hsplit h hr with h1 | h1
  · exact ⟨((hD h hr).1 h1).2, ((hD h hr).1 h1).1⟩
  · have hid : gh.rho h = h := (hD h hr).2 (Nat.lt_of_lt_of_le h1 hpb)
    refine ⟨?_, ?_⟩
    · rw [hid]; exact denoteAgree_low hZ.wf hnodes h1
    · rw [hid]; exact Nat.lt_of_lt_of_le h1 hgrows

/-- **D1**: the zone's store has not shrunk below the zone's base. -/
theorem done_D1 {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
    (hinv : Inv x gh cur hsCur) : x.P ≤ gh.st.top := by
  have h1 := hinv.grow.top
  rw [hinv.img_top] at h1
  exact h1

/-- **D2**: every node below the zone's base is the entry's (handle 0 included: neither store has a node
there). -/
theorem done_D2 {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
    (hZ : ZoneOK2 x) (hinv : Inv x gh cur hsCur) :
    ∀ h : Handle, h < x.P → gh.st.nodes[h]? = x.st.nodes[h]? :=
  (nodesAgree_of_pos hZ.wf hinv.wf (fun h h1 hlt => hinv.keeps_low h h1 hlt) hinv.src_agree.2).1

/-- **D4**: the zone's store stays inside the zone. -/
theorem done_D4 {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
    (hinv : Inv x gh cur hsCur) : gh.st.top ≤ x.pl :=
  hinv.in_zone

theorem done_D2_node {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
    (hZ : ZoneOK2 x) (hinv : Inv x gh cur hsCur) :
    ∀ h, h < x.P → gh.st.node? h = x.st.node? h := by
  intro h hh
  show gh.st.nodes[h]?.map Entry.node = x.st.nodes[h]?.map Entry.node
  rw [done_D2 hZ hinv h hh]

theorem done_D124 {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    (hZ : ZoneOK2 x) (hinv : Inv x gh (fun _ c => c) (fun _ => [])) :
    x.P ≤ gh.st.top ∧ (∀ h, h < x.P → gh.st.node? h = x.st.node? h) ∧ gh.st.top ≤ x.pl :=
  ⟨done_D1 hinv, done_D2_node hZ hinv, done_D4 hinv⟩

theorem name_lt_P {V : Tables2} {x : PromoArgs2 V} (hEB : EnvAtBoundary2 x) {c : CInfoH}
    (hc : c ∈ x.fe.base.consts.toList) : c.cv.name < x.P := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
  rw [Array.getElem?_toList] at hk
  exact hEB.low_split k c hk _ (name_mem_hs c) (hEB.name_low k c hk)

theorem done_A3 {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    (hinv : Inv x gh (fun _ c => c) (fun _ => [])) (hi : gh.i = x.e.et)
    (hZ : ZoneOK2 x) (hEB : EnvAtBoundary2 x) (hBR : BeforeRehash2 x)
    (hra : ∀ h : Handle, x.P ≤ h → x.stc.resBit h = false)
    (hg : ConLecheX86.Link.Kept.Grows { x.stc with cap := x.pl } gh.st) :
    ∀ env : ConLeche.Env, ConLecheX86.Model.Store.ResOK env x.st →
      ConLecheX86.Model.EnvOK x.st x.fe.base env →
      ConLecheX86.Model.Store.ResOK env gh.st ∧ ConLecheX86.Model.EnvOK gh.st (x.fe.base.mapH gh.rho) env := by
  intro env hR hE
  have hc := hBR.cut
  have key := (done_key hinv hi hZ hEB ⟨hEB.low_split, hEB.low_split_tab⟩).2
  have hnodes : NodesAgree x.st gh.st x.P := ⟨done_D2 hZ hinv, hinv.src_agree.2⟩
  refine ⟨hg.res env (resOK_cut hZ.wf hc.nodes_below hc.ctx hc.resBit hra hR)
    (declRes_cut hZ.wf hc.nodes_below hc.ctx hc.declOf_below hc.declOf_above (ConLecheX86.Link.Kept.EnvOK.declRes hE))
    (litRes_cut hc.natRes hc.strRes (ConLecheX86.Link.Kept.EnvOK.litRes hE)), ?_⟩
  have hd : ∀ n, gh.st.declOf n = x.st.declOf n := by
    intro n
    rw [ConLecheX86.Link.EnvGrow.declOf_eq hg.decl n]
    show x.stc.declOf n = x.st.declOf n
    by_cases hh : n < x.P
    · exact hc.declOf_below n hh
    · rw [hc.declOf_above n (Nat.le_of_not_lt hh)]
      cases hz : x.st.declOf n with
      | zero => rfl
      | succ i =>
        exfalso
        obtain ⟨c, hcm, -, hname⟩ :=
          ConLecheX86.Link.Kept.EnvOK.declared_own hE hZ.wf (by rw [hz]; exact Nat.succ_ne_zero i)
        have := name_lt_P hEB hcm
        rw [hname] at this
        exact hh this
  refine ConLecheX86.Link.Kept.EnvOK.ren_new_declOf (K := fun n => decide (n < x.P)) hE hZ.wf hinv.wf ?_ hd ?_
    (hg.natRes.trans hc.natRes) (hg.strRes.trans hc.strRes) ?_ ?_
  · intro n hn
    exact (denoteAgree_low hZ.wf hnodes (by simpa using hn)).2.2.2.1
  · intro c hc'
    exact decide_eq_true (name_lt_P hEB hc')
  · intro c hc' y hy
    exact renAt_of_agree (key y (Or.inl ⟨c, hc', hy⟩)).1
  · intro t ht y hy
    exact renAt_of_agree (key y (Or.inr ⟨t, ht, hy⟩)).1

theorem done_pure_D3 {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} {S : BitVec 64}
    (hinv : Inv x gh (fun _ c => c) (fun _ => [])) (hi : gh.i = x.e.et)
    (hZ : ZoneOK2 x) (hEB : EnvAtBoundary2 x) (hvacc : V.acc S gh.vi)
    (hlow : LowSplit x) (hc5 : C5Eq x gh) (hBR : BeforeRehash2 x)
    (hra : ∀ h : Handle, x.P ≤ h → x.stc.resBit h = false)
    (hg : ConLecheX86.Link.Kept.Grows { x.stc with cap := x.pl } gh.st)
    (hD3 : ConLecheX86.Prove.Store.TiledTo2 gh.st gh.img.us gh.st.top)
    (hVA : Units.AboveLaw V) {us1 : List (BitVec 32)} (hlen : us1.length = gh.img.us.length)
    (hag : ∀ j, j < gh.st.top → us1.getD j 0 = gh.img.us.getD j 0)
    (hz : (gh.st.top < x.pl → us1.getD gh.st.top 0 = 0) ∧ (gh.st.top + 1 < x.pl → us1.getD (gh.st.top + 1) 0 = 0)) :
    PostPure x S { gh.img with us := us1 } gh.vi gh.e gh.st gh.rho := by
  have hok := hinv.imgok
  have hgr := Units.grow_us hok hlen hag
  have hR0 := hEB.rep
  obtain ⟨hD, key⟩ := done_key hinv hi hZ hEB hlow
  have hnodes : NodesAgree x.st gh.st x.P :=
    nodesAgree_of_pos hZ.wf hinv.wf (fun h h1 hlt => hinv.keeps_low h h1 hlt) hinv.src_agree.2
  have hgrows : x.P ≤ gh.st.top := done_D1 hinv
  have hSpec := spec_of_denote x.sb x.P x.pl x.st gh.st x.fe.base.consts.toList
    x.fe.base.tables.toList gh.rho hnodes hgrows hinv.wf hinv.in_zone
    (fun c hc y hy => (key y (Or.inl ⟨c, hc, hy⟩)).1)
    (fun t ht y hy => (key y (Or.inr ⟨t, ht, hy⟩)).1)
    (fun c hc y hy => (key y (Or.inl ⟨c, hc, hy⟩)).2)
    (fun t ht y hy => (key y (Or.inr ⟨t, ht, hy⟩)).2)
  have e1 : (x.fe.base.mapH gh.rho).consts.toList =
      x.fe.base.consts.toList.map (CInfoH.mapH gh.rho) := Array.toList_map
  have e2 : (x.fe.base.mapH gh.rho).tables.toList =
      x.fe.base.tables.toList.map (ProjTableH.mapH gh.rho) := Array.toList_map
  have hV := view_eq hR0 hinv hi hc5
  have hRep : EnvRep gh.st ⟨x.fe.base.mapH gh.rho, [], x.fe.wk⟩ gh.img gh.e := by
    rw [← hV]; exact hinv.rep
  obtain ⟨d1, d2, d4⟩ := done_D124 hZ hinv
  have hkeep := hinv.keep_below
  have hok1 := Units.imgok_us hok hlen hag
  refine ⟨hD, by rw [e1, e2]; exact hSpec, Units.envRep_us hok hRep hlen hag, hinv.geom, hinv.et,
    hVA hok hlen hag hinv.vok, hvacc, hinv.litres,
    hok1.arena, ConLecheX86.F2.Prove.Store.GenChunkMk.PayloadOK2.of_agree hok.wf2 hinv.payload hag, ?_, ?_, hinv.tapp, hinv.tlam, hinv.tpi, hinv.tapp_lg, hinv.tlam_lg,
    hinv.tpi_lg, hinv.grow.keep.1, hinv.grow.keep.2, d1, d2, d4, done_A3 hinv hi hZ hEB hBR hra hg,
    Units.tiles_us hD3 hag,
    hg.ext.cap, hok1, fun j hj => (hag j (Nat.lt_of_lt_of_le hj d1)).trans (hkeep j hj), hinv.decl_below hBR.cut,
    ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_old hinv.wf hok hgr hinv.cache, hz⟩
  · rw [hinv.img_top]; try rfl
  · rw [hinv.img_limit]; try rfl

theorem d3_of_padsOK2 {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle} (hinv : Inv x gh cur hsCur)
    (hpads : ConLecheX86.Model.Store.PadsOK2 gh.st gh.img.us) :
    ConLecheX86.Prove.Store.TiledTo2 gh.st gh.img.us gh.st.top :=
  ConLecheX86.Model.Store.TiledTo2.of_splitOK hinv.imgok.wf2 hinv.packed hpads

/-! ## The memory side -/

/-- The spatial part of `BodyMem` at the ghost `gh`. -/
abbrev Spat {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    (Top.Mem x gh t.regs.r15.toBitVec t.regs.r14.toBitVec (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗ R)

/-- `Spat` with `Top.Mem` spelled out. -/
abbrev Core {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img ∗ V.cells t.regs.r14.toBitVec gh.vi ∗
      LitCell t.regs.r14.toBitVec x.lr ∗ EnvCells t.regs.r14.toBitVec gh.e ∗
      PromoTopCell t.regs.r14.toBitVec x.P ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
      StackCells x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗
      ScratchCells2 t.regs.r15.toBitVec x.pl (gh.sc.cur gh.vi)) ∗ R)

/-- `Spat` is `Core` (the definition of `Top.Mem`). -/
theorem spat_core {V : Tables2} {x : PromoArgs2 V} {R : SepProp} {ra : Int64} {t : MachineData}
    {gh : Ghost V} {m : DataMem} (hm : m ⊨ Spat x R ra t gh) : m ⊨ Core x R ra t gh := hm

section Body

variable {V : Tables2} {x : PromoArgs2 V} {R : SepProp} {ra : Int64} {t s0 : MachineData}
  {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
  {extra : Ghost V → MachineData → Prop}

theorem sat_body {m : DataMem} (hm : m ⊨ BodyMem x R ra t s0 cur hsCur extra) :
    ∃ gh : Ghost V, (Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi) ∧
      m ⊨ Spat x R ra t gh := by
  obtain ⟨h, ⟨gh, hh⟩, hk⟩ := hm
  have hh' : (⌜Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi⌝ ∗
      Spat x R ra t gh).holds h := hh
  rw [pure_sepConj] at hh'
  exact ⟨gh, hh'.1, h, hh'.2, hk⟩

/-- The cut's memory opened at its ghost. -/
theorem wpS_body {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : ∀ gh : Ghost V, (Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi) →
      wpS p Q E s (Satisfies (Core x R ra t gh))) :
    wpS p Q E s (Satisfies (BodyMem x R ra t s0 cur hsCur extra)) :=
  fun m hm => let ⟨gh, hφ, hm'⟩ := sat_body hm; h gh hφ m (spat_core hm')

end Body

theorem done_outcome {V : Tables2} {x : PromoArgs2 V} {R : SepProp} {ra a : Int64} {t st : MachineData}
    {img' : StoreImg2} {vi' : V.Img} {e' : EnvImg} {st2 : Store} {rho : Handle → Handle}
    {sus : List (BitVec 32)} (hsus : sus.length = (scrW x).length) (ha : a = ra) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : PostPure x t.regs.r14.toBitVec img' vi' e' st2 rho)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PostCells x t img' vi' e' st2 sus ∗ R)) :
    (capPromoteC2 V).Outcome 0 x R ra t ⟨st, a⟩ := by
  rw [ha]
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero]
  have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) hm
  refine Satisfies.mono (sepConj_mono_right ?_) hm'
  rw [SepProp.emp_sepConj]
  refine sepConj_mono_left ?_
  exact Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right e'
    (Entails.sepExists_right st2 (Entails.sepExists_right rho
      (Entails.sepExists_right sus (SepProp.pure_intro ⟨hsus, hφ⟩))))))

/-! ## The region -/

set_option maxHeartbeats 8000000 in
theorem done_region_of_D3 {V : Tables2}
    (hD3 : ∀ (x : PromoArgs2 V) (gh : Ghost V), Inv x gh (fun _ c => c) (fun _ => []) → gh.i = x.e.et →
      ConLecheX86.Prove.Store.TiledTo2 gh.st gh.img.us gh.st.top)
    (hVA : Units.AboveLaw V)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) :
    DoneRegion V := by
  intro x _ R ra t
  xenter hk
  have hpre' : Regs x t s := hpre
  obtain ⟨h14, h15, hsp, hdf, hal, hkept, hargs, hacc⟩ := hpre'
  obtain ⟨hAR, hBR, hZ, hEB, hCS, hok0, hvok0, hlr0, hfit⟩ := id hargs
  obtain ⟨hsa0, hva0, hea0, hSA0⟩ := id hacc
  have hSA : StackArea x.lo t.regs.rsp.toBitVec := hSA0
  have hT : x.lo.toNat + 160 ≤ t.regs.rsp.toBitVec.toNat := hfit.2
  have hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := hsa0
  refine wpS_body (fun gh ⟨hinv, hscan, hdone, hvacc⟩ => ?_)
  have hφ : ∀ us1 : List (BitVec 32), us1.length = gh.img.us.length →
      (∀ j, j < gh.st.top → us1.getD j 0 = gh.img.us.getD j 0) →
      ((gh.st.top < x.pl → us1.getD gh.st.top 0 = 0) ∧ (gh.st.top + 1 < x.pl → us1.getD (gh.st.top + 1) 0 = 0)) →
      PostPure x t.regs.r14.toBitVec { gh.img with us := us1 } gh.vi gh.e gh.st gh.rho := fun us1 h1 h2 h3 =>
    done_pure_D3 hinv hdone hZ hEB hvacc ⟨hEB.low_split, hEB.low_split_tab⟩ hinv.c5_eq hBR hBR.cut.resBit_above
      hinv.grows (hD3 x gh hinv hdone) hVA h1 h2 h3
  have hpl32 : x.pl ≤ 2 ^ 32 := Nat.le_trans hZ.below_scratch hBR.sb_lt
  have hulen : gh.img.us.length = x.pl := hinv.imgok.arena.len.trans hinv.grows.ext.cap
  have hxl : x.pl ≤ x.img.us.length := by rw [hok0.len]; exact hZ.zone_cap
  have hxc : x.img.us.length ≤ 2 ^ 32 := by rw [hok0.len]; exact hBR.imgs.1.wf2.cap_le
  have hB : ∀ (i : BitVec 64), gh.st.top ≤ i.toNat → i.toNat < x.pl → WrOK (t.regs.r15.toBitVec + i * 4#64) 4 := fun i h1 h2 => by
    have hf : x.img.fl ≤ gh.st.top := by
      have := hinv.imgok.floor; rw [hinv.img_top, hinv.grow.keep.1] at this; exact this
    exact wr_less (hsa.wr.unit (i := i) rfl (Nat.le_trans hf h1) (by lia) hxc) (by lia)
  have htl := hinv.in_zone
  have htn : (BitVec.ofNat 64 gh.img.top).toNat = gh.st.top := by
    rw [hinv.img_top, BitVec.toNat_ofNat]; lia
  have hpn : (BitVec.ofNat 64 x.pl).toNat = x.pl := by rw [BitVec.toNat_ofNat]; lia
  have e14 : t.regs.r14.toBitVec = s.regs.r14.toBitVec := by rw [h14]
  have ersp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; simp only [frame, BitVec.sub_add_cancel]
  have hsp40 : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec := by
    rw [hsp]; rfl
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [← e14]; exact hsa.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hat : StackAt 40 t.regs.rsp.toBitVec := hSA.guard (by lia)
  have hKw : WrOK s.regs.rsp.toBitVec 48 := by rw [← hsp40]; exact hat.2
  have hKr : RdOK s.regs.rsp.toBitVec 48 := RdOK.of_wr hKw
  have hlo40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have e15 : t.regs.r15.toBitVec = s.regs.r15.toBitVec := by rw [h15]
  rw [e15] at hB
  simp only [Core, Saved, StoreCells2, EnvCells, PromoTopCell, ZoneCells, ScanCell, O_ENV_SCAN,
    ConLecheX86.Prove.Cap16.O_PROMO_LIMIT, frame]
  rw [e14, e15, ersp]
  have fin : ∀ (us1 : List (BitVec 32)) (st : MachineData) (a : Int64),
      us1.length = gh.img.us.length → (∀ j, j < gh.st.top → us1.getD j 0 = gh.img.us.getD j 0) →
      ((gh.st.top < x.pl → us1.getD gh.st.top 0 = 0) ∧ (gh.st.top + 1 < x.pl → us1.getD (gh.st.top + 1) 0 = 0)) → a = ra →
      st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false → Kraken.X64.SysV.SavedRegs t st → Kept t st →
      (st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (PostCells x t { gh.img with us := us1 } gh.vi gh.e gh.st (gh.sc.cur gh.vi) ∗ R)) →
      (capPromoteC2 V).Outcome 0 x R ra t ⟨st, a⟩ := fun us1 st a h1 h2 h3 ha hr hd hs hk' hm =>
    done_outcome hinv.scr_len ha hr hd hs hk' (hφ us1 h1 h2 h3) hm
  have hlo40' : x.lo.toNat + 40 ≤ (s.regs.rsp.toBitVec + 40#64).toNat := by rw [← ersp]; exact hlo40
  obtain ⟨T, hTd⟩ : ∃ T : BitVec 64, T = BitVec.ofNat 64 gh.img.top := ⟨_, rfl⟩
  rw [← hTd] at htn ⊢
  have hTs : BitVec.ofNat 64 gh.st.top = T := by rw [← hinv.img_top]; exact hTd.symm
  xrun hk
  ·
    have hlt : gh.st.top < gh.img.us.length := by
      rename_i hroom
      have h1 := hroom
      rw [BitVec.ult_eq_decide, htn, hpn] at h1
      rw [hulen]; exact of_decide_eq_true h1
    have hidx : T.toNat < gh.img.us.length := by rw [htn]; exact hlt
    have htn1 : (T + 1#64).toNat = gh.st.top + 1 := by
      rw [BitVec.toNat_add, htn]; simp only [BitVec.toNat_ofNat]; lia
    have hlen1 : (gh.img.us.set T.toNat 0#32).length = gh.img.us.length := List.length_set ..
    have hw0 := hB T (by lia) (by lia)
    xrun hk
    ·
      have hlt1 : gh.st.top + 1 < gh.img.us.length := by
        rename_i hroom
        have h1 := hroom
        rw [BitVec.ult_eq_decide, htn1, hpn] at h1
        rw [hulen]; exact of_decide_eq_true h1
      have hw1 := hB (T + 1#64) (by lia) (by lia)
      have hidx1 : (T + 1#64).toNat < (gh.img.us.set T.toNat 0#32).length := by rw [htn1, hlen1]; exact hlt1
      xrun hk
      xend
      refine fin ((gh.img.us.set T.toNat 0#32).set (T + 1#64).toNat 0#32) _ _ (by rw [List.length_set, List.length_set]) (fun j hj => ?_)
        ⟨fun _ => ?_, fun _ => ?_⟩ rfl ?_ ?_ ?_ hkept ?_
      · rw [htn, htn1, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), List.getElem?_set_ne (by lia),
          ← List.getD_eq_getElem?_getD]
      · rw [htn, htn1, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), List.getElem?_set_self hlt]; rfl
      · rw [htn1, List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hlen1]; exact hlt1)]; rfl
      · xnormt; rw [ersp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · xnormt; exact hdf
      · exact ⟨rfl, rfl, rfl, rfl, by xnormt; exact h14, by xnormt; exact h15⟩
      · simp only [PostCells]
        rw [ersp, stack_frame40' hlo40']
        simp only [StoreCells2, EnvCells, PromoTopCell, ZoneCells, ScanCell, O_ENV_SCAN,
          ConLecheX86.Prove.Cap16.O_PROMO_LIMIT, hTs, ← hTd]
        rw [e14, e15]
        xsep hm
    ·
      have hge1 : ¬ gh.st.top + 1 < x.pl := by
        rename_i hfull
        intro h
        have h1 : (T + 1#64).ult (BitVec.ofNat 64 x.pl) = true := by
          rw [BitVec.ult_eq_decide]; exact decide_eq_true (by rw [htn1, hpn]; exact h)
        rw [h1] at hfull; cases hfull
      xend
      refine fin (gh.img.us.set T.toNat 0#32) _ _ (List.length_set ..) (fun j hj => ?_)
        ⟨fun _ => ?_, fun h => absurd h hge1⟩ rfl ?_ ?_ ?_ hkept ?_
      · rw [htn, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), ← List.getD_eq_getElem?_getD]
      · rw [htn, List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]; rfl
      · xnormt; rw [ersp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · xnormt; exact hdf
      · exact ⟨rfl, rfl, rfl, rfl, by xnormt; exact h14, by xnormt; exact h15⟩
      · simp only [PostCells]
        rw [ersp, stack_frame40' hlo40']
        simp only [StoreCells2, EnvCells, PromoTopCell, ZoneCells, ScanCell, O_ENV_SCAN,
          ConLecheX86.Prove.Cap16.O_PROMO_LIMIT, hTs, ← hTd]
        rw [e14, e15]
        xsep hm
  ·
    rename_i hfull
    have hge : ¬ gh.st.top < x.pl := by
      intro hlt
      have h1 : T.ult (BitVec.ofNat 64 x.pl) = true := by
        rw [BitVec.ult_eq_decide]; exact decide_eq_true (by rw [htn, hpn]; exact hlt)
      rw [h1] at hfull; cases hfull
    xend
    refine fin gh.img.us _ _ rfl (fun _ _ => rfl) ⟨fun h => absurd h hge, fun h => absurd (Nat.lt_of_succ_lt h) hge⟩ rfl ?_ ?_ ?_ hkept ?_
    · xnormt; rw [ersp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · xnormt; exact hdf
    · exact ⟨rfl, rfl, rfl, rfl, by xnormt; exact h14, by xnormt; exact h15⟩
    · simp only [PostCells]
      rw [ersp, stack_frame40' hlo40']
      simp only [StoreCells2, EnvCells, PromoTopCell, ZoneCells, ScanCell, O_ENV_SCAN,
        ConLecheX86.Prove.Cap16.O_PROMO_LIMIT, hTs, ← hTd]
      rw [e14, e15]
      xsep hm

theorem done_region_of_padsOK2 {V : Tables2}
    (hpads : ∀ (x : PromoArgs2 V) (gh : Ghost V), Inv x gh (fun _ c => c) (fun _ => []) → gh.i = x.e.et →
      ConLecheX86.Model.Store.PadsOK2 gh.st gh.img.us)
    (hVA : Units.AboveLaw V) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) :
    DoneRegion V :=
  done_region_of_D3 (fun x gh h hd => d3_of_padsOK2 h (hpads x gh h hd)) hVA hk

theorem done_region {V : Tables2} (hVA : Units.AboveLaw V) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) : DoneRegion V :=
  done_region_of_padsOK2 (fun _ _ h _ => h.pads) hVA hk

end ConLecheX86.F2.Prove.Cap16.Top.Done115
