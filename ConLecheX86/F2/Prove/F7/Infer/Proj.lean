import ConLecheX86.F2.Prove.F7.Infer.ProjBase
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Infer.Proj
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Proj
open_if_ns ConLecheX86.Prove.F7.Infer.Body.Proj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

/-! Helpers of this file (their own namespace: the arm's other files share `Proj`). -/
namespace Main

open_if_ns ConLecheX86.Prove.F7.Infer.Body.Proj.Main
/-! ## The model of the arm and the facts of the `inst_lparams` call -/

theorem instLP_ok {ks : List Handle} {us e b : Handle} {usL : List Handle} {σ σ' : RState}
    (hu : σ.store.viewLs? us = some usL) (h : Red.instLPHF2 ks usL e σ = .ok (b, σ')) :
    instLevelParamsHF2 ks us e σ = .ok (b, σ') :=
  (F7.RM.bind_ok (ConLecheX86.Prove.F7.Infer.Body.Proj.readS_ok' (f := (·.viewLs? us)) hu)).trans h

/-- **The model of the arm**, from the facts the text's run gives. -/
theorem proj_model (L : Lim2) (K : EnvV → Nat → Bool → KnotH) (n : Nat) (x : HFD) (fe : EnvV) (e : Bool)
    {σ0 σ1 σ2 σ3 σ4 σ5 : RState} {sn : Handle} {fi : Nat} {pe tpe te hh us b v : Handle} {en : ProjEntryH}
    {targs : List Handle}
    (hv : σ0.store.viewE? x.i = some (.proj sn fi pe))
    (h1 : (if x.f = true then (K fe n e).inferIO x.d pe else (K fe n e).infer x.d pe) σ0 = .ok (tpe, σ1))
    (h2 : (K fe n e).whnf x.d tpe σ1 = .ok (te, σ2))
    (h3 : Red.appFnS σ2.store te = some hh) (h4 : σ2.store.viewE? hh = some (.const sn us))
    (h5 : fe.findProjV σ2.store sn fi = some en) (h6 : Red.appArgsAccS σ2.store te [] = some targs)
    (h8 : targs.length = en.numParams) (h9 : σ2.store.lsLen? us = some en.levelParams.length)
    (hg : checkProjGuardHF2 (K fe n e) fe x.d en us σ2 = .ok ((), σ3))
    (hb : instLevelParamsHF2 en.levelParams us en.body σ3 = .ok (b, σ4))
    (hr : (instListRevHF2 b (targs.toArray.push pe) : RM Handle) σ4 = .ok (v, σ5)) :
    bodyM L K n x fe e σ0 = .ok (v, σ5) := by
  rw [bodyM_proj L K n x fe e σ0 hv]
  cases hf : x.f
  · rw [hf, if_neg Bool.false_ne_true] at h1
    rw [if_neg Bool.false_ne_true]
    exact inferProjH_ok h1 h2 h3 h4 h5 h6 rfl h8 h9 hg hb hr
  · rw [hf, if_pos rfl] at h1
    rw [if_pos rfl]
    exact inferProjH_ok (k := (K fe n e).ioView) h1 h2 h3 h4 h5 h6 rfl h8 h9
      (by rw [guard_io]; exact hg) hb hr

/-- A level-list node's units lie below the top. -/
theorem ls_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {us : List Handle}
    (hv : st.viewLs? h = some us) : h + 4 + us.length ≤ img.top := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  obtain ⟨-, hs2⟩ := hok.wf2.span h ent he
  rw [hnode] at hs2
  have hu : (Node.ls us).units = 2 * (2 + (us.length + 1) / 2) := rfl
  rw [hu] at hs2
  rw [hok.top]
  simp only [Handle] at hs2 ⊢
  omega

/-- A 32-bit load at unit `r + j` (`movl 4j(%r15,%r,4)`), zero-extended: the field the unit holds. -/
theorem unitU {us : List (BitVec 32)} {r : BitVec 64} {h j a : Nat} (hr : r.toNat = h)
    (hf : us.getD (h + j) 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + j) 0#32)).toNat = a := by
  rw [hr, show (0#32 : BitVec 32) = 0 from rfl, hf, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem cnt_eqU {ews : List (BitVec 64)} {uss : List (BitVec 32)} {L us : Nat} {lps usL : List Handle}
    (hc : BitVec.setWidth 64 (BitVec.setWidth 32 (ews.getD ((BitVec.ofNat 64 L * 8#64).toNat / 8) 0#64)) =
      u64At uss ((BitVec.ofNat 64 us).toNat + 2))
    (hL : L < 2 ^ 32) (hu : us < 2 ^ 32) (hLc : u32At ews L 0 = lps.length)
    (hf : u64At uss (us + 2) = BitVec.ofNat 64 usL.length) (hul : usL.length < 2 ^ 64) :
    lps.length = usL.length := by
  have e2 : (BitVec.ofNat 64 us).toNat = us := by rw [BitVec.toNat_ofNat]; omega
  rw [e2, hf] at hc
  have h := congrArg BitVec.toNat hc
  rw [ConLecheX86.Prove.F7.Infer.Body.Proj.Main.cnt_val hL hLc, BitVec.toNat_ofNat] at h
  omega

/-- `leaq 16(%r15,%rax,4)` with `rax = us`: the address of unit `us + 4`. -/
theorem add_4_16 (a : BitVec 64) {u : Nat} (_hu : u < 2 ^ 32) :
    a + BitVec.ofNat 64 u * 4#64 + 16#64 = a + BitVec.ofNat 64 (4 * (u + 4)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem ks_holds {img : StoreImg2} {e : EnvImg} {L n : Nat} {lps : List Handle} (hn : n = lps.length)
    (hLw : L + (lps.length + 2) / 2 ≤ e.ews.length)
    (hLe : ∀ i (hi : i < lps.length), u32At e.ews L (i + 1) = lps[i]) :
    ConLecheX86.F2.Prove.F7.KLoc.Holds img e n lps (.env e.eb (2 * L + 1)) := by
  have ha : areaWs e e.eb = e.ews := by
    show (if e.eb = e.eb then e.ews else e.rws) = e.ews; exact if_pos rfl
  show (e.eb = e.eb ∨ e.eb = e.rb) ∧ 2 * L + 1 + n ≤ 2 * (areaWs e e.eb).length ∧
    ∀ i, i < n → u32W (areaWs e e.eb) (2 * L + 1 + i) = lps.getD i 0
  rw [ha]
  refine ⟨Or.inl rfl, by omega, fun i hi => ?_⟩
  have hi' : i < lps.length := by omega
  have h := hLe i hi'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, ← h]
  delta u32W u32At X86WP.Heap.fld
  rw [show (2 * L + 1 + i) / 2 = L + (i + 1) / 2 by omega, show (2 * L + 1 + i) % 2 = (i + 1) % 2 by omega]
  rfl

theorem vs_holds {img : StoreImg2} {e : EnvImg} {us n : Nat} {usL : List Handle} (hn : n = usL.length)
    (hf : FieldsOK2 img.us us (.ls usL)) (htop : us + 4 + usL.length ≤ img.top) :
    ConLecheX86.F2.Prove.F7.KLoc.Holds img e n usL (.arena (us + 4)) := by
  refine ⟨by omega, fun i hi => ?_⟩
  have hi' : i < usL.length := by omega
  have h := hf.2 i hi'
  simp only [List.getD_eq_getElem?_getD] at h ⊢
  rw [List.getElem?_eq_getElem hi', Option.getD_some]
  exact h

theorem ptype_cont (L : Lim2) (K : EnvV → Nat → Bool → KnotH) (n : Nat) (x : HFD) (fe : EnvV) (e : Bool)
    {σ0 σ1 σ2 σ3 σ4 : RState} {T : Handle} {fi : Nat} {pe v1 v2 hh us b : Handle} {nk : Nat} {tb : ProjTableH}
    {usL : List Handle}
    (hv : σ0.store.viewE? x.i = some (.proj T fi pe))
    (h1 : (if x.f = true then (K fe n e).inferIO x.d pe else (K fe n e).infer x.d pe) σ0 = .ok (v1, σ1))
    (h2 : (K fe n e).whnf x.d v1 σ1 = .ok (v2, σ2))
    (h3 : Red.appFnS σ2.store v2 = some hh) (h4 : σ2.store.viewE? hh = some (.const T us))
    (h5 : fe.findProjV σ2.store T fi = some (tb.entryH fi))
    (hnk : Red.numArgsS σ2.store v2 0 = some nk) (hnp : nk = tb.numParams)
    (husL : σ2.store.viewLs? us = some usL) (hlen : tb.levelParams.length = usL.length)
    (hg : checkProjGuardHF2 (K fe n e) fe x.d (tb.entryH fi) us σ2 = .ok ((), σ3))
    (hb : Red.instLPHF2 tb.levelParams usL (tb.bodies.getD fi 0) σ3 = .ok (b, σ4))
    (hx23 : σ2.store.Ext σ3.store) (hx34 : σ3.store.Ext σ4.store) :
    ∀ targs, Red.appArgsAccS σ4.store v2 [] = some targs → ∀ v σ',
      (instListRevHF2 b (targs.toArray.push pe) : RM Handle) σ4 = .ok (v, σ') →
        bodyM L K n x fe e σ0 = .ok (v, σ') := by
  intro targs htg v σ' hr
  obtain ⟨l, hl, hll⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.appArgs_of_numArgs v2 0 nk [] hnk
  have hl4 := ConLecheX86.Prove.F7.Infer.Body.Proj.appArgsAccS_ext (hx23.trans hx34) _ _ _ hl
  rw [htg] at hl4
  cases hl4
  refine proj_model L K n x fe e hv h1 h2 h3 h4 h5 hl ?_ ?_ hg (instLP_ok (hx23.viewLs? husL) hb) hr
  · show _ = tb.numParams
    simp only [List.length_nil, Nat.add_zero] at hll
    omega
  · show (σ2.store.viewLs? us).map List.length = some tb.levelParams.length
    rw [husL, hlen]; rfl

theorem top_le_len {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) : img.top ≤ img.us.length := by
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.top, hok.arena.len]
  omega

end Main

open Main

section Proof

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
theorem r_proj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hfp : ConLecheX86.F2.Prove.Env.envFindProjC.Meets 0 (Kraken.Labels.label! "env_find_proj"))
    (hguard : (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 W K n).Meets 0 (Kraken.Labels.label! "infer_guard"))
    (ndl : Nat) (hndl : ndl + 96 ≤ cStackSlack)
    (hilp : (instLPK W ndl).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hTy : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → ConLecheX86.F2.Prove.F7.Infer.GuardSig.GuardTypes fe σ.store)
    (hPT : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → ∀ T tb, fe.findTableV σ.store T = some tb →
      (∃ v, σ.store.node? tb.ctor = some (.n v)) ∧ ∀ j < tb.numFields, LiveE σ.store (tb.bodies.getD j 0))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts L W K n y R ra t).Region ((bodyC L W K n).Outcome 0 y R ra t) .proj := by
  xenter hk
  obtain ⟨sn, fi, pe, hrsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hEO, hview, hrep, hacc⟩ := hpre
  have hEO' := hEO
  obtain ⟨hS, hB, hal8, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hEO'
  have hS' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hcs : cStackSlack = 331776 := rfl
  obtain ⟨hsn, hroom, harea8, hal0⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.stack_facts (s := s) hrsp hlim hslack harea hal8
  refine ConLecheX86.Prove.F7.Infer.Body.Proj.wpS_ent' (armMem_flat W hrsp hS' hB') ?_
  have hok := hrep.1
  have hwf := hok.wf
  obtain ⟨hi1, hi4, hlen⟩ := view_spanW hok hview 8 rfl
  have hfo := fields_of_view hok.arena hview
  replace hi32 := ConLecheX86.Prove.F7.Infer.Body.Proj.natLT hi32
  obtain ⟨hsnl, hpel, hsnN, hpeL⟩ := proj_kids hwf hview
  have hBw : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hB' ▸ hacc.1.2.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hacc.1.1
  have hEw : WrOK y.x.env.eb (8 * y.x.env.ews.length) := hacc.2.2.1.1
  have hstw : WrOK y.lo (t.regs.rsp.toBitVec.toNat + 8 - y.lo.toNat) := harea.2.2
  have hlot : y.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := harea.1
  xrun hk
  xcallK2 hKM.infer with { y with a := ⟨pe, y.a.f, y.a.d⟩ } (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [kcells_eq, ← hS', ← hB']
    simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs =>
    exact ⟨unitU (a := pe) hbx (ConLecheX86.Prove.Store.u64At_pack (a := sn) (b := pe) hfo.1 (by omega) (by omega)).2 (by omega), zx32 h13 (ConLecheX86.Prove.F7.Infer.Body.Proj.bool_lt32 _), h12, hpeL⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept ?_))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  replace hm1 : (if y.a.f = true then (K y.fe n y.e).inferIO y.a.d pe else (K y.fe n y.e).infer y.a.d pe) y.σ =
    .ok (v1, σ1) := hm1
  obtain ⟨hax1, hlv1⟩ := hres1
  replace hrep1 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x1 σ1 := hrep1
  replace hgeo1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hgeo1
  replace hext1 : y.σ.store.Ext σ1.store := hext1
  replace hφ1 : φ1 ≤ y.φ := hφ1
  have hacc1 := hacc.of_geom hgeo1
  have henv1 : x1.env = y.x.env := hgeo1.2.2.1
  simp only [KAt]
  rw [kcells_eq, ← hS', ← hB', henv1]
  simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, sepConj_assoc]
  xrun hk
  xcallK2 hKM.whnf with { y with x := x1, σ := σ1, φ := φ1, a := ⟨v1, y.a.d⟩ } (frame := F2)
  case hmem =>
    simp only [KAt]
    rw [kcells_eq, ← hS', ← hB', henv1]
    simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs => exact ⟨zx32 hax1 (hlv1.lt32 hrep1.1.wf), h12, hlv1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφn
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc1
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept ?_))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hret =>
  intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  replace hm2 : (K y.fe n y.e).whnf y.a.d v1 σ1 = .ok (v2, σ2) := hm2
  obtain ⟨hax2, hlv2⟩ := hres2
  replace hrep2 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x2 σ2 := hrep2
  replace hgeo2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x1 x2 := hgeo2
  replace hext2 : σ1.store.Ext σ2.store := hext2
  replace hφ2 : φ2 ≤ φ1 := hφ2
  have hgeo12 := hgeo1.trans hgeo2
  have hacc2 := hacc.of_geom hgeo12
  have henv2 : x2.env = y.x.env := hgeo12.2.2.1
  have hBr2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := (hB' ▸ hacc2.1.2.1)
  have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB' ▸ hacc2.1.2.1
  simp only [KAt]
  rw [kcells_eq, ← hS', ← hB', henv2]
  simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, sepConj_assoc]
  xrun hk
  obtain ⟨hv20, hv23, hlen2, hv232⟩ := live_facts' hrep2.1 hlv2
  refine len_call (F := ?Fs) (by xtgt) hsl (st := σ2.store) (img := x2.img) (e := v2) ?hm ?hb hal0 rfl hrep2.1 hlv2
    ?hdi hBr2 ?hstk ?hret
  case hm =>
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.slot_split y.lo s.regs.rsp.toBitVec (by omega)]
    xent
  case hb =>
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.slot_split y.lo s.regs.rsp.toBitVec (by omega)]
    xent
  case hdi => exact zx32 hax2 (hlv2.lt32 hrep2.1.wf)
  case hstk => exact StackArea.guard (slack := 0) harea8 (by have := harea8.1; omega)
  case hret =>
  intro s3 nk hh hnk hhh hax3 hdx3 hhl
  obtain ⟨hh0, hh3, hlen3, hh32⟩ := live_facts' hrep2.1 hhl
  have hext12 : y.σ.store.Ext σ2.store := hext1.trans hext2
  have hext12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
  have hv2 := hext12.viewE? hview
  obtain ⟨-, hi4', -⟩ := view_spanW hrep2.1 hv2 8 rfl
  have hfo2 := fields_of_view hrep2.1.arena hv2
  xstep 1
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x2.img.us) (by xent) hBr2 (fun hU => ?_)
  obtain ⟨rh0, ah0⟩ := hU.tag s3.regs.rdx.toBitVec (by rw [hdx3]; omega)
  xstep 3
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (ConLecheX86.Prove.F7.Infer.Body.Proj.end_any hm (by xent))
  rename_i htag
  obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.1 hhl
  rw [hdx3, tag_val' hrep2.1.arena hvh] at htag
  obtain ⟨T, us, rfl⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.const_of_tag htag
  obtain ⟨hTl, husl, hTN, usL, husL⟩ := const_kids hrep2.1.wf hvh
  have hfh := fields_of_view hrep2.1.arena hvh
  obtain ⟨-, hh4, -⟩ := view_span hrep2.1 hvh
  have hu4 : 4 ≤ (Node.e (NodeE.const T us)).units := by simp [Node.units, Node.small, Node.words]
  obtain ⟨rh3, ah3⟩ := hU.unit s3.regs.rdx.toBitVec 12 3 rfl (by rw [hdx3]; omega)
  xstep 2
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x2.img.us) (by xent) hBr2 (fun hUa => ?_)
  obtain ⟨rh2, ah2⟩ := hUa.unit s3.regs.rdx.toBitVec 8 2 rfl (by rw [hdx3]; omega)
  xstep 2
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x2.img.us) (by xent) hBr2 (fun hUb => ?_)
  obtain ⟨re6, ae6⟩ := hUb.pair s.regs.rbx.toBitVec 24 6 rfl (by rw [hbx]; omega)
  xrun hk
  obtain ⟨hT1, hu1⟩ := ConLecheX86.Prove.Store.u64At_pack (a := T) (b := us) hfh (by omega) (by omega)
  have hVT : BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 T :=
    BitVec.eq_of_toNat_eq (by rw [unitU hdx3 hT1 (by omega), BitVec.toNat_ofNat]; omega)
  have hVu : BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 us :=
    BitVec.eq_of_toNat_eq (by rw [unitU hdx3 hu1 (by omega), BitVec.toNat_ofNat]; omega)
  rw [hVT, hVu]
  have hfi64 := proj_fits hrep2.1.wf hv2
  have hER2 : EnvRep σ2.store y.fe x2.img y.x.env := by
    have h := hrep2.2.2.1.1
    rw [henv2] at h
    exact h
  have hacc2' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x2.img ∧ EnvAcc y.x.env := by
    refine ⟨?_, ?_⟩
    · rw [hB', hS']; exact hacc2.1
    · have h := hacc2.2.2.1
      rw [henv2] at h
      exact h
  refine fp_call (F := ?Fp) (by xtgt) hfp
    { st := σ2.store, V := y.fe, img := x2.img, e := y.x.env, n := T, i := fi } ?hm ?hb hal0 rfl hrep2.1 hER2 hTN
    ?hdi ?hsi hacc2' ?hstk ?hnone ?hsome
  case hm =>
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.slot_split y.lo s.regs.rsp.toBitVec (by omega)]
    delta KRestP SRest ConLecheX86.Prove.F7.Infer.Body.Proj.ERest StoreCells2 EnvCells
    rw [henv2]
    xent
  case hb =>
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.slot_split y.lo s.regs.rsp.toBitVec (by omega)]
    delta KRestP SRest ConLecheX86.Prove.F7.Infer.Body.Proj.ERest StoreCells2 EnvCells
    rw [henv2]
    xent
  case hdi => show (BitVec.ofNat 64 T).toNat = T; rw [BitVec.toNat_ofNat]; omega
  case hsi => rw [hbx, hfo2.2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hfi64
  case hstk => exact StackArea.guard (slack := 0) harea8 (by have := harea8.1; omega)
  case hnone =>
    intro hfn s4 hax4 hdx4 hcx4
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_regs3 hax4 hdx4 hcx4]
    xrun hk
    xcut (.pmiss sn fi pe T us s3.regs.rax.toBitVec x2 σ2 φ2)
    · exact ⟨hrsp, rfl, hkept, h14, h15, hbx, hEO, hv2, hrep2, hgeo12, hacc2, Nat.le_trans hφ2 hφ1, hTN,
        Nat.lt_trans hTl hh32⟩
    · delta PmissMem
      dsimp only
      exact hm
  case hsome =>
  intro en hen s4 ⟨tb, htb, hfin, hent, hTA, o, c, hrdx, hcrec, hfv⟩
  obtain ⟨o', p, c', hrcx, hrdx', hrax, hcrec', hname', hkind, hc5, hp0, hpw, htab⟩ := hTA
  rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_regs3 hrax hrdx' hrcx]
  have hebg := hER2.eb_geom
  have het := hER2.et_le
  have hews := hER2.ews_cap
  replace hpw : p + tableWords tb.numFields ≤ y.x.env.et := hpw
  have htw : tableWords tb.numFields = 2 + (tb.numFields + 1) / 2 := rfl
  have hrax0 : y.x.env.eb + BitVec.ofNat 64 (8 * p) ≠ 0#64 := ConLecheX86.Prove.F7.Infer.Body.Proj.base_off_ne0 hebg.1 (by omega)
  replace hcrec' : CRecOK y.x.env.ews y.x.env.et o' c' := hcrec'
  have ho6 : o' + 6 ≤ y.x.env.et := hcrec'.1
  xstep 4
  rotate_left
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x2.img.us) (by xent) hBr2 (fun hU2 => ?_)
  obtain ⟨re2', ae2'⟩ := hU2.unit s.regs.rbx.toBitVec 8 2 rfl (by rw [hbx]; omega)
  xstep 8
  all_goals (try (exact absurd ‹y.x.env.eb + BitVec.ofNat 64 (8 * p) = 0#64› hrax0))
  all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
  rename_i hTsn hnp
  have hsnT : T = sn := by
    have := congrArg BitVec.toNat hTsn
    have hU := (ConLecheX86.Prove.Store.u64At_pack (a := sn) (b := pe) hfo2.1 (Nat.lt_trans hsnl hi32)
      (Nat.lt_trans hpel hi32)).1
    have hT32 : @LT.lt Nat _ T (2 ^ 32) := Nat.lt_trans hTl hh32
    have hsn32 : @LT.lt Nat _ sn (2 ^ 32) := Nat.lt_trans hsnl hi32
    simp only [hbx, show (0#32 : BitVec 32) = 0 from rfl, hU, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    show @Eq Nat T sn
    omega
  subst hsnT
  replace htab : tableAt y.x.env.ews p c' = tb := htab
  replace htb : y.fe.findTableV σ2.store T = some tb := htb
  obtain ⟨hstT, htbm⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.findTable_mem htb
  have hp1 : (BitVec.ofNat 64 (8 * p) + 8#64).toNat / 8 = p + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hnpk : nk = tb.numParams := by
    have := congrArg BitVec.toNat hnp
    rw [hp1, hax3, ConLecheX86.Prove.F7.Infer.Body.Proj.lo32_fld] at this
    rw [← htab]
    exact this.symm
  have e1 : ((BitVec.ofNat 64 (8 * o')).toNat + 12) / 8 = o' + 1 := by rw [BitVec.toNat_ofNat]; omega
  have e2 : ((BitVec.ofNat 64 (8 * o')).toNat + 12) % 8 = 4 := by rw [BitVec.toNat_ofNat]; omega
  rw [e1, e2, ConLecheX86.Prove.F7.Infer.Body.Proj.hi32_fld]
  obtain ⟨hLw, hLc, hLe⟩ := hcrec'.2.2.1
  have hlw : listWords c'.cv.lps.length = (c'.cv.lps.length + 2) / 2 := rfl
  have hfus := fields_of_ls hrep2.1.arena husL
  have hL1 : fld (y.x.env.ews.getD (o' + 1) 0#64) 32 32 + listWords c'.cv.lps.length ≤ y.x.env.et := hLw
  rw [hlw] at hL1
  have hus4 : us + 4 ≤ x2.img.us.length :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (ls_span hrep2.1 husL)) (top_le_len hrep2.1)
  have husV : (BitVec.ofNat 64 us).toNat = us := by rw [BitVec.toNat_ofNat]; omega
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x2.img.us) (by xent) hBr2 (fun hU3 => ?_)
  obtain ⟨ru2, au2⟩ := hU3.pair (BitVec.ofNat 64 us) 8 2 rfl (by rw [husV]; omega)
  obtain ⟨re6', ae6'⟩ := hU3.pair s.regs.rbx.toBitVec 24 6 rfl (by rw [hbx]; omega)
  xrun hk
  all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.decline; done))
  rename_i hcnt
  have hoo : o = o' := by
    have h1 := hrdx.symm.trans hrdx'
    have h2 := congrArg BitVec.toNat h1
    have ho6' : o + 6 ≤ y.x.env.et := hcrec.1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
    omega
  subst hoo
  replace hcrec : CRecOK y.x.env.ews y.x.env.et o c := hcrec
  replace hfv : y.fe.findV σ2.store T = some c := hfv
  have hTA' : TableAt (envOf x2) tb (y.x.env.eb + BitVec.ofNat 64 (8 * p)) (y.x.env.eb + BitVec.ofNat 64 (8 * o))
      (envOf x2).eb := by
    show TableAt x2.env _ _ _ x2.env.eb
    rw [henv2]
    exact ⟨o, p, c', rfl, rfl, rfl, hcrec', hname', hkind, hc5, hp0, hpw, htab⟩
  have hPT2 := hPT _ _ _ hrep2 T tb htb
  refine wpS_callKc (ConLecheX86.F2.Prove.F7.KView.withEnv W) (by xtgt) hguard (sig := { regs := GArg.regs, res := resU })
    (m := fun g fe e => checkProjGuardHF2 (K fe n e) fe g.D (g.tb.entryH g.i) g.us) (n := n)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim,
      ⟨y.x.env.eb + BitVec.ofNat 64 (8 * p), y.x.env.eb + BitVec.ofNat 64 (8 * o), us, fi, tb, y.a.d⟩⟩ :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) GArg)
    (F := ?Fg) ?hm ?hargs hacc2 trivial harea8 (by show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; omega) hal0 rfl
    ?hret ?hend
  case hm =>
    simp only [KAt]
    rw [kcells_eq, ← hS', ← hB', henv2]
    simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    xent
  case hargs =>
    refine ⟨⟨⟨?_, ?_, ⟨rfl, ?_, rfl, ?_, by show (σ2.store.viewLs? us).isSome = true; rw [husL]; rfl, ?_⟩, hrep2, Nat.le_trans hφ2 (Nat.le_trans hφ1 hφn),
      Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt), hslack, ?_⟩, hTA', hfin⟩,
      ⟨o, c, ?_, ?_, ?_⟩, hTy _ _ _ hrep2, hPT2.1⟩
    · rw [callEntry_r14]; exact hS'
    · rw [callEntry_r15]; exact hB'
    · show (BitVec.ofNat 64 us).toNat = us; rw [BitVec.toNat_ofNat]; omega
    · rw [hbx, hfo2.2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hfi64
    · exact h12
    · show y.lo.toNat + 0 ≤ (callEntry _ 0).noMem.regs.rsp.toBitVec.toNat
      rw [ConLecheX86.Prove.F7.callEntry_rsp]
      show y.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · show _ = x2.env.eb + _; rw [henv2]
    · show CRecOK x2.env.ews x2.env.et o c; rw [henv2]; exact hcrec
    · show y.fe.findV σ2.store tb.structName = some c; rw [hstT]; exact hfv
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept ?_))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hret =>
  intro s5 v5 σ3 x3 φ3 hm5 hres5 hrep3 hgeo3 hext3 hφ3 hext3_pk
  replace hm5 : checkProjGuardHF2 (K y.fe n y.e) y.fe y.a.d (tb.entryH fi) us σ2 = .ok (v5, σ3) := hm5
  replace hrep3 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x3 σ3 := hrep3
  replace hgeo3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x2 x3 := hgeo3
  replace hext3 : σ2.store.Ext σ3.store := hext3
  replace hφ3 : φ3 ≤ φ2 := hφ3
  have hgeo13 := hgeo12.trans hgeo3
  have hacc3 := hacc.of_geom hgeo13
  have henv3 : x3.env = y.x.env := hgeo13.2.2.1
  have hBw3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := hB' ▸ hacc3.1.2.1
  have hext13 := hext12.trans hext3
  have hext13_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext3 hext12_pk hext3_pk)
  have hv3 := hext13.viewE? hview
  obtain ⟨-, hi4'', -⟩ := view_spanW hrep3.1 hv3 8 rfl
  have hfo3 := fields_of_view hrep3.1.arena hv3
  have husL3 := hext3.viewLs? husL
  have hfi3 : u64At x3.img.us (s.regs.rbx.toBitVec.toNat + 6) = BitVec.ofNat 64 fi := by rw [hbx]; exact hfo3.2
  simp only [KAt]
  rw [kcells_eq, ← hS', ← hB', henv3]
  simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, sepConj_assoc]
  xstep 4
  rw [e1, e2, ConLecheX86.Prove.F7.Infer.Body.Proj.hi32_fld]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x3.img.us) (by xent) hBw3 (fun hU4 => ?_)
  obtain ⟨re6'', ae6''⟩ := hU4.pair s.regs.rbx.toBitVec 24 6 rfl (by rw [hbx]; omega)
  xstep 6
  rw [hfi3]
  have hfin' : fi < tb.numFields := hfin
  have hpw' : p + 2 + (tb.numFields + 1) / 2 ≤ y.x.env.ews.length := by omega
  have heb2 := hebg.2
  have hbv : tb.bodies.getD fi 0 = u32At y.x.env.ews (p + 2) fi := by
    rw [← htab]; exact tableAt_body (by rw [htab]; exact hfin')
  have eba : y.x.env.eb + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 fi * 4#64 + 16#64 - y.x.env.eb =
      BitVec.ofNat 64 (8 * (p + 2) + 4 * fi) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hrok : RdOK (y.x.env.eb + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 fi * 4#64 + 16#64) 4 :=
    RdOK.within_wr hEw (by rw [eba, BitVec.toNat_ofNat]; omega)
  have hrok' : RdOK (y.x.env.eb + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 fi * 4#64 + 16#64)
      Width.W32.bytes := hrok
  refine wpS_rd_intro (a := y.x.env.eb + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 fi * 4#64 + 16#64)
    (w := .W32) (v := BitVec.ofNat 32 (u32At y.x.env.ews (p + 2) fi))
    (rd_u32 (a := y.x.env.eb) (F := ?_) (by xent) (by omega) (by rw [eba, BitVec.toNat_ofNat]; omega))
    (fun hrd => ?_)
  xstep 1
  have hL32 : fld (y.x.env.ews.getD (o + 1) 0#64) 32 32 < 2 ^ 32 := by omega
  have hLc' : u32At y.x.env.ews (fld (y.x.env.ews.getD (o + 1) 0#64) 32 32) 0 = c'.cv.lps.length := hLc
  have hLe' : ∀ i (hi : i < c'.cv.lps.length),
      u32At y.x.env.ews (fld (y.x.env.ews.getD (o + 1) 0#64) 32 32) (i + 1) = c'.cv.lps[i] := hLe
  have hspan2 := ls_span hrep2.1 husL
  have htop2 := top_le_len hrep2.1
  have hus32 : us < 2 ^ 32 := Nat.lt_trans husl hh32
  have hcl : c'.cv.lps.length = usL.length := cnt_eqU hcnt hL32 hus32 hLc' hfus.1 (by omega)
  have hlp : tb.levelParams = c'.cv.lps := by rw [← htab]; rfl
  refine wpS_callKX (ConLecheX86.F2.Prove.F7.KView.withEnv W) (by xtgt) hilp
    (⟨y.S, y.B, y.fe, x3, σ3, φ3, y.e, y.lo, y.lim,
      ⟨.env y.x.env.eb (2 * fld (y.x.env.ews.getD (o + 1) 0#64) 32 32 + 1), .arena (us + 4), c'.cv.lps, usL,
        tb.bodies.getD fi 0⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ILA)
    (F := ?Fl) ?hm hS' hB' ?hregs ?hxi hrep3 ?hn ?htop hslack ?hneed hacc3 ⟨trivial, trivial⟩ harea8 hal0 rfl
    ?hret ?hend
  case hm =>
    simp only [KAt]
    rw [kcells_eq, ← hS', ← hB', henv3]
    simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    delta ILA.xcells KLoc.cells
    dsimp only
    xent
  case hregs =>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show y.x.env.eb + BitVec.ofNat 64 (fld (y.x.env.ews.getD (o + 1) 0#64) 32 32) * 8#64 + 4#64 = _
      exact add_8_4 _ hL32
    · show s.regs.r15.toBitVec + BitVec.ofNat 64 us * 4#64 + 16#64 = _
      exact add_4_16 _ hus32
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (y.x.env.ews.getD
        ((BitVec.ofNat 64 (fld (y.x.env.ews.getD (o + 1) 0#64) 32 32) * 8#64).toNat / 8) 0#64))).toNat =
          min c'.cv.lps.length usL.length
      rw [cnt_val hL32 hLc', hcl, Nat.min_self]
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At y.x.env.ews (p + 2) fi))).toNat = tb.bodies.getD fi 0
      rw [u32At_val, hbv]
    · intro v hv; exact ls_dec hrep3.1.wf husL3 v (List.mem_of_mem_take hv)
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (live_ext hext3 (hPT2.2 fi hfin'))
      exact ConLecheX86.Link.decodeE_isSome_of_view hrep3.1.wf hw
  case hxi =>
    show ConLecheX86.F2.Prove.F7.KLoc.Holds x3.img x3.env (min c'.cv.lps.length usL.length) c'.cv.lps (.env y.x.env.eb _) ∧
      ConLecheX86.F2.Prove.F7.KLoc.Holds x3.img x3.env (min c'.cv.lps.length usL.length) usL (.arena (us + 4))
    rw [← henv3]
    exact ⟨ConLecheX86.F2.Prove.F7.Infer.Body.Proj.Main.ks_holds (by rw [hcl, Nat.min_self]) (by rw [henv3]; omega) (by rw [henv3]; exact hLe'),
      ConLecheX86.F2.Prove.F7.Infer.Body.Proj.Main.vs_holds (by rw [hcl, Nat.min_self]) (fields_of_ls hrep3.1.arena husL3) (ls_span hrep3.1 husL3)⟩
  case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt))
  case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt))
  case hneed => show y.lo.toNat + ndl + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept ?_))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hret =>
  intro s6 b σ4 x4 φ4 hm6 hres6 hrep4 hgeo4 hext4 hφ4 hext4_pk
  replace hm6 : Red.instLPHF2 c'.cv.lps usL (tb.bodies.getD fi 0) σ3 = .ok (b, σ4) := hm6
  replace hrep4 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x4 σ4 := hrep4
  replace hgeo4 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x3 x4 := hgeo4
  replace hext4 : σ3.store.Ext σ4.store := hext4
  replace hφ4 : φ4 ≤ φ3 := hφ4
  have hb4 : s6.regs.rax.toBitVec.toNat = b := hres6.1
  have hlb : LiveE σ4.store b := hres6.2
  have hb32 := hlb.lt32 hrep4.1.wf
  have hgeo14 := hgeo13.trans hgeo4
  have hacc4 := hacc.of_geom hgeo14
  have henv4 : x4.env = y.x.env := hgeo14.2.2.1
  have hext24 := hext3.trans hext4
  have hext24_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext4 hext3_pk hext4_pk)
  have hext14 := hext13.trans hext4
  have hext14_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext13 hext4 hext13_pk hext4_pk)
  have hv4 := hext14.viewE? hview
  obtain ⟨-, -, -, hpe4⟩ := proj_kids hrep4.1.wf hv4
  have hen' : y.fe.findProjV σ2.store T fi = some (tb.entryH fi) := by
    have h := hen
    rw [hent] at h
    exact h
  have hax2' : s2.regs.rax.toBitVec.toNat = v2 := hax2
  have hcont := ptype_cont L K n y.a y.fe y.e hview hm1 hm2 hhh hvh hen' hnk hnpk husL (by rw [hlp]; exact hcl)
    (by cases v5; exact hm5) (by rw [hlp]; exact hm6) hext3 hext4
  simp only [KAt]
  rw [kcells_eq, ← hS', ← hB', henv4]
  simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, sepConj_assoc]
  delta ILA.xcells KLoc.cells
  dsimp only
  simp only [emp_sepConj]
  xrun hk
  have hb32' : @LT.lt Nat _ b (2 ^ 32) := hb32
  have hv232' : @LT.lt Nat _ v2 (2 ^ 32) := hv232
  xcut (.ptype v2 b nk pe x4 σ4 φ4)
  · refine ⟨hrsp, rfl, hkept, h14, h15, hbx, ?_, ?_, ?_, hEO, hrep4, hgeo14, hacc4, hext14,
      Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)), hext14_pk, ⟨T, fi, hv4⟩,
      live_ext hext24 hlv2, hlb, hpe4, ConLecheX86.Prove.F7.Infer.Body.Proj.numArgsS_ext hext24 _ _ _ hnk, hcont⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = v2
      simp only [BitVec.toNat_setWidth]; omega
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s6.regs.rax.toBitVec)).toNat = b
      simp only [BitVec.toNat_setWidth]; omega
    · exact hax3
  · refine SepProp.Satisfies.mono ?_ hm
    delta RetMem BFrame ConLecheX86.Prove.F7.Infer.Body.Proj.FrameTop
    rw [kcells_eq, ← hS', ← hB', henv4, ← hrsp, ConLecheX86.Prove.F7.Infer.Body.Proj.locals_split]
    simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (locals_dead s.regs.rsp.toBitVec
          (y.x.env.eb + BitVec.ofNat 64 (8 * o)) (y.x.env.eb + BitVec.ofNat 64 (8 * p)) (BitVec.ofNat 64 T)
          (BitVec.ofNat 64 us) s3.regs.rax.toBitVec _))))))))) ?_
    xent

theorem proj_goal {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hfp : ConLecheX86.F2.Prove.Env.envFindProjC.Meets 0 (Kraken.Labels.label! "env_find_proj"))
    (hguard : ∀ n, KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 W K n).Meets 0 (Kraken.Labels.label! "infer_guard"))
    (ndl : Nat) (hndl : ndl + 96 ≤ cStackSlack)
    (hilp : (instLPK W ndl).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hTy : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → ConLecheX86.F2.Prove.F7.Infer.GuardSig.GuardTypes fe σ.store)
    (hPT : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → ∀ T tb, fe.findTableV σ.store T = some tb →
      (∃ v, σ.store.node? tb.ctor = some (.n v)) ∧ ∀ j < tb.numFields, LiveE σ.store (tb.bodies.getD j 0))
    (hptail : ∀ y R ra t (te b nk pe : Nat) (x4 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ4 : RState) (φ4 : Nat),
      (cuts L W K n y R ra t).Region ((bodyC L W K n).Outcome 0 y R ra t) (.ptype te b nk pe x4 σ4 φ4))
    (hpmiss : ∀ y R ra t (sn fi pe T us : Nat) (w0 : BitVec 64) (x2 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ2 : RState)
      (φ2 : Nat), (cuts L W K n y R ra t).Region ((bodyC L W K n).Outcome 0 y R ra t) (.pmiss sn fi pe T us w0 x2 σ2 φ2))
    (hret : ∀ y R ra t, RetGoal L W K n y R ra t) :
    ∀ y R ra t v, (∃ sn i pe, v = .proj sn i pe) → ArmGoal L W K "infer_body__proj" n y R ra t v := by
  intro y R ra t v hv s hpre m hmem
  obtain ⟨sn, i, pe, rfl⟩ := hv
  have hreg : ∀ c, (cuts L W K n y R ra t).Region ((bodyC L W K n).Outcome 0 y R ra t) c := by
    intro c
    cases c with
    | proj => exact r_proj L W K hk n hKM hsl hfp (hguard n hKM) ndl hndl hilp hTy hPT y R ra t
    | ptype te b nk pe x4 σ4 φ4 => exact hptail y R ra t te b nk pe x4 σ4 φ4
    | pmiss sn fi pe T us w0 x2 σ2 φ2 => exact hpmiss y R ra t sn fi pe T us w0 x2 σ2 φ2
    | ret v σ' x' φ' => exact r_ret L W K n y R ra t (hret y R ra t) v σ' x' φ'
  exact (cuts L W K n y R ra t).runs_label hreg .proj rfl (s := { s with dmem := m }) ⟨sn, i, pe, hpre⟩ hmem

end Proof

end ConLecheX86.F2.Prove.F7.Infer.Body.Proj
