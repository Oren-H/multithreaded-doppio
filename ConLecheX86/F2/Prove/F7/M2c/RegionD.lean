import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.StuckIrrel
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.F7.M2c.Cuts
import ConLecheX86.F2.Prove.F7.M2c.FactsA
import ConLecheX86.F2.Prove.F7.M2c.CallWscoped
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.M3a.ScopeLink
import ConLecheX86.M3a.SpineLink
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import X86WP.Loop.Tactic
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.M2c.ModelA
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Prove.Kept.XGet

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.M2c.RegionD
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The loose-bvar walk at a wide window is the negation of `looseBVarsBounded` -/

/-- Every stored bvar index is below `2^16` (`Node.fits`, `BVAR_LIMIT`). -/
theorem bvar_fits {st : Store} (hwf : st.WF) {h i : Nat} (hv : st.viewE? h = some (.bvar i)) : i < 2 ^ 16 := by
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hf := hwf.fits h ent he
  rw [hnode] at hf
  simpa [Node.fits] using hf

/-- The exact header range at or below `c`: the decode is bounded at `c`. -/
theorem cut_bound {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {c : Nat}
    (hd : st.decodeE h = some E) (hc : lbrCut st h c = true) : E.looseBVarsBounded c = true := by
  simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq] at hc
  have he := (lbr_spec hwf hd).2 hc.1
  exact Expr.looseBVarsBounded_iff.2 (he ▸ hc.2)

/-- **`looseBVarInS` at a window of at least `2^16` is `!looseBVarsBounded`** (on a well-formed store). -/
theorem looseBVarInS_wide {st : Store} (hwf : st.WF) {w : Nat} (hw : 2 ^ 16 ≤ w) :
    ∀ {E : Expr} {h : Handle} {d : Nat}, st.decodeE h = some E →
      looseBVarInS st w h d = some (!E.looseBVarsBounded d) := by
  intro E
  induction E with
  | bvar j =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [cut_bound hwf hd hc]; rfl
    · have hv := decodeE_bvar_inv hd
      have hj := bvar_fits hwf hv
      rw [hv]
      simp only [Expr.looseBVarsBounded, Option.some.injEq]
      by_cases h1 : d ≤ j
      · have h2 : ¬ j < d := by lia
        have h3 : j < d + w := by lia
        simp [h1, h2, h3]
      · have h2 : j < d := by lia
        simp [h1, h2]
  | fvar idx T _ =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [cut_bound hwf hd hc]; rfl
    · obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
      rw [hv]; rfl
  | sort u =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [cut_bound hwf hd hc]; rfl
    · obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
      rw [hv]; rfl
  | const n us =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [cut_bound hwf hd hc]; rfl
    · obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv hd
      rw [hv]; rfl
  | lit l =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [cut_bound hwf hd hc]; rfl
    · cases l with
      | natVal v => rw [decodeE_natLit_inv hd]; rfl
      | strVal x =>
        obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
        rw [hv]; rfl
      | byteArrayVal x =>
        obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
        rw [hv]; rfl
  | app F A ihf iha =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [cut_bound hwf hd hc]; rfl
    · obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_app_inv hd
      simp only [hv, hf, ha, ↓reduceIte, ihf hdf, iha hda, Expr.looseBVarsBounded]
      cases Expr.looseBVarsBounded d F <;> simp
  | lam T B iht ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [cut_bound hwf hd hc]; rfl
    · obtain ⟨ty, b, hv, hty, hb, hdt, hdb⟩ := decodeE_lam_inv hd
      simp only [hv, hty, hb, ↓reduceIte, iht hdt, ihb hdb, Expr.looseBVarsBounded]
      cases Expr.looseBVarsBounded d T <;> simp
  | forallE T B iht ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [cut_bound hwf hd hc]; rfl
    · obtain ⟨ty, b, hv, hty, hb, hdt, hdb⟩ := decodeE_forallE_inv hd
      simp only [hv, hty, hb, ↓reduceIte, iht hdt, ihb hdb, Expr.looseBVarsBounded]
      cases Expr.looseBVarsBounded d T <;> simp
  | letE T V B iht ihv ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [cut_bound hwf hd hc]; rfl
    · obtain ⟨ty, v, b, hv, hty, hvl, hb, hdt, hdv, hdb⟩ := decodeE_letE_inv hd
      simp only [hv, hty, hvl, hb, ↓reduceIte, iht hdt, ihv hdv, ihb hdb, Expr.looseBVarsBounded]
      cases Expr.looseBVarsBounded d T <;> cases Expr.looseBVarsBounded d V <;> simp
  | proj n ix S ih =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [cut_bound hwf hd hc]; rfl
    · obtain ⟨nh, eh, hv, -, he, -, hde⟩ := decodeE_proj_inv hd
      simp only [hv, he, ↓reduceIte, ih hde, Expr.looseBVarsBounded]

/-- **`has_loose_bvar_in(0, 2^32 - 1, fab)`'s model** (`hasLooseBVarInC`'s, at the text's arguments): a loose bvar
exists, i.e. `!looseBVarsBounded 0` of the decode. -/
theorem hlbi_model {st : Store} (hwf : st.WF) {fab : Handle} {F : Expr} (hd : st.decodeE fab = some F) :
    (if (4294967295 : Nat) = 0 then some false else looseBVarInS st 4294967295 fab 0) =
      some (!F.looseBVarsBounded 0) := by
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
  exact looseBVarInS_wide hwf (by decide) hd

/-- A stored range 0 (exact): no loose bvar. -/
theorem range_closed {F : Expr} {r : Nat} (hR : r < 65535 → r = F.bvarBound) (h0 : r = 0) :
    F.looseBVarsBounded 0 = true := by
  subst h0
  exact Expr.looseBVarsBounded_iff.2 (by have := hR (by decide); lia)

/-- A stored range strictly between 0 and `RANGE_SAT` (exact): a loose bvar exists. -/
theorem range_open {F : Expr} {r : Nat} (hR : r < 65535 → r = F.bvarBound) (h0 : r ≠ 0) (hs : r ≠ 65535)
    (hr : r < 65536) : F.looseBVarsBounded 0 = false := by
  have he := hR (by lia)
  cases hb : F.looseBVarsBounded 0 with
  | false => rfl
  | true =>
    have := Expr.looseBVarsBounded_iff.1 hb
    lia

theorem range_load (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 16 (us.getD j 0#32 >>> 16))).toNat = fld (hdrAt us j) 16 16 :=
  rng32u us j

/-- A decoded expression handle has an arena entry. -/
theorem entry_of_decode {st : Store} {h : Handle} {F : Expr} (hd : st.decodeE h = some F) :
    ∃ ent, st.nodes[h]? = some ent := by
  have hv : ∃ v, st.viewE? h = some v := by
    cases F with
    | bvar i => exact ⟨_, decodeE_bvar_inv hd⟩
    | fvar idx T => obtain ⟨_, _, -, hv, -⟩ := decodeE_fvar_inv hd; exact ⟨_, hv⟩
    | sort u => obtain ⟨_, hv, -⟩ := decodeE_sort_inv hd; exact ⟨_, hv⟩
    | const n us => obtain ⟨_, _, hv, -⟩ := decodeE_const_inv hd; exact ⟨_, hv⟩
    | app f a => obtain ⟨_, _, hv, -⟩ := decodeE_app_inv hd; exact ⟨_, hv⟩
    | lam t b => obtain ⟨_, _, hv, -⟩ := decodeE_lam_inv hd; exact ⟨_, hv⟩
    | forallE t b => obtain ⟨_, _, hv, -⟩ := decodeE_forallE_inv hd; exact ⟨_, hv⟩
    | letE t v b => obtain ⟨_, _, _, hv, -⟩ := decodeE_letE_inv hd; exact ⟨_, hv⟩
    | lit l =>
      cases l with
      | natVal v => exact ⟨_, decodeE_natLit_inv hd⟩
      | strVal x => obtain ⟨_, hv, -⟩ := decodeE_strLit_inv hd; exact ⟨_, hv⟩
      | byteArrayVal x => obtain ⟨_, hv, -⟩ := decodeE_byteLit_inv hd; exact ⟨_, hv⟩
    | proj n i e => obtain ⟨_, _, hv, -⟩ := decodeE_proj_inv hd; exact ⟨_, hv⟩
  obtain ⟨v, hv⟩ := hv
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, -⟩ := hn
  exact ⟨ent, he⟩

theorem range16 {st : Store} {us : List (BitVec 32)} (hwf : st.WF) {fab : Handle} {F : Expr}
    (hd : st.decodeE fab = some F)
    (hD10 : (∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → fld (hdrAt us h) 16 16 = ent.hdr.lbr) ∧
      satLbr = 0xFFFF) :
    fld (hdrAt us fab) 16 16 < 65536 ∧
      (fld (hdrAt us fab) 16 16 < 65535 → fld (hdrAt us fab) 16 16 = F.bvarBound) := by
  have hlt : fld (hdrAt us fab) 16 16 < 65536 := by unfold ConLecheX86.Prove.Store.fld; lia
  refine ⟨hlt, fun hr => ?_⟩
  obtain ⟨ent, hent⟩ := entry_of_decode hd
  have hlbr : st.lbr fab = ent.hdr.lbr := by simp [Store.lbr, Store.hdrD, Store.hdr?, hent]
  rw [hD10.1 fab ent hent] at hr ⊢
  rw [← hlbr] at hr ⊢
  exact (lbr_spec hwf hd).2 (by rw [hD10.2]; exact hr)

/-! ## L3: the guard in the machine's short-circuit order -/

/-- At a depth of at most `2 ^ 29` the guard reads only: its answer is the walk's and con-leche's two other tests of the decodes. -/
theorem fabGuardD_run {σ : RState} {d fab major : Nat} {F M : Expr} {b : Bool} (hd : d ≤ 2 ^ 29) (hws : wscopedBW σ.store d fab = some b)
    (hf : σ.store.decodeE fab = some F) (hm : σ.store.decodeE major = some M) :
    Red.fabGuardD d fab major σ =
      .ok (b && Expr.looseBVarsBounded 0 F && Expr.leafGuard F M, σ) := by
  unfold Red.fabGuardD
  rw [ite_eq_right (Nat.not_lt.mpr hd)]
  simp [Red.decE, Red.readS, hf, hm, hws, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem fg_ws_false {σ : RState} {d fab major : Nat} {F M : Expr} (hd : d ≤ 2 ^ 29)
    (hf : σ.store.decodeE fab = some F) (hm : σ.store.decodeE major = some M)
    (hws : wscopedBW σ.store d fab = some false) : Red.fabGuardD d fab major σ = .ok (false, σ) := by
  rw [fabGuardD_run hd hws hf hm]; rfl

theorem fg_lbb_false {σ : RState} {d fab major : Nat} {F M : Expr} {b : Bool} (hd : d ≤ 2 ^ 29) (hws : wscopedBW σ.store d fab = some b)
    (hf : σ.store.decodeE fab = some F) (hm : σ.store.decodeE major = some M)
    (hlb : F.looseBVarsBounded 0 = false) : Red.fabGuardD d fab major σ = .ok (false, σ) := by
  rw [fabGuardD_run hd hws hf hm, hlb, Bool.and_false, Bool.false_and]

theorem fg_leaf {σ : RState} (hwf : σ.store.WF) {d fab major : Nat} {F M : Expr} {b : Bool} (hd : d ≤ 2 ^ 29)
    (hf : σ.store.decodeE fab = some F) (hm : σ.store.decodeE major = some M)
    (hws : wscopedBW σ.store d fab = some true) (hlb : F.looseBVarsBounded 0 = true)
    (hlg : leafGuardS σ.store fab major = some b) : Red.fabGuardD d fab major σ = .ok (b, σ) := by
  rw [fabGuardD_run hd hws hf hm, hlb]
  rw [leafGuardS_spec hwf hf hm, Option.some.injEq] at hlg
  rw [hlg]; rfl

/-! ## The return through the frame -/

/-- **The stack area at a frame of four pushed words** (`[r - 32, r)`, `r` the entry's `rsp`). -/
theorem frame4 {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
      (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 32) h, show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + 8))) = r - 32#64 := rfl
  have e2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r.toNat - (8 + (8 + (8 + 8))) - lo.toNat = (r - 32#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, sepConj_assoc, sepConj_assoc, sepConj_assoc]

section Ret

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem ret4 {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA} {R : SepProp} {ra : Int64} {t st : MachineData}
    (v : MajorViewH × ConLecheX86.Prove.Env.EnvImg) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) {w1 w2 w3 w4 : BitVec 64}
    (h32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : withEn x.a.en (majorToCtorHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.isK x.a.rules x.a.m) x.σ =
        .ok (v, σ') ∧ MajorRes v σ' st.noMem ∧ KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧
        KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w1) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ w2) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ w3) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ w4) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (majorToCtorC W K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  unfold majorToCtorC
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) v σ' x' φ' hrsp hdf hsaved hkept hres ?_
  rw [frame4 h32]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono_left (pointsTo64_memRegion _ _))))))))) hm
  simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
  xsep hm'

/-- The seventeen frame words are a region of 136 bytes. -/
theorem loc_region (b : BitVec 64) (l : Loc) : LocCells b l ⊢ memRegion b 136 := by
  rw [show (136 : Nat) = 8 * 17 from rfl, memRegion_cells b 17 (by decide)]
  simp only [cells_succ, cells_zero, sepExists_sepConj_left, sepExists_sepConj_right, sepConj_emp,
    BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.sepExists_right l.w0 <| Entails.sepExists_right l.w8 <| Entails.sepExists_right l.w16 <|
    Entails.sepExists_right l.w24 <| Entails.sepExists_right l.w32 <| Entails.sepExists_right l.w40 <|
    Entails.sepExists_right l.w48 <| Entails.sepExists_right l.w56 <| Entails.sepExists_right l.w64 <|
    Entails.sepExists_right l.w72 <| Entails.sepExists_right l.w80 <| Entails.sepExists_right l.w88 <|
    Entails.sepExists_right l.w96 <| Entails.sepExists_right l.w104 <| Entails.sepExists_right l.w112 <|
    Entails.sepExists_right l.w120 <| Entails.sepExists_right l.w128 ?_
  simp only [LocCells]
  exact fun _ h => h

theorem memF_ret {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA} {R : SepProp} {ra : Int64} {t : MachineData}
    {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φ : Nat} {l : Loc} (h : y.lo.toNat + 168 ≤ t.regs.rsp.toBitVec.toNat) :
    MemF W y R ra t x φ l ⊢ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ ((y.S + 56#64) ↦₆₄ y.lim ∗
        (y.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ ∗ (y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat) ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 32#64).toNat - y.lo.toNat) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R := by
  have hr := t.regs.rsp.toBitVec.isLt
  have h1 : y.lo.toNat + 136 ≤ (t.regs.rsp.toBitVec - 32#64).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 136) h1]
  have e1 : t.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 136 = fb t := by unfold fb; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : (t.regs.rsp.toBitVec - 32#64).toNat - 136 - y.lo.toNat = (fb t).toNat - y.lo.toNat := by
    unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2]
  simp only [MemF, Fr, Saved, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
  refine Entails.trans (sepConj_mono_left (sepConj_mono_right (loc_region (fb t) l))) ?_
  xent

/-- The answer's registers: `MajorRes` reads `rax rdx rcx` only. -/
theorem majorRes_regs {v : MajorViewH × ConLecheX86.Prove.Env.EnvImg} {σ : RState} {s s' : MachineData}
    (ha : s'.regs.rax.toBitVec = s.regs.rax.toBitVec) (hd : s'.regs.rdx.toBitVec = s.regs.rdx.toBitVec)
    (hc : s'.regs.rcx.toBitVec = s.regs.rcx.toBitVec) (h : MajorRes v σ s) : MajorRes v σ s' := by
  unfold MajorRes at h ⊢
  rw [ha, hd, hc]
  exact h

end Ret

/-! ## `mk_app_n`'s model: the range of the buffer is the list (`fabArgs`) -/

/-- `mkAppRange f args i j` is `mkAppN` of the arguments `i ..< j` (for `j ≤ |args|`). -/
theorem mkAppRange_eq (args : Array Handle) :
    ∀ (m i j : Nat) (f : Handle), j - i = m → j ≤ args.size →
      Red.mkAppRangeF2 f args i j = Red.mkAppNF2 f ((args.toList.drop i).take (j - i)) := by
  intro m
  induction m with
  | zero =>
    intro i j f hm hj
    rw [Red.mkAppRangeF2, dif_neg (by lia), hm, List.take_zero]
    rfl
  | succ m ih =>
    intro i j f hm hj
    have hi : i < args.size := by lia
    rw [Red.mkAppRangeF2, dif_pos ⟨by lia, hi⟩]
    have e : (args.toList.drop i).take (j - i) = args[i] :: (args.toList.drop (i + 1)).take (j - (i + 1)) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]
      rw [show j - i = (j - (i + 1)) + 1 by lia, List.take_succ_cons]
      simp
    rw [e]
    show _ = (do Red.mkAppNF2 (← Red.mkAppF2 f args[i]) _)
    congr 1
    funext f'
    exact ih (i + 1) j f' (by lia) hj

/-- The handles of `cells32 hs`, read back (every handle below `2^32`). -/
theorem cells32_toNat (hs : List Handle) (h : ∀ v ∈ hs, v < 2 ^ 32) :
    (cells32 hs).map BitVec.toNat = hs := by
  induction hs with
  | nil => rfl
  | cons a as ih =>
    simp only [cells32, List.map_cons, List.map_map] at ih ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h a (List.mem_cons_self ..))]
    congr 1
    exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))

/-! ## The argument buffer after `mk_app_n`: its bytes go back to the stack area -/

/-- A 32-bit cell is a region of 4 bytes. -/
theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

/-- The 32-bit cells `ws` are a region of `4 |ws|` bytes. -/
theorem words32_region (a : BitVec 64) (ws : List (BitVec 32)) (h : 4 * ws.length ≤ 2 ^ 64) :
    (ConLecheX86.Prove.Store.pointsToWords32 a ws) ⊢ memRegion a (4 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact Entails.refl _
  | cons v ws ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by lia,
      memRegion_split a 4 (4 * ws.length) (by simp only [List.length_cons] at h; lia)]
    exact sepConj_mono (pointsTo32_memRegion a v) (ih (a + 4#64) (by simp only [List.length_cons] at h; lia))

/-- The argument buffer is a region of its `sz` bytes. -/
theorem buf_region (a : BitVec 64) (ws : List (BitVec 32)) (sz : Nat) (h1 : 4 * ws.length ≤ sz) (h2 : sz ≤ 2 ^ 64) :
    Buf a ws sz ⊢ memRegion a sz := by
  unfold Buf
  have e : sz = 4 * ws.length + (sz - 4 * ws.length) := by lia
  conv => rhs; rw [e]
  rw [memRegion_split a (4 * ws.length) (sz - 4 * ws.length) (by lia)]
  exact sepConj_mono_left (words32_region a ws (by lia))

/-- The stack area below `b` with the `sz` bytes below `b` apart (`a = b - sz`). -/
theorem fold_stack {lo a b : BitVec 64} {sz : Nat} (ha : a = b - BitVec.ofNat 64 sz) (h : lo.toNat + sz ≤ b.toNat) :
    memRegion lo (b.toNat - lo.toNat) = memRegion a sz ∗ memRegion lo (a.toNat - lo.toNat) := by
  have hb := b.isLt
  rw [memRegion_split_below (n := sz) h, ← ha]
  have e : a.toNat = b.toNat - sz := by
    rw [ha]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show sz < 2 ^ 64 by lia)]; lia
  rw [e]

section ClosedModel

variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {major tmaj fab : Handle} {σ : RState}

/-- The guard fails: the answer is `.stuck major`, the state as it was. -/
theorem fabTail_false (mode : Nat) (hg : Red.fabGuardD d fab major σ = .ok (false, σ)) :
    fabTail fe e k d major mode tmaj fab σ = (pure (.stuck major) : RM MajorViewH) σ := by
  unfold fabTail
  split
  · unfold etaFab; rw [RM.bind_ok hg]; rfl
  · unfold certTail; rw [RM.bind_ok hg]; rfl

/-- η, the guard holds: `ctor_view` of `fab`. -/
theorem fabTail_eta (hg : Red.fabGuardD d fab major σ = .ok (true, σ)) :
    fabTail fe e k d major 1 tmaj fab σ = ctorViewH fe fab σ := by
  unfold fabTail etaFab; rw [if_pos rfl, RM.bind_ok hg]; rfl

/-- K, the guard holds: the io type of `fab`, then `defeq`, proof irrelevance, the view. -/
theorem fabTail_cert {mode : Nat} (hmode : mode ≠ 1) (hg : Red.fabGuardD d fab major σ = .ok (true, σ)) :
    fabTail fe e k d major mode tmaj fab σ =
      (do
        let tfab ← k.inferIO d fab
        if ← k.defeq d tmaj tfab then
          if ← proofIrrelHF2 fe e k d fab major then ctorViewH fe fab else pure (.stuck major)
        else pure (.stuck major) : RM MajorViewH) σ := by
  unfold fabTail certTail; rw [if_neg hmode, RM.bind_ok hg]; rfl

end ClosedModel

section ComStep

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem com_step {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA} {t s s' : MachineData} {σ σ' : RState}
    {x x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φ φ' : Nat} {rest rest' : RM MajorViewH}
    (hc : Com W K n y t σ x φ rest s) (hbp : s'.regs.rbp = s.regs.rbp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hk : Kept s s') (hm : rest σ = rest' σ')
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x' σ') (hg : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x') (hx : σ.store.Ext σ'.store)
    (hφ : φ' ≤ φ) (hx_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store x.img x'.img) : Com W K n y t σ' x' φ' rest' s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, b1, b2, b3, -, ⟨k1, k2, k3, k4⟩, c1, -, c3, c4, c5, c6⟩ := hc
  obtain ⟨l1, l2, l3, l4⟩ := hk
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, by rw [hbp]; exact b1, h14.trans b2, h15.trans b3, hdf,
    ⟨l1.trans k1, l2.trans k2, l3.trans k3, l4.trans k4⟩, c1.trans hm, hrep, c3.trans hg, c4.trans hx,
    Nat.le_trans hφ c5, ConLecheX86.F2.Prove.F7.KPadsKept.trans c4 hx c6 hx_pk⟩

end ComStep

/-! ## Calling the read-only walks from a function in the knot form -/

section Reader

variable [XHost] (V : KView)

/-- **`KAt` with the kept tables' conjunct as a parameter.** `KAt V y x φ xc r F` is
`KAtK V y x φ (V.keptCells y.S y.B x.kept) xc r F` by `rfl` (`kat_eq_katK`), and a caller that holds a kept
bridge carves LBV's table OUT of that conjunct rather than asking for it beside the knot's cells: the two
bridge fields are EQUATIONS of the view's own cells, so
no word is owned twice. -/
def KAtK {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (kc xc : SepProp) (r : BitVec 64) (F : SepProp) :
    SepProp :=
  (ConLecheX86.Prove.Store.StoreCells2 y.B y.S x.img ∗ V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ kc) ∗
    KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F

theorem kat_eq_katK {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc : SepProp) (r : BitVec 64)
    (F : SepProp) : KAt V y x φ xc r F = KAtK V y x φ (V.keptCells y.S y.B x.kept) xc r F := rfl

section Carve

variable {L2 : Lim2} {KK : F2.Compose.Bridge.Kept.KeptKRel L2 V}

/-- LBV's table carved out of the kept tables: the X-map, the PAIR, T15, the side tables T1M and T2M and
`krest` stand where `V.keptCells` stood. -/
theorem kept_carve (LL : F2.Compose.Bridge.Kept.KeptLbv L2 V KK) (S B : BitVec 64) (k : V.Kept) :
    V.keptCells S B k = (LL.lbvI k).cells S ∗
      (ConLecheX86.Prove.Kept.XCells S (KK.xi k) ∗ ConLecheX86.Prove.Kept.PairCells S (KK.pi k) ∗
        ConLecheX86.F2.Prove.Kept.PairHome.HCells S (KK.hi k) ∗
        ConLecheX86.Prove.Kept.LGCells S (KK.li k) ∗ ConLecheX86.Prove.Store.T1MCells S (KK.t1m k) ∗
        ConLecheX86.Prove.Store.T2MCells S (KK.t2m k) ∗ LL.krest S B k) := by
  rw [KK.cells, LL.cells]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]

/-- The caller's assertion with LBV's table carved out: what `wpS_callLbvRead` asks of the memory. -/
theorem kat_carve (LL : F2.Compose.Bridge.Kept.KeptLbv L2 V KK) {β : Type} (y : KArgs V β)
    (x : KImg V) (φ : Nat) (xc : SepProp) (r : BitVec 64) (F : SepProp) :
    KAt V y x φ xc r F = KAtK V y x φ
      ((LL.lbvI x.kept).cells y.S ∗
        (ConLecheX86.Prove.Kept.XCells y.S (KK.xi x.kept) ∗
          ConLecheX86.Prove.Kept.PairCells y.S (KK.pi x.kept) ∗
          ConLecheX86.F2.Prove.Kept.PairHome.HCells y.S (KK.hi x.kept) ∗
          ConLecheX86.Prove.Kept.LGCells y.S (KK.li x.kept) ∗
          ConLecheX86.Prove.Store.T1MCells y.S (KK.t1m x.kept) ∗
          ConLecheX86.Prove.Store.T2MCells y.S (KK.t2m x.kept) ∗ LL.krest y.S y.B x.kept)) xc r F := by
  rw [kat_eq_katK, kept_carve V LL]

end Carve

/-- LBV's table at the state block `S` with SOME words at `base`, the length and the invariant kept: what
`lbvReadC`'s post hands back. -/
def LAnyR (base : BitVec 64) (st : Store) (S : BitVec 64) : SepProp :=
  ∃∗ ws' : List (BitVec 64),
    ⌜ws'.length = ConLecheX86.Prove.F5.Read.lbvWords ∧
      ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨base, ws'⟩ st⌝ ∗
    ConLecheX86.Prove.F5.Read.LbvImg.cells ⟨base, ws'⟩ S

/-- `lbvReadC`'s post is the kept cells beside some table. -/
theorem postR_eq (A : SepProp) (base : BitVec 64) (st : Store) (S : BitVec 64) :
    (∃∗ ws' : List (BitVec 64),
      ⌜ws'.length = ConLecheX86.Prove.F5.Read.lbvWords ∧
        ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨base, ws'⟩ st⌝ ∗
      (A ∗ ConLecheX86.Prove.F5.Read.LbvImg.cells ⟨base, ws'⟩ S)) = A ∗ LAnyR base st S := by
  unfold LAnyR
  rw [SepProp.sepConj_sepExists]
  congr 1
  funext ws'
  exact (sepConj_pure_left_comm _ _ _).symm

/-- **The table the post hands back is SOME table**, with its length and its soundness in front, so that a
caller can name the words and use the bridge's write-back law on them. -/
theorem katK_lanyR_split {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (base : BitVec 64) (st : Store)
    (krest xc : SepProp) (r : BitVec 64) (F : SepProp) :
    KAtK V y x φ (LAnyR base st y.S ∗ krest) xc r F ⊢
      ∃∗ ws' : List (BitVec 64),
        ⌜ws'.length = ConLecheX86.Prove.F5.Read.lbvWords ∧
          ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨base, ws'⟩ st⌝ ∗
        KAtK V y x φ (ConLecheX86.Prove.F5.Read.LbvImg.cells ⟨base, ws'⟩ y.S ∗ krest) xc r F := by
  simp only [KAtK, LAnyR, SepProp.sepExists_sepConj, SepProp.sepConj_sepExists]
  refine Entails.sepExists_elim fun ws' => Entails.sepExists_right ws' ?_
  simp only [KAtK, sepConj_assoc, sepConj_comm, sepConj_left_comm]
  exact entails_refl _

/-- **Naming the words the post handed back.** The caller proves its continuation for EVERY table of the right
length that is sound at the state, and so may use the bridge's write-back law on the words. -/
theorem wpS_of_lanyR {β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s' : MachineData} {y : KArgs V β} {x : KImg V} {φ : Nat} {base : BitVec 64} {st : Store}
    {krest xc : SepProp} {r : BitVec 64} {F : SepProp}
    (h : ∀ ws' : List (BitVec 64), ws'.length = ConLecheX86.Prove.F5.Read.lbvWords →
      ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨base, ws'⟩ st →
      wpS p Q E s' (SepProp.Satisfies (KAtK V y x φ
        (ConLecheX86.Prove.F5.Read.LbvImg.cells ⟨base, ws'⟩ y.S ∗ krest) xc r F))) :
    wpS p Q E s' (SepProp.Satisfies (KAtK V y x φ (LAnyR base st y.S ∗ krest) xc r F)) := by
  intro m hm
  obtain ⟨hh, hh1, hh2⟩ := hm
  obtain ⟨ws', hw⟩ := katK_lanyR_split V y x φ base st krest xc r F hh hh1
  simp only [SepProp.pure_sepConj] at hw
  exact h ws' hw.1.1 hw.1.2 m ⟨hh, hw.2, hh2⟩

theorem wpS_callLbvRead {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    {need : Store → MachineData → Prop} {model : Store → MachineData → Option Bool}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ConLecheX86.F2.Prove.F5.Read.lbvReadC need model).Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (li : ConLecheX86.Prove.F5.Read.LbvImg) (krest : SepProp)
    (hmem : P ⊢ KAtK V y x φ (li.cells y.S ∗ krest) xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hneed : need σ.store (callEntry s 0).noMem)
    (hlen : li.ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hfit : li.base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64)
    (hliok : li.OK σ.store) (hliacc : li.acc y.S)
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x) (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData),
      (∃ b : Bool, model σ.store (callEntry s 0).noMem = some b ∧
        (afterCall s s').regs.rax.toBitVec.toNat = b.toNat) →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAtK V y x φ (LAnyR li.base σ.store y.S ∗ krest) xc s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := rsp_sub8_toNat s.regs.rsp.toBitVec (by lia)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let ra : ConLecheX86.F2.Prove.F5.Read.LbvArgs :=
    { st := σ.store, img := x.img, lim := y.lim, lo := y.lo, li := li }
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = y.S := by rw [callEntry_r14]; exact h14
  have e14' : (callEntry s 0).regs.r14.toBitVec = y.S := e14
  have esp : (callEntry s 0).noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have esp' : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := esp
  refine wpS_callR' htgt hc (x := ra)
    (F := ((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      ConLecheX86.Prove.Store.HotCellsApp2 y.S x.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 y.S x.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 y.S x.img.tpi ∗
      V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ krest ∗
      ConLecheX86.Prove.F7.FuelCell y.S φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e ∗ xc ∗ F)
    (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((ConLecheX86.F2.Prove.F5.Read.lbvReadC need model).pre ra (callEntry s 0).noMem ∗ _)
    simp only [ConLecheX86.F2.Prove.F5.Read.lbvReadC, ConLecheX86.F2.Prove.F5.Read.LbvCells,
      ConLecheX86.F2.Prove.F5.Read.RdCells, e15', e14', esp', ra, KAtK,
      ConLecheX86.Prove.Store.StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell]
    rw [hsplit]
    xent
  ·
    refine ⟨hrep.1, ?_, hlen, hfit, hliok, hneed⟩
    unfold cStackSlack at hlo; show y.lo.toNat + 64 ≤ y.lim.toNat; lia
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    refine hret s' hres mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [ConLecheX86.F2.Prove.F5.Read.lbvReadC, ConLecheX86.F2.Prove.F5.Read.RdCells, ra, e15', e14', esp',
      KAtK, ConLecheX86.Prove.Store.StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, Reg64s.get64]
    rw [postR_eq]
    rw [hsplit]
    xent
  ·
    intro ra' a' s' hg hm'
    have h1 := any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    exact hend ra' a' s' hg (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb h1))))))
  ·
    refine ⟨?_, ?_, ?_, ?_⟩
    · show RdOK (callEntry s 0).noMem.regs.r15.toBitVec (4 * x.img.us.length)
      rw [e15]; exact hacc.1.2.1
    · show RdOK ((callEntry s 0).noMem.regs.r14.toBitVec + 56#64) 8
      rw [e14]; exact (RdOK.of_wr hacc.1.1).sub 56 8 (by decide)
    · show StackArea y.lo (callEntry s 0).noMem.regs.rsp.toBitVec
      rw [esp]; exact harea
    · show ConLecheX86.Prove.F5.Read.LbvImg.acc li (callEntry s 0).noMem.regs.r14.toBitVec
      rw [e14]; exact hliacc
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

omit [XHost] in
/-- A live expression handle decodes on a well-formed store. -/
theorem live_decodes {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact decodeE_isSome_of_view hwf hv

omit [XHost] in
theorem callEntry_regs (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rdi = s.regs.rdi ∧ (callEntry s ra).noMem.regs.rsi = s.regs.rsi ∧
      (callEntry s ra).noMem.regs.rdx = s.regs.rdx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- **The `has_loose_bvar_in` call step** (call 14, `has_loose_bvar_in(edi 0, esi 2^32 - 1, edx fab)`): the answer
is `!looseBVarsBounded 0` of the decode of `fab` in `eax` (`hlbi_model`). -/
theorem wpS_callHlbi {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp) (fab : Nat) (FE : Expr)
    (li : ConLecheX86.Prove.F5.Read.LbvImg) (krest : SepProp)
    (hmem : P ⊢ KAtK V y x φ (li.cells y.S ∗ krest) xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = 0) (hrsi : s.regs.rsi.toBitVec.toNat = 4294967295)
    (hrdx : s.regs.rdx.toBitVec.toNat = fab) (hfab : σ.store.decodeE fab = some FE)
    (hlen : li.ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hfit : li.base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64)
    (hliok : li.OK σ.store) (hliacc : li.acc y.S)
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x) (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData),
      (afterCall s s').regs.rax.toBitVec.toNat = (!FE.looseBVarsBounded 0).toNat →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAtK V y x φ (LAnyR li.base σ.store y.S ∗ krest) xc s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨e1, e2, e3⟩ := callEntry_regs s 0
  refine wpS_callLbvRead V htgt hc y x σ φ xc li krest hmem h14 h15 ?_ hlen hfit hliok hliacc hrep hacc hlo harea
    hlo8 hal hdf ?_ hend
  · show (σ.store.decodeE (callEntry s 0).noMem.regs.rdx.toBitVec.toNat).isSome
    rw [e3, hrdx, hfab]; rfl
  · intro s' ⟨b, hb, hr⟩
    refine hret s' ?_
    rw [e1, e2, e3, hrdi, hrsi, hrdx, hlbi_model hrep.1.wf hfab, Option.some.injEq] at hb
    rw [hr, hb]

end Reader

/-- A handle that decodes is live. -/
theorem live_of_dec {st : Store} {h : Handle} {E : Expr} (hE : st.decodeE h = some E) : LiveE st h := by
  obtain ⟨v, hn⟩ := ConLecheX86.Prove.Store.live_of_decodeE (st := st) (h := h) (by rw [hE]; rfl)
  show (st.viewE? h).isSome
  rw [ConLecheX86.Link.viewE_of_node hn]; rfl

/-- The function and the argument of a decoding application node are live, the function below it. -/
theorem dec_app {st : Store} {h f a : Handle} {E : Expr} (hv : st.viewE? h = some (.app f a))
    (hE : st.decodeE h = some E) : f < h ∧ LiveE st f ∧ LiveE st a := by
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  split at hE
  · rename_i hf
    split at hE
    · cases h1 : st.decodeE f with
      | none => rw [h1] at hE; cases hE
      | some ef =>
        cases h2 : st.decodeE a with
        | none => rw [h1, h2] at hE; cases hE
        | some ea => exact ⟨hf, live_of_dec h1, live_of_dec h2⟩
    · cases hE
  · cases hE

/-- The arguments of a live application spine are live. -/
theorem appArgs_live {st : Store} (hwf : st.WF) : ∀ (h : Handle) (acc as : List Handle), LiveE st h →
    (∀ v ∈ acc, LiveE st v) → Red.appArgsAccS st h acc = some as → ∀ v ∈ as, LiveE st v := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro acc as hl hacc heq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  by_cases happ : ∃ f a, v = .app f a
  · obtain ⟨f, a, rfl⟩ := happ
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (live_decodes hwf hl)
    obtain ⟨hf, hlf, hla⟩ := dec_app hv hE
    rw [Red.appArgsAccS, hv] at heq; simp only [hf, ite_true] at heq
    refine ih f hf (a :: acc) as hlf ?_ heq
    intro w hw
    cases hw with
    | head => exact hla
    | tail _ hw => exact hacc w hw
  · rw [Red.appArgsAccS, hv] at heq
    have heq' : some acc = some as := by
      cases v <;> first | exact heq | exact absurd ⟨_, _, rfl⟩ happ
    cases heq'; exact hacc

/-! ## The `ctor_view` call and its answer (C10, one lemma) -/

section CtorView

variable [XHost] (W : KView)

theorem wpS_callCV {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type} {nc : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ctorViewK W nc).Meets 0 f)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) β) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ : RState) (φ : Nat) (fab : Handle)
    (en : ConLecheX86.Prove.Env.EnvImg)
    (hmem : P ⊢ KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ emp s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = fab) (hfab : LiveE σ.store fab) (hen : en = x.env)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x σ) (hφ : φ ≤ fuelTop) (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat) (hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : MajorViewH) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat),
      ctorViewH y.fe fab σ = .ok (v, σ') → MajorRes (v, en) σ' (afterCall s s').noMem →
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x' σ' → KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x' → σ.store.Ext σ'.store → φ' ≤ φ → ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store x.img x'.img →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x' φ' emp s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨e1, -, -⟩ := callEntry_regs s 0
  refine wpS_callKX (ConLecheX86.F2.Prove.F7.KView.withEnv W) htgt hc
    (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨fab, en⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CVA) hmem h14 h15
    ⟨by rw [e1]; exact hrdi, hfab⟩ hen hrep hφ hφ hlo hneed hacc trivial harea hal hdf ?_ hend
  intro s' ⟨v, en'⟩ σ' x' φ' hm hres hrep' hg hx hφ' hx_pk
  obtain ⟨hm', rfl⟩ := withEn_ok.mp hm
  exact hret s' v σ' x' φ' hm' hres hrep' hg hx hφ' hx_pk

end CtorView

/-! ## The `mk_app_n` call (call 12, one lemma) -/

section MkAppN

variable [XHost] (W : KView)

omit [XHost] in
theorem callEntry_rcx (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rcx = s.regs.rcx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem wpS_callMkAppN {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type} {nm : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ConLecheX86.F2.Prove.F7.WhnfCore.mkAppNK W nm).Meets 0 f)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) β) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ : RState) (φ : Nat) (h : Handle)
    (cs : List (BitVec 32)) (j : Nat)
    (hmem : P ⊢ KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ (ConLecheX86.Prove.Store.pointsToWords32 s.regs.rsp.toBitVec cs) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = h) (hrsi : s.regs.rsi.toBitVec = s.regs.rsp.toBitVec)
    (hrdx : s.regs.rdx.toBitVec = 0#64) (hrcx : s.regs.rcx.toBitVec.toNat = j) (hj : j ≤ cs.length)
    (hwrap : s.regs.rsp.toBitVec.toNat + 4 * cs.length < 2 ^ 64) (hlh : LiveE σ.store h)
    (hlcs : ∀ v ∈ cs, LiveE σ.store v.toNat)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x σ) (hφ : φ ≤ fuelTop) (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nm + 8 ≤ s.regs.rsp.toBitVec.toNat) (hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x)
    (hrd : RdOK s.regs.rsp.toBitVec (4 * cs.length))
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : Handle) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat),
      Red.mkAppRangeF2 h (cs.map BitVec.toNat).toArray 0 j σ = .ok (v, σ') → resH v σ' (afterCall s s').noMem →
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x' σ' → KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x' → σ.store.Ext σ'.store → φ' ≤ φ → ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x' φ' (ConLecheX86.Prove.Store.pointsToWords32 s.regs.rsp.toBitVec cs) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨e1, e2, e3⟩ := callEntry_regs s 0
  have e4 := callEntry_rcx s 0
  refine wpS_callK (ConLecheX86.F2.Prove.F7.KView.withEnv W) htgt (ConLecheX86.F2.Prove.F7.rmC.meets_of_le (ConLecheX86.F2.Prove.F7.KView.withEnv W) hc (Nat.le_refl _))
    (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨h, s.regs.rsp.toBitVec, cs, 0, j⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) WhnfCore.MA)
    hmem h14 h15 ?_ hrep hφ hφ hlo hneed hacc hrd harea hal hdf ?_ hend
  · refine ⟨by rw [e1]; exact hrdi, by rw [e2]; exact hrsi, by rw [e3, hrdx]; rfl, by rw [e4]; exact hrcx,
      Nat.zero_le _, hj, hwrap, hlh, hlcs⟩
  · intro s' v σ' x' φ' hm hres hrep' hg hx hφ' hx_pk
    exact hret s' v σ' x' φ' hm hres hrep' hg hx hφ' hx_pk

end MkAppN

/-- `if ← m then A else B`, `m` answers `false`. -/
theorem RM.ite_bind_false {β : Type} {m : RM Bool} {A B : RM β} {σ σ₁ : RState} (h : m σ = .ok (false, σ₁)) :
    (do if ← m then A else B : RM β) σ = B σ₁ := by
  rw [RM.bind_ok h]; rfl

/-- `if ← m then A else B`, `m` answers `true`. -/
theorem RM.ite_bind_true {β : Type} {m : RM Bool} {A B : RM β} {σ σ₁ : RState} (h : m σ = .ok (true, σ₁)) :
    (do if ← m then A else B : RM β) σ = A σ₁ := by
  rw [RM.bind_ok h]; rfl

/-- F[104] = `mode` (at most 1) compared with 1. -/
theorem mode_eq_one {w : BitVec 64} {mode : Nat} (hw : w = BitVec.ofNat 64 mode) (h2 : mode ≤ 1) (h : w = 1#64) :
    mode = 1 := by
  subst hw; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; lia

theorem mode_ne_one {w : BitVec 64} {mode : Nat} (hw : w = BitVec.ofNat 64 mode) (h : (w == 1#64) = false) :
    mode ≠ 1 := by
  rintro rfl; subst hw; simp at h

open Lean Meta Elab Tactic in
open X86WP.Loop.Tac in
elab "xenterD_at " hk:term:max lab:str hm:ident : tactic => withMainContext do
  let hkE ← Term.elabTerm hk none
  let bs ← blocksOf hkE
  let l ← normLabel (mkStrLit lab.getString)
  let some j := bs.byLabel[l]? |
    throwError "xenterD_at: no block of the function starts with the label {lab.getString}"
  let bl := bs.arr[j]!
  let hb ← Term.exprToSyntax bl.hb
  let he ← Term.exprToSyntax bl.hend
  let g ← getMainGoal
  let g ← g.withContext do
    let some d := (← getLCtx).findFromUserName? hm.getId | throwError "xenterD_at: no hypothesis {hm.getId}"
    let ctx ← X86WP.Tac.mkNormCtx
    let (ty', p?) ← X86WP.Tac.normExpr ctx (← instantiateMVars d.type)
    match ← applySimpResultToLocalDecl g d.fvarId { expr := ty', proof? := p? } (mayCloseGoal := false) with
    | some (_, g') => return g'
    | none => return g
  replaceMainGoal [g]
  withMainContext do
    evalTactic (← `(tactic| show X86WP.Runs (Kraken.Labels.label! $lab) _ _))
    evalTactic (← `(tactic|
      refine X86WP.Loop.region_enter_at $hb (X86WP.Loop.label_head $hb rfl) $he $hm ?_))

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

open_if_ns ConLecheX86.F2.Prove.F7.M2c

theorem r_stuck {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) :
    (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t) (.stuck σ x φ) := by
  intro s hpre m hmem
  simp only [cuts] at hpre hmem
  obtain ⟨l, hl16, hm⟩ := hmem
  obtain ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, hdf,
    hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩, hlive⟩ := hpre
  have hl168 : y.lo.toNat + 168 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlolim; lia
  obtain ⟨hfr, hfw⟩ : StackAt 168 t.regs.rsp.toBitVec := hareat.guard (by lia)
  have e168 : t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rbp.toBitVec := by rw [hbp]; rfl
  rw [e168] at hfr hfw
  simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell] at hm
  rw [← hbp] at hm
  xenterD_at hk "major_to_ctor__stuck" hm
  xrunH hk
  have hm32 : y.a.m < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep0.1.wf2 hregs0.2.2.2.2.1
  xcut (.ret (.stuck y.a.m) σ x φ)
  case pre =>
    refine ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, hdf,
      hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩, ?_, hlive, rfl⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 l.w16)).toNat = y.a.m
    rw [hl16]
    have hd := hregs0.2.2.1
    simp only [BitVec.toNat_setWidth]
    rw [hd, Nat.mod_eq_of_lt hm32, Nat.mod_eq_of_lt (Nat.lt_trans hm32 (by decide))]
  case mem =>
    refine ⟨l, ?_⟩
    simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    rw [← hbp]
    exact hm
  case meas => simp [rank]

theorem r_ret {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : MajorViewH) (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) :
    (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t) (.ret v σ x φ) := by
  intro s hpre m hmem
  simp only [cuts] at hpre hmem
  obtain ⟨l, hm⟩ := hmem
  obtain ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, hdf,
    hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩, hres⟩ := hpre
  have hl168 : y.lo.toNat + 168 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlolim; lia
  have hm0 := hm
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 168#64 := by rw [hbp]; unfold fb; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell] at hm
  rw [← hbp, hb] at hm
  have e8 : s.regs.rbp.toBitVec + 168#64 - 8#64 = s.regs.rbp.toBitVec + 160#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : s.regs.rbp.toBitVec + 168#64 - 16#64 = s.regs.rbp.toBitVec + 152#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : s.regs.rbp.toBitVec + 168#64 - 24#64 = s.regs.rbp.toBitVec + 144#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : s.regs.rbp.toBitVec + 168#64 - 32#64 = s.regs.rbp.toBitVec + 136#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8, e16, e24, e32] at hm
  obtain ⟨hfr, hfw⟩ : StackAt 168 t.regs.rsp.toBitVec := hareat.guard (by lia)
  have e168 : t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rbp.toBitVec := by rw [hbp]; rfl
  rw [e168] at hfr hfw
  have r136 : RdOK (s.regs.rbp.toBitVec + 136#64) 8 := hfr.sub 136 8 (by decide)
  have r144 : RdOK (s.regs.rbp.toBitVec + 144#64) 8 := hfr.sub 144 8 (by decide)
  have r152 : RdOK (s.regs.rbp.toBitVec + 152#64) 8 := hfr.sub 152 8 (by decide)
  have r160 : RdOK (s.regs.rbp.toBitVec + 160#64) 8 := hfr.sub 160 8 (by decide)
  have r168 : RdOK (s.regs.rbp.toBitVec + 168#64) 8 := hfr.sub 168 8 (by decide)
  xenterD_at hk "major_to_ctor__ret" hm
  xrunH hk
  all_goals first | exact r136 | exact r144 | exact r152 | exact r160 | exact r168 | skip
  xend
  have hmF : m ⊨ MemF W y R ra t x φ l := by
    simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    rw [← hbp, hb, e8, e16, e24, e32]
    exact hm
  refine ret4 W K (v, y.a.en) σ x φ (by lia) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨withEn_ok.mpr ⟨by rw [hmod]; rfl, rfl⟩, majorRes_regs rfl rfl rfl hres, hrep, hgeo, hext, hφ, hext_pk⟩
    (Satisfies.mono (memF_ret W hl168) hmF)
  show s.regs.rbp.toBitVec + 176#64 = t.regs.rsp.toBitVec + 8#64
  rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A give-up of a callee of `major_to_ctor` is its outcome. -/
theorem mtc_end {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA} {R : SepProp} {ra : Int64} {t s1 : MachineData}
    (h14 : s1.regs.r14 = t.regs.r14) (h15 : s1.regs.r15 = t.regs.r15) (hk : Kept t s1) {ra' a' : Int64}
    {s' : MachineData} (hg : ConLecheX86.Prove.Exit.GiveUpAt (callEntry s1 ra').noMem a' s'.noMem)
    (hm : s'.dmem ⊨ anyHeap ∗ R) : (majorToCtorC W K n).Outcome 0 y R ra t ⟨s', a'⟩ := by
  unfold majorToCtorC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg ((callEntry_r14 _ _).trans h14) ((callEntry_r15 _ _).trans h15) hk hm

/-- `anyHeap` absorbs the frame's parts in front of `R`. -/
macro "absorbR " h:ident : tactic => `(tactic| first
  | exact $h
  | exact any_absorb $h
  | exact any_absorb (any_absorb $h)
  | exact any_absorb (any_absorb (any_absorb $h))
  | exact any_absorb (any_absorb (any_absorb (any_absorb $h)))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb $h))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb $h)))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb $h))))))
  | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
      (any_absorb $h))))))))

set_option maxHeartbeats 8000000 in
theorem r_closed {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n : Nat) (nc nl : Nat)
    (hnc : nc ≤ 65536) (hnl : nl ≤ 65536)
    (hcv : (ctorViewK W nc).Meets 0 (Kraken.Labels.label! "ctor_view"))
    (hlg : (ConLecheX86.F2.Prove.F7.IotaB.leafGuardK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nl).Meets 0 (Kraken.Labels.label! "leaf_guard"))
    (hpi : (armC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K
      ConLecheX86.F2.Prove.F7.StuckIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (hinf : (inferC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer"))
    (hdeq : (defeqC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH) (g2 : G2)
    (ps : List Handle) (fab : Handle) :
    (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t) (.closed σ x φ g mode tb? g2 ps fab) := by
  intro s hpre m hmem
  simp only [cuts] at hpre hmem
  obtain ⟨l, hla, hlr, hl104, hlsp, hl128, hm⟩ := hmem
  obtain ⟨hcom, hg1, hmode, hg2, hrsp, hlimrsp, hps, hlivefab, hd29, hws, ⟨FE, hdF, hlbF⟩, hnw⟩ := hpre
  have hc0 := hcom
  obtain ⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, hdf,
    hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩ := hc0
  have hl168 : y.lo.toNat + 168 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlolim; lia
  obtain ⟨hfr, hfw⟩ : StackAt 168 t.regs.rsp.toBitVec := hareat.guard (by lia)
  have e168 : t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rbp.toBitVec := by rw [hbp]; rfl
  rw [e168] at hfr hfw
  have hrspb : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)) := by
    rw [hrsp, hbp]
  have hnwb : y.lo.toNat + bsz (g2.margs.length + g2.extra) ≤ s.regs.rbp.toBitVec.toNat := by
    rw [hbp]; unfold cStackSlack at hlolim; lia
  obtain ⟨M, hdM⟩ := Option.isSome_iff_exists.mp (live_decodes hrep.1.wf (LiveE.ext hext hregs0.2.2.2.2.1))
  have hlen : (cells32 (g2.margs ++ ps)).length = g2.margs.length + g2.extra := by
    simp [cells32, hps]
  have hbsz4 : 4 * (cells32 (g2.margs ++ ps)).length ≤ bsz (g2.margs.length + g2.extra) := by
    rw [hlen]; unfold bsz; lia
  obtain ⟨hltm, -, hargs2, -, hk32, hx32, hmode2, -, -⟩ := hg2
  have hbszle : bsz (g2.margs.length + g2.extra) ≤ 2 ^ 64 := by unfold bsz; lia
  have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (buf_region _ _ _ hbsz4 hbszle))) hm
  clear hm
  simp only [Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell] at hm1
  rw [← hrsp, ← hbp] at hm1
  have hfab32 : fab < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlivefab
  have hm32 : y.a.m < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep0.1.wf2 hregs0.2.2.2.2.1
  have hlivem : LiveE σ.store y.a.m := LiveE.ext hext hregs0.2.2.2.2.1
  have hw16 : (BitVec.setWidth 64 (BitVec.setWidth 32 l.w16)).toNat = y.a.m := by
    rw [hla.2.2.1]; exact zx32 hregs0.2.2.1 hm32
  have hw128 : (BitVec.setWidth 64 (BitVec.setWidth 32 l.w128)).toNat = fab := by
    rw [hl128]; exact zx32 (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hfab32 (by decide))) hfab32
  have hsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 168 - bsz (g2.margs.length + g2.extra) := by
    rw [hrsp]; unfold fb at hnw ⊢; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hnw ⊢
    have := t.regs.rsp.toBitVec.isLt; unfold cStackSlack at hlolim; lia
  have hbsz16 : bsz (g2.margs.length + g2.extra) % 16 = 0 := by unfold bsz; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; unfold cStackSlack at hlolim; lia
  have harea0 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have e : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 (176 + bsz (g2.margs.length + g2.extra)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt; rw [hsp]; unfold cStackSlack at hlolim; lia
    rw [e]; exact hareat.below (by rw [hsp] at hlimrsp; unfold cStackSlack at hlolim; lia)
  xenterD_at hk "major_to_ctor__closed" hm1
  xrunH hk
  xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le (ConLecheX86.F2.Prove.F7.KView.withEnv W) hlg (Nat.le_refl _)) with
    (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨fab, y.a.m⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HH) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, IotaB.leafSig, emp_sepConj]
    xent
  case h14 => rw [h14]; exact h14t
  case h15 => rw [h15]; exact h15t
  case hregs =>
    obtain ⟨e1, e2, -⟩ := callEntry_regs _ 0
    exact ⟨by rw [e1]; exact hw128, by rw [e2]; exact hw16, hlivefab, hlivem⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlolim
  case hneed => show y.lo.toNat + nl + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlolim; lia
  case hacc => exact hacc0.of_geom hgeo
  case hxacc => trivial
  case harea => exact harea0
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (mtc_end W K (by exact h14) (by exact h15) (by exact hkept) hg' (by absorbR hm')))
  case hret =>
    intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    obtain ⟨hlg2, rfl⟩ := readS_ok hm2
    simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, IotaB.leafSig, emp_sepConj]
    xrunH hk
    ·
      rename_i _ hz
      obtain rfl := resB_false hres2 hz
      have hfg := fg_leaf hrep.1.wf hd29 hdF hdM hws hlbF hlg2
      xcut (.stuck σ2 x2 φ2)
      case pre =>
        exact ⟨com_step W K hcom rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (fabTail_false mode hfg) hrep2 hgeo2
          hext2 hφ2 hext2_pk, hlivem⟩
      case mem =>
        refine ⟨l, hla.2.2.1, ?_⟩
        simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
        rw [← hbp, fold_stack hrspb hnwb]
        xsep hm
      case meas => simp [rank]
    ·
      rename_i _ hnz h1
      obtain rfl := resB_true hres2 hnz
      have hfg := fg_leaf hrep.1.wf hd29 hdF hdM hws hlbF hlg2
      have hmA := fabTail_cert (fe := y.fe) (e := y.e) (k := K y.fe n y.e) (tmaj := g2.tmaj)
        (mode_ne_one hl104 h1) hfg
      have hd24 : l.w24.toNat = y.a.d := by rw [hla.2.2.2]; exact hregs0.2.2.2.1
      have htm32 : g2.tmaj < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hltm
      have hw64 : (BitVec.setWidth 64 (BitVec.setWidth 32 l.w64)).toNat = g2.tmaj := by
        rw [hlsp.1]
        exact zx32 (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans htm32 (by decide))) htm32
      xcallK2 hinf with
        (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨fab, true, y.a.d⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
        xent
      case h14 => rw [h14]; exact h14t
      case h15 => rw [h15]; exact h15t
      case hregs =>
        obtain ⟨e1, e2, e3⟩ := callEntry_regs _ 0
        exact ⟨by rw [e1]; exact hw128, by rw [e2]; rfl, by rw [e3]; exact hd24, hlivefab⟩
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ hφn)
      case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ hφt)
      case hlo => exact hlolim
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlolim; lia
      case hacc => exact hacc0.of_geom (hgeo.trans hgeo2)
      case hxacc => trivial
      case harea => exact harea0
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (mtc_end W K (by exact h14) (by exact h15) (by exact hkept) hg' (by absorbR hm')))
      case hret =>
        intro s3 tf σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        have hm3' : (K y.fe n y.e).inferIO y.a.d fab σ2 = .ok (tf, σ3) := hm3
        have hmB := hmA.trans (RM.bind_ok hm3')
        have htf32 : tf < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hres3.2
        simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
        xrunH hk
        xcallK2 hdeq with
          (⟨y.S, y.B, y.fe, x3, σ3, φ3, y.e, y.lo, y.lim, ⟨g2.tmaj, tf, y.a.d⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD)
          (frame := F3)
        case hmem =>
          simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
          xent
        case h14 => rw [h14]; exact h14t
        case h15 => rw [h15]; exact h15t
        case hregs =>
          obtain ⟨e1, e2, e3⟩ := callEntry_regs _ 0
          refine ⟨by rw [e1]; exact hw64, by rw [e2]; exact zx32 hres3.1 htf32,
            by rw [e3]; exact hd24, LiveE.ext hext3 hltm, hres3.2⟩
        case hrep => exact hrep3
        case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ hφn))
        case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ hφt))
        case hlo => exact hlolim
        case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlolim; lia
        case hacc => exact hacc0.of_geom (hgeo.trans (hgeo2.trans hgeo3))
        case hxacc => trivial
        case harea => exact harea0
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (mtc_end W K (by exact h14) (by exact h15) (by exact hkept) hg' (by absorbR hm')))
        case hret =>
          intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
          have hm4' : (K y.fe n y.e).defeq y.a.d g2.tmaj tf σ3 = .ok (v4, σ4) := hm4
          simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
          xrunH hk
          ·
            rename_i _ hz
            obtain rfl := resB_false hres4 hz
            xcut (.stuck σ4 x4 φ4)
            case pre =>
              exact ⟨com_step W K hcom rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (hmB.trans (RM.ite_bind_false hm4'))
                hrep4 (hgeo2.trans (hgeo3.trans hgeo4)) (hext2.trans (hext3.trans hext4))
                (Nat.le_trans hφ4 (Nat.le_trans hφ3 hφ2)) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (hext3.trans hext4) hext2_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext4 hext3_pk hext4_pk)), LiveE.ext (hext3.trans hext4) hlivem⟩
            case mem =>
              refine ⟨l, hla.2.2.1, ?_⟩
              simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
              rw [← hbp, fold_stack hrspb hnwb]
              xsep hm
            case meas => simp [rank]
          ·
            rename_i _ hnz
            obtain rfl := resB_true hres4 hnz
            have hmC := hmB.trans (RM.ite_bind_true hm4')
            xcallK2 hpi with
              (⟨y.S, y.B, y.fe, x4, σ4, φ4, y.e, y.lo, y.lim, ⟨fab, y.a.m, y.a.d⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD)
              (frame := F5)
            case hmem =>
              simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
              xent
            case h14 => rw [h14]; exact h14t
            case h15 => rw [h15]; exact h15t
            case hregs =>
              obtain ⟨e1, e2, e3⟩ := callEntry_regs _ 0
              exact ⟨by rw [e1]; exact hw128, by rw [e2]; exact hw16, by rw [e3]; exact hd24,
                LiveE.ext (hext3.trans hext4) hlivefab, LiveE.ext (hext3.trans hext4) hlivem⟩
            case hrep => exact hrep4
            case hn => exact Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ hφn)))
            case htop => exact Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ hφt)))
            case hlo => exact hlolim
            case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlolim; lia
            case hacc => exact hacc0.of_geom (hgeo.trans (hgeo2.trans (hgeo3.trans hgeo4)))
            case hxacc => trivial
            case harea => exact harea0
            case hal => exact hal0
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg' hm'
              exact Runs.done (Or.inl (mtc_end W K (by exact h14) (by exact h15) (by exact hkept) hg'
                (by absorbR hm')))
            case hret =>
              intro s5 v5 σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
              have hm5' : proofIrrelHF2 y.fe y.e (K y.fe n y.e) y.a.d fab y.a.m σ4 = .ok (v5, σ5) := hm5
              have hG5 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x5 := hgeo2.trans (hgeo3.trans (hgeo4.trans hgeo5))
              have hX5 : σ2.store.Ext σ5.store := hext2.trans (hext3.trans (hext4.trans hext5))
              have hX5_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (hext3.trans (hext4.trans hext5)) hext2_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 (hext4.trans hext5) hext3_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4 hext5 hext4_pk hext5_pk)))
              have hΦ5 : φ5 ≤ φ := Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3 hφ2))
              simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
              xrunH hk
              ·
                rename_i _ hz
                obtain rfl := resB_false hres5 hz
                xcut (.stuck σ5 x5 φ5)
                case pre =>
                  exact ⟨com_step W K hcom rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (hmC.trans (RM.ite_bind_false hm5'))
                    hrep5 hG5 hX5 hΦ5 hX5_pk, LiveE.ext (hext3.trans (hext4.trans hext5)) hlivem⟩
                case mem =>
                  refine ⟨l, hla.2.2.1, ?_⟩
                  simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
                  rw [← hbp, fold_stack hrspb hnwb]
                  xsep hm
                case meas => simp [rank]
              ·
                rename_i _ hnz
                obtain rfl := resB_true hres5 hnz
                have hmD := hmC.trans (RM.ite_bind_true hm5')
                refine wpS_callCV W (F := ?Fcv) (by xtgt) hcv y x5 σ5 φ5 fab y.a.en ?hmem (by rw [h14]; exact h14t)
                  (by rw [h15]; exact h15t) ?hrdi (LiveE.ext (hext3.trans (hext4.trans hext5)) hlivefab)
                  (hxi0.1.trans (hgeo.trans hG5).2.2.1.symm) hrep5
                  (Nat.le_trans hΦ5 (Nat.le_trans hφ hφt)) hlolim
                  (by show y.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlolim; lia)
                  (hacc0.of_geom (hgeo.trans hG5)) harea0 hal0 rfl ?hret ?hend
                case hmem =>
                  simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
                  xent
                case hrdi => exact hw128
                case hret =>
                  intro s6 v6 σ6 x6 φ6 hv6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
                  simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
                  xrunH hk
                  xcut (.ret v6 σ6 x6 φ6)
                  case pre =>
                    exact ⟨com_step W K hcom rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (hmD.trans hv6) hrep6
                      (hG5.trans hgeo6) (hX5.trans hext6) (Nat.le_trans hφ6 hΦ5) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX5 hext6 hX5_pk hext6_pk), hres6⟩
                  case mem =>
                    refine ⟨l, ?_⟩
                    simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
                    rw [← hbp, fold_stack hrspb hnwb]
                    xsep hm
                  case meas => simp [rank]
                case hend =>
                  intro ra' a' s' hg' hm'
                  exact Runs.done (Or.inl (mtc_end W K (by exact h14) (by exact h15) (by exact hkept) hg'
                    (by absorbR hm')))
    ·
      rename_i _ hnz h1
      obtain rfl := resB_true hres2 hnz
      have hfg := fg_leaf hrep.1.wf hd29 hdF hdM hws hlbF hlg2
      obtain rfl := mode_eq_one hl104 hmode2 h1
      refine wpS_callCV W (F := ?Fcv) (by xtgt) hcv y x2 σ2 φ2 fab y.a.en ?hmem (by rw [h14]; exact h14t)
        (by rw [h15]; exact h15t) ?hrdi hlivefab (hxi0.1.trans (hgeo.trans hgeo2).2.2.1.symm) hrep2 (Nat.le_trans hφ2 (Nat.le_trans hφ hφt))
        hlolim (by show y.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlolim; lia)
        (hacc0.of_geom (hgeo.trans hgeo2)) harea0 hal0 rfl ?hret ?hend
      case hmem =>
        simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
        xent
      case hrdi => exact hw128
      case hret =>
        intro s3 v3 σ3 x3 φ3 hv3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
        xrunH hk
        xcut (.ret v3 σ3 x3 φ3)
        case pre =>
          exact ⟨com_step W K hcom rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ((fabTail_eta hfg).trans hv3) hrep3
            (hgeo2.trans hgeo3) (hext2.trans hext3) (Nat.le_trans hφ3 hφ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk), hres3⟩
        case mem =>
          refine ⟨l, ?_⟩
          simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
          rw [← hbp, fold_stack hrspb hnwb]
          xsep hm
        case meas => simp [rank]
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (mtc_end W K (by exact h14) (by exact h15) (by exact hkept) hg' (by absorbR hm')))

/-- A live handle indexes the arena words (ProjLit's `live_facts`, the part used here). -/
theorem live_lt_len {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h < img.us.length := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; cases e <;> simp only [Node.words] <;> (try split) <;> lia
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  lia

theorem sat_replace {m : DataMem} {P A A' Q : SepProp} (hm : m ⊨ P) (hP : P ⊢ A ∗ Q) (hA : A ⊢ A') : m ⊨ A' ∗ Q :=
  Satisfies.mono (Entails.trans hP (sepConj_mono_left hA)) hm

/-- A 0/1 answer in `rax` whose low half is 0 is `false`. -/
theorem bool_of_ax_zero {w : BitVec 64} {b : Bool} (h : w.toNat = b.toNat)
    (hz : BitVec.setWidth 32 w = 0#32) : b = false := by
  cases b
  · rfl
  · have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_setWidth, h] at this
    simp at this

/-- A 0/1 answer in `rax` whose low half is not 0 is `true`. -/
theorem bool_of_ax_nz {w : BitVec 64} {b : Bool} (h : w.toNat = b.toNat)
    (hz : (BitVec.setWidth 32 w == 0#32) = false) : b = true := by
  cases b
  · simp only [beq_eq_false_iff_ne, ne_eq] at hz
    exact absurd (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h]; simp)) hz
  · rfl

/-! ### `G2.ok` after `mk_app_n`: the store grew -/

theorem appFnS_ext {st st' : Store} (hx : st.Ext st') (h : Handle) :
    ∀ {r : Handle}, Red.appFnS st h = some r → Red.appFnS st' h = some r := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro r hr
    rw [Red.appFnS] at hr ⊢
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; exact absurd hr (by simp)
    | some v =>
      rw [hv] at hr; rw [hx.viewE? hv]
      cases v <;> simp only at hr ⊢ <;> try exact hr
      split at hr
      · rename_i hlt; rw [if_pos hlt]; exact ih _ hlt hr
      · exact absurd hr (by simp)

theorem appArgsAccS_ext {st st' : Store} (hx : st.Ext st') (h : Handle) :
    ∀ {acc r : List Handle}, Red.appArgsAccS st h acc = some r → Red.appArgsAccS st' h acc = some r := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc r hr
    rw [Red.appArgsAccS] at hr ⊢
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; exact absurd hr (by simp)
    | some v =>
      rw [hv] at hr; rw [hx.viewE? hv]
      cases v <;> simp only at hr ⊢ <;> try exact hr
      split at hr
      · rename_i hlt; rw [if_pos hlt]; exact ih _ hlt hr
      · exact absurd hr (by simp)

theorem numArgsS_ext {st st' : Store} (hx : st.Ext st') (h : Handle) :
    ∀ {n r : Nat}, Red.numArgsS st h n = some r → Red.numArgsS st' h n = some r := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n r hr
    rw [Red.numArgsS] at hr ⊢
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; exact absurd hr (by simp)
    | some v =>
      rw [hv] at hr; rw [hx.viewE? hv]
      cases v <;> simp only at hr ⊢ <;> try exact hr
      split at hr
      · rename_i hlt; rw [if_pos hlt]; exact ih _ hlt hr
      · exact absurd hr (by simp)

theorem g2ok_ext {σ σ1 : RState} (hx : σ.store.Ext σ1.store) {g : G1} {mode : Nat} {tb? : Option ProjTableH}
    {g2 : G2} (h : ConLecheX86.F2.Prove.F7.M2c.G2.ok σ g mode tb? g2) : ConLecheX86.F2.Prove.F7.M2c.G2.ok σ1 g mode tb? g2 := by
  obtain ⟨h1, h2, h3, ⟨hd, h4, h5⟩, h6⟩ := h
  exact ⟨LiveE.ext hx h1, numArgsS_ext hx _ h2, appArgsAccS_ext hx _ h3, ⟨hd, appFnS_ext hx _ h4, hx.viewE? h5⟩, h6⟩

theorem d10 : ∀ (st : Store) (img : StoreImg2), StoreImgOK2 st img →
    (∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → fld (hdrAt img.us h) 16 16 = ent.hdr.lbr) ∧
      satLbr = 0xFFFF :=
  fun _ _ hok => ⟨fun h ent he => (hok.arena.node h ent he).1.lbr, rfl⟩

set_option maxHeartbeats 16000000 in
theorem r_app {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n : Nat) (nm : Nat) (hnm : nm ≤ 65536)
    (hman : (ConLecheX86.F2.Prove.F7.WhnfCore.mkAppNK W nm).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hws : (ConLecheX86.F2.Prove.F7.M2c.CallWscoped.wsK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "wscoped"))
    (hhlb : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH) (g2 : G2)
    (ps : List Handle) (h : Handle)
    {L2 : Lim2} {KK : F2.Compose.Bridge.Kept.KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W)}
    (LL : F2.Compose.Bridge.Kept.KeptLbv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) KK) :
    (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t) (.app σ x φ g mode tb? g2 ps h) := by
  intro s hpre m hmem
  simp only [cuts] at hpre hmem
  obtain ⟨l, hla, hlr, hl104, hlsp, hm⟩ := hmem
  obtain ⟨hcom, hg1, hmode, hg2, hrsp, hr12, hlimrsp, hrbx, hps, hpsl, hlh, hrdi, hrsi, hrdx, hrcx, hnw⟩ := hpre
  have hc0 := hcom
  obtain ⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, hdf,
    hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩ := hc0
  have hg2c := hg2
  obtain ⟨hltm, -, hargs2, -, hk32, hx32, hmode2, hm0, -⟩ := hg2c
  have hl168 : y.lo.toNat + 168 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlolim; lia
  obtain ⟨hfr, hfw⟩ : StackAt 168 t.regs.rsp.toBitVec := hareat.guard (by lia)
  have e168 : t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rbp.toBitVec := by rw [hbp]; rfl
  rw [e168] at hfr hfw
  have hrspb : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)) := by
    rw [hrsp, hbp]
  have hnwb : y.lo.toNat + bsz (g2.margs.length + g2.extra) ≤ s.regs.rbp.toBitVec.toNat := by
    rw [hbp]; unfold cStackSlack at hlolim; lia
  have hlen : (cells32 (g2.margs ++ ps)).length = g2.margs.length + g2.extra := by
    simp [cells32, hps]
  have hbsz4 : 4 * (cells32 (g2.margs ++ ps)).length ≤ bsz (g2.margs.length + g2.extra) := by
    rw [hlen]; unfold bsz; lia
  have hsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 168 - bsz (g2.margs.length + g2.extra) := by
    rw [hrsp]; unfold fb at hnw ⊢; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hnw ⊢
    have := t.regs.rsp.toBitVec.isLt; unfold cStackSlack at hlolim; lia
  have hbsz16 : bsz (g2.margs.length + g2.extra) % 16 = 0 := by unfold bsz; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; unfold cStackSlack at hlolim; lia
  have harea0 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have e : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 (176 + bsz (g2.margs.length + g2.extra)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt; rw [hsp]; unfold cStackSlack at hlolim; lia
    rw [e]; exact hareat.below (by rw [hsp] at hlimrsp; unfold cStackSlack at hlolim; lia)
  have hlivem : LiveE σ.store y.a.m := LiveE.ext hext hregs0.2.2.2.2.1
  have hm32 : y.a.m < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep0.1.wf2 hregs0.2.2.2.2.1
  have hd24 : l.w24.toNat = y.a.d := by rw [hla.2.2.2]; exact hregs0.2.2.2.1
  obtain ⟨M, hdM⟩ := Option.isSome_iff_exists.mp (live_decodes hrep.1.wf hlivem)
  have hmargs : ∀ v ∈ g2.margs, LiveE σ.store v :=
    appArgs_live hrep.1.wf g2.tmaj [] g2.margs hltm (by simp) hargs2
  have hall : ∀ v ∈ g2.margs ++ ps, LiveE σ.store v := by
    intro v hv; rcases List.mem_append.mp hv with hv | hv
    · exact hmargs v hv
    · exact hpsl v hv
  have hall32 : ∀ v ∈ g2.margs ++ ps, v < 2 ^ 32 := fun v hv => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hall v hv)
  have hcs : (cells32 (g2.margs ++ ps)).map BitVec.toNat = g2.margs ++ ps := cells32_toNat _ hall32
  have hlcs : ∀ v ∈ cells32 (g2.margs ++ ps), LiveE σ.store v.toNat := by
    intro v hv
    have : v.toNat ∈ (cells32 (g2.margs ++ ps)).map BitVec.toNat := List.mem_map_of_mem hv
    rw [hcs] at this; exact hall _ this
  simp only [MemB, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, Buf] at hm
  rw [← hrsp, ← hbp] at hm
  xenterD_at hk "major_to_ctor__app" hm
  xrunH hk
  refine wpS_callMkAppN W (F := ?F1) (by xtgt) hman y x σ φ h (cells32 (g2.margs ++ ps))
    (if mode = 0 then g.cnP else g2.margs.length + g2.extra) ?hmem (by rw [h14]; exact h14t)
    (by rw [h15]; exact h15t) hrdi hrsi hrdx hrcx ?hj ?hwrap hlh hlcs hrep (Nat.le_trans hφ hφt) hlolim
    (by unfold cStackSlack at hlolim; lia) (hacc0.of_geom hgeo) ?hrd harea0 hal0 hdf ?hret ?hend
  case hmem =>
    simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    xent
  case hj =>
    rw [hlen]; split
    · rename_i h0; have := (hm0 h0); lia
    · exact Nat.le_refl _
  case hwrap => rw [hlen]; rw [hlen] at hbsz4; unfold fb at hnw; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hnw; lia
  case hrd =>
    refine RdOK.within_wr hareat.2.2 ?_
    rw [hlen]; rw [hlen] at hbsz4
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hlolim; lia
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (mtc_end W K (by exact h14) (by exact h15) (by exact hkept) hg' (by absorbR hm')))
  case hret =>
    intro s2 fab σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    have hjl : (if mode = 0 then g.cnP else g2.margs.length + g2.extra) ≤ ((g2.margs ++ ps).toArray).size := by
      simp only [List.size_toArray, List.length_append, hps]; split
      · rename_i h0; have := (hm0 h0); lia
      · exact Nat.le_refl _
    rw [hcs, mkAppRange_eq _ _ 0 _ h rfl hjl] at hm2
    have hfa : ((g2.margs ++ ps).toArray.toList.drop 0).take ((if mode = 0 then g.cnP else g2.margs.length + g2.extra) - 0)
        = fabArgs mode g2.margs g.cnP ps := by
      simp only [List.toList_toArray, List.drop_zero, Nat.sub_zero, fabArgs]
      split
      · rename_i h0; have hx0 := (hm0 h0).1
        have : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hps, hx0])
        subst this; simp
      · rw [← hps, ← List.length_append]; exact List.take_length
    rw [hfa] at hm2
    have hmB : majorToCtorHF2 y.fe y.e (K y.fe n y.e) y.a.d y.a.c y.a.isK y.a.rules y.a.m y.σ =
        fabTail y.fe y.e (K y.fe n y.e) y.a.d y.a.m mode g2.tmaj fab σ2 := by
      rw [hmod]; unfold appRest; exact RM.bind_ok hm2
    have hfab32 : fab < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hres2.2
    have hrax2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = fab :=
      zx32 (by exact hres2.1) hfab32
    have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hgeo.trans hgeo2
    have hX2 : y.σ.store.Ext σ2.store := hext.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk)
    obtain ⟨FE, hdF⟩ := Option.isSome_iff_exists.mp (live_decodes hrep2.1.wf hres2.2)
    have hdM2 : σ2.store.decodeE y.a.m = some M := decodeE_ext hext2 hdM
    simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    xrunH hk
    ·
      xend
      exact mtc_out_end W K ConLecheX86.Prove.Exit.GiveUp.exhausted (by exact h14) (by exact h15)
        (by first | rfl | exact hdf) (by exact hkept) (end_anyA hm (by xent))
    rename_i hdn
    have hd29 : y.a.d ≤ 2 ^ 29 := by
      rw [← hd24]
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hdn
      exact hdn
    refine ConLecheX86.F2.Prove.F7.M2c.CallWscoped.wpS_callWscopedK (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F2) (by xtgt) hws y x2 σ2 φ2 emp y.a.d fab ?hmem
      (by rw [h14]; exact h14t) (by rw [h15]; exact h15t) hd24 hrax2 hres2.2 hrep2 (hacc0.of_geom hG2)
      (Nat.le_trans hφ2 (Nat.le_trans hφ hφt)) hlolim
      harea0 (by show y.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlolim; lia) hal0 rfl
      ?hret ?hend
    case hmem =>
      simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
      xent
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (mtc_end W K (by exact h14) (by exact h15) (by exact hkept) hg' (by absorbR hm')))
    case hret =>
      intro s3 b x3 φ3 hb hrax3 hrep3 hgeo3 hφ3 hpk3
      have hG3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x3 := hG2.trans hgeo3
      have hfabl : fab < x3.img.us.length := live_lt_len hrep3.1 hres2.2
      have hBr : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := by
        rw [h15, h15t]; exact (hacc0.of_geom hG3).1.2.1
      have hidx : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat < x3.img.us.length := by
        rw [hrax2]; exact hfabl
      simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj, KCells, StoreCells2]
      rw [← h15t, ← h15]
      have hA : appRest y.fe y.e (K y.fe n y.e) y.a.d y.a.m mode h g2.margs g.cnP g2.tmaj ps σ =
          fabTail y.fe y.e (K y.fe n y.e) y.a.d y.a.m mode g2.tmaj fab σ2 := by
        unfold appRest; exact RM.bind_ok hm2
      have hbszle : bsz (g2.margs.length + g2.extra) ≤ 2 ^ 64 := by unfold bsz; lia
      xrunH hk
      ·
        rename_i _ hz
        obtain rfl := bool_of_ax_zero (w := s3.regs.rax.toBitVec) hrax3 hz
        have hfg := fg_ws_false hd29 hdF hdM2 hb
        xcut (.stuck σ2 x3 φ3)
        case pre =>
          exact ⟨com_step W K hcom rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (hA.trans (fabTail_false mode hfg)) hrep3
            (hgeo2.trans hgeo3) hext2 (Nat.le_trans hφ3 hφ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (Store.Ext.refl _) hext2_pk hpk3), LiveE.ext hext2 hlivem⟩
        case mem =>
          refine ⟨{ l with w128 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec) }, hla.2.2.1, ?_⟩
          have hm' := sat_replace hm (A := Buf s.regs.rsp.toBitVec (cells32 (g2.margs ++ ps))
            (bsz (g2.margs.length + g2.extra))) (by simp only [Buf]; xent) (buf_region _ _ _ hbsz4 hbszle)
          simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
          rw [← hbp, fold_stack hrspb hnwb, ← h15t, ← h15]
          xsep hm'
        case meas => simp [rank]
      ·
        rename_i _ hnz _ hz
        obtain rfl := bool_of_ax_nz (w := s3.regs.rax.toBitVec) hrax3 hnz
        have hR := range16 hrep3.1.wf hdF (d10 _ _ hrep3.1)
        rw [hrax2] at hz
        have h0 : fld (hdrAt x3.img.us fab) 16 16 = 0 := by rw [← range_load, hz]; rfl
        have hlb := range_closed hR.2 h0
        xcut (.closed σ2 x3 φ3 g mode tb? g2 ps fab)
        case pre =>
          have hg22 := g2ok_ext hext2 hg2
          exact ⟨com_step W K hcom rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hA hrep3
            (hgeo2.trans hgeo3) hext2 (Nat.le_trans hφ3 hφ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (Store.Ext.refl _) hext2_pk hpk3), hg1, hmode, hg22,
            hrsp, hlimrsp, hps, hres2.2, hd29, hb, ⟨FE, hdF, hlb⟩, hnw⟩
        case mem =>
          refine ⟨{ l with w128 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec) }, hla, hlr, hl104,
            hlsp, BitVec.eq_of_toNat_eq (by
              rw [hrax2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hfab32 (by decide))]), ?_⟩
          simp only [MemB, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, Buf, KCells, StoreCells2]
          rw [← hrsp, ← hbp, ← h15t, ← h15]
          xsep hm
        case meas => simp [rank]
      ·
        rename_i _ hnz _ hnz0 hn65
        obtain rfl := bool_of_ax_nz (w := s3.regs.rax.toBitVec) hrax3 hnz
        have hR := range16 hrep3.1.wf hdF (d10 _ _ hrep3.1)
        rw [hrax2] at hnz0 hn65
        have h0 : fld (hdrAt x3.img.us fab) 16 16 ≠ 0 := by
          rw [← range_load]; intro hc; simp only [beq_eq_false_iff_ne, ne_eq] at hnz0
          exact hnz0 (BitVec.eq_of_toNat_eq (by rw [hc]; rfl))
        have h65 : fld (hdrAt x3.img.us fab) 16 16 ≠ 65535 := by
          rw [← range_load]; intro hc; simp only [beq_eq_false_iff_ne, ne_eq] at hn65
          exact hn65 (BitVec.eq_of_toNat_eq (by rw [hc]; rfl))
        have hfg := fg_lbb_false (d := y.a.d) (major := y.a.m) hd29 hb hdF hdM2 (range_open hR.2 h0 h65 hR.1)
        xcut (.stuck σ2 x3 φ3)
        case pre =>
          exact ⟨com_step W K hcom rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (hA.trans (fabTail_false mode hfg)) hrep3
            (hgeo2.trans hgeo3) hext2 (Nat.le_trans hφ3 hφ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (Store.Ext.refl _) hext2_pk hpk3), LiveE.ext hext2 hlivem⟩
        case mem =>
          refine ⟨{ l with w128 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec) }, hla.2.2.1, ?_⟩
          have hm' := sat_replace hm (A := Buf s.regs.rsp.toBitVec (cells32 (g2.margs ++ ps))
            (bsz (g2.margs.length + g2.extra))) (by simp only [Buf]; xent) (buf_region _ _ _ hbsz4 hbszle)
          simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
          rw [← hbp, fold_stack hrspb hnwb, ← h15t, ← h15]
          xsep hm'
        case meas => simp [rank]
      ·
        rename_i _ hnz _ _ _ _
        obtain rfl := bool_of_ax_nz (w := s3.regs.rax.toBitVec) hrax3 hnz
        obtain ⟨hlenL, hfitL, hokL⟩ := LL.ok hrep3.2.2.2.2
        refine wpS_callHlbi (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F3) (by xtgt) hhlb y x3 σ2 φ3 emp fab FE
          (LL.lbvI x3.kept)
          (ConLecheX86.Prove.Kept.XCells y.S (KK.xi x3.kept) ∗
            ConLecheX86.Prove.Kept.PairCells y.S (KK.pi x3.kept) ∗
            ConLecheX86.F2.Prove.Kept.PairHome.HCells y.S (KK.hi x3.kept) ∗
            ConLecheX86.Prove.Kept.LGCells y.S (KK.li x3.kept) ∗
            ConLecheX86.Prove.Store.T1MCells y.S (KK.t1m x3.kept) ∗
            ConLecheX86.Prove.Store.T2MCells y.S (KK.t2m x3.kept) ∗ LL.krest y.S y.B x3.kept) ?hmem3
          (by rw [h14]; exact h14t) (by rw [h15]; exact h15t) (by first | rfl | simp) (by first | rfl | simp)
          hrax2 hdF hlenL hfitL hokL (LL.acc (hacc0.of_geom hG3).2.2.2.2)
          hrep3 (hacc0.of_geom hG3) hlolim harea0
          (by show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlolim; lia) hal0 rfl
          ?hret3 ?hend3
        case hmem3 =>
          rw [← kat_carve (ConLecheX86.F2.Prove.F7.KView.withEnv W) LL]
          simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj, KCells, StoreCells2]
          rw [← h15t, ← h15]
          xent
        case hend3 =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (mtc_end W K (by exact h14) (by exact h15) (by exact hkept) hg' (by absorbR hm')))
        case hret3 =>
          intro s4 hr4
          refine wpS_of_lanyR (ConLecheX86.F2.Prove.F7.KView.withEnv W) fun ws' hlenw hokw => ?_
          obtain ⟨k', hkept', hgeomk, hxiK, hpiK, hhiK, hliK, ht1K, ht2K, hlbvK, hkrestK⟩ :=
            LL.back ws' hrep3.2.2.2.2 hlenw hokw
          have hrepK : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe ⟨x3.img, x3.tv, x3.env, k', x3.hs⟩ σ2 :=
            ⟨hrep3.1, hrep3.2.1, hrep3.2.2.1, hrep3.2.2.2.1, hkept'⟩
          have hgeoK : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x3 ⟨x3.img, x3.tv, x3.env, k', x3.hs⟩ :=
            ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, (ConLecheX86.F2.Prove.F7.KView.withEnv W).tGeom_refl _, rfl, rfl, hgeomk⟩
          simp only [KAtK, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj, StoreCells2]
          rw [← h15t, ← h15]
          xrunH hk
          ·
            rename_i _ hnz
            have hlb : FE.looseBVarsBounded 0 = false := by
              have := bool_of_ax_nz (w := s4.regs.rax.toBitVec) hr4 hnz; simpa using this
            have hfg := fg_lbb_false (d := y.a.d) (major := y.a.m) hd29 hb hdF hdM2 hlb
            xcut (.stuck σ2 ⟨x3.img, x3.tv, x3.env, k', x3.hs⟩ φ3)
            case pre =>
              exact ⟨com_step W K hcom rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (hA.trans (fabTail_false mode hfg)) hrepK
                ((hgeo2.trans hgeo3).trans hgeoK) hext2 (Nat.le_trans hφ3 hφ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (Store.Ext.refl _) hext2_pk hpk3), LiveE.ext hext2 hlivem⟩
            case mem =>
              refine ⟨{ l with w128 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec) }, hla.2.2.1, ?_⟩
              have hm' := sat_replace hm (A := Buf s.regs.rsp.toBitVec (cells32 (g2.margs ++ ps))
                (bsz (g2.margs.length + g2.extra))) (by simp only [Buf]; xent) (buf_region _ _ _ hbsz4 hbszle)
              simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
              rw [← hbp, fold_stack hrspb hnwb, ← h15t, ← h15]
              simp only [kept_carve (ConLecheX86.F2.Prove.F7.KView.withEnv W) LL, hlbvK, hxiK, hpiK, hhiK, hliK, ht1K, ht2K, hkrestK]
              xsep hm'
            case meas => simp [rank]
          ·
            rename_i _ hz
            have hlb : FE.looseBVarsBounded 0 = true := by
              have := bool_of_ax_zero (w := s4.regs.rax.toBitVec) hr4 hz; simpa using this
            xcut (.closed σ2 ⟨x3.img, x3.tv, x3.env, k', x3.hs⟩ φ3 g mode tb? g2 ps fab)
            case pre =>
              have hg22 := g2ok_ext hext2 hg2
              exact ⟨com_step W K hcom rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hA hrepK
            ((hgeo2.trans hgeo3).trans hgeoK) hext2 (Nat.le_trans hφ3 hφ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (Store.Ext.refl _) hext2_pk hpk3), hg1, hmode, hg22,
                hrsp, hlimrsp, hps, hres2.2, hd29, hb, ⟨FE, hdF, hlb⟩, hnw⟩
            case mem =>
              refine ⟨{ l with w128 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec) }, hla, hlr, hl104,
                hlsp, BitVec.eq_of_toNat_eq (by
                  rw [hrax2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hfab32 (by decide))]), ?_⟩
              simp only [MemB, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, Buf, KCells, StoreCells2]
              rw [← hrsp, ← hbp, ← h15t, ← h15]
              simp only [kept_carve (ConLecheX86.F2.Prove.F7.KView.withEnv W) LL, hlbvK, hxiK, hpiK, hhiK, hliK, ht1K, ht2K, hkrestK]
              xsep hm
            case meas => simp [rank]

end Regions

end ConLecheX86.F2.Prove.F7.M2c.RegionD
