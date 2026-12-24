import ConLecheX86.F2.Prove.F7.FindStable
import ConLecheX86.Hand.Prove.F7.ProjLazyBase
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.SpineWalk
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.Prove.F7.WcR5Aux
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Hand.Model.ProjLazy

noncomputable section

/-! ## The model's peel -/

section PeelModel

variable {L : Lim2} {fe : EnvV} {eg : Bool} {sn : Handle} {i : Nat} {pe : Handle} {hh na : Nat}

/-- Two runs that agree at `σ` agree under every continuation. -/
theorem pb_bind_congr {α β : Type} {x y : RM α} {K : α → RM β} {σ : RState} (h : x σ = y σ) :
    (x >>= K) σ = (y >>= K) σ := by
  show (do let p ← x σ; K p.1 p.2 : Except Stop (β × RState)) = (do let p ← y σ; K p.1 p.2)
  rw [h]

/-- No lambda left to peel: the body is the term itself. -/
theorem pb_plPeel_zero (t : Handle) :
    plPeel L fe eg sn i pe hh na 0 t = plBody L fe eg sn i pe hh na t := by
  simp only [plPeel, peelLamsH]
  rfl

/-- A lambda: the peel goes on in its body. -/
theorem pb_peelLams_lam {σ : RState} {t ty b : Handle} (hv : σ.store.viewE? t = some (.lam ty b)) (m : Nat) :
    peelLamsH (m + 1) t σ = peelLamsH m b σ := by
  simp only [peelLamsH]
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.F2.Prove.F7.ProjLit.view_run hv)]

/-- Not a lambda while lambdas are left: no body. -/
theorem pb_peelLams_none {σ : RState} {t : Handle} {v : NodeE} (hv : σ.store.viewE? t = some v)
    (hn : ∀ ty b, v ≠ .lam ty b) (m : Nat) : peelLamsH (m + 1) t σ = .ok (none, σ) := by
  simp only [peelLamsH]
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.F2.Prove.F7.ProjLit.view_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

/-- `plPeel` at a lambda: the peel of its body. -/
theorem pb_plPeel_lam {σ : RState} {t ty b : Handle} (hv : σ.store.viewE? t = some (.lam ty b)) (m : Nat) :
    plPeel L fe eg sn i pe hh na (m + 1) t σ = plPeel L fe eg sn i pe hh na m b σ := by
  unfold plPeel
  exact pb_bind_congr (pb_peelLams_lam hv m)

/-- `plPeel` at a node that is not a lambda while lambdas are left: `none`. -/
theorem pb_plPeel_none {σ : RState} {t : Handle} {v : NodeE} (hv : σ.store.viewE? t = some v)
    (hn : ∀ ty b, v ≠ .lam ty b) (m : Nat) : plPeel L fe eg sn i pe hh na (m + 1) t σ = .ok (none, σ) := by
  unfold plPeel
  rw [ConLecheX86.Prove.F7.RM.bind_ok (pb_peelLams_none hv hn m)]
  rfl

end PeelModel

/-! ## The model's body: the string-literal test, `reduce_proj`, the head of the body -/

section BodyModel

variable {L : Lim2} {fe : EnvV} {eg : Bool} {sn : Handle} {i : Nat} {pe : Handle} {hh na : Nat}

/-- The store reads of the model: a read that finds its value leaves the state; one that does not stops. -/
theorem pb_readS_run {α : Type} {σ : RState} {f : Store → Option α} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp [Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem pb_readS_none {α : Type} {σ : RState} {f : Store → Option α} (h : f σ.store = none) :
    Red.readS f σ = .error .exhausted := by
  simp [Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe,
    MonadExceptOf.throw, StateT.lift, Except.bind, Except.pure, Pure.pure]

theorem pb_findProj_run {σ : RState} :
    Red.findProj fe sn i σ = .ok (fe.findProjV σ.store sn i, σ) := by
  simp [Red.findProj, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem pb_appFn_run {σ : RState} {e h : Nat} (hfn : Red.appFnS σ.store e = some h) :
    Red.appFn e σ = .ok (h, σ) :=
  pb_readS_run (f := fun st => Red.appFnS st e) hfn

theorem pb_appFn_none {σ : RState} {e : Nat} (hfn : Red.appFnS σ.store e = none) :
    Red.appFn e σ = .error .exhausted :=
  pb_readS_none (f := fun st => Red.appFnS st e) hfn

theorem pb_view_none {σ : RState} {h : Nat} (hv : σ.store.viewE? h = none) :
    Red.view h σ = .error .exhausted :=
  pb_readS_none (f := fun st => st.viewE? h) hv

/-- `reduceProjCoreH` at a body that is no literal over bytes: from the lookup of the projection on. -/
theorem pb_rp_other {b : Handle} {σ : RState} {v : NodeE} (hv : σ.store.viewE? b = some v)
    (hns : ∀ sh, v ≠ .strLit sh) :
    reduceProjCoreHF2 fe sn i b σ = (do
      match ← Red.findProj fe sn i with
      | some entry =>
        match ← Red.view (← Red.appFn b) with
        | .const kk us => do
          let args ← Red.appArgs b
          let nus ← Red.lsLen us
          if kk == entry.ctor ∧ i < entry.numFields ∧
              args.length = entry.numParams + entry.numFields ∧ nus = entry.levelParams.length then do
            let arg ← match args[entry.numParams + i]? with
              | some a => pure a
              | none => Red.mkEF2 (.bvar 0)
            if ← projCertH fe kk args then pure (some arg) else pure none
          else pure none
        | _ => pure none
      | none => pure none) σ := by
  unfold reduceProjCoreHF2
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.F2.Prove.F7.ProjLit.view_run hv)]
  cases v <;> first | exact absurd rfl (hns _) | rfl

/-- **`reduce_proj` fires only on an application of a constant**: when it answers a field for a body that is not
a string literal, the body's head is a constant node (every other form of the head answers `none`). -/
theorem pb_rp_head {b f : Handle} {σ σ' : RState} {v : NodeE} (hv : σ.store.viewE? b = some v)
    (hns : ∀ sh, v ≠ .strLit sh) (hr : reduceProjCoreHF2 fe sn i b σ = .ok (some f, σ')) :
    ∃ h kk us, Red.appFnS σ.store b = some h ∧ σ.store.viewE? h = some (.const kk us) := by
  rw [pb_rp_other hv hns, ConLecheX86.Prove.F7.RM.bind_ok pb_findProj_run] at hr
  cases hfp : fe.findProjV σ.store sn i with
  | none => rw [hfp] at hr; cases hr
  | some en =>
    rw [hfp] at hr
    simp only at hr
    cases hfn : Red.appFnS σ.store b with
    | none =>
      rw [ConLecheX86.Prove.F7.RM.bind_err (pb_appFn_none hfn)] at hr
      cases hr
    | some h =>
      rw [ConLecheX86.Prove.F7.RM.bind_ok (pb_appFn_run hfn)] at hr
      cases hw : σ.store.viewE? h with
      | none =>
        rw [ConLecheX86.Prove.F7.RM.bind_err (pb_view_none hw)] at hr
        cases hr
      | some w =>
        rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.F2.Prove.F7.ProjLit.view_run hw)] at hr
        cases w with
        | const kk us => exact ⟨h, kk, us, rfl, hw⟩
        | _ => cases hr

/-- A string literal: no field. -/
theorem pb_plBody_str {σ : RState} {b sh : Handle} (hv : σ.store.viewE? b = some (.strLit sh)) :
    plBody L fe eg sn i pe hh na b σ = .ok (none, σ) := by
  unfold plBody
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.F2.Prove.F7.ProjLit.view_run hv)]
  rfl

/-- `reduce_proj` answers `none`: no field. -/
theorem pb_plBody_rpnone {σ σ' : RState} {b : Handle} {v : NodeE} (hv : σ.store.viewE? b = some v)
    (hns : ∀ sh, v ≠ .strLit sh) (hr : reduceProjCoreHF2 fe sn i b σ = .ok (none, σ')) :
    plBody L fe eg sn i pe hh na b σ = .ok (none, σ') := by
  unfold plBody
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.F2.Prove.F7.ProjLit.view_run hv)]
  cases v <;> first | exact absurd rfl (hns _) | (simp only; rw [ConLecheX86.Prove.F7.RM.bind_ok hr]; rfl)

/-- `reduce_proj` answers the field `f`: the rest is the head test of the body. -/
theorem pb_plBody_some {σ σ' : RState} {b f : Handle} {v : NodeE} (hv : σ.store.viewE? b = some v)
    (hns : ∀ sh, v ≠ .strLit sh) (hr : reduceProjCoreHF2 fe sn i b σ = .ok (some f, σ')) :
    plBody L fe eg sn i pe hh na b σ = plTail L fe eg sn i pe hh na b f σ' := by
  unfold plBody
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.F2.Prove.F7.ProjLit.view_run hv)]
  cases v <;> first | exact absurd rfl (hns _) | (simp only; rw [ConLecheX86.Prove.F7.RM.bind_ok hr])

/-- A node that is not an application is its own head. -/
theorem pb_appFnS_self {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : Red.appFnS st h = some h := by
  rw [Red.appFnS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

end BodyModel

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

open ConLecheX86.F2.Prove.F7.SpineWalk in
/-- The key head's loop `proj_lazy__kh_l`, with its end label, inside `codePL`. -/
theorem kh_walk_at {k : Nat} (hk : XInfixAt codePL k) :
    ∃ k', XInfixAt (headK "proj_lazy__kh_l" "proj_lazy__khead" .rdi) k' := by
  have e : codePL = (p0 ++ p0p ++ p1o ++ p1 ++ p1w ++ p1k ++ p2 ++ p3 ++ p3k ++ p3c ++ p4 ++ p4l ++ p5) ++
      (headCode "proj_lazy__kh_l" .rdi ++ (endCode "proj_lazy__khead" ++ p6.tail)) ++
      (p7 ++ p7o ++ p7f ++ p7k ++ p8 ++ p8w ++ p8x ++ p8o ++ p9 ++ p9k ++ p10 ++ p11 ++ p12 ++ p13 ++ p13l) := by
    simp only [codePL, List.append_assoc]; rfl
  rw [e] at hk
  exact ⟨_, headK_of hk.append_left.append_right⟩

/-! ## The frame, the tags, the cut facts after a call -/

omit [XHost] in
/-- The body's slot holding a word is weakened back to a region. -/
theorem pb_fr_weaken (ra : Int64) (t : MachineData) (b w : BitVec 64) : Fr ra t b (some w) ⊢ Fr ra t b none := by
  unfold Fr Slot
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))))

omit [XHost] in
/-- A give-up's memory: the caller's frame `R` out of `F`. -/
theorem pb_any_drop {F R X : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) :
    m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

omit [XHost] in
/-- The byte test `cmpb $c` taken: the node's tag is `c`. -/
theorem pb_tag8_is {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 256) (h8 : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 c) :
    tagOf (.e e) = c := by
  rw [ConLecheX86.F2.Prove.F7.ProjLit.tag8 har hv] at h8
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  have := congrArg BitVec.toNat h8
  simp only [BitVec.toNat_ofNat] at this
  lia

omit [XHost] in
/-- The byte test `cmpb $c` not taken: the node's tag is not `c`. -/
theorem pb_tag8_not {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat}
    (h8 : (BitVec.setWidth 8 (us.getD h 0#32) == BitVec.ofNat 8 c) = false) : tagOf (.e e) ≠ c := by
  rw [ConLecheX86.F2.Prove.F7.ProjLit.tag8 har hv] at h8
  intro he
  rw [he] at h8
  simp at h8

omit [XHost] in
/-- A 32-bit move of a value below `2 ^ 32`, zero-extended: the value. -/
theorem pb_zext {r : BitVec 64} {a : Nat} (hr : r.toNat = a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = a := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr]
  lia

/-- A word that stands for `a` is `a`'s word. -/
theorem pb_ofNat {r : BitVec 64} {a : Nat} (hr : r.toNat = a) : r = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← hr, Nat.mod_eq_of_lt r.isLt]

/-- The head constant in `rbp` is one of the grown store, and still a definition with that many levels. -/
theorem HdK.ext {fe : EnvV} {y y' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ σ' : RState} {hh : Nat} {s s' : MachineData} (h : HdK fe σ hh s)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe y σ) (hrep' : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe y' σ')
    (hext : σ.store.Ext σ'.store) (hbp : s'.regs.rbp = s.regs.rbp) : HdK fe σ' hh s' := by
  obtain ⟨h1, c, us, h2, cv, v, r, h3, h4⟩ := h
  refine ⟨by rw [hbp]; exact h1, c, us, ConLecheX86.Prove.F7.WhnfCore.R5Aux.viewE_ext hext h2, cv, v, r, ?_, ?_⟩
  · rw [ConLecheX86.F2.Prove.Env.findV_stable hrep.2.2.1.rep hrep'.2.2.1.rep c]; exact h3
  · unfold Store.lsLen? at h4 ⊢
    cases hv : σ.store.viewLs? us with
    | none => rw [hv] at h4; cases h4
    | some vs => rw [hv] at h4; rw [hext.viewLs? hv]; exact h4

/-- `Base` after a call that keeps `rsp`, the callee-saved registers and clears DF: the new image, state and fuel
the call left. -/
theorem pb_base_step {npl f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {t : MachineData}
    {g : G W} {s s' : MachineData} (hB : Base W K L npl f x t g s)
    (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ' : RState) (φ' : Nat)
    (hrsp : s'.regs.rsp = s.regs.rsp) (hdf : s'.df = false) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ')
    (hgeo : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x1 x') (hext : g.σ1.store.Ext σ'.store)
    (hφ : φ' ≤ g.φ1) (hpk : KPadsKept g.σ1.store σ'.store g.x1.img x'.img) :
    Base W K L npl f x t ⟨x', σ', φ'⟩ s' := by
  obtain ⟨hsp, -, hkept, hr14, hr15, hbx0, hal, hlim, hargs, hacc, -, hgeo0, hext0, hφ1, hpk0⟩ := hB
  exact ⟨by rw [hrsp]; exact hsp, hdf, Kept.intro, by rw [h14]; exact hr14, by rw [h15]; exact hr15,
    by rw [hbx]; exact hbx0, hal, hlim, hargs, hacc, hrep, ConLecheX86.F2.Prove.F7.KGeom.trans hgeo0 hgeo, Store.Ext.trans hext0 hext,
    Nat.le_trans hφ hφ1, KPadsKept.trans hext0 hext hpk0 hpk⟩

set_option maxHeartbeats 40000000 in
theorem r_peel {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G W) (hh na j tt : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.peel g hh na j tt) := by
  xenter hk
  obtain ⟨hB, hHd, h12, hnum, hsi, hdi, hjn, hlive, htie⟩ := hpre
  have hB0 := hB
  obtain ⟨hsp, hdf, hkept, hr14, hr15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ1, hpk⟩ := hB
  obtain ⟨h14t, h15t, -, -, -, -, -, -⟩ := hargs
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hr15]; exact h15t
  simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hmem ⊢
  rw [← h15] at hmem ⊢
  xrun hk
  ·
    rename_i hz
    have h0 : s.regs.rsi.toBitVec.toNat = 0 := by
      first
      | (rw [hz]; rfl)
      | (have := congrArg BitVec.toNat hz; simpa using this)
    have hjn' : j = na := by lia
    xcut (.body g hh na tt)
    · refine ⟨hB0, hHd, h12, hnum, hdi, hlive, ?_⟩
      have h0' : na - j = 0 := by lia
      rw [h0'] at htie
      exact Tie.of_eq W K L htie (by rw [pb_plPeel_zero])
    · simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · lia
  ·
    rename_i hne
    have hjn' : j < na := by
      have h0 : s.regs.rsi.toBitVec.toNat ≠ 0 := by
        intro h0
        have e0 : s.regs.rsi.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
        rw [e0] at hne; simp at hne
      lia
    xcut (.peel_l g hh na j tt)
    · exact ⟨hB0, hHd, h12, hnum, hsi, hdi, hjn', hlive, htie⟩
    · simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · lia

set_option maxHeartbeats 40000000 in
theorem r_peel_l {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G W) (hh na j tt : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.peel_l g hh na j tt) := by
  xenter hk
  obtain ⟨hB, hHd, h12, hnum, hsi, hdi, hjn, hlive, htie⟩ := hpre
  have hB0 := hB
  obtain ⟨hsp, hdf, hkept, hr14, hr15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ1, hpk⟩ := hB
  obtain ⟨h14t, h15t, -, -, -, -, -, -⟩ := hargs
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hr15]; exact h15t
  have hok := hrep.1
  have hacc1 := hacc.1.of_geom hgeo
  have hRd : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by
    rw [h15]; exact hacc1.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, hfl, h2t, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hup := Node.units_pos (Node.e v)
  have hdi' : s.regs.rdi.toBitVec.toNat < g.x1.img.us.length := by lia
  simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hmem ⊢
  rw [← h15] at hmem ⊢
  have hr12 := s.regs.r12.toBitVec.isLt
  obtain ⟨m', hm'⟩ : ∃ m', na - j = m' + 1 := ⟨na - j - 1, by lia⟩
  xrun hk
  ·
    rename_i hn6
    rw [hdi] at hn6
    have hnl : ∀ ty b, v ≠ .lam ty b := by
      refine ConLecheX86.Prove.F7.WhnfCore.notlam_of_tag ?_
      intro h6
      have h6' : BitVec.setWidth 8 (g.x1.img.us.getD tt 0#32) = 6#8 := by
        apply BitVec.eq_of_toNat_eq
        have := ConLecheX86.F2.Prove.F5.HLB.tag32u g.x1.img.us tt
        rw [htag, h6, BitVec.toNat_setWidth] at this
        rw [BitVec.toNat_ofNat]
        have hlt := (BitVec.setWidth 8 (g.x1.img.us.getD tt 0#32)).isLt
        lia
      rw [h6'] at hn6
      exact absurd hn6 (by decide)
    rw [hm'] at htie
    xcut (.none_ g)
    · exact ⟨hB0, htie none g.σ1 (pb_plPeel_none hv hnl m')⟩
    · simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · lia
  ·
    rename_i h6
    rw [hdi] at h6
    have hte : tagOf (Node.e v) = 6 := by
      have := ConLecheX86.F2.Prove.F5.HLB.tag32u g.x1.img.us tt
      rw [htag, h6] at this
      rw [← this]; rfl
    obtain ⟨ty, bd, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_of_tag hte
    have hfb : g.x1.img.us.getD (tt + 2) 0 = BitVec.ofNat 32 bd := hfl.2
    have hu3 : (Node.e (NodeE.lam ty bd)).units = 3 := rfl
    have hd2 : s.regs.rdi.toBitVec.toNat + 2 < g.x1.img.us.length := by lia
    obtain ⟨-, hlb⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_kids_live hok.wf hv
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hlb
    have hb32 := (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hbv).2.2.2.2
    have hdi1 : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = bd := by
      rw [hdi]; exact ConLecheX86.F2.Prove.F5.HLB.unit_val hfb hb32
    have hsi1 : (s.regs.rsi.toBitVec - 1#64).toNat = na - (j + 1) := by
      have hl := s.regs.rsi.toBitVec.isLt
      rw [BitVec.toNat_sub, hsi]
      rw [hsi] at hl
      simp only [BitVec.toNat_ofNat]
      lia
    have htie1 : Tie W K L f x (plPeel L x.fe x.e x.a.sn x.a.i x.a.pe hh na m' bd) g.σ1 := by
      rw [hm'] at htie
      exact Tie.of_eq W K L htie (pb_plPeel_lam hv m')
    xrun hk
    ·
      rename_i hne
      have hj1 : j + 1 < na := by
        have h1 : s.regs.rsi.toBitVec.toNat ≠ 1 := by
          intro h1
          have e1 : s.regs.rsi.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
          rw [e1] at hne; simp at hne
        lia
      xcut (.peel_l g hh na (j + 1) bd)
      · refine ⟨hB0, hHd, h12, hnum, hsi1, hdi1, hj1, hlb, ?_⟩
        have e1 : na - (j + 1) = m' := by lia
        rw [e1]
        exact htie1
      · simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [← h15]
        xsep hm
      · lia
    ·
      rename_i hz
      have h1 : s.regs.rsi.toBitVec.toNat = 1 := by
        first
        | (rw [hz]; rfl)
        | (rw [beq_iff_eq.mp hz]; rfl)
        | (simp only [beq_iff_eq] at hz; rw [hz]; rfl)
      have hm0 : m' = 0 := by lia
      subst hm0
      xcut (.body g hh na bd)
      · refine ⟨hB0, hHd, h12, hnum, hdi1, hlb, ?_⟩
        exact Tie.of_eq W K L htie1 (by rw [pb_plPeel_zero])
      · simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [← h15]
        xsep hm
      · lia

set_option maxHeartbeats 40000000 in
theorem r_body {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    {nr : Nat} (hnr : nr + 128 ≤ cStackSlack)
    (hRP : (ConLecheX86.F2.Prove.F7.WhnfCore.rpC W K nr f).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (hSL : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (g : G W) (hh na b : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.body g hh na b) := by
  xenter hk
  obtain ⟨hB, hHd, h12, hnum, hdi, hlive, htie⟩ := hpre
  have hB0 := hB
  obtain ⟨hsp, hdf, hkept, hr14, hr15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ1, hpk⟩ := hB
  have hargs0 := hargs
  obtain ⟨h14t, h15t, hregs, hrep0, hφf, hφt, hlolim, hneed⟩ := hargs
  obtain ⟨hpe, hsn, hi, hd, hsnd, hpel, -⟩ := hregs
  have hacc0 := hacc
  obtain ⟨haccK, -, harea⟩ := hacc
  replace harea : StackArea x.lo t.regs.rsp.toBitVec := harea
  replace hneed : x.lo.toNat + npl ≤ t.regs.rsp.toBitVec.toNat := hneed
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hr14]; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hr15]; exact h15t
  have hok := hrep.1
  have hacc1 := haccK.of_geom hgeo
  have hRd : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by
    rw [h15]; exact hacc1.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, hfl, h2b, hend, hb32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hup := Node.units_pos (Node.e v)
  have hdi' : s.regs.rdi.toBitVec.toNat < g.x1.img.us.length := by lia
  have hsl : cStackSlack = 331776 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hsr := s.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  obtain ⟨hfrR, hfrW⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by lia)
  have e72 : t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e72] at hfrR hfrW
  simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hmem ⊢
  rw [← h15] at hmem ⊢
  xrun hk
  ·
    rename_i h10
    rw [hdi] at h10
    have ht := pb_tag8_is hok.arena hv (by decide) h10
    obtain ⟨sh, rfl⟩ : ∃ sh, v = .strLit sh := by
      cases v <;> simp [tagOf] at ht <;> exact ⟨_, rfl⟩
    xcut (.none_ g)
    · exact ⟨hB0, htie none g.σ1 (pb_plBody_str hv)⟩
    · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15]
      xsep hm
  ·
    rename_i hn10
    rw [hdi] at hn10
    have ht10 := pb_tag8_not hok.arena hv hn10
    have hns : ∀ sh, v ≠ .strLit sh := by
      rintro sh rfl; exact ht10 rfl
    have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 80) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    refine ConLecheX86.F2.Prove.F7.wpS_callK (ConLecheX86.F2.Prove.F7.KView.withEnv W) (by xtgt) hRP
      (⟨x.S, x.B, x.fe, g.x1, g.σ1, g.φ1, x.e, x.lo, x.lim, ⟨x.a.sn, x.a.i, b, x.a.d⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.RP) ?_ h14 h15
      ⟨hsn, hi, ?_, hd, ConLecheX86.Link.isSome_decodeN_ext hext hsnd, hlive⟩ hrep
      (Nat.le_trans hφ1 hφf) (Nat.le_trans hφ1 hφt) hlolim ?_ hacc1 trivial hareaC halC hdf ?_ ?_
      (F := Fr ra t s.regs.rsp.toBitVec (some s.regs.rdi.toBitVec) ∗ R)
    · simp only [ConLecheX86.F2.Prove.F7.KAt, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15]
      xent
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = b
      exact pb_zext hdi hb32
    · show x.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat
      lia
    ·
      intro s' w σ' x' φ' hres hrax hrep' hgeom' hext' hφ' hpk'
      have hok' := hrep'.1
      have hacc2 := hacc1.of_geom hgeom'
      have hlen' : x'.img.us.length = g.x1.img.us.length := hgeom'.1.1
      have hRd' : RdOK s.regs.r15.toBitVec (4 * x'.img.us.length) := by
        rw [h15]; exact hacc2.1.2.1
      have hdi2 : s.regs.rdi.toBitVec.toNat < x'.img.us.length := by lia
      have hlive' : LiveE σ'.store b := ConLecheX86.Prove.F7.LiveE.ext hext' hlive
      have hv' : σ'.store.viewE? b = some v := ConLecheX86.Prove.F7.WhnfCore.R5Aux.viewE_ext hext' hv
      have hnum' : Red.numArgsS σ'.store x.a.pe 0 = some na :=
        ConLecheX86.Prove.F7.WhnfCore.R5Aux.numArgsS_ext hext' x.a.pe 0 na hnum
      simp only [ConLecheX86.F2.Prove.F7.KAt, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15]
      xrun hk stops ["proj_lazy__kh_l"]
      ·
        rename_i _ hz
        have hw : w = none := by
          cases w with
          | none => rfl
          | some h =>
            exfalso
            obtain ⟨hrh, hlh⟩ := hrax
            have hrh' : s'.regs.rax.toBitVec.toNat = h := hrh
            obtain ⟨hv0, hv0'⟩ := Option.isSome_iff_exists.mp hlh
            have h2 := (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok' hv0').2.2.1
            have : s'.regs.rax.toBitVec.toNat = 0 := by rw [hz]; rfl
            lia
        subst hw
        xcut (.none_ ⟨x', σ', φ'⟩)
        · exact ⟨pb_base_step W K L hB0 x' σ' φ' rfl rfl rfl rfl rfl hrep' hgeom' hext' hφ' hpk',
            htie none σ' (pb_plBody_rpnone hv hns hres)⟩
        · simp only [Mem]
          refine Satisfies.mono (sepConj_mono_left (pb_fr_weaken ra t _ s.regs.rdi.toBitVec)) ?_
          simp only [Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← h15]
          xsep hm
      ·
        rename_i _ hnz hn5
        obtain ⟨f', rfl⟩ : ∃ f', w = some f' := by
          cases w with
          | none =>
            exfalso
            have h0 : s'.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hrax
            rw [h0] at hnz; simp at hnz
          | some h => exact ⟨h, rfl⟩
        obtain ⟨hrf, hlf⟩ := hrax
        have hrf' : s'.regs.rax.toBitVec.toNat = f' := hrf
        have hf32 : f' < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok'.wf2 hlf
        have hr13 : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = f' := pb_zext hrf' hf32
        rw [hdi] at hn5
        have ht5 := pb_tag8_not hok'.arena hv' hn5
        have hna : ∀ f a, v ≠ .app f a := by rintro f a rfl; exact ht5 rfl
        obtain ⟨h0, kk, us, hfn0, hc0⟩ := pb_rp_head hv hns hres
        have hfnb : Red.appFnS g.σ1.store b = some b := pb_appFnS_self hv hna
        have hh0 : h0 = b := by rw [hfnb] at hfn0; exact (Option.some.inj hfn0).symm
        subst hh0
        xcut (.khead ⟨x', σ', φ'⟩ hh na h0 f' h0)
        · exact ⟨pb_base_step W K L hB0 x' σ' φ' rfl rfl rfl rfl rfl hrep' hgeom' hext' hφ' hpk', hHd.ext W hrep hrep' hext' rfl, h12, hr13, hdi,
            pb_appFnS_self hv' hna, ⟨kk, us, ConLecheX86.Prove.F7.WhnfCore.R5Aux.viewE_ext hext' hc0⟩, hlf,
            ConLecheX86.Prove.F7.LiveE.ext hext' hlive, hnum',
            fun r σ'' h2 => htie r σ'' ((pb_plBody_some hv hns hres).trans h2)⟩
        · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← h15, ← pb_ofNat hdi]
          xsep hm
      ·
        rename_i _ hnz h5
        obtain ⟨f', rfl⟩ : ∃ f', w = some f' := by
          cases w with
          | none =>
            exfalso
            have h0 : s'.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hrax
            rw [h0] at hnz; simp at hnz
          | some h => exact ⟨h, rfl⟩
        obtain ⟨hrf, hlf⟩ := hrax
        have hrf' : s'.regs.rax.toBitVec.toNat = f' := hrf
        have hf32 : f' < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok'.wf2 hlf
        have hr13 : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = f' := pb_zext hrf' hf32
        obtain ⟨h0, kk, us, hfn0, hc0⟩ := pb_rp_head hv hns hres
        have hfn0' : Red.appFnS σ'.store b = some h0 :=
          ConLecheX86.Prove.F7.WhnfCore.R5Aux.appFnS_ext hext' b h0 hfn0
        have hc0' := ConLecheX86.Prove.F7.WhnfCore.R5Aux.viewE_ext hext' hc0
        rw [hdi] at h5
        obtain ⟨htagb, -, -, -, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok' hv'
        obtain ⟨fb, ab, rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagb h5
        obtain ⟨kw, hkw⟩ := kh_walk_at hk
        refine ConLecheX86.F2.Prove.F7.SpineWalk.head_knot (ConLecheX86.F2.Prove.F7.KView.withEnv W) hkw (Or.inr rfl)
          x x' σ' φ' emp (Fr ra t s.regs.rsp.toBitVec (some s.regs.rdi.toBitVec) ∗ R) _ b _ _ ?_ h15 hdi
          ⟨fb, ab, hv'⟩ hrep' hacc2 ?_
        · simp only [ConLecheX86.F2.Prove.F7.KAt, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← h15]
          xent
        · intro fl vh h' vh' hfn' hvh hnah hvhN
          have hh' : h' = h0 := by rw [hfn0'] at hfn'; exact (Option.some.inj hfn').symm
          subst hh'
          xcut (.khead ⟨x', σ', φ'⟩ hh na b f' h')
          · exact ⟨pb_base_step W K L hB0 x' σ' φ' rfl rfl rfl rfl rfl hrep' hgeom' hext' hφ' hpk', hHd.ext W hrep hrep' hext' rfl, h12, hr13,
              hvhN, hfn', ⟨kk, us, hc0'⟩, hlf, ConLecheX86.Prove.F7.LiveE.ext hext' hlive, hnum',
              fun r σ'' h2 => htie r σ'' ((pb_plBody_some hv hns hres).trans h2)⟩
          · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
            rw [← h15, ← pb_ofNat hdi]
            simp only [ConLecheX86.F2.Prove.F7.KAt, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hm
            try rw [← h15] at hm
            xsep hm
    ·
      intro ra' a' s'' hg hm'
      exact Runs.done (Or.inl (rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg hr14 hr15 hkept
        (pb_any_drop hm' (by rw [sepConj_comm]; exact entails_refl _))))

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
