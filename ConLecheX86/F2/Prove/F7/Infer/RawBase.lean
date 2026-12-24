import ConLecheX86.F2.Prove.F7.Infer.RawCuts
import ConLecheX86.F2.Prove.Head.RawF
import ConLecheX86.F2.Prove.F7.Infer.RawHit
import ConLecheX86.F2.Prove.F7.Infer.AppBuf
import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.F7.Infer.ConstB
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Head.KForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F5c (LvOK)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.F2.Prove.F7.InstLr (LrA lrH instLrK lrSig lrH_inv)
open ConLecheX86.F2.Prove.F7.DomMatchLv (domMatchLv topF_hit)
open ConLecheX86.F2.Prove.Walk.Lr (idle)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-! ## The walk's functions -/

/-- The functions of the walk. -/
structure RawFnsOK (F : RawFns) : Prop where
  lr : F.lr = lrH
  mt : F.mt = rawMtH

/-! ## The constant at the head stays known -/

/-- The table's constant of a name is found at every later state that stands for the environment. -/
theorem findH_step {st st' : Store} {fe : EnvV} {img img' : StoreImg2} {e e' : ConLecheX86.Prove.Env.EnvImg} (hr : EnvRep st fe img e)
    (hr' : EnvRep st' fe img' e') {n : Handle} {w : NodeN} {c : CInfoH} (hn : st.node? n = some (.n w)) (hf : fe.base.findH st n = some c) :
    fe.base.findH st' n = some c := by
  unfold EnvT.findH at hf ⊢
  split at hf
  · rename_i k hk
    have hnc := hr.name n w k c hn hk hf
    have hd := hr'.own_decl k c hf
    rw [hnc] at hd
    rw [hd]; exact hf
  · cases hf

/-- Whether the levels are the own names is the same in a larger store. -/
theorem ownLevels_ext {st st' : Store} (hx : st.Ext st') : ∀ (us ns : List Handle), (∀ u ∈ us, (st.decodeL u).isSome) →
    ownLevels st' us ns = ownLevels st us ns
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | u :: us, n :: ns, h => by
    have hv : ∃ v, st.viewL? u = some v := by
      have := h u (by simp)
      rw [Store.decodeL.eq_def] at this
      cases hv : st.viewL? u with
      | none => simp [hv] at this
      | some v => exact ⟨v, rfl⟩
    obtain ⟨v, hv⟩ := hv
    unfold ownLevels
    rw [hx.viewL? hv, hv, ownLevels_ext hx us ns (fun w hw => h w (by simp [hw]))]

/-- The two readings of 'own names'. -/
theorem ownLevels_idle {st : Store} : ∀ (us ns : List Handle), us.length = ns.length → ownLevels st us ns = idle ns us st
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | u :: us, n :: ns, h => by
    have ih := ownLevels_idle (st := st) us ns (by simpa using h)
    unfold ownLevels
    rw [ih]
    unfold idle
    simp only [List.zip_cons_cons, List.all_cons]
    cases st.viewL? u with
    | none => simp
    | some l =>
      cases l with
      | param m => by_cases h : m = n <;> simp [h]
      | _ => simp

/-- The levels of a live constant decode. -/
theorem levels_dec {st : Store} (hwf : st.WF) {hd nm us : Handle} {usL : List Handle} (hv : st.viewE? hd = some (.const nm us))
    (hl : st.viewLs? us = some usL) : ∀ u ∈ usL, (st.decodeL u).isSome := by
  obtain ⟨-, kvs⟩ := ConLecheX86.Prove.F5c.lp_kids_const hwf hv
  obtain ⟨hs, h1, h2⟩ := ConLecheX86.Prove.F5c.lp_ls_kids kvs
  rw [hl] at h1
  cases h1
  exact h2

theorem HdOK.step {fe : EnvV} {σ σ' : RState} {hd : Handle} (h : HdOK fe σ hd) {img img' : StoreImg2} {e e' : ConLecheX86.Prove.Env.EnvImg}
    (hr : EnvRep σ.store fe img e) (hr' : EnvRep σ'.store fe img' e') (hok : StoreImgOK2 σ.store img) (hx : σ.store.Ext σ'.store) : HdOK fe σ' hd := by
  obtain ⟨nm, us, usL, c, hv, hl, hf, h1, h2, h3⟩ := h
  obtain ⟨-, -, ⟨w, hn⟩, -⟩ := ConstB.cb_kids hok hv
  exact ⟨nm, us, usL, c, hx.viewE? hv, hx.viewLs? hl, findH_step hr hr' hn hf, h1, h2,
    (ownLevels_ext hx usL c.cv.lps (levels_dec hok.wf hv hl)).trans h3⟩

/-- The range of an arrow's parts. -/
theorem pi_range {st : Store} (hwf : st.WF) {h dom body : Handle} (hv : st.viewE? h = some (.forallE dom body)) {m : Nat} (hm : st.lbr h ≤ m) (hsat : m < satLbr) :
    st.lbr dom ≤ m ∧ st.lbr body ≤ m + 1 := by
  have h1 : st.lbr h = max (st.lbr dom) (lbrPred (st.lbr body)) := congrArg Hdr.lbr (ConLecheX86.Link.hdrD_of_viewE hwf hv)
  unfold lbrPred at h1
  split at h1 <;> omega

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (F : RawFns)

/-- **What holds between two arrows, after a call**: the state grew, the registers are the same. -/
theorem RawRegs.step {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {g : G W} {hd : Handle} {s : MachineData}
    (hR : RawRegs W n y t g hd s) {σ' : RState} {x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φ' : Nat}
    (hr' : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x' σ') (hg' : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x')
    (hx' : g.σ.store.Ext σ'.store) (hφ' : φ' ≤ y.φ) (hp' : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ'.store g.x.img x'.img)
    {q : MachineData} (e1 : q.regs.rbp = s.regs.rbp) (e2 : q.regs.rsp = s.regs.rsp) (e3 : q.df = false) (e4 : Kept t q) (e5 : q.regs.r14 = s.regs.r14)
    (e6 : q.regs.r15 = s.regs.r15) (e7 : q.regs.r12 = s.regs.r12) (e8 : q.regs.r13 = s.regs.r13) (e9 : q.regs.rbx = s.regs.rbx) :
    RawRegs W n y t ⟨g.args, g.nd, σ', x', φ'⟩ hd q := by
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, hE, hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, he, hH, hb, ha0, hrg⟩ := hR
  have hok := hrep.1
  refine ⟨⟨by rw [e1, e2]; exact hbp, by rw [e2]; exact hsp, e3, e4, by rw [e5]; exact h14, by rw [e6]; exact h15,
      by rw [e7]; exact h12, hE, hnd16, hnd, by rw [e2]; exact hlim, by rw [e8]; exact hik, by rw [e9]; exact hlty.ext hx',
      hlargs.ext hx', hr', hgeo.trans hg', hext.trans hx', hφ',
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hx' hext_pk hp', hacc.of_geom hg'⟩, hf, he,
    hH.step hrep.2.2.1.1 hr'.2.2.1.1 hok hx', hb, fun a ha => ?_, ?_⟩
  · obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (dec_of_live hok.wf (hlargs.2 a ha))
    exact (ConLecheX86.F2.Prove.Walk.lbrCut_ext hx' hE 0).trans (ha0 a ha)
  · obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (dec_of_live hok.wf hlty)
    obtain ⟨ent, hent⟩ := ConLecheX86.F2.Prove.Walk.nodes_of_decodeE hE
    show σ'.store.lbr q.regs.rbx.toBitVec.toNat ≤ q.regs.r13.toBitVec.toNat
    rw [e9, e8, ConLecheX86.F2.Prove.Walk.lbr_ext hx' hent]; exact hrg

/-! ## `inst_lr` on a piece -/

theorem xcells_lr (hd e : Handle) (top : BitVec 64) (vs : List Handle) :
    LrA.xcells ⟨hd, e, top, vs.map (BitVec.ofNat 32)⟩ = RR.cells ⟨e, top, vs⟩ := by
  delta LrA.xcells RR.cells
  dsimp only
  simp only [List.length_map, words32_heap]

theorem lr_args (hd e : Handle) (top : BitVec 64) {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    LrA.args ⟨hd, e, top, vs.map (BitVec.ofNat 32)⟩ = vs.toArray := by
  delta LrA.args
  dsimp only
  rw [map_toNat_ofNat32 h32]

theorem lr_side {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {g : G W} {hd : Handle} {s : MachineData}
    (hR : RawRegs W n y t g hd s) {e : Handle} (hle : LiveE g.σ.store e) (hlb : g.σ.store.lbr e ≤ s.regs.r13.toBitVec.toNat) :
    (4 * ((accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat ∧
      LiveE g.σ.store e ∧ ∀ v ∈ (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32),
        LiveE g.σ.store v.toNat ∧ lbrCut g.σ.store v.toNat 0 = true) ∧
      LrA.fits y.fe g.σ ⟨hd, e, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32)⟩ := by
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk,
    hacc⟩, hf, he, hH, hb, ha0, hrg⟩ := hR
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hln := accOf_length (Nat.zero_le _) hik
  refine ⟨⟨?_, hle, fun v hv => ?_⟩, ?_⟩
  · rw [List.length_map, hln]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    have h32 : (BitVec.ofNat 32 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hlargs.lt32 a (accOf_mem ha))
    rw [h32]
    exact ⟨hlargs.acc a ha, ha0 a (List.mem_of_mem_take ha)⟩
  · obtain ⟨nm, us, usL, c, hv, hl, hf, h1, h2, h3⟩ := hH
    refine ⟨nm, us, usL, c, hv, hl, hf, h1, fun h0 => ?_⟩
    show 0 < ((accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32)).length
    rw [List.length_map, hln]
    rcases Nat.eq_zero_or_pos (s.regs.r13.toBitVec.toNat) with h | h
    · rw [h] at hlb
      have : lbrCut g.σ.store e 0 = true := by
        simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by have : satLbr = 65535 := rfl; omega, by omega⟩
      exact absurd (h0.symm.trans this) (by decide)
    · exact h

/-- `inst_lr`'s contract in the form of `wpS_callQ`. -/
noncomputable def instLrQ (V : KView) : Contract (KArgs V LrA) :=
  ConLecheX86.F2.Prove.Head.rmCQ V lrSig (fun fe σ _ x => x.fits fe σ) (fun _ _ _ _ _ _ _ _ => True) (fun x fe _ => lrH fe x.L x.t x.args) fuelTop

theorem instLrQ_of {V : KView} {entry : Int64} (h : (instLrK V).Meets 0 entry) : (instLrQ V).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro a t m R hargs hacc _
  refine ⟨a, emp, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact entails_refl _
  · intro s
    rw [sepConj_emp]
    refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' => Entails.sepExists_elim fun φ' => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' ?_)))
    exact Entails.pure_left fun h => Entails.pure_right ⟨h, trivial⟩ (entails_refl _)

/-! ## The arrow's step -/

/-- The comparisons of the knot say yes to a term against itself, at every level at which an inference returned. -/
def SelfOK (n : Nat) : Prop := ∀ (fe : EnvV) (e : Bool) (d : Nat) (a ta : Handle) (σ σ₁ : RState), (K fe n e).infer d a σ = .ok (ta, σ₁) →
  (∀ x σ, (K fe n e).defeq d x x σ = .ok (true, σ)) ∧ ∀ x σ, (K fe n e).defeqE d x x σ = .ok (true, σ)

theorem selfOK_theKnot (L : Lim2) (mkB : EnvV → Bodies) (n : Nat) : SelfOK (ConLecheX86.F2.Prove.F7.theKnot L mkB) n := by
  intro fe e d a ta σ σ₁ h
  obtain ⟨m, rfl⟩ := knot_level_of_infer (L := L) (B := mkB fe) (e := e) h
  exact ⟨knot_defeq_self L fe (mkB fe) m e d, knot_defeqE_self L fe (mkB fe) m e d⟩

variable {L W K F}

/-- The match at a constant that is known. -/
theorem mt_eq (hF : RawFnsOK F) {fe : EnvV} {σ : RState} {hd nm us : Handle} {usL : List Handle} {c : CInfoH} (hv : σ.store.viewE? hd = some (.const nm us))
    (hl : σ.store.viewLs? us = some usL) (hf : fe.base.findH σ.store nm = some c) (dom : Handle) (acc : Array Handle) (ta : Handle) :
    F.mt fe hd dom acc ta σ = .ok (rawMatch σ.store c.cv.lps usL dom acc ta, σ) := by
  rw [hF.mt]; simp only [rawMtH, hv, hl, hf]

/-- **`inst_lr` of a domain that matches** gives the argument's type itself, the state as it was. -/
theorem lr_hit (hF : RawFnsOK F) {fe : EnvV} {σ σ' : RState} (hwf : σ.store.WF2) {hd nm us : Handle} {usL : List Handle} {c : CInfoH}
    (hv : σ.store.viewE? hd = some (.const nm us)) (hl : σ.store.viewLs? us = some usL) (hf : fe.base.findH σ.store nm = some c)
    (h1 : usL.length = c.cv.lps.length) (h2 : 1 ≤ usL.length) (h3 : ownLevels σ.store usL c.cv.lps = false) (hov : fe.ovl = [])
    {dom ta r : Handle} {acc : Array Handle} (hsz : acc.size ≤ 65534) (h0 : lbrCut σ.store dom 0 = false → 0 < acc.size)
    (hrg : lbrCut σ.store dom 0 = false → lbrCut σ.store dom acc.size = true)
    (hm : domMatchLv σ.store c.cv.lps usL acc acc.size acc.size dom 0 ta = true) (h : F.lr fe hd dom acc σ = .ok (r, σ')) : r = ta ∧ σ' = σ := by
  rw [hF.lr] at h
  obtain ⟨n', us', usL', c', st', e1, e2, e3, -, e4, rfl⟩ := lrH_inv h
  rw [hv] at e1; cases e1
  rw [hl] at e2; cases e2
  rw [hf] at e3; cases e3
  have hph : decide (fe.ovl.length ≠ 0) = false := by simp [hov]
  rw [hph] at e4
  have hlv : LvOK c.cv.lps usL σ.store = true := by
    unfold LvOK
    rw [List.all_eq_true]
    exact fun u hu => levels_dec hwf.toWF hv hl u (List.mem_of_mem_take hu)
  obtain ⟨rfl, hst⟩ := topF_hit hwf hlv hsz (by intro h; rw [h] at h1; have h4 : usL.length = 0 := h1; omega) ((ownLevels_idle usL c.cv.lps h1).symm.trans h3) h0 hrg hm e4
  exact ⟨rfl, by rw [hst]⟩

/-- **The step where the match says yes.** -/
theorem spR_hit {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {hd ty dom body a ta : Handle} {acc : Array Handle} {rest : List Handle} {σ σ₁ : RState}
    (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH true (keptTypeH false) dom a σ = .ok (false, σ))
    (h1 : (K y.fe n y.e).infer y.a.d a σ = .ok (ta, σ₁)) (hm : F.mt y.fe hd dom acc ta σ₁ = .ok (true, σ₁)) :
    spR L W K F n y hd ty acc (a :: rest) σ = spR L W K F n y hd body (acc.push a) rest σ₁ :=
  spineR_pi_hit _ _ _ _ _ _ _ _ _ hv hc h1 hm

/-- **The step where the domain is built and compared**: at a match that says no, and at a domain, no variable and not closed without level names, whatever it says. -/
theorem spR_built (hF : RawFnsOK F) {n : Nat} (hself : SelfOK K n) {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {hd ty dom body a ta dom' : Handle}
    {acc : Array Handle} {rest : List Handle} {σ σ₁ σ₂ σ₃ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body))
    (hc : caseH true (keptTypeH false) dom a σ = .ok (false, σ)) (h1 : (K y.fe n y.e).infer y.a.d a σ = .ok (ta, σ₁)) (hwf : σ₁.store.WF2)
    (hH : HdOK y.fe σ₁ hd) (hov : y.fe.ovl = []) (hsz : acc.size ≤ 65534) (h0 : lbrCut σ₁.store dom 0 = false → 0 < acc.size)
    (hrg : lbrCut σ₁.store dom 0 = false → lbrCut σ₁.store dom acc.size = true)
    (hnot : F.mt y.fe hd dom acc ta σ₁ = .ok (false, σ₁) ∨ ((∀ c, σ₁.store.viewE? dom ≠ some (.bvar c)) ∧ ¬ (σ₁.store.hasLP dom = false ∧ σ₁.store.lbr dom = 0)))
    (h2 : F.lr y.fe hd dom acc σ₁ = .ok (dom', σ₂)) (h3 : defeqArgH (K y.fe n y.e) y.fe y.a.d a ta dom' σ₂ = .ok (true, σ₃)) :
    spR L W K F n y hd ty acc (a :: rest) σ = spR L W K F n y hd body (acc.push a) rest σ₃ := by
  obtain ⟨nm, us, usL, c, e1, e2, e3, e4, e5, e6⟩ := hH
  have hmt := mt_eq hF e1 e2 e3 dom acc ta
  cases hb : rawMatch σ₁.store c.cv.lps usL dom acc ta with
  | false => rw [hb] at hmt; exact spineR_pi_miss _ _ _ _ _ _ _ _ _ hv hc h1 hmt h2 h3
  | true =>
    rw [hb] at hmt
    rcases hnot with hn | ⟨hnb, hncl⟩
    · rw [hmt] at hn; cases hn
    have hm : domMatchLv σ₁.store c.cv.lps usL acc acc.size acc.size dom 0 ta = true := by
      unfold rawMatch at hb
      split at hb
      · rename_i i hi; exact absurd hi (hnb i)
      · rwa [ite_eq_right hncl] at hb
    obtain ⟨rfl, rfl⟩ := lr_hit hF hwf e1 e2 e3 e4 e5 e6 hov hsz h0 hrg hm h2
    obtain ⟨hs1, hs2⟩ := hself _ _ _ _ _ _ _ h1
    obtain ⟨-, rfl⟩ := defeqArgH_self hs1 hs2 h3
    exact spineR_pi_hit _ _ _ _ _ _ _ _ _ hv hc h1 hmt

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
