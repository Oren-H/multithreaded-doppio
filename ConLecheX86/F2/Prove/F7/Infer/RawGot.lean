import ConLecheX86.F2.Prove.F7.Infer.RawBase
import ConLecheX86.F2.Prove.F7.Infer.RawLv
import ConLecheX86.F2.Prove.F7.Infer.AppSl
import ConLecheX86.F2.Prove.F5c.ILPTopCuts
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.KArm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecOK)
open ConLecheX86.F2.Prove.F7.DomMatchLv (domMatchLv)
open ConLecheX86.F2.Prove.Env (EnvRep nw)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- The range of a variable: not 0, and under a bound below the saturation the variable is under it. -/
theorem lbrSucc_facts (c m : Nat) : lbrSucc c ≠ 0 ∧ (lbrSucc c ≤ m → m < satLbr → c < m) := by
  unfold lbrSucc satLbr
  omega

/-- The record behind the name's link. -/
theorem rec_of_link {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} (hr : EnvRep st fe img e) {n : Handle} {w : NodeN} {c : CInfoH}
    (hn : st.node? n = some (.n w)) (hf : fe.base.findH st n = some c) : CRecOK e.ews e.et (nw img.us n) c := by
  unfold EnvT.findH at hf
  obtain ⟨-, h1⟩ := hr.word n w hn
  split at hf
  · rename_i k hk
    exact hr.crec k c _ hf (h1 k hk)
  · cases hf

theorem xcells_lv (hd e t us : Handle) (top kb : BitVec 64) (vs : List Handle) :
    LvK.xcells ⟨hd, e, t, top, vs.map (BitVec.ofNat 32), kb, us⟩ = RR.cells ⟨e, top, vs⟩ := by
  delta LvK.xcells RR.cells
  dsimp only
  simp only [List.length_map, words32_heap]

theorem lv_args (hd e t us : Handle) (top kb : BitVec 64) {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    LvK.args ⟨hd, e, t, top, vs.map (BitVec.ofNat 32), kb, us⟩ = vs.toArray := by
  delta LvK.args
  dsimp only
  rw [map_toNat_ofNat32 h32]

/-- Two words from the top of the stack area. -/
theorem stack2 {lo r : BitVec 64} (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 16#64).toNat - lo.toNat) ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  have hr := r.isLt
  have h1 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h2 : (r - 16#64).toNat = r.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e1 : memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), h1]
  have e2 : memRegion lo ((r - 8#64).toNat - lo.toNat) = memRegion (r - 16#64) 8 ∗ memRegion lo ((r - 16#64).toNat - lo.toNat) := by
    rw [memRegion_split_below (r := r - 8#64) (n := 8) (by omega), h1, h2, show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
      show r.toNat - 8 - 8 = r.toNat - 16 by omega]
  rw [e1, e2]
  ac_rfl

section

variable [XHost] {L : Lim2} {W : KView} {K : EnvV → Nat → Bool → KnotH} {F : RawFns} {Bd : RM Handle} {n : Nat}
  {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {g : G W} {hd ty dom body dom' ta : Handle} {i : Nat} {σ₀ σ₁ σ₂ σ₃ : RState}

/-- A closed domain without level names: the match is the comparison of the nodes. -/
theorem rawMatch_closed {st : Store} {ks us : List Handle} {acc : Array Handle} {v : NodeE} (hv : st.viewE? dom = some v) (hnb : ∀ c, v ≠ .bvar c)
    (h1 : st.hasLP dom = false) (h2 : st.lbr dom = 0) : rawMatch st ks us dom acc ta = domMatchSl st dom acc ta := by
  unfold rawMatch
  rw [hv]
  cases v with
  | bvar c => exact absurd rfl (hnb c)
  | _ => simp only [h1, h2, and_self, ↓reduceIte]

/-- The step where the match says yes. -/
theorem gotStep_hit (hM : AtWalk L W K F Bd n y g hd ty i σ₀) (hi : i < g.args.length) (hv : σ₀.store.viewE? ty = some (.forallE dom body))
    (hc : caseH true (keptTypeH false) dom (g.args.getD i 0) σ₀ = .ok (false, σ₀)) (h1 : (K y.fe n y.e).infer y.a.d (g.args.getD i 0) σ₀ = .ok (ta, σ₁))
    (hm : F.mt y.fe hd dom (pend W g i) ta σ₁ = .ok (true, σ₁)) : AtWalk L W K F Bd n y g hd body (i + 1) σ₁ := by
  unfold AtWalk at hM ⊢
  rw [hM, drop_consD hi]
  refine (spR_hit hv hc h1 hm).trans ?_
  rw [accOf_pushD (Nat.zero_le _) hi]

/-- The step where the domain is built and compared. -/
theorem gotStep_built (hF : RawFnsOK F) (hself : SelfOK K n) (hM : AtWalk L W K F Bd n y g hd ty i σ₀) (hi : i < g.args.length)
    (hv : σ₀.store.viewE? ty = some (.forallE dom body))
    (hc : caseH true (keptTypeH false) dom (g.args.getD i 0) σ₀ = .ok (false, σ₀)) (h1 : (K y.fe n y.e).infer y.a.d (g.args.getD i 0) σ₀ = .ok (ta, σ₁)) (hwf : σ₁.store.WF2)
    (hH : HdOK y.fe σ₁ hd) (hov : y.fe.ovl = []) (hsz : (pend W g i).size ≤ 65534) (h0 : lbrCut σ₁.store dom 0 = false → 0 < (pend W g i).size)
    (hrg : lbrCut σ₁.store dom 0 = false → lbrCut σ₁.store dom (pend W g i).size = true)
    (hnot : F.mt y.fe hd dom (pend W g i) ta σ₁ = .ok (false, σ₁) ∨ ((∀ c, σ₁.store.viewE? dom ≠ some (.bvar c)) ∧ ¬ (σ₁.store.hasLP dom = false ∧ σ₁.store.lbr dom = 0)))
    (h2 : F.lr y.fe hd dom (pend W g i) σ₁ = .ok (dom', σ₂)) (h3 : defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD i 0) ta dom' σ₂ = .ok (true, σ₃)) :
    AtWalk L W K F Bd n y g hd body (i + 1) σ₃ := by
  unfold AtWalk at hM ⊢
  rw [hM, drop_consD hi]
  refine (spR_built hF hself hv hc h1 hwf hH hov hsz h0 hrg hnot h2 h3).trans ?_
  rw [accOf_pushD (Nat.zero_le _) hi]

end

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (F : RawFns)

set_option maxHeartbeats 6000000 in
/-- `infer_body__rgot`. -/
theorem rw_got {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hF : RawFnsOK F) (hself : SelfOK K n)
    (hdm : (dmLvK W).Meets 0 (Kraken.Labels.label! "dom_match_lv"))
    (Bd : RM Handle) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) (g : G W) (ta : Handle) :
    (rcuts L W K F Bd n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) (.got g ta) := by
  xenter hk
  obtain ⟨⟨hR, hi', hlvt, dom, body, σ₀, hv0, hv2, hM, hc, hinf⟩, hax⟩ := hpre
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, he, hH, hb, ha0, hrg⟩ := id hR
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hlo16 : y.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  simp only [RawMem, KCells_eq] at hmem ⊢
  rw [← h15', ← h14']
  obtain ⟨-, hty3, -, -, hty32⟩ := live_facts hok hlty
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  have hk64 : g.args.length < 2 ^ 64 := by omega
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have h32p : ∀ a ∈ accOf g.args 0 s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => h32 a (accOf_mem ha)
  have hplen : (pend W g s.regs.r13.toBitVec.toNat).size = s.regs.r13.toBitVec.toNat := by
    rw [List.size_toArray, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi'), Nat.sub_zero]
  have hta32 : ta < 2 ^ 32 := hlvt.lt32 hok.wf
  have hpw := pi_word hok.arena hv2
  obtain ⟨hld, hlb⟩ := pi_live hok.wf hv2
  obtain ⟨-, hdom3, -, -, hd32⟩ := live_facts hok hld
  have hty1 : s.regs.rbx.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have hdomU : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = dom := zx_unit hpw.1 hd32
  have hdlen : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat + 1 < g.x.img.us.length := by rw [hdomU]; omega
  obtain ⟨vd, hvd⟩ := Option.isSome_iff_exists.1 hld
  have hsat : s.regs.r13.toBitVec.toNat < satLbr := by have : satLbr = 65535 := rfl; have := hb.2; omega
  have hrd := (pi_range hok.wf hv2 hrg hsat).1
  have hlpb := ConLecheX86.F2.Prove.F5c.ILPTop.lp_bit hok (dec_of_live hok.wf hld)
  have hRs : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → Kept t q → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 → q.regs.rbx = s.regs.rbx → RawRegs W n y t g hd q := fun q e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
    hR.step W hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ (ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _) e1 e2 e3 e4 e5 e6 e7 e8 e9
  obtain ⟨nm, us, usL, c0, e1, e2, e3, e4, e5, e6⟩ := id hH
  have hmt := fun d => mt_eq hF e1 e2 e3 d (pend W g s.regs.r13.toBitVec.toNat) ta
  have hsz : (pend W g s.regs.r13.toBitVec.toNat).size ≤ 65534 := by rw [hplen]; have := hb.2; omega
  have h01 : lbrCut g.σ.store dom 0 = false → lbrCut g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat).size = true := fun _ => by
    rw [hplen]
    simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by have : satLbr = 65535 := rfl; omega, hrd⟩
  have h00 : lbrCut g.σ.store dom 0 = false → 0 < (pend W g s.regs.r13.toBitVec.toNat).size := by
    intro h0
    rw [hplen]
    rcases Nat.eq_zero_or_pos (s.regs.r13.toBitVec.toNat) with h | h
    · rw [h] at hrd
      have : lbrCut g.σ.store dom 0 = true := by
        simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by have : satLbr = 65535 := rfl; omega, by omega⟩
      exact absurd (h0.symm.trans this) (by decide)
    · exact h
  have hyes : F.mt y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) ta g.σ = .ok (true, g.σ) →
      AtWalk L W K F Bd n y g hd body (s.regs.r13.toBitVec.toNat + 1) g.σ := fun hm => gotStep_hit hM hi' hv0 hc hinf hm
  have hno : F.mt y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) ta g.σ = .ok (false, g.σ) → ∀ (dom' : Handle) (σ₂ σ₃ : RState),
      F.lr y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) g.σ = .ok (dom', σ₂) →
      defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) ta dom' σ₂ = .ok (true, σ₃) →
      AtWalk L W K F Bd n y g hd body (s.regs.r13.toBitVec.toNat + 1) σ₃ := fun hm dom' σ₂ σ₃ h2 h3 =>
    gotStep_built hF hself hM hi' hv0 hc hinf hok.wf2 hH hb.1 hsz h00 h01 (Or.inl hm) h2 h3
  have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 ta := by
    apply BitVec.eq_of_toNat_eq; rw [hax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  xrun hk
  ·
    rename_i htag
    rw [hdomU] at htag
    obtain ⟨c, rfl⟩ := tag1_bvar hok hvd htag
    xcut (.bv g ta)
    case pre =>
      exact ⟨⟨hRs _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hlvt, dom, body, σ₀, hv0, hv2, hM, hc, hinf⟩, hax, dom, body, c, hv2, hdomU, hvd⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14', ← hax']
      xsep hm
    case meas => omega
  ·
    rename_i htag _ h9
    rw [hdomU] at htag h9
    have hnb : ∀ c, g.σ.store.viewE? dom ≠ some (.bvar c) := by
      intro c hc'; rw [hvd] at hc'; cases hc'; exact tag1_not_bvar hok hvd htag c rfl
    have hlp : g.σ.store.hasLP dom = true := by rw [hlpb] at h9; simpa using h9
    xcut (.lv g ta)
    case pre =>
      exact ⟨⟨hRs _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hlvt, dom, body, σ₀, hv0, hv2, hM, hc, hinf⟩, hax, dom, body, hv2, hdomU, hnb,
        fun h => by rw [hlp] at h; exact absurd h.1 (by decide)⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14', ← hax']
      xsep hm
    case meas => omega
  ·
    rename_i htag _ h9 h16
    rw [hdomU] at htag h9 h16
    have hnb : ∀ c, g.σ.store.viewE? dom ≠ some (.bvar c) := by
      intro c hc'; rw [hvd] at hc'; cases hc'; exact tag1_not_bvar hok hvd htag c rfl
    have hlb0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok hvd h16
    xcut (.lv g ta)
    case pre =>
      exact ⟨⟨hRs _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hlvt, dom, body, σ₀, hv0, hv2, hM, hc, hinf⟩, hax, dom, body, hv2, hdomU, hnb,
        fun h => hlb0 h.2⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14', ← hax']
      xsep hm
    case meas => omega
  ·
    rename_i htag _ h9 h16 hcmp
    rw [hdomU] at htag h9 h16
    have hlb0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hvd h16
    have hlp : g.σ.store.hasLP dom = false := by rw [h9] at hlpb; simpa using hlpb
    have hmr : F.mt y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) ta g.σ = .ok (true, g.σ) := by
      rw [hmt dom, rawMatch_closed hvd (tag1_not_bvar hok hvd htag) hlp hlb0, domSl_closed hlb0, beq_of_eq32 hpw.1 hd32 hax hta32 hcmp]
    xcut (.next g)
    case pre =>
      exact ⟨hRs _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', dom, body, hv2, hyes hmr⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega
  ·
    rename_i htag _ h9 h16 hncmp
    rw [hdomU] at htag h9 h16
    have hlb0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hvd h16
    have hlp : g.σ.store.hasLP dom = false := by rw [h9] at hlpb; simpa using hlpb
    have hmr : F.mt y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) ta g.σ = .ok (false, g.σ) := by
      rw [hmt dom, rawMatch_closed hvd (tag1_not_bvar hok hvd htag) hlp hlb0, domSl_closed hlb0, bne_of_ne32 hpw.1 hd32 hax hta32 hncmp]
    xcut (.sm g ta)
    case pre =>
      exact ⟨hRs _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hlvt, dom, body, hv2, hno hmr⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14', ← hax']
      xsep hm
    case meas => omega

set_option maxHeartbeats 3000000 in
/-- `infer_body__rbvar`. -/
theorem rw_bv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hF : RawFnsOK F) (hself : SelfOK K n)
    (Bd : RM Handle) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) (g : G W) (ta : Handle) :
    (rcuts L W K F Bd n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) (.bv g ta) := by
  xenter hk
  obtain ⟨⟨hR, hi', hlvt, dom, body, σ₀, hv0, hv2, hM, hc, hinf⟩, hax, dom1, body1, c, hv3, hdi, hvd⟩ := hpre
  rw [hv2] at hv3
  cases hv3
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, he, hH, hb, ha0, hrg⟩ := id hR
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  simp only [RawMem, KCells_eq] at hmem ⊢
  rw [← h15', ← h14']
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have hplen : (pend W g s.regs.r13.toBitVec.toNat).size = s.regs.r13.toBitVec.toNat := by
    rw [List.size_toArray, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi'), Nat.sub_zero]
  have hta32 : ta < 2 ^ 32 := hlvt.lt32 hok.wf
  have hsat : s.regs.r13.toBitVec.toNat < satLbr := by have : satLbr = 65535 := rfl; have := hb.2; omega
  have hrd := (pi_range hok.wf hv2 hrg hsat).1
  obtain ⟨hcw, hc16, hd6⟩ := bvar_facts hok hvd
  have h1 : g.σ.store.lbr dom = lbrSucc c := congrArg Hdr.lbr (ConLecheX86.Link.hdrD_of_viewE hok.wf hvd)
  have hlb0 : g.σ.store.lbr dom ≠ 0 := by rw [h1]; exact (lbrSucc_facts c 0).1
  have hlp0 : g.σ.store.hasLP dom = false := congrArg Hdr.lp (ConLecheX86.Link.hdrD_of_viewE hok.wf hvd)
  have hcl : c < s.regs.r13.toBitVec.toNat := (lbrSucc_facts c _).2 (h1 ▸ hrd) hsat
  have hj : s.regs.r13.toBitVec.toNat - 1 - c < g.args.length := by omega
  have hx32 := h32 _ (getD_mem hj)
  have hent := pend_entry (c := c) (Nat.zero_le _) (Nat.le_of_lt hi') hcl
  have hsz0 : (pend W g s.regs.r13.toBitVec.toNat).size ≠ 0 := by rw [hplen]; omega
  have hcs : c < (pend W g s.regs.r13.toBitVec.toNat).size := by rw [hplen]; omega
  have hsz : (pend W g s.regs.r13.toBitVec.toNat).size ≤ 65534 := by rw [hplen]; have := hb.2; omega
  have h01 : lbrCut g.σ.store dom 0 = false → lbrCut g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat).size = true := fun _ => by
    rw [hplen]
    simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by have : satLbr = 65535 := rfl; omega, hrd⟩
  have hea := bvar_ea s.regs.rbp.toBitVec s.regs.r13.toBitVec c (by omega)
  have hRs : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → Kept t q → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 → q.regs.rbx = s.regs.rbx → RawRegs W n y t g hd q := fun q e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
    hR.step W hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ (ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _) e1 e2 e3 e4 e5 e6 e7 e8 e9
  obtain ⟨nm, us, usL, c0, e1, e2, e3, -, -, -⟩ := id hH
  have hmt : F.mt y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) ta g.σ = .ok (g.args.getD (s.regs.r13.toBitVec.toNat - 1 - c) 0 == ta, g.σ) := by
    rw [mt_eq hF e1 e2 e3]
    congr 2
    unfold rawMatch
    rw [hvd]
    simp only [hlp0, Bool.not_false, Bool.true_and]
    exact domSl_bvar hsz0 hlb0 hvd hcs hent
  clear hrd hrg hlty hext hext_pk hgeo hrep hH e1 e2 e3 hsat
  have hd6' : s.regs.rdi.toBitVec.toNat + 6 ≤ g.x.img.us.length := by rw [hdi]; exact hd6
  have hc64 : c < 2 ^ 64 := by omega
  xstep 2
  rw [hdi, hcw]
  xstep 3
  ·
    exfalso
    rename_i hge
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64] at hge
    omega
  xstep 2
  refine X86WP.wpS_cmp (X86WP.RdM.mem (ea := s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * (s.regs.r13.toBitVec.toNat - 1 - c)))
    (hea ▸ X86WP.AddrEq.base_idx_disp)
    (X86WP.Heap.MemRd.of_words32_in (vs := g.args.map (BitVec.ofNat 32)) (off := 4 * (s.regs.r13.toBitVec.toNat - 1 - c)) (by xent)
      (by simp only [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega) (by omega) (by rw [List.length_map]; omega)) (by xacc))
    (X86WP.OpRdM.of_rm X86WP.RdM.reg32) ?_
  rw [show 4 * (s.regs.r13.toBitVec.toNat - 1 - c) / 4 = s.regs.r13.toBitVec.toNat - 1 - c by omega, argw32 hj]
  have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 ta := by
    apply BitVec.eq_of_toNat_eq; rw [hax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  xrun hk
  ·
    rename_i hcmp
    have hmr : F.mt y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) ta g.σ = .ok (true, g.σ) := by
      rw [hmt, beq_of_eq32 rfl hx32 hax hta32 hcmp]
    xcut (.next g)
    case pre =>
      exact ⟨hRs _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', dom, body, hv2, gotStep_hit hM hi' hv0 hc hinf hmr⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega
  ·
    rename_i hncmp
    have hmr : F.mt y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) ta g.σ = .ok (false, g.σ) := by
      rw [hmt, bne_of_ne32 rfl hx32 hax hta32 hncmp]
    xcut (.sm g ta)
    case pre =>
      exact ⟨hRs _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hlvt, dom, body, hv2, fun dom' σ₂ σ₃ h2 h3 =>
        gotStep_built hF hself hM hi' hv0 hc hinf hok.wf2 hR.head hR.bound.1 hsz (fun _ => Nat.pos_of_ne_zero hsz0) h01 (Or.inl hmr) h2 h3⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
