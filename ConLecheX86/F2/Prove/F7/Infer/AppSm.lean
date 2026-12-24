import ConLecheX86.F2.Prove.F7.Infer.AppPlain
import ConLecheX86.F2.Prove.F7.Infer.AppCuts
import ConLecheX86.F2.Prove.F7.Infer.AppBuf
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F7.Infer.MissHit

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

def MissStep (L : Lim2) (K : EnvV → Nat → Bool → KnotH) (n : Nat) : Prop :=
  ∀ (fe : EnvV) (e : Bool) (d : Nat) (ty dom body a ta dom' : Handle) (acc : Array Handle) (rest : List Handle)
    (σ σ₁ σ₂ σ₃ : RState), σ.store.viewE? ty = some (.forallE dom body) →
    caseH (!e) (keptTypeH e) dom a σ = .ok (false, σ) → (K fe n e).infer d a σ = .ok (ta, σ₁) →
    σ₁.store.WF2 → (∀ c, σ₁.store.viewE? dom = some (.bvar c) → domMatchSl σ₁.store dom acc ta = false) →
    instListRevHF2 dom acc 0 σ₁ = .ok (dom', σ₂) →
    defeqArgH (K fe n e) fe d a ta dom' σ₂ = .ok (true, σ₃) →
    inferSpineWHF2 (!e) (keptTypeH e) (putUMF2 L fe e .infer) (inferLamKH e fe fun d W a => inferLamWHF2 (probeU fe e .infer) (K fe n e) d W a) (K fe n e)
        fe d ty acc (a :: rest) σ =
      inferSpineWHF2 (!e) (keptTypeH e) (putUMF2 L fe e .infer) (inferLamKH e fe fun d W a => inferLamWHF2 (probeU fe e .infer) (K fe n e) d W a) (K fe n e)
        fe d body (acc.push a) rest σ₃

/-- The knot's records have the step (`spineW_pi_miss_knot`). -/
theorem missStep_theKnot (L : Lim2) (mkB : EnvV → Bodies) (n : Nat) :
    MissStep L (ConLecheX86.F2.Prove.F7.theKnot L mkB) n :=
  fun fe e d _ _ _ _ _ _ _ _ _ _ _ _ hv hc h1 hwf hbm h2 h3 =>
    spineW_pi_miss_knot _ _ _ _ L fe (mkB fe) n e d hv hc h1 hwf hbm h2 h3

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

theorem spW_miss {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} (hmiss : MissStep L K n)
    {ty dom body a ta dom' : Handle} {acc : Array Handle} {rest : List Handle} {σ σ₁ σ₂ σ₃ : RState}
    (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : NotLamCase W y dom a σ)
    (h1 : (K y.fe n y.e).infer y.a.d a σ = .ok (ta, σ₁)) (hwf : σ₁.store.WF2)
    (hbm : ∀ c, σ₁.store.viewE? dom = some (.bvar c) → domMatchSl σ₁.store dom acc ta = false)
    (h2 : instListRevHF2 dom acc 0 σ₁ = .ok (dom', σ₂))
    (h3 : defeqArgH (K y.fe n y.e) y.fe y.a.d a ta dom' σ₂ = .ok (true, σ₃)) :
    spW L W K n y ty acc (a :: rest) σ = spW L W K n y body (acc.push a) rest σ₃ :=
  hmiss y.fe y.e y.a.d _ _ _ _ _ _ _ _ _ _ _ _ hv hc h1 hwf hbm h2 h3

set_option maxHeartbeats 1500000 in
theorem r_sm {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hdarg : (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    {nr : Nat} (hnr : nr + 512 ≤ cStackSlack)
    (hrr : (instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nr).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (hmiss : MissStep L K n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE)
    (g : G W) (ta : Handle) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.sm g ta) := by
  xenter hk
  obtain ⟨⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, hi', hlvt, dom, body, σ₀,
    hv0, hv, hM, hc, hinf⟩, hbmq⟩ := hpre
  have hbm : ∀ c, g.σ.store.viewE? dom = some (.bvar c) →
      domMatchSl g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat) ta = false :=
    fun c hc => hbmq dom body c hv hc
  simp only [LoopMemT, KCells_eq] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, hty3, -, -, hty32⟩ := live_facts hok hlty
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  rw [← h15', ← h14']
  have hk64 : g.args.length < 2 ^ 64 := by omega
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have hty : s.regs.rbx.toBitVec.toNat < g.x.img.us.length := by omega
  have hty1 : s.regs.rbx.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have hpw := pi_word hok.arena hv
  obtain ⟨hld, hlb⟩ := pi_live hok.wf hv
  have hd32 := (live_facts hok hld).2.2.2.2
  have hb32 := (live_facts hok hlb).2.2.2.2
  have hta32 : ta < 2 ^ 32 := hlvt.lt32 hok.wf
  have ha32 : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := h32 _ (getD_mem hi')
  have hla : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hi'
  have h32p : ∀ a ∈ accOf g.args 0 s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => h32 a (accOf_mem ha)
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlo8 : y.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hnr; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  xrun hk
  rw [hpw.1]
  rw [arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl,
    ← xcells_rr dom _ _ 0]
  xcallK hrr with (kargs W y g.x g.σ g.φ
      (⟨dom, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64,
        (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32), 0⟩ : RangeA))
      (frame := F1)
  case hmem =>
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨⟨zx_unit rfl hd32, rfl, ?_, rfl, ?_, dec_of_live hok.wf hld,
      dec_of_live32 hok.wf hlargs.acc h32p⟩, hf.toPlainArgs.cs h32p, Or.inl rfl⟩
    · show s.regs.r13.toBitVec.toNat = _
      rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi'), Nat.sub_zero]
    · show 4 * ((accOf g.args 0 _).map (BitVec.ofNat 32)).length ≤
        (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
      rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi')]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => exact hlo8
  case hacc => exact hacc
  case hxacc =>
    show RdOK _ (4 * ((accOf g.args 0 _).map (BitVec.ofNat 32)).length)
    refine RdOK.within_wr hw2 ?_
    rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi')]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    obtain ⟨hax1, hlv1⟩ := hres1
    have hX1 : g.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hgeo.trans hgeo1
    have hΦ1 : φ1 ≤ y.φ := Nat.le_trans hφ1 hφ
    have hm1' : instListRevHF2 dom (pend W g s.regs.r13.toBitVec.toNat) 0 g.σ = .ok (v1, σ1) := by
      rw [← range_model dom (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32p]; exact hm1
    have hla1 : LiveE σ1.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hla.ext hX1
    xrun hk
    xcallK hdarg with (kargs W y x1 σ1 φ1 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, ta, v1, y.a.d⟩ : DA))
      (frame := F3)
    case hmem =>
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      refine ⟨?_, hax1, h12, ?_, hla1, hlvt.ext hX1, hlv1⟩
      · show (BitVec.ofNat 64 ta).toNat = ta
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hta32 (by decide))]
      · exact zx_unit rfl ha32
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφn
    case htop => exact Nat.le_trans hΦ1 hφt
    case hlo => exact hslack
    case hneed => exact hlo0
    case hacc => exact hacc.of_geom hgeo1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s3 b σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      have hX3 : σ1.store.Ext σ3.store := hext3
      have hX03 : g.σ.store.Ext σ3.store := hX1.trans hX3
      have hX03_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX3 hX1_pk hext3_pk
      have hG03 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x3 := hgeo1.trans hgeo3
      have hΦ3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hΦ1
      have hlty3 : LiveE σ3.store s.regs.rbx.toBitVec.toNat := hlty.ext hX03
      xrun hk
      case ht =>
        xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (end_any hm (by xent))
      rename_i hb0
      have hbt : b = true := resB_true hres3 hb0
      subst hbt
      have hm3' : defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) ta v1 σ1
          = .ok (true, σ3) := hm3
      have hv3 : σ3.store.viewE? s.regs.rbx.toBitVec.toNat = some (.forallE dom body) := hX03.viewE? hv
      xcut (.sn ⟨g.args, g.nd, σ3, x3, φ3⟩ ta)
      case pre =>
        refine ⟨⟨hbp, hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12,
          ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hnd16, hnd, hlim, hik, hlty3,
          hlargs.ext hX03, hrep3, hgeo.trans hG03, hext.trans hX03, hΦ3,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX03 hext_pk hX03_pk, hacc.of_geom hG03⟩, hf.ext hok.wf hlargs hlty hX03 x3 φ3, hi', dom, body,
          hv3, ?_⟩
        show _ = spW L W K n y body (pend W g (s.regs.r13.toBitVec.toNat + 1))
          (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) σ3
        rw [hM, drop_consD hi', spW_miss L W K hmiss hv0 hc hinf hok.wf2 hbm hm1' hm3',
          accOf_pushD (Nat.zero_le _) hi']
      case mem =>
        simp only [LoopMem, KCells_eq, free24]
        rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl,
          ← xcells_rr dom _ _ 0]
        xsep hm
      case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
