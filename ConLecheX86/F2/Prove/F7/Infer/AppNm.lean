import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Prove.F7.Infer.AppSl
import ConLecheX86.F2.Prove.F7.Infer.AppCuts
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
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
import ConLecheX86.Hand.Prove.F7.DomMatch.GoSig
import ConLecheX86.Hand.Prove.F7.InferNioMC
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.Prove.Kept.XGetL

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

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

/-- The tag byte read at a node, compared with `6`. -/
theorem tag6 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.setWidth 8 (ws.getD h 0#32) = 6#8) : ∃ t b, e = .lam t b := by
  have htw : (ws.getD h 0#32).toNat % 256 = tagOf (.e e) := ConLecheX86.F2.Roots.ViewE.tag_word2 har hv
  have h7 := congrArg BitVec.toNat ht
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h7
  cases e <;> simp only [tagOf] at htw <;> first | exact ⟨_, _, rfl⟩ | omega

theorem ntag6 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : (BitVec.setWidth 8 (ws.getD h 0#32) == 6#8) = false) : tagOf (.e e) ≠ 6 := by
  intro h7
  have htw : (ws.getD h 0#32).toNat % 256 = tagOf (.e e) := ConLecheX86.F2.Roots.ViewE.tag_word2 har hv
  apply ne_of_beq_false ht
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 1600000 in
/-- `infer_body__ni_miss`. -/
theorem r_nm {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.nm g a Fr) := by
  xenter hk
  obtain ⟨hR, hf, hM, hi', hφ1, he, hdi, hT, hp0, hkt⟩ := hpre.1
  obtain ⟨dom, body, hv0⟩ := hpre.2
  have hP := hpre.1
  obtain ⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hwi, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := id hR
  obtain ⟨heq, hah, hae, -, -, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩ := id hT
  dsimp only [kargs] at heq hah hlen hbig hBr hhit hnone
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hok := hrep.1
  have hla0 : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hwi hi'
  have hh : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := (live_facts hok hla0).2.2.2.2
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlo8' : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.1 hla0
  obtain ⟨-, ha3, -, -, -⟩ := live_facts hok hla0
  have hj0 : s.regs.rdi.toBitVec.toNat + 3 ≤ g.x.img.us.length := by rw [hdi]; exact ha3
  have hB' : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  refine sl_ent (P' := LoopMem W y R ra t ⟨g.args, g.nd, g.w, g.σ, g.x, g.φ - 1⟩ free24 s)
    (loop_ofN W heq he hlo8') ?_
  simp only [LoopMem, KCells_eq, free24]
  rw [← h14', ← h15']
  have hdx : s.regs.r12.toBitVec.toNat = y.a.d := h12
  xrun hk
  ·
    rename_i htag
    rw [hdi] at htag
    obtain ⟨ty, b, rfl⟩ := tag6 hok.arena hva htag
    xcut (.nl g a Fr)
    case pre =>
      exact ⟨⟨hR, hf, hM, hi', hφ1, he, hdi, hT, hp0, hkt⟩, hdx, ⟨dom, body, hv0⟩, ty, b, hva⟩
    case mem =>
      refine SepProp.Satisfies.mono (loopN_of W (q := s) heq he hlo8') ?_
      simp only [LoopMem, KCells_eq, free24]
      rw [← h14', ← h15']
      xsep hm
    case meas => omega
  ·
    rename_i htag
    rw [hdi] at htag
    have hne := ntag6 hok.arena hva htag
    xcut (.nc g a Fr)
    case pre =>
      exact ⟨⟨hR, hf, hM, hi', hφ1, he, hdi, hT, hp0, hkt⟩, hdx, dom, body, hv0, caseH_not_lam hva hne⟩
    case mem =>
      refine SepProp.Satisfies.mono (loopN_of W (q := s) heq he hlo8') ?_
      simp only [LoopMem, KCells_eq, free24]
      rw [← h14', ← h15']
      xsep hm
    case meas => omega

set_option maxHeartbeats 4000000 in
/-- `infer_body__ni_call`: `infer_nio_m`, on to `infer_body__ni_got`. -/
theorem r_nc {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hnm : (ConLecheX86.Hand.Prove.F7.InferNioM.inferNioMC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K probeT n).Meets 0
      (Kraken.Labels.label! "infer_nio_m"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.nc g a Fr) := by
  xenter hk
  obtain ⟨⟨hR, hf, hM, hi', hφ1, he, hdi, hT, hp0, hkt⟩, hdx, dom, body, hv0, hc⟩ := hpre
  obtain ⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hwi, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := id hR
  obtain ⟨heq, hah, hae, -, -, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩ := id hT
  dsimp only [kargs] at heq hah hlen hbig hBr hhit hnone
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hok := hrep.1
  have hla0 : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hwi hi'
  have hh : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := (live_facts hok hla0).2.2.2.2
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlo8' : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hLR : ∀ (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat),
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x' σ' →
      KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x' → g.σ.store.Ext σ'.store → φ' ≤ g.φ →
      ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ'.store g.x.img x'.img →
      ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → Kept t q →
        q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 →
        q.regs.rbx = s.regs.rbx → LoopRegs W n y t ⟨g.args, g.nd, g.w, σ', x', φ'⟩ q := by
    intro σ' x' φ' hr' hg' hx' hφ' hp' q e1 e2 e3 e4 e5 e6 e7 e8 e9
    refine ⟨by rw [e1, e2]; exact hbp, by rw [e2]; exact hsp, e3, e4, by rw [e5]; exact h14, by rw [e6]; exact h15,
      by rw [e7]; exact h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hnd16, hnd,
      by rw [e2]; exact hlim, by rw [e8]; exact hwi, by rw [e8]; exact hik, by rw [e9]; exact hlty.ext hx',
      hlargs.ext hx', hr', hgeo.trans hg', hext.trans hx', Nat.le_trans hφ' hφ,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hx' hext_pk hp', hacc.of_geom hg'⟩
  simp only [LoopMemN, ConLecheX86.F2.Prove.Kept.TypeGet.Cells, ConLecheX86.Prove.Kept.TowerCell, T1MCells,
    SideCells]
  rw [← h14', ← h15']
  xrun hk
  refine ConLecheX86.Hand.Prove.F7.InferNioM.wpS_callS _ (F := ?F4) (by xtgt) hnm
    (kargs W y g.x g.σ g.φ (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
    ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hφ ?hX ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    refine SepProp.entails_trans ?_ (callN_of W heq he hlo8')
    simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, ConLecheX86.Prove.Kept.TowerCell, T1MCells, SideCells]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨hdi, rfl, hdx, hla0⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => exact hlo0
  case hφ => exact hφ1
  case hX =>
    refine ⟨a, Fr, ?_, hp0⟩
    rw [ConLecheX86.Prove.F7.callEntry_rsp]
    exact hT
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s2 ta σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    obtain ⟨hax2, hlv2⟩ := hres2
    have hm2' : (K y.fe n y.e).infer y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ = .ok (ta, σ2) := hm2
    have hax2' : s2.regs.rax.toBitVec.toNat = ta := hax2
    have hX2 : g.σ.store.Ext σ2.store := hext2
    xrun hk
    xcut (.ng ⟨g.args, g.nd, g.w, σ2, x2, φ2⟩ ta)
    case pre =>
      exact ⟨⟨hLR σ2 x2 φ2 hrep2 hgeo2 hX2 hφ2 hext2_pk _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl
        rfl, hf, hi', hlv2, dom, body, g.σ, hv0, hX2.viewE? hv0, hM, hc, hm2'⟩, hax2'⟩
    case mem =>
      simp only [LoopMem, KCells_eq, free24]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
