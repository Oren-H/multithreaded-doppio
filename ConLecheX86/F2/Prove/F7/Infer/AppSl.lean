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

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- A weaker memory assertion at the same point. -/
theorem sl_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem sl_fuel_sub1 {φ : Nat} (h1 : 1 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 1#64 = BitVec.ofNat 64 (φ - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sl_fuel_pos {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 1#64 = false) (h2 : φ < 2 ^ 64) : 1 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

set_option hygiene false in
macro "slmemS" : tactic => `(tactic| (simp only [LoopMemT, KCells_eq]; rw [← h15', ← h14']; rw [hax2''] at hm; xsep hm))

set_option hygiene false in
macro "slmemN" : tactic => `(tactic| (simp only [LoopMem, KCells_eq, free24]; rw [← h15', ← h14']; xsep hm))

set_option hygiene false in
macro "slmemSR" : tactic => `(tactic| (simp only [LoopMemT, KCells_eq]; rw [← h15', ← h14', arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom hwi (Nat.le_of_lt hi') rfl, ← xcells_dm dom _ _ ta]; rw [hax2''] at hm; xsep hm))

set_option hygiene false in
macro "slmemNR" : tactic => `(tactic| (simp only [LoopMem, KCells_eq, free24]; rw [← h15', ← h14', arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom hwi (Nat.le_of_lt hi') rfl, ← xcells_dm dom _ _ ta]; xsep hm))

section

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

/-- The loop's memory after the fuel step (`S_FUEL` one below the ghost's) is `np`'s memory: the knot's cells and
words with the stack area below a call's return slot are `kr_type_get`'s cells of `a` beside `Fr`. -/
theorem loopN_of {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64}
    {t : MachineData} {g : G W} {a : ConLecheX86.F2.Prove.Kept.TypeGet.Args} {Fr : SepProp} {q : MachineData}
    (heq : (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim (g.φ - 1) false ∗
      memRegion y.lo ((q.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) =
      (ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr))
    (he : y.e = false) (hlo : y.lo.toNat + 8 ≤ q.regs.rsp.toBitVec.toNat) :
    LoopMem W y R ra t ⟨g.args, g.nd, g.w, g.σ, g.x, g.φ - 1⟩ free24 q ⊢ LoopMemN W y R ra t g a Fr q := by
  have hrl := q.regs.rsp.toBitVec.isLt
  have hsub : (q.regs.rsp.toBitVec - 8#64).toNat = q.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (q.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (q.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((q.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  simp only [LoopMem, LoopMemN, free24]
  rw [hsplit, he, ← heq]
  xent

/-- `np`'s memory is the loop's memory after the fuel step (`loopN_of` read backwards). -/
theorem loop_ofN {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64}
    {t : MachineData} {g : G W} {a : ConLecheX86.F2.Prove.Kept.TypeGet.Args} {Fr : SepProp} {q : MachineData}
    (heq : (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim (g.φ - 1) false ∗
      memRegion y.lo ((q.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) =
      (ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr))
    (he : y.e = false) (hlo : y.lo.toNat + 8 ≤ q.regs.rsp.toBitVec.toNat) :
    LoopMemN W y R ra t g a Fr q ⊢ LoopMem W y R ra t ⟨g.args, g.nd, g.w, g.σ, g.x, g.φ - 1⟩ free24 q := by
  have hrl := q.regs.rsp.toBitVec.isLt
  have hsub : (q.regs.rsp.toBitVec - 8#64).toNat = q.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (q.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (q.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((q.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  simp only [LoopMem, LoopMemN, free24]
  rw [hsplit, he, ← heq]
  xent

/-- `np`'s memory is a call's: the knot's cells and words (`S_FUEL` one below the ghost's) with the stack area up
to `rsp`, beside the rest `X`. -/
theorem callN_of {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {g : G W}
    {a : ConLecheX86.F2.Prove.Kept.TypeGet.Args} {Fr X : SepProp} {r : BitVec 64}
    (heq : (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim (g.φ - 1) false ∗
      memRegion y.lo ((r - 8#64).toNat - y.lo.toNat)) =
      (ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr))
    (he : y.e = false) (hlo : y.lo.toNat + 8 ≤ r.toNat) :
    (ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∗ memRegion (r - 8#64) 8 ∗ X ⊢
      KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim (g.φ - 1) y.e ∗ emp ∗
        memRegion y.lo (r.toNat - y.lo.toNat) ∗ X := by
  have hrl := r.isLt
  have hsub : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (r.toNat - y.lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion y.lo ((r - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  rw [hsplit, he, ← heq]
  xent

set_option maxHeartbeats 400000 in
theorem r_sl {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W) :
    (cuts W K probeT n y R ra t v).Region ((bodyC W K n).Outcome 0 y R ra t) (.sl g) := by
  xenter hk
  have hR := hpre.1
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hwi, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, hM⟩ := hpre
  simp only [LoopMem, KCells_eq, free24] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, hty3, -, -, hty32⟩ := live_facts hok hlty
  have hwB : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK (s.regs.rbp.toBitVec - 48#64) 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  have hlen : (g.args.map (BitVec.ofNat 32)).length = g.args.length := List.length_map ..
  rw [← h15', ← h14']
  have hk64 : g.args.length < 2 ^ 64 := by omega
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  xrun hk
  case ht =>
    rename_i hge
    have hik' : s.regs.r13.toBitVec.toNat = g.args.length := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, decide_eq_false_iff_not, Nat.not_lt] at hge
      omega
    xcut (.send g)
    case pre => exact ⟨hR, hik', by rw [hM, hik', List.drop_length, spineD_nil]⟩
    case mem =>
      simp only [LoopMem, KCells_eq, free24]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega
  rename_i hlt
  have hi' : s.regs.r13.toBitVec.toNat < g.args.length := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, decide_eq_true_eq] at hlt
    exact hlt
  xcut (.st g)
  case pre => exact ⟨⟨hR, hf, hM⟩, hi'⟩
  case mem =>
    simp only [LoopMem, KCells_eq, free24]
    rw [← h15', ← h14']
    xsep hm
  case meas => omega

set_option maxHeartbeats 8000000 in
theorem r_st {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeT fe e) (putT fe e) (fun i => inferBodySHF2 (K fe f e) fe d i) i)
    (hT1 : ConLecheX86.F2.Prove.F7.Infer.Entry.T1Inline (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT)
    (hnm : (ConLecheX86.Hand.Prove.F7.InferNioM.inferNioMC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K probeT n).Meets 0
      (Kraken.Labels.label! "infer_nio_m"))
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W) :
    (cuts W K probeT n y R ra t v).Region ((bodyC W K n).Outcome 0 y R ra t) (.st g) := by
  xenter hk
  have hR := hpre.1.1
  obtain ⟨⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hwi, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, hM⟩, hi'⟩ := hpre
  simp only [LoopMem, KCells_eq, free24, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
    ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, hty3, -, -, hty32⟩ := live_facts hok hlty
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hwB : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hw1 : WrOK (s.regs.rbp.toBitVec - 48#64) 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  have hlen : (g.args.map (BitVec.ofNat 32)).length = g.args.length := List.length_map ..
  rw [← h15', ← h14']
  have hk64 : g.args.length < 2 ^ 64 := by omega
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have hi : s.regs.r13.toBitVec.toNat < (g.args.map (BitVec.ofNat 32)).length := by
    rw [hlen]; exact hi'
  have hty : s.regs.rbx.toBitVec.toNat < g.x.img.us.length := by omega
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hlty
  have hla0 : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hwi hi'
  obtain ⟨-, ha3, -, ha_lt, ha32⟩ := live_facts hok hla0
  have hφ64 : g.φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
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
  xstep 7
  ·
    rename_i h7
    have hne := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_ne7b hok hv0 h7
    xcut (.sw g)
    case pre => exact ⟨hR, hf, hM, hi', v0, hv0, hne⟩
    case mem =>
      simp only [LoopMem, KCells_eq, free24, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega
  ·
    rename_i h7 _
    obtain ⟨dom, body, rfl⟩ := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_eq7b hok hv0 h7
    xrun hk
    xcallK hKM.inferNio with (kargs W y g.x g.σ g.φ (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
      (frame := F2)
    case hmem =>
      simp only [KAt, KCells_eq, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
      rw [← h14', ← h15']
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs => exact ⟨argw_toNat hi' h32, rfl, h12, hla0⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφn
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed => exact hlo0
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
          rfl, hf, hi', hlv2, dom, body, g.σ, hv0, hX2.viewE? hv0, hM, hm2'⟩, hax2'⟩
      case mem =>
        simp only [LoopMem, KCells_eq, free24]
        rw [← h15', ← h14']
        xsep hm
      case meas => omega
  rename_i h7 he0
  obtain ⟨dom, body, rfl⟩ := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_eq7b hok hv0 h7
  have he : y.e = false := ConLecheX86.Prove.Kept.XGet.XB.e_false he0
  xstep 1
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15
      (by first | rfl | exact hdf) hkept (end_any hm (by xent))
  rename_i hfu
  have hφ1 := sl_fuel_pos hfu hφ64
  rw [sl_fuel_sub1 hφ1 hφ64]
  obtain ⟨a, Fr, heq, hah, hae, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩ :=
    hT1 y.S y.B y.lim (g.φ - 1) y.fe g.x g.σ (g.args.getD s.regs.r13.toBitVec.toNat 0)
      (memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) hrep hla0 hacc
  have hT : ConLecheX86.Hand.Prove.F7.InferNioM.T1At (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT
      (kargs W y g.x g.σ g.φ (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
      (s.regs.rsp.toBitVec - 8#64) a Fr :=
    ⟨heq, hah, hae, rfl, he, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩
  refine sl_ent (P' := LoopMemN W y R ra t g a Fr s) ?_ ?_
  · refine SepProp.entails_trans ?_ (loopN_of W heq he hlo8')
    simp only [LoopMem, KCells_eq, free24, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    rw [← h15', ← h14']
    xent
  simp only [LoopMemN, ConLecheX86.F2.Prove.Kept.TypeGet.Cells, ConLecheX86.Prove.Kept.TowerCell, T1MCells,
    SideCells]
  rw [← h14', ← h15']
  have hB' : RdOK s.regs.r15.toBitVec (4 * a.us.length) := by rw [h15']; exact hBr
  generalize hrd : BitVec.setWidth 64 ((g.args.map (BitVec.ofNat 32)).getD s.regs.r13.toBitVec.toNat 0#32) = rd
  have hdi : rd.toNat = g.args.getD s.regs.r13.toBitVec.toNat 0 := by rw [← hrd]; exact argw_toNat hi' h32
  have hj0 : rd.toNat < a.us.length := by omega
  have hpow : (ConLecheX86.F2.Prove.Kept.SX a.t1).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  xrun hk
  ·
    have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (a.us.getD rd.toNat 0#32)) - 5#32) = false := by assumption
    rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi] at hu
    have hs0 : ConLecheX86.F2.Prove.Kept.smallU a.us (g.args.getD s.regs.r13.toBitVec.toNat 0) = true := by
      simpa using hu
    have hr0 := ConLecheX86.Prove.Kept.XGet.XB.rax0 (ConLecheX86.F2.Prove.Kept.SX a.t1) hdi hsok.lg_pos hsok.lg_le
    have hf0 : (ConLecheX86.F2.Prove.Kept.SX a.t1).findAux (g.args.getD s.regs.r13.toBitVec.toNat 0)
        ((ConLecheX86.F2.Prove.Kept.SX a.t1).n - 0) 0 =
        (ConLecheX86.F2.Prove.Kept.SX a.t1).find (g.args.getD s.regs.r13.toBitVec.toNat 0) := by
      rw [Nat.sub_zero]; rfl
    xcut (.np g a Fr 0)
    case pre =>
      exact ⟨hR, hf, hM, hi', ⟨dom, body, hv0⟩, hφ1, he, hdi, hT, hs0, rfl, hr0, Nat.two_pow_pos _, hf0,
        fun e he' => absurd he' (Nat.not_lt_zero e)⟩
    case mem =>
      simp only [LoopMemN, ConLecheX86.F2.Prove.Kept.TypeGet.Cells, ConLecheX86.Prove.Kept.TowerCell, T1MCells,
        SideCells]
      rw [← h14', ← h15']
      xsep hm
    case meas => omega
  ·
    have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (a.us.getD rd.toNat 0#32)) - 5#32) = true := by assumption
    rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi] at hu
    have hs0 : ConLecheX86.F2.Prove.Kept.smallU a.us (g.args.getD s.regs.r13.toBitVec.toNat 0) = false := by
      simpa using hu
    have hs' : ConLecheX86.F2.Prove.Kept.smallU a.us a.h = false := by rw [hah]; exact hs0
    have hb5 : rd.toNat + 5 < a.us.length := by rw [hdi]; exact hbig hs0
    xrun hk
    ·
      rename_i hnz
      rw [hdi] at hnz
      have hne : ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 := by
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_big hs', hah]; intro h0
        have : a.us.getD (g.args.getD s.regs.r13.toBitVec.toNat 0 + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
        rw [this] at hnz; exact absurd hnz (by decide)
      have hm1 : probeT y.fe y.e (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ =
          .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), g.σ) := by
        rw [he]; exact (hhit hne).1
      have hinf : (K y.fe n y.e).infer y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ =
          .ok (ConLecheX86.F2.Prove.Kept.TypeGet.plain a, g.σ) := by
        obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
        rw [hK]; exact ConLecheX86.Prove.F7.Infer.Entry.slotI_hit hm1
      xcut (.ng ⟨g.args, g.nd, g.w, g.σ, g.x, g.φ - 1⟩ (ConLecheX86.F2.Prove.Kept.TypeGet.plain a))
      case pre =>
        refine ⟨⟨hLR g.σ g.x (g.φ - 1) hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) (Nat.sub_le _ _)
          (ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _) _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl,
          hf, hi', (hhit hne).2, dom, body, g.σ, hv0, hv0, hM, hinf⟩, ?_⟩
        show (BitVec.setWidth 64 (a.us.getD (rd.toNat + 4) 0#32)).toNat = _
        rw [hdi, BitVec.toNat_setWidth, ConLecheX86.F2.Prove.Kept.TypeGet.plain_big hs', hah]
        have := (a.us.getD (g.args.getD s.regs.r13.toBitVec.toNat 0 + 4) 0#32).isLt
        omega
      case mem =>
        refine SepProp.Satisfies.mono (loop_ofN W (q := s) heq he hlo8') ?_
        simp only [LoopMemN, ConLecheX86.F2.Prove.Kept.TypeGet.Cells, ConLecheX86.Prove.Kept.TowerCell, T1MCells,
          SideCells]
        rw [← h14', ← h15']
        xsep hm
      case meas => omega
    ·
      rename_i hz
      rw [hdi] at hz
      have hp0 : ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0 := by
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_big hs', hah, hz]; rfl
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
      case hregs => exact ⟨hdi, rfl, h12, hla0⟩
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
            rfl, hf, hi', hlv2, dom, body, g.σ, hv0, hX2.viewE? hv0, hM, hm2'⟩, hax2'⟩
        case mem =>
          simp only [LoopMem, KCells_eq, free24]
          rw [← h15', ← h14']
          xsep hm
        case meas => omega

set_option maxHeartbeats 8000000 in
theorem r_np {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeT fe e) (putT fe e) (fun i => inferBodySHF2 (K fe f e) fe d i) i)
    (hnm : (ConLecheX86.Hand.Prove.F7.InferNioM.inferNioMC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K probeT n).Meets 0
      (Kraken.Labels.label! "infer_nio_m"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (d : Nat) :
    (cuts W K probeT n y R ra t v).Region ((bodyC W K n).Outcome 0 y R ra t) (.np g a Fr d) := by
  xenter hk
  have hR : LoopRegs W n y t g s := hpre.1
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hwi, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, hM, hi', ⟨dom, body, hv0⟩,
    hφ1, he, hdi, hT, hs, hrcx, hrax, hd, hfind, hprev⟩ := hpre
  obtain ⟨heq, hah, hae, -, -, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩ := id hT
  dsimp only [kargs] at heq hah hlen hbig hBr hhit hnone
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  simp only [LoopMemN, ConLecheX86.F2.Prove.Kept.TypeGet.Cells, ConLecheX86.Prove.Kept.TowerCell, T1MCells,
    SideCells] at hmem ⊢
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hok := hrep.1
  have hla0 : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hwi hi'
  have hh : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := (live_facts hok hla0).2.2.2.2
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hs' : ConLecheX86.F2.Prove.Kept.smallU a.us a.h = true := by rw [hah]; exact hs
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
  rw [← h14', ← hrcx]
  rw [← hrcx] at hTr
  have hwl' : (ConLecheX86.F2.Prove.Kept.SX a.t1).walk
      ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD s.regs.r13.toBitVec.toNat 0)) d <
      (ConLecheX86.F2.Prove.Kept.SX a.t1).n := ConLecheX86.Prove.Kept.XGet.XL.walk_lt _ _ _
  have hwl : (ConLecheX86.F2.Prove.Kept.SX a.t1).walk
      ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD s.regs.r13.toBitVec.toNat 0)) d <
      a.t1.slots.length := by rw [hsok.len]; exact hwl'
  have hi : s.regs.rax.toBitVec.toNat / 8 = (ConLecheX86.F2.Prove.Kept.SX a.t1).walk
      ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD s.regs.r13.toBitVec.toNat 0)) d := by omega
  have hnd1 : (ConLecheX86.F2.Prove.Kept.SX a.t1).n - d = ((ConLecheX86.F2.Prove.Kept.SX a.t1).n - (d + 1)) + 1 := by
    omega
  have hsl : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 =
      (ConLecheX86.F2.Prove.Kept.SX a.t1).slot ((ConLecheX86.F2.Prove.Kept.SX a.t1).walk
        ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD s.regs.r13.toBitVec.toNat 0)) d) := by
    rw [hi]; rfl
  have hpow : (ConLecheX86.F2.Prove.Kept.SX a.t1).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  xrun hk
  ·
    have hl := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_eq hdi hh (by assumption)
    have hnz0 := ConLecheX86.Prove.Kept.XGet.XB.ne_of_beq0
      (v := a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32) (by assumption)
    have hnz : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 ≠ 0#64 := by
      intro h0; apply hnz0; rw [h0]; rfl
    rw [hsl] at hnz hl
    have hsome : (ConLecheX86.F2.Prove.Kept.SX a.t1).find (g.args.getD s.regs.r13.toBitVec.toNat 0) =
        some ((ConLecheX86.F2.Prove.Kept.SX a.t1).walk
          ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD s.regs.r13.toBitVec.toNat 0)) d) := by
      rw [← hfind, hnd1, ConLecheX86.Prove.Kept.XGet.XL.findAux_hit (ConLecheX86.F2.Prove.Kept.SX a.t1) hnz hl]
    have hv := ConLecheX86.F2.Prove.Kept.SideGet.get_some hsome
    have hval : (a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat =
        ConLecheX86.F2.Prove.Kept.TypeGet.plain a := by
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah, hv, ← ConLecheX86.F2.Prove.Kept.SideGet.hi32_val,
        ← hsl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hne : ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 := by
      rw [← hval]; intro h0; exact hnz0 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hm1 : probeT y.fe y.e (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ =
        .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), g.σ) := by
      rw [he]; exact (hhit hne).1
    have hinf : (K y.fe n y.e).infer y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ =
        .ok (ConLecheX86.F2.Prove.Kept.TypeGet.plain a, g.σ) := by
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
      rw [hK]; exact ConLecheX86.Prove.F7.Infer.Entry.slotI_hit hm1
    xcut (.ng ⟨g.args, g.nd, g.w, g.σ, g.x, g.φ - 1⟩ (ConLecheX86.F2.Prove.Kept.TypeGet.plain a))
    case pre =>
      exact ⟨⟨hLR g.σ g.x (g.φ - 1) hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) (Nat.sub_le _ _)
        (ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _) _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl,
        hf, hi', (hhit hne).2, dom, body, g.σ, hv0, hv0, hM, hinf⟩, hval⟩
    case mem =>
      refine SepProp.Satisfies.mono (loop_ofN W (q := s) heq he hlo8') ?_
      simp only [LoopMemN, ConLecheX86.F2.Prove.Kept.TypeGet.Cells, ConLecheX86.Prove.Kept.TowerCell, T1MCells,
        SideCells]
      rw [← h14', ← hrcx]
      xsep hm
    case meas => omega
  ·
    have hnz := ConLecheX86.Prove.Kept.XGet.XB.ne_of_beq0 (by assumption)
    have hne := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < (ConLecheX86.F2.Prove.Kept.SX a.t1).n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := ConLecheX86.F2.Prove.Kept.SP.exists_empty hsok
        ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD s.regs.r13.toBitVec.toNat 0))
      rcases Nat.lt_or_ge de d with h | h
      · exact hprev de h hz
      · have : de = d := by omega
        subst this; exact hnz hz
    xcut (.np g a Fr (d + 1))
    case pre =>
      refine ⟨hR, hf, hM, hi', ⟨dom, body, hv0⟩, hφ1, he, hdi, hT, hs, hrcx, ?_, hd1, ?_, ?_⟩
      · show ((s.regs.rax.toBitVec + 8#64) &&&
            BitVec.ofNat 64 (((ConLecheX86.F2.Prove.Kept.SX a.t1).n - 1) * 8)).toNat =
          8 * (ConLecheX86.F2.Prove.Kept.SX a.t1).walk
            ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD s.regs.r13.toBitVec.toNat 0)) (d + 1)
        rw [ConLecheX86.Prove.Kept.XGet.XB.wrap8 (ConLecheX86.F2.Prove.Kept.SX a.t1) hrax hwl' hsok.lg_le,
          ConLecheX86.Prove.Kept.XGet.XL.walk_succ]
      · rw [← hfind, hnd1, ConLecheX86.Prove.Kept.XGet.XL.findAux_next (ConLecheX86.F2.Prove.Kept.SX a.t1) hnz hne]
      · intro e he'
        rcases Nat.lt_or_ge e d with h | h
        · exact hprev e h
        · have : e = d := by omega
          subst this; exact hnz
    case mem =>
      simp only [LoopMemN, ConLecheX86.F2.Prove.Kept.TypeGet.Cells, ConLecheX86.Prove.Kept.TowerCell, T1MCells,
        SideCells]
      rw [← h14', ← hrcx]
      xsep hm
    case meas => omega
  ·
    have hz : (ConLecheX86.F2.Prove.Kept.SX a.t1).slot ((ConLecheX86.F2.Prove.Kept.SX a.t1).walk
        ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD s.regs.r13.toBitVec.toNat 0)) d) = 0#64 := by
      rw [← hsl]; assumption
    have hnone' : (ConLecheX86.F2.Prove.Kept.SX a.t1).find (g.args.getD s.regs.r13.toBitVec.toNat 0) = none := by
      rw [← hfind, hnd1, ConLecheX86.Prove.Kept.XGet.XL.findAux_miss (ConLecheX86.F2.Prove.Kept.SX a.t1) hz]
    have hp0 : ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0 := by
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah, ConLecheX86.F2.Prove.Kept.SideGet.get_none hnone']
    refine ConLecheX86.Hand.Prove.F7.InferNioM.wpS_callS _ (F := ?F4) (by xtgt) hnm
      (kargs W y g.x g.σ g.φ (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
      ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hφ ?hX ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      refine SepProp.entails_trans ?_ (callN_of W heq he hlo8')
      simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, ConLecheX86.Prove.Kept.TowerCell, T1MCells, SideCells]
      rw [← h14', ← hrcx]
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs => exact ⟨hdi, rfl, h12, hla0⟩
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
          rfl, hf, hi', hlv2, dom, body, g.σ, hv0, hX2.viewE? hv0, hM, hm2'⟩, hax2'⟩
      case mem =>
        simp only [LoopMem, KCells_eq, free24]
        rw [← h15', ← h14']
        xsep hm
      case meas => omega
  ·
    have hl := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_eq hdi hh (by assumption)
    have hz0 : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32 = 0#64 := by assumption
    have hp0 : ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0 := by
      by_cases hz : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64
      · rw [hsl] at hz
        have hnone' : (ConLecheX86.F2.Prove.Kept.SX a.t1).find (g.args.getD s.regs.r13.toBitVec.toNat 0) = none := by
          rw [← hfind, hnd1, ConLecheX86.Prove.Kept.XGet.XL.findAux_miss (ConLecheX86.F2.Prove.Kept.SX a.t1) hz]
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah,
          ConLecheX86.F2.Prove.Kept.SideGet.get_none hnone']
      · have hnz : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 ≠ 0#64 := hz
        rw [hsl] at hnz hl
        have hsome : (ConLecheX86.F2.Prove.Kept.SX a.t1).find (g.args.getD s.regs.r13.toBitVec.toNat 0) =
            some ((ConLecheX86.F2.Prove.Kept.SX a.t1).walk
              ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD s.regs.r13.toBitVec.toNat 0)) d) := by
          rw [← hfind, hnd1, ConLecheX86.Prove.Kept.XGet.XL.findAux_hit (ConLecheX86.F2.Prove.Kept.SX a.t1) hnz hl]
        have hv := ConLecheX86.F2.Prove.Kept.SideGet.get_some hsome
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah, hv, ← ConLecheX86.F2.Prove.Kept.SideGet.hi32_val,
          ← hsl]
        have := congrArg BitVec.toNat hz0
        rw [BitVec.toNat_ushiftRight] at this
        simpa [Nat.shiftRight_eq_div_pow] using this
    refine ConLecheX86.Hand.Prove.F7.InferNioM.wpS_callS _ (F := ?F4) (by xtgt) hnm
      (kargs W y g.x g.σ g.φ (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
      ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hφ ?hX ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      refine SepProp.entails_trans ?_ (callN_of W heq he hlo8')
      simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, ConLecheX86.Prove.Kept.TowerCell, T1MCells, SideCells]
      rw [← h14', ← hrcx]
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs => exact ⟨hdi, rfl, h12, hla0⟩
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
          rfl, hf, hi', hlv2, dom, body, g.σ, hv0, hX2.viewE? hv0, hM, hm2'⟩, hax2'⟩
      case mem =>
        simp only [LoopMem, KCells_eq, free24]
        rw [← h15', ← h14']
        xsep hm
      case meas => omega

/-- The bound-variable fact at `sm`, from the `∀`'s view and the match's answer at its domain. -/
theorem bvarMiss_of {g : G W} {ta : Handle} {q : MachineData} {dom body : Handle}
    (hv : g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body))
    (h : ∀ c, g.σ.store.viewE? dom = some (.bvar c) →
      domMatchSl g.σ.store dom (pend W g q.regs.r13.toBitVec.toNat) ta = false) :
    BvarMiss W g ta q := by
  intro dom' body' c hv' hc
  rw [hv] at hv'
  cases hv'
  exact h c hc

/-- The bound-variable fact at `sm` where the `∀`'s domain is not a bound variable. -/
theorem bvarMiss_nb {g : G W} {ta : Handle} {q : MachineData} {dom body : Handle}
    (hv : g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body))
    (hnb : ∀ c, g.σ.store.viewE? dom ≠ some (.bvar c)) : BvarMiss W g ta q :=
  bvarMiss_of W hv (fun c hc => absurd hc (hnb c))

set_option maxHeartbeats 6000000 in
theorem r_ng {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    {nm : Nat} (hns : nm + 512 ≤ cStackSlack)
    (hdm : (domMatchGoK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "dom_match_go0"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W)
    (ta : Handle) :
    (cuts W K probeT n y R ra t v).Region ((bodyC W K n).Outcome 0 y R ra t) (.ng g ta) := by
  xenter hk
  obtain ⟨⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hwi, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, hi', hlv2, dom, body, σ₀,
    hv0, hv2, hM, hm2'⟩, hax2'⟩ := hpre
  simp only [LoopMem, KCells_eq, free24] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hwB : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hw1 : WrOK (s.regs.rbp.toBitVec - 48#64) 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  have hlen : (g.args.map (BitVec.ofNat 32)).length = g.args.length := List.length_map ..
  rw [← h15', ← h14']
  have hk64 : g.args.length < 2 ^ 64 := by omega
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have hi : s.regs.r13.toBitVec.toNat < (g.args.map (BitVec.ofNat 32)).length := by
    rw [hlen]; exact hi'
  have hlo8 : y.lo.toNat + nm + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hns; omega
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
  have hLR2 := hLR g.σ g.x g.φ hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _)
    (ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _)
  have h32p : ∀ a ∈ accOf g.args g.w s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => h32 a (accOf_mem ha)
  have hplen : (pend W g s.regs.r13.toBitVec.toNat).size = s.regs.r13.toBitVec.toNat - g.w := by
    rw [List.size_toArray, accOf_length hwi (Nat.le_of_lt hi')]
  have hta32 : ta < 2 ^ 32 := hlv2.lt32 hok.wf
  have hpw2 := pi_word hok.arena hv2
  obtain ⟨hld, hlb⟩ := pi_live hok.wf hv2
  have hd32 := (live_facts hok hld).2.2.2.2
  have hb32 := (live_facts hok hlb).2.2.2.2
  obtain ⟨-, hty2', -, -, -⟩ := live_facts hok hlty
  have hwB2 : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  obtain ⟨-, hdom3, -, -, -⟩ := live_facts hok hld
  have hdomU : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = dom :=
    zx_unit hpw2.1 hd32
  have hax2'' : s.regs.rax.toBitVec = BitVec.ofNat 64 ta := by
    apply BitVec.eq_of_toNat_eq; rw [hax2', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨vd, hvd⟩ := Option.isSome_iff_exists.1 hld
  have hok2 := hok
  xrun hk
  ·
    rename_i hk0 hrng htag _ _
    rw [hdomU] at hrng htag
    have hlbr := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok2 hvd hrng
    have hnb : ∀ c, g.σ.store.viewE? dom ≠ some (.bvar c) := by
      intro c hc; rw [hvd] at hc; cases hc; exact tag1_not_bvar hok2 hvd htag c rfl
    have hiw : s.regs.r13.toBitVec.toNat ≠ g.w := by
      intro h; apply absurd hk0; rw [Bool.not_eq_false, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat]; omega
    rw [arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom hwi (Nat.le_of_lt hi') rfl, ← xcells_dm dom _ _ ta]
    xcallK hdm with (kargs W y g.x g.σ g.φ
        (⟨dom, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64,
          (accOf g.args g.w s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32), ta⟩ : DMA))
      (frame := F3)
    case hmem =>
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      refine ⟨hdomU, zx32 hax2' hta32, ?_, rfl, ?_, ?_, ?_, dec_of_live hok2.wf hld, dec_of_live hok2.wf hlv2,
        dec_of_live32 hok2.wf hlargs.acc h32p⟩
      · first | rfl | simp
      · show (s.regs.r13.toBitVec - BitVec.ofNat 64 g.w).toNat = _
        rw [sub_toNat hwi, List.length_map, accOf_length hwi (Nat.le_of_lt hi')]
      · rw [List.length_map, accOf_length hwi (Nat.le_of_lt hi')]; omega
      · show 4 * ((accOf g.args g.w _).map (BitVec.ofNat 32)).length ≤
          (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
        rw [List.length_map, accOf_length hwi (Nat.le_of_lt hi')]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed => exact hlo8
    case hacc => exact hacc
    case hxacc =>
      show RdOK _ (4 * ((accOf g.args g.w _).map (BitVec.ofNat 32)).length)
      refine RdOK.within_wr hw2 ?_
      rw [List.length_map, accOf_length hwi (Nat.le_of_lt hi')]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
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
      have hm3' : domMatchCallH dom (DMA.args ⟨dom, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64,
          (accOf g.args g.w s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32), ta⟩) ta g.σ = .ok (b, σ3) := hm3
      rw [dm_args _ _ _ h32p, domMatchCallH_ok] at hm3'
      simp only [Except.ok.injEq, Prod.mk.injEq] at hm3'
      obtain ⟨hb3, rfl⟩ := hm3'
      obtain ⟨hr1, hr1b⟩ := hres3
      have hLR3 := hLR g.σ x3 φ3 hrep3 hgeo3 (Store.Ext.refl _) hφ3 hext3_pk
      have hr1' : s3.regs.rax.toBitVec.toNat ≤ 1 := hr1
      have hr1b' : s3.regs.rax.toBitVec.toNat = 1 → b = true := hr1b
      xrun hk
      ·
        rename_i hz
        have hne : s3.regs.rax.toBitVec.toNat ≠ 0 := by
          intro h0; apply absurd hz; rw [Bool.not_eq_false, beq_iff_eq]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, h0]
        have hb : b = true := hr1b' (by omega)
        have hmt : domMatchSl g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat) ta = true := by
          rw [domSl_call (by rw [hplen]; omega) hlbr hnb]; exact hb3.trans hb
        xcut (.sn ⟨g.args, g.nd, g.w, g.σ, x3, φ3⟩ ta)
        case pre =>
          refine ⟨hLR3 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hf, hi', dom, body, hv2, ?_⟩
          show _ = inferSpineDHF2 (K y.fe n y.e) y.fe y.a.d body (pend W g (s.regs.r13.toBitVec.toNat + 1))
            (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) g.σ
          rw [hM, drop_consD hi', spineD_pi_hit (K y.fe n y.e) y.fe y.a.d hv0 hm2' hmt, accOf_pushD hwi hi']
        case mem => slmemNR
        case meas => omega
      ·
        xcut (.sm ⟨g.args, g.nd, g.w, g.σ, x3, φ3⟩ ta)
        case pre =>
          exact ⟨⟨hLR3 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hf, hi', hlv2, dom, body, σ₀,
            hv0, hv2, hM, hm2'⟩, bvarMiss_nb W hv2 hnb⟩
        case mem => slmemSR
        case meas => omega
  ·
    rename_i hk0 hcmp
    have hiw : s.regs.r13.toBitVec.toNat = g.w := by rw [hk0, BitVec.toNat_ofNat]; omega
    have hmt : domMatchSl g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat) ta = true := by
      rw [domSl_empty (by rw [hplen]; omega)]
      exact beq_of_eq32 hpw2.1 hd32 hax2' hta32 hcmp
    xcut (.sn g ta)
    case pre =>
      refine ⟨hLR2 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hf, hi', dom, body, hv2, ?_⟩
      show _ = inferSpineDHF2 (K y.fe n y.e) y.fe y.a.d body (pend W g (s.regs.r13.toBitVec.toNat + 1))
        (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) g.σ
      rw [hM, drop_consD hi', spineD_pi_hit (K y.fe n y.e) y.fe y.a.d hv0 hm2' hmt, accOf_pushD hwi hi']
    case mem => slmemN
    case meas => omega
  ·
    rename_i hk0 hncmp
    have hmf : ∀ c, g.σ.store.viewE? dom = some (.bvar c) →
        domMatchSl g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat) ta = false := by
      have hiw : s.regs.r13.toBitVec.toNat = g.w := by rw [hk0, BitVec.toNat_ofNat]; omega
      intro _ _
      rw [domSl_empty (by rw [hplen]; omega)]
      exact bne_of_ne32 hpw2.1 hd32 hax2' hta32 hncmp
    xcut (.sm g ta)
    case pre =>
      exact ⟨⟨hLR2 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hf, hi', hlv2, dom, body, σ₀,
        hv0, hv2, hM, hm2'⟩, bvarMiss_of W hv2 hmf⟩
    case mem => slmemS
    case meas => omega
  ·
    rename_i _ _ hrng hcmp
    rw [hdomU] at hrng
    have hmt : domMatchSl g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat) ta = true := by
      rw [domSl_closed (ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok2 hvd hrng)]
      exact beq_of_eq32 hpw2.1 hd32 hax2' hta32 hcmp
    xcut (.sn g ta)
    case pre =>
      refine ⟨hLR2 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hf, hi', dom, body, hv2, ?_⟩
      show _ = inferSpineDHF2 (K y.fe n y.e) y.fe y.a.d body (pend W g (s.regs.r13.toBitVec.toNat + 1))
        (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) g.σ
      rw [hM, drop_consD hi', spineD_pi_hit (K y.fe n y.e) y.fe y.a.d hv0 hm2' hmt, accOf_pushD hwi hi']
    case mem => slmemN
    case meas => omega
  ·
    rename_i _ _ hrng hncmp
    rw [hdomU] at hrng
    have hmf : ∀ c, g.σ.store.viewE? dom = some (.bvar c) →
        domMatchSl g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat) ta = false := by
      intro _ _
      rw [domSl_closed (ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok2 hvd hrng)]
      exact bne_of_ne32 hpw2.1 hd32 hax2' hta32 hncmp
    xcut (.sm g ta)
    case pre =>
      exact ⟨⟨hLR2 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hf, hi', hlv2, dom, body, σ₀,
        hv0, hv2, hM, hm2'⟩, bvarMiss_of W hv2 hmf⟩
    case mem => slmemS
    case meas => omega
  ·
    rename_i hk0 hrng htag
    rw [hdomU] at hrng htag
    have hlbr := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok2 hvd hrng
    obtain ⟨c, rfl⟩ := tag1_bvar hok2 hvd htag
    obtain ⟨hcw, hc16, hd6⟩ := bvar_facts hok2 hvd
    have hiw : s.regs.r13.toBitVec.toNat ≠ g.w := by
      intro h; apply absurd hk0; rw [Bool.not_eq_false, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat]; omega
    xstep 1
    rw [hdomU, hcw]
    xstep 5
    ·
      rename_i hge
      have hc64 : c < 2 ^ 64 := by omega
      have hco : ¬ c < (pend W g s.regs.r13.toBitVec.toNat).size := by
        rw [hplen]
        simp only [BitVec.ult, decide_eq_false_iff_not, Bool.not_eq_true, BitVec.toNat_ofNat,
          sub_toNat hwi, Nat.mod_eq_of_lt hc64] at hge
        omega
      have hmf : ∀ c', g.σ.store.viewE? dom = some (.bvar c') →
          domMatchSl g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat) ta = false := by
        intro c' hc'
        rw [hvd] at hc'
        cases hc'
        exact domSl_bvar_out (by rw [hplen]; omega) hlbr hvd hco
      xrun hk
      xcut (.sm g ta)
      case pre =>
        exact ⟨⟨hLR2 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hf, hi', hlv2, _, body, σ₀,
          hv0, hv2, hM, hm2'⟩, bvarMiss_of W hv2 hmf⟩
      case mem => slmemS
      case meas => omega
    rename_i hlt
    have hcl : c < s.regs.r13.toBitVec.toNat - g.w := by
      have hc64 : c < 2 ^ 64 := by omega
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, sub_toNat hwi, Nat.mod_eq_of_lt hc64] at hlt
      exact hlt
    have hj : s.regs.r13.toBitVec.toNat - 1 - c < g.args.length := by omega
    have hea := bvar_ea s.regs.rbp.toBitVec s.regs.r13.toBitVec c (by omega)
    refine X86WP.wpS_mov (X86WP.OpRdM.of_rm (X86WP.RdM.mem
      (ea := s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * (s.regs.r13.toBitVec.toNat - 1 - c)))
      (hea ▸ X86WP.AddrEq.base_idx_disp)
      (X86WP.Heap.MemRd.of_words32_in (vs := g.args.map (BitVec.ofNat 32))
        (off := 4 * (s.regs.r13.toBitVec.toNat - 1 - c)) (by xent)
        (by simp only [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega) (by omega)
        (by rw [List.length_map]; omega)) (by xacc))) X86WP.WrM.reg32 ?_
    rw [show 4 * (s.regs.r13.toBitVec.toNat - 1 - c) / 4 = s.regs.r13.toBitVec.toNat - 1 - c by omega, argw32 hj]
    have hxl : LiveE g.σ.store (g.args.getD (s.regs.r13.toBitVec.toNat - 1 - c) 0) := hlargs.getD (by omega) hj
    obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.1 hxl
    obtain ⟨-, hx3, -, -, -⟩ := live_facts hok2 hxl
    have hx32 := h32 _ (getD_mem hj)
    have hxs : (BitVec.setWidth 64 (BitVec.ofNat 32 (g.args.getD (s.regs.r13.toBitVec.toNat - 1 - c) 0))).toNat =
        g.args.getD (s.regs.r13.toBitVec.toNat - 1 - c) 0 := zx_unit rfl hx32
    have hsz0 : (pend W g s.regs.r13.toBitVec.toNat).size ≠ 0 := by rw [hplen]; omega
    have hcs : c < (pend W g s.regs.r13.toBitVec.toNat).size := by rw [hplen]; omega
    have hent := pend_entry (c := c) hwi (Nat.le_of_lt hi') hcl
    xrun hk
    ·
      rename_i hcmp
      have hmt : domMatchSl g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat) ta = true := by
        rw [domSl_bvar hsz0 hlbr hvd hcs hent]
        exact beq_of_eq32 rfl hx32 hax2' hta32 hcmp
      xcut (.sn g ta)
      case pre =>
        refine ⟨hLR2 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hf, hi', dom, body, hv2, ?_⟩
        show _ = inferSpineDHF2 (K y.fe n y.e) y.fe y.a.d body (pend W g (s.regs.r13.toBitVec.toNat + 1))
          (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) g.σ
        rw [hM, drop_consD hi', spineD_pi_hit (K y.fe n y.e) y.fe y.a.d hv0 hm2' hmt, accOf_pushD hwi hi']
      case mem => slmemN
      case meas => omega
    ·
      rename_i hncmp
      have hmf : ∀ c', g.σ.store.viewE? dom = some (.bvar c') →
          domMatchSl g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat) ta = false := by
        intro c' hc'
        rw [hvd] at hc'
        cases hc'
        rw [domSl_bvar hsz0 hlbr hvd hcs hent]
        exact bne_of_ne32 rfl hx32 hax2' hta32 hncmp
      xcut (.sm g ta)
      case pre =>
        exact ⟨⟨hLR2 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hf, hi', hlv2, dom, body, σ₀,
          hv0, hv2, hM, hm2'⟩, bvarMiss_of W hv2 hmf⟩
      case mem => slmemS
      case meas => omega
  ·
    rename_i _ _ htag _
    rw [hdomU] at htag
    have hnb : ∀ c, g.σ.store.viewE? dom ≠ some (.bvar c) := by
      intro c hc; rw [hvd] at hc; cases hc; exact tag1_not_bvar hok2 hvd htag c rfl
    xcut (.sm g ta)
    case pre =>
      exact ⟨⟨hLR2 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hf, hi', hlv2, dom, body, σ₀,
        hv0, hv2, hM, hm2'⟩, bvarMiss_nb W hv2 hnb⟩
    case mem => slmemS
    case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
