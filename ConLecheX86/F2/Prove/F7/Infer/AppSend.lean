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

/-- An owned region is its first `i` bytes beside the rest, at the address `b` the rest starts at. -/
theorem mr_cons (a b : BitVec 64) (i n : Nat) (hab : b.toNat = a.toNat + i) (hn : i ≤ n)
    (htop : a.toNat + n ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion b (n - i) := by
  have := memRegion_split a i (n - i) (by omega)
  rw [show i + (n - i) = n by omega] at this
  rw [this]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The arm's buffer given back** (the frame's layout): the stack area below `sp`, the six words of the frame at
`bp - 48 .. bp - 8`, the `k` argument cells at `bp` (ending at `sp + nd`) and the `nd - 48 - 4 k` bytes at `sp` are
the stack area below `sp + nd`. -/
theorem frame_free2 {lo sp bp : BitVec 64} {nd k : Nat} (L : List (BitVec 32)) (hL : L.length = k)
    (hbp : bp.toNat + 4 * k = sp.toNat + nd) (hk : 4 * k + 48 ≤ nd) (hlo : lo.toNat ≤ sp.toNat)
    (htop : sp.toNat + nd < 2 ^ 64) :
    memRegion lo (sp.toNat - lo.toNat) ∗ (memRegion (bp - 48#64) 8 ∗ memRegion (bp - 40#64) 8 ∗
        memRegion (bp - 32#64) 8 ∗ memRegion (bp - 24#64) 8 ∗ memRegion (bp - 16#64) 8 ∗
        memRegion (bp - 8#64) 8 ∗ X86WP.Heap.pointsToWords32 bp L ∗
        memRegion sp (nd - 48 - 4 * k)) ⊢
      memRegion lo (sp.toNat + nd - lo.toNat) := by
  have hb48 : (bp - 48#64).toNat = sp.toNat + (nd - 48 - 4 * k) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t40 : (bp - 40#64).toNat = (bp - 48#64).toNat + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t32 : (bp - 32#64).toNat = (bp - 40#64).toNat + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t24 : (bp - 24#64).toNat = (bp - 32#64).toNat + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t16 : (bp - 16#64).toNat = (bp - 24#64).toNat + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t8 : (bp - 8#64).toNat = (bp - 16#64).toNat + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t0 : bp.toNat = (bp - 8#64).toNat + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [mr_cons lo sp (sp.toNat - lo.toNat) (sp.toNat + nd - lo.toNat) (by omega) (by omega) (by omega),
    show sp.toNat + nd - lo.toNat - (sp.toNat - lo.toNat) = nd by omega,
    mr_cons sp (bp - 48#64) (nd - 48 - 4 * k) nd hb48 (by omega) (by omega),
    show nd - (nd - 48 - 4 * k) = 48 + 4 * k by omega,
    mr_cons (bp - 48#64) (bp - 40#64) 8 (48 + 4 * k) t40 (by omega) (by omega),
    mr_cons (bp - 40#64) (bp - 32#64) 8 (48 + 4 * k - 8) t32 (by omega) (by omega),
    mr_cons (bp - 32#64) (bp - 24#64) 8 (48 + 4 * k - 8 - 8) t24 (by omega) (by omega),
    mr_cons (bp - 24#64) (bp - 16#64) 8 (48 + 4 * k - 8 - 8 - 8) t16 (by omega) (by omega),
    mr_cons (bp - 16#64) (bp - 8#64) 8 (48 + 4 * k - 8 - 8 - 8 - 8) t8 (by omega) (by omega),
    mr_cons (bp - 8#64) bp 8 (48 + 4 * k - 8 - 8 - 8 - 8 - 8) t0 (by omega) (by omega),
    show 48 + 4 * k - 8 - 8 - 8 - 8 - 8 - 8 = 4 * k by omega]
  have hw : X86WP.Heap.pointsToWords32 bp L ⊢ memRegion bp (4 * k) := by
    rw [← hL]; exact words32_region L bp (by omega)
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hw)))))))) ?_
  exact Entails.of_eq (by ac_rfl)

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

set_option maxHeartbeats 4000000 in
theorem r_send {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    {nr : Nat} (hnr : nr + 512 ≤ cStackSlack)
    (hrr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W)
    (hret : ConLecheX86.F2.Prove.F7.Infer.Body.RetGoal L W K n y R ra t) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.send g) := by
  xenter hk
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hwi, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hik', hM⟩ := hpre
  simp only [LoopMem, KCells_eq, free24] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, -, -, -, hty32⟩ := live_facts hok hlty
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK (s.regs.rbp.toBitVec - 48#64) 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  rw [← h15', ← h14']
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  rw [arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat hwi hik rfl,
    ← xcells_rr s.regs.rbx.toBitVec.toNat _ _ 0]
  have h32p : ∀ a ∈ accOf g.args g.w s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => h32 a (accOf_mem ha)
  have hlo8 : y.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hnr; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  xrun hk
  xcallK hrr with (kargs W y g.x g.σ g.φ
      (⟨s.regs.rbx.toBitVec.toNat, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64,
        (accOf g.args g.w s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32), 0⟩ : RangeA))
      (frame := F1)
  case hmem =>
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨zx32 rfl hty32, rfl, ?_, rfl, ?_, dec_of_live hok.wf hlty,
      dec_of_live32 hok.wf hlargs.acc h32p⟩
    · show (s.regs.r13.toBitVec - BitVec.ofNat 64 g.w).toNat = _
      rw [sub_toNat hwi, List.length_map, accOf_length hwi hik]
    · show 4 * ((accOf g.args g.w _).map (BitVec.ofNat 32)).length ≤
        (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
      rw [List.length_map, accOf_length hwi hik]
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
    rw [List.length_map, accOf_length hwi hik]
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
    have hm1' : instListRevHF2 s.regs.rbx.toBitVec.toNat (pend W g s.regs.r13.toBitVec.toNat) 0 g.σ
        = .ok (v1, σ1) := by
      rw [← range_model s.regs.rbx.toBitVec.toNat (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32p]
      exact hm1
    xrun hk stops ["infer_body__ret"]
    intro m hm'
    have htnd : (t.regs.rsp.toBitVec - 88#64).toNat = s.regs.rsp.toBitVec.toNat + g.nd := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega
    have hrsp' : BitVec.ofNat 64 g.nd + s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [htnd]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega
    refine runs_trans (hret v1 σ1 x1 φ1 _ ?_ m ?_) (fun st hst => Runs.done (Or.inl hst))
    · exact ⟨hrsp', rfl, hkept, h14, h15, hax1,
        ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hM.trans hm1', hlv1, hrep1, hgeo.trans hgeo1,
        hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩
    have ff := frame_free2 (lo := y.lo) (sp := s.regs.rsp.toBitVec) (bp := s.regs.rbp.toBitVec) (nd := g.nd)
      (g.args.map (BitVec.ofNat 32)) (List.length_map ..) (by omega) hnd (by unfold cStackSlack at hslack; omega)
      (by unfold cStackSlack at hslack; omega)
    rw [arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat hwi hik rfl,
      ← xcells_rr s.regs.rbx.toBitVec.toNat _ _ 0] at ff
    delta RetMem
    simp only [KCells_eq]
    rw [← h15', ← h14', htnd]
    exact SepProp.Satisfies.mono (entails_trans (by xent) (entails_trans (sepConj_mono_left ff) (by xent))) hm'

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
