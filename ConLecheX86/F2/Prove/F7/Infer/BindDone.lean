import ConLecheX86.F2.Prove.F7.Infer.BindCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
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
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

/-- An entailment through a frame: the atoms `A` of `P` (found by `xent`, rest `F`) become `B`. -/
theorem dn_frame {P A B F Q : SepProp} (hl : A ⊢ B) (he : P ⊢ A ∗ F) (h : B ∗ F ⊢ Q) : P ⊢ Q :=
  SepProp.entails_trans he (SepProp.entails_trans (sepConj_mono_left hl) h)

/-- Two adjacent regions are one. -/
theorem dn_join {a b : BitVec 64} {i j : Nat} (hb : b = a + BitVec.ofNat 64 i) (hij : i + j ≤ 2 ^ 64) :
    memRegion a i ∗ memRegion b j ⊢ memRegion a (i + j) := by
  rw [memRegion_split a i j hij, hb]
  exact SepProp.entails_refl _

/-- A list of 32-bit cells is a region of `4 * length` bytes. -/
theorem dn_words32 : ∀ (ws : List (BitVec 32)) (a : BitVec 64), 4 * ws.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: ws, a, h => by
    have hl : 4 * ws.length + 4 ≤ 2 ^ 64 := by simp only [List.length_cons] at h; omega
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by omega]
    refine SepProp.entails_trans (sepConj_mono_right (dn_words32 ws _ (by omega))) ?_
    refine SepProp.entails_trans (sepConj_mono_left ?_) (dn_join rfl (by omega))
    rw [memRegion_four]
    exact sepExists_intro (P := fun w => a ↦₃₂ w) v

theorem dn_buf {r q : BitVec 64} {nm c : Nat} {v0 v1 v2 v3 v4 : BitVec 64} {fw sw : List (BitVec 32)}
    (hq : q = r + 48#64) (hfw : fw.length = nm) (hsw : sw.length = nm) (hc : 48 + 8 * nm ≤ c) (hc' : c ≤ 2 ^ 64) :
    (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗ ((r + 32#64) ↦₆₄ v4) ∗
      memRegion (r + 40#64) 8 ∗ X86WP.Heap.pointsToWords32 q fw ∗
      X86WP.Heap.pointsToWords32 (q + BitVec.ofNat 64 (4 * nm)) sw ∗
      memRegion (q + BitVec.ofNat 64 (8 * nm)) (c - 48 - 8 * nm) ⊢ memRegion r c := by
  have hs := dn_words32 sw (q + BitVec.ofNat 64 (4 * nm)) (by omega)
  have hf := dn_words32 fw q (by omega)
  rw [hsw] at hs
  rw [hfw] at hf
  have j1 : memRegion (q + BitVec.ofNat 64 (4 * nm)) (4 * nm) ∗
      memRegion (q + BitVec.ofNat 64 (8 * nm)) (c - 48 - 8 * nm) ⊢
      memRegion (q + BitVec.ofNat 64 (4 * nm)) (4 * nm + (c - 48 - 8 * nm)) := by
    refine dn_join ?_ (by omega)
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have j2 : memRegion q (4 * nm) ∗ memRegion (q + BitVec.ofNat 64 (4 * nm)) (4 * nm + (c - 48 - 8 * nm)) ⊢
      memRegion q (4 * nm + (4 * nm + (c - 48 - 8 * nm))) := dn_join rfl (by omega)
  have j3 : memRegion (r + 40#64) 8 ∗ memRegion q (4 * nm + (4 * nm + (c - 48 - 8 * nm))) ⊢
      memRegion (r + 40#64) (8 + (4 * nm + (4 * nm + (c - 48 - 8 * nm)))) := by
    refine dn_join ?_ (by omega)
    rw [hq, BitVec.add_assoc]; rfl
  have c4 := cell_region (r + 32#64) (r + 40#64) v4 (8 + (4 * nm + (4 * nm + (c - 48 - 8 * nm))))
    (by rw [BitVec.add_assoc]; rfl) (by omega)
  have c3 := cell_region (r + 24#64) (r + 32#64) v3 (8 + (8 + (4 * nm + (4 * nm + (c - 48 - 8 * nm)))))
    (by rw [BitVec.add_assoc]; rfl) (by omega)
  have c2 := cell_region (r + 16#64) (r + 24#64) v2 (8 + (8 + (8 + (4 * nm + (4 * nm + (c - 48 - 8 * nm))))))
    (by rw [BitVec.add_assoc]; rfl) (by omega)
  have c1 := cell_region (r + 8#64) (r + 16#64) v1
    (8 + (8 + (8 + (8 + (4 * nm + (4 * nm + (c - 48 - 8 * nm)))))))
    (by rw [BitVec.add_assoc]; rfl) (by omega)
  have c0 := cell_region r (r + 8#64) v0
    (8 + (8 + (8 + (8 + (8 + (4 * nm + (4 * nm + (c - 48 - 8 * nm))))))))
    rfl (by omega)
  rw [show 8 + (8 + (8 + (8 + (8 + (8 + (4 * nm + (4 * nm + (c - 48 - 8 * nm)))))))) = c by omega] at c0
  refine SepProp.entails_trans ?_ c0
  refine sepConj_mono_right (SepProp.entails_trans ?_ c1)
  refine sepConj_mono_right (SepProp.entails_trans ?_ c2)
  refine sepConj_mono_right (SepProp.entails_trans ?_ c3)
  refine sepConj_mono_right (SepProp.entails_trans ?_ c4)
  refine sepConj_mono_right (SepProp.entails_trans ?_ j3)
  refine sepConj_mono_right (SepProp.entails_trans ?_ j2)
  refine SepProp.entails_trans (sepConj_mono_left hf) (sepConj_mono_right ?_)
  exact SepProp.entails_trans (sepConj_mono_left hs) j1

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (P : Handle) (pw : BitVec 64)

theorem bmem_ret {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64} {t : MachineData}
    {xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φc : Nat} {r q : BitVec 64} {pi : Bool} {nm : Nat} {fw sw : List (BitVec 32)}
    {w24 w16 : BitVec 64} (hr : r.toNat + cOf nm + 88 = t.regs.rsp.toBitVec.toNat) (hq : q = r + 48#64)
    (hlo : y.lo.toNat ≤ r.toNat) (hfw : fw.length = nm) (hsw : sw.length = nm) (hc : 48 + 8 * nm ≤ cOf nm) :
    BMem W pw y R ra t xc φc r q pi nm fw sw w24 w16 ⊢ RetMem W y R ra t xc φc := by
  have ht := t.regs.rsp.toBitVec.isLt
  have hb := dn_buf (v0 := BitVec.ofNat 64 (cOf nm)) (v1 := BitVec.ofNat 64 nm) (v2 := BitVec.ofNat 64 (armTag pi))
    (v3 := w24) (v4 := w16) hq hfw hsw hc (by omega)
  have hj : memRegion y.lo (r.toNat - y.lo.toNat) ∗ memRegion r (cOf nm) ⊢
      memRegion y.lo ((t.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat) := by
    have e : (t.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat = r.toNat - y.lo.toNat + cOf nm := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e]
    refine dn_join ?_ (by omega)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine dn_frame (F := ?f0) (pointsTo64_memRegion (r + 40#64) pw) ?e0 ?_
  case e0 =>
    simp only [BMem]
    xent
  refine dn_frame (F := ?f1) hb ?e1 ?_
  case e1 => xent
  refine dn_frame (F := ?f2) hj ?e2 ?_
  case e2 => xent
  simp only [RetMem, bKCells_eq]
  xent

/-- `infer_body__bdone`: `rax := ebx`, `rsp += cOf nm` (the cell at `-48(%rbp)`), jump to `infer_body__ret`: the
buffer and the stack area below it fold back into `memRegion lo (t.rsp - 88 - lo)`, the locals into `BFrame`. -/
theorem r_done {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (hret : RetGoalW L W K pi P n y R ra t) (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm v : Nat) (fl : Bool) (fw sw : List (BitVec 32))
    (w24 w16 : BitVec 64) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.done σc xc φc nm v fl fw sw w24 w16) := by
  xenter hk
  obtain ⟨⟨hsz, hrbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx,
    hmod, hl, hfw, hsw, hn1, hnF⟩ := hpre
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hnmB : nm ≤ 16777217 := by rw [peelFuel_val] at hnF; omega
  have hc48 : 48 + 8 * nm ≤ cOf nm := by unfold cOf; omega
  have hlob : y.lo.toNat + (88 + cOf nm) ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hbr, hbw⟩ : StackAt (88 + cOf nm) t.regs.rsp.toBitVec := harea.guard hlob
  have hbase : t.regs.rsp.toBitVec - BitVec.ofNat 64 (88 + cOf nm) = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hbase] at hbr hbw
  have htLt := t.regs.rsp.toBitVec.isLt
  have hrbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 48 := by
    rw [hrbp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hv32 : v < 2 ^ 32 := hl.lt32 hrep.1.wf
  have hfold := bmem_ret W pw (y := y) (R := R) (ra := ra) (xc := xc) (φc := φc) (pi := pi) (w24 := w24) (w16 := w16)
    hsz hrbp (by omega) hfw hsw hc48
  simp only [BMem] at hfold ⊢
  xrun hk stops ["infer_body__ret"]
  have h0 : (s.regs.rbp.toBitVec - 48#64 - s.regs.rsp.toBitVec).toNat = 0 := by
    rw [hrbp]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine exit_runs (fun m hm' => runs_trans (hret (v, fl) (putCtx σc y.σ.store.ctx) xc φc _ ?_ m (SepProp.Satisfies.mono hfold hm'))
    (fun st hst => Runs.done (Or.inl hst)))
  refine ⟨?_, by first | rfl | exact hdf, hkept, h14, h15, ?_, ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64,
    hi32⟩, hmod, hl, hcf.rep _ hrep, hG, hX.back, hφ, hX_pk⟩
  · show BitVec.ofNat 64 (cOf nm) >>> (8 * (s.regs.rbp.toBitVec - 48#64 - s.regs.rsp.toBitVec).toNat) +
        s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64
    rw [h0, Nat.mul_zero, BitVec.ushiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hbx

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind
