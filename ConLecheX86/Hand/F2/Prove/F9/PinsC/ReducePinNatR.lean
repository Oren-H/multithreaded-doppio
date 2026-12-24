import ConLecheX86.F2.Prove.F9.PinsC.ReducePinNat
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinCutsR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt LpsAt CVAt)
namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin
private abbrev DataP2 {T : Tables2} (S B : BitVec 64) (d : DeclImg) (ea : BitVec 64) (k : Nat) (x0 : QX T)
    (F0 : SepProp) : SepProp :=
  (((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗ ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗
    ((S + 1112#64) ↦₆₄ d.bb) ∗ ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗
    ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
    (((ea + 8#64) ↦₃₂ (d.dw.getD (4 * k + 1) 0#64).extractLsb' 0 32) ∗
      ((ea + 12#64) ↦₃₂ (d.dw.getD (4 * k + 1) 0#64).extractLsb' 32 32) ∗
      ((ea + 16#64) ↦₃₂ (d.dw.getD (4 * k + 2) 0#64).extractLsb' 0 32) ∗
      ((ea + 20#64) ↦₃₂ (d.dw.getD (4 * k + 2) 0#64).extractLsb' 32 32) ∗
      ((d.db ↦₆₄* d.dw.take (4 * k + 1)) ∗ ((ea + 24#64) ↦₆₄* d.dw.drop (4 * k + 3)))) ∗
    (d.bb ↦₆₄* d.bw)) ∗
  ((StoreCells2 B S x0.img ∗ T.cells S x0.tv ∗ EnvCells S x0.e ∗ FuelCell S x0.f ∗ LimitCell S x0.lim ∗
      X86WP.Heap.pointsToWords32 (S + 8192#64) x0.hs ∗ WalkArea S x0.gen x0.wb x0.ws) ∗ F0)
private theorem dataP_BH2 {T : Tables2} (S B : BitVec 64) (d : DeclImg) (ea : BitVec 64) (k : Nat) (x0 : QX T)
    (F0 : SepProp) :
    DataP2 S B d ea k x0 F0 ⊢ (d.bb ↦₆₄* d.bw) ∗ X86WP.Heap.pointsToWords32 (S + 8192#64) x0.hs ∗ anyHeap := by
  unfold DataP2
  refine comb ?_ (drop_r ?_)
  · repeat (first | exact pick_end _ | refine drop_l ?_)
  · repeat (first | exact pick_l | refine drop_l ?_)
variable [XHost] {A : ArmsIR}
section Regions
variable {k : Nat} (hk : XInfixAt code k) {T : Tables2} (H : RPHR A T)
  (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H
set_option maxHeartbeats 8000000 in
/-- **`stored`, Nat**: `pin_matches` against `BI_PIN_REDUCE_NAT`, then `find`. -/
theorem krn_storedR : ∀ q : KG T, q.b = true → (kcutsR A x R ra t).Region (KPostR x R ra t) (.stored q) := by
  intro q hb
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hbx, h12, h13, hv32, hcall⟩, hspl, hdi, hcx⟩ := hpre
  have hcall' := hcall
  obtain ⟨h14, h15, hk32, hrec, hrr, hname, hlo, hneed, ⟨hAcc, hdacc⟩, hsa, hal⟩ := hcall'
  have hspl' := hspl
  obtain ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hacc0, hclose0, hmake0, -⟩ := hspl
  simp only [calleeNeed] at hneed
  obtain ⟨hkn, hshape, hrat, hlive⟩ := hrec
  have hw : 4 * x.a.k + 2 < x.d.dw.length := by
    obtain ⟨h1, h2, h3⟩ := hshape; lia
  have hea : x.d.db + BitVec.ofNat 64 (8 * (4 * x.a.k)) = s.regs.rbx.toBitVec := by
    rw [hbx, show 8 * (4 * x.a.k) = 32 * x.a.k by lia]
  have hrat' := hrat
  rw [hrr] at hrat'
  obtain ⟨hw0, hcv, hval, hw3⟩ := hrat'
  have hTop' := H.hTop x ⟨hkn, hshape, hrat, hlive⟩
  have hroom : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := t.regs.rsp.toBitVec.isLt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [KMemR, KStackR, DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), decl_split x.d.db _ x.d.dw x.a.k hw hea, hS0, hB0,
    ← h14, ← h15, ← h14', ← h15']
  obtain ⟨hwS, hwD, hwB⟩ := hdacc
  have hr1112 : RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by
    rw [h14', h14]; exact RdOK.of_wr (hwS.sub 1112 8 (by lia))
  obtain ⟨hqs, hqt, hqe, hqh, hqw⟩ := hacc0
  have hhl : q.x0.hs.length = 4096 := hrep0.pins.1
  have hrH : ∀ i, i < 4096 → RdOK (s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * i)) 4 := by
    intro i hi; rw [h14', h14, ← hS0]; exact hqh.sub (4 * i) 4 (by rw [hhl]; lia)
  have hr8204 : RdOK (s.regs.r14.toBitVec + 8204#64) 4 := by
    have := hrH 3 (by decide); rwa [BitVec.add_assoc] at this
  have hrD : ∀ o, o + 4 ≤ 24 → RdOK (s.regs.rbx.toBitVec + BitVec.ofNat 64 o) 4 := by
    intro o ho; rw [← hea]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hwD.sub _ 4 (by lia)
  have hr12 := hrD 12 (by decide)
  have hr16 := hrD 16 (by decide)
  have hst : StackAt 32 t.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨-, hwr32⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hL1 := lps_addr x.d.bb (x.d.dw.getD (4 * x.a.k + 1) 0#64)
  have hcx' : s.regs.rcx.toBitVec = s.regs.r14.toBitVec + 13824#64 := by
    rw [hcx, hb, h14', h14]; rfl
  have hcv' := hcv
  obtain ⟨hnm, hlps, hty⟩ := hcv'
  xrun hk
  xcallHe H.hPM with (⟨⟨(x.d.dw.getD (4 * x.a.k + 1) 0#64).extractLsb' 0 32,
      (x.d.dw.getD (4 * x.a.k + 2) 0#64).extractLsb' 0 32,
      x.d.bb + BitVec.setWidth 64 ((x.d.dw.getD (4 * x.a.k + 1) 0#64).extractLsb' 32 32) <<< 3,
      s.regs.r14.toBitVec + 13824#64,
      ((h32 x.d.bw).drop (2 * ((x.d.dw.getD (4 * x.a.k + 1) 0#64).toNat / 2 ^ 32) + 1)).take q.cv.lps.length,
      q.x0.hs.getD 1409 0#32, q.x0.hs.getD 1410 0#32, []⟩,
    DataP2 s.regs.r14.toBitVec s.regs.r15.toBitVec x.d s.regs.rbx.toBitVec x.a.k q.x0 q.F0⟩ : PMO)
    (frame := F1)
  case hd => decide
  case hmem =>
    simp only [pinMatchesOC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xentU
  case hal => dsimp only; rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [pinMatchesOC, pinMatchesC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [hdi]; exact sw32_sw64 _, trivial, sw32_sw64 _, hcx', ?_, by simp⟩, ?_⟩
    · rw [lps_cells_len hlps hTop', ← hlps.2.1]
      exact Nat.mod_lt _ (by decide)
    · refine pm_of (B := x.d.bb ↦₆₄* x.d.bw)
        (H := X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) q.x0.hs) (dataP_BH2 _ _ _ _ _ _ _) ?_ ?_
      · dsimp only
        rw [lps_cells_len hlps hTop', hL1]
        exact lps_cells hlps hTop'
      · dsimp only
        have hc := pin_cells (s.regs.r14.toBitVec + 8192#64) q.x0.hs 1408 (by lia)
        have e1 : s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 1408) = s.regs.r14.toBitVec + 13824#64 := by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e0 : q.x0.hs.getD (1408 + 3) 0#32 = BitVec.ofNat 32 0 := by
          have := (dec_BI_PIN_REDUCE_NAT hrep0.pins).2.2
          apply BitVec.eq_of_toNat_eq; simpa [hslot] using this
        rw [e1, e0] at hc
        simp only [List.length_nil, X86WP.Heap.pointsToWords32_nil, emp_sepConj]
        exact hc
  case hacc =>
    simp only [pinMatchesOC, pinMatchesC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, ?_, fun j hj => absurd hj (by simp)⟩
    · rw [lps_cells_len hlps hTop', hL1]
      obtain ⟨hb', -, -⟩ := hlps
      simp only [ConLecheX86.Prove.F1.Decl.lpsWords] at hb'
      exact hwB.sub _ _ (by lia)
    · have hq : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * q.x0.hs.length) := by
        rw [h14', h14, ← hS0]; exact hqh
      have := hq.sub 5636 12 (by lia)
      rwa [show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 5636 = s.regs.r14.toBitVec + 13824#64 + 4#64 by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  case hstk =>
    simp only [Reg64s.get64]
    rw [hrsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact (hsa.below (n := 32) (by lia)).guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s' hends; exact hends.elim
  case hret =>
    intro s1 hres1
    simp only [pinMatchesOC, pinMatchesC, DataP2] at hres1 ⊢
    xrun hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
    ·
      have hC : BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.a.k + 1) 0#64) = q.x0.hs.getD 1409 0#32 ∧
          BitVec.extractLsb' 0 32 (x.d.dw.getD (4 * x.a.k + 2) 0#64) = q.x0.hs.getD 1410 0#32 ∧
            List.take q.cv.lps.length
                (List.drop (2 * ((x.d.dw.getD (4 * x.a.k + 1) 0#64).toNat / 2 ^ 32) + 1) (h32 x.d.bw)) = [] := by
        refine Classical.byContradiction (fun hn => ?_)
        have e : s1.regs.rax.toBitVec = 0#64 := hres1.trans (if_neg hn)
        have hz := ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false›
        rw [e] at hz
        exact absurd hz (by decide)
      have hpm : pinMatchesM q.x0.hs (pOp q.b) q.cv.name q.cv.type q.cv.lps = true := by
        rw [hb]; exact pm_true hcv hTop' (slots_op hrep0.pins true).2.2 hC
      xcut (KCutR.find q q.x0)
      · exact ⟨⟨hrsp, hbp, h14', h15', rfl, hkept, hbx, h12, h13, hv32, hcall⟩, hspl', checkStep_refl _, hrep0,
          hpm, by rw [hb]; rfl⟩
      · simp only [KMemR, KStackR, DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
        rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), decl_split x.d.db _ x.d.dw x.a.k hw hea, hS0, hB0,
          ← h14, ← h15, ← h14', ← h15']
        xsep hm
    ·
      exfalso
      have h := ‹BitVec.setWidth 32 s.regs.r12.toBitVec = 0#32›
      rw [h12, hb] at h
      exact absurd h (by decide)
set_option maxHeartbeats 8000000 in
/-- **`find`, Nat**: `env_find(BI_N_NAT)`, the kind check, `pin_matches` against `BI_PIN_NAT`,
then `guard`. -/
theorem krn_findR : ∀ (q : KG T) (xc : QX T), q.b = true →
    (kcutsR A x R ra t).Region (KPostR x R ra t) (.find q xc) := by
  intro q xc hb
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hbx, h12, h13, hv32, hcall⟩, hspl, hcs, hrepc, hpm, hdi⟩ := hpre
  have hcall' := hcall
  obtain ⟨h14, h15, hk32, hrec, hrr, hname, hlo, hneed, ⟨hAcc, hdacc⟩, hsa, hal⟩ := hcall'
  have hspl' := hspl
  obtain ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hacc0, hclose0, hmake0, -⟩ := hspl
  have hcs' := hcs
  obtain ⟨hcS, hcB, hcst, hcimg, hctv, hcV, hcenv, hce, hchs, hcf, hclim, hcwb, hclo, -⟩ := hcs'
  simp only [calleeNeed] at hneed
  have hroom : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := t.regs.rsp.toBitVec.isLt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have haccc : QAcc xc := qacc_step hcs hacc0
  have hxS : xc.S = s.regs.r14.toBitVec := by rw [hcS, hS0, ← h14, h14']
  have hxB : xc.B = s.regs.r15.toBitVec := by rw [hcB, hB0, ← h15, h15']
  simp only [KMemR, KStackR, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), hxS, hxB]
  have hst : StackAt 32 t.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨-, hwr32⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  xcallHe H.hEF with (⟨xc.st, xc.V, xc.img, xc.e, hslot xc.hs 3, 0, xc.f⟩ : ConLecheX86.F2.Prove.Env.FindArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xentU
  case hal => rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [F2.Prove.Env.envFindC, ConLecheX86.F2.Prove.Env.FindPre, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hrepc.img, hrepc.env, ConLecheX86.Prove.F9.PinsB.node_of_decodeN (slots_el hrepc.pins true).2, ?_⟩,
      hrepc.fuel⟩
    rw [hdi, hb, hchs]
    simp only [hslot, sEl, if_true, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := (q.x0.hs.getD 3 0#32).isLt; lia)
  case hacc =>
    simp only [F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [← hxS, ← hxB]; exact ⟨haccc.1, haccc.2.2.1⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hrsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact (hsa.below (n := 32) (by lia)).guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [F2.Prove.Env.envFindC, afterCall, MachineData.noMem] at hres1
    simp only [F2.Prove.Env.envFindC]
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun f' hf' => ?_)
    simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
    obtain ⟨hres, hdi1, h91, h101, h111⟩ := hres1
    cases hfv : EnvV.findV xc.st xc.V (hslot xc.hs 3) with
    | none =>
      rw [hfv] at hres
      obtain ⟨hax, hdx1⟩ := hres
      xrun hk
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' (by first | rfl | exact hdf) hkept, by xdrop hm⟩
    | some cN =>
      rw [hfv] at hres
      have hne0 : s1.regs.rax.toBitVec ≠ 0#64 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrepc.env hres
      obtain ⟨Ab, ws, Rest, o, lim, hEnv, hax, hdx, hcr, hlim, hg, hRA⟩ :=
        crec_of hrepc.env haccc.2.2.1 hres s.regs.r14.toBitVec
      rw [hEnv]
      have ho6 : o + 6 ≤ ws.length := by have := hcr.1; lia
      have haxN : s1.regs.rax.toBitVec.toNat = Ab.toNat + 8 * o := by
        rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : 8 * o < 2 ^ 64),
          Nat.mod_eq_of_lt (by lia)]
      have hrd : ∀ off len, 8 * o + off + len ≤ 8 * ws.length →
          RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 off) len := by
        intro off len h
        have := hRA.sub (8 * o + off) len h
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hax] at this
        exact this
      have hr0 : RdOK s1.regs.rax.toBitVec 1 := by
        have := hrd 0 1 (by lia); simpa using this
      have hr8 : RdOK (s1.regs.rax.toBitVec + 8#64) 4 := hrd 8 4 (by lia)
      have hr12 : RdOK (s1.regs.rax.toBitVec + 12#64) 4 := hrd 12 4 (by lia)
      have hr16 : RdOK (s1.regs.rax.toBitVec + 16#64) 4 := hrd 16 4 (by lia)
      have hhl : xc.hs.length = 4096 := hrepc.pins.1
      have hqh : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * xc.hs.length) := by rw [← hxS]; exact haccc.2.2.2.1
      have hr8544 : RdOK (s.regs.r14.toBitVec + 8544#64) 4 := by
        have := hqh.sub (4 * 88) 4 (by lia); rwa [BitVec.add_assoc] at this
      have i0 : (s1.regs.rax.toBitVec - Ab).toNat / 8 = o := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have i8 : (s1.regs.rax.toBitVec + 8#64 - Ab).toNat / 8 = o + 1 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have i12 : (s1.regs.rax.toBitVec + 12#64 - Ab).toNat / 8 = o + 1 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have i12m : (s1.regs.rax.toBitVec + 12#64 - Ab).toNat % 8 = 4 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have i16 : (s1.regs.rax.toBitVec + 16#64 - Ab).toNat / 8 = o + 2 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have hl := lpsAt_of_list hcr.2.2.1
      xrun hk
      ·
        xend
        exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' (by first | rfl | exact hdf) hkept, by xdrop hm⟩
      ·
        exfalso
        have h := ‹BitVec.setWidth 32 s.regs.r12.toBitVec = 0#32›
        rw [h12, hb] at h
        exact absurd h (by decide)
      ·
        have hk4 := ‹BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD ((s1.regs.rax.toBitVec - Ab).toNat / 8) 0#64)) = 4#32›
        rw [i0] at hk4
        have hkind : ckOf cN = 4 := by
          rw [← hcr.kind]
          have h := congrArg BitVec.toNat hk4
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          show (ws.getD o 0#64).toNat / 2 ^ 0 % 2 ^ 8 = 4
          lia
        rw [i8, i12, i12m, i16]
        xcallHe H.hPM with (⟨⟨BitVec.setWidth 32 (ws.getD (o + 1) 0#64), BitVec.setWidth 32 (ws.getD (o + 2) 0#64),
            Ab + BitVec.ofNat 64 (8 * fld (ws.getD (o + 1) 0) 32 32), s.regs.r14.toBitVec + 9088#64,
            ((h32 ws).drop (2 * fld (ws.getD (o + 1) 0) 32 32 + 1)).take cN.cv.lps.length,
            xc.hs.getD 225 0#32, xc.hs.getD 226 0#32, []⟩,
          (Ab ↦₆₄* ws) ∗ X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) xc.hs⟩ : PMO)
          (frame := F2)
        case hd => decide
        case hmem =>
          simp only [pinMatchesOC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero]; xnormt; xentU
        case hal => rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => first | rfl | exact hdf
        case hargs =>
          simp only [pinMatchesOC, pinMatchesC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨⟨sw32_sw64 _, by rw [hdx]; exact lps_addr_env _ _, sw32_sw64 _, trivial, ?_, by simp⟩, ?_⟩
          · rw [lps_cells_len hl hlim, ← hl.2.1]
            exact Nat.mod_lt _ (by decide)
          · refine pm_of (B := Ab ↦₆₄* ws)
              (H := X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) xc.hs)
              (sepConj_mono_right (pick_end _)) ?_ ?_
            · dsimp only
              rw [lps_cells_len hl hlim]
              exact lps_cells hl hlim
            · dsimp only
              have hc := pin_cells (s.regs.r14.toBitVec + 8192#64) xc.hs 224 (by lia)
              have e1 : s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 224) =
                  s.regs.r14.toBitVec + 9088#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              have e0 : xc.hs.getD (224 + 3) 0#32 = BitVec.ofNat 32 0 := by
                have := (slots_el hrepc.pins true).1.2.2
                apply BitVec.eq_of_toNat_eq; simpa [hslot, pEl] using this
              rw [e1, e0] at hc
              simp only [List.length_nil, X86WP.Heap.pointsToWords32_nil, emp_sepConj]
              exact hc
        case hacc =>
          simp only [pinMatchesOC, pinMatchesC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨?_, ?_, fun j hj => absurd hj (by simp)⟩
          · rw [lps_cells_len hl hlim]
            have hb' := hl.1
            simp only [ConLecheX86.Prove.F1.Decl.lpsWords] at hb'
            exact hRA.sub _ _ (by lia)
          · have := hqh.sub (4 * 224 + 4) 12 (by lia)
            rwa [show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 224 + 4) =
              s.regs.r14.toBitVec + 9088#64 + 4#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
        case hstk =>
          simp only [Reg64s.get64]
          rw [hrsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact (hsa.below (n := 32) (by lia)).guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        case hend =>
          intro ra' a' s' hends; exact hends.elim
        case hret =>
          intro s2 hres2
          simp only [pinMatchesOC, pinMatchesC] at hres2 ⊢
          xrun hk
          ·
            xend
            exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' (by first | rfl | exact hdf) hkept, by xdrop hm⟩
          ·
            have hC2 : BitVec.setWidth 32 (ws.getD (o + 1) 0#64) = xc.hs.getD 225 0#32 ∧
                BitVec.setWidth 32 (ws.getD (o + 2) 0#64) = xc.hs.getD 226 0#32 ∧
                ((h32 ws).drop (2 * fld (ws.getD (o + 1) 0) 32 32 + 1)).take cN.cv.lps.length = [] := by
              refine Classical.byContradiction (fun hn => ?_)
              have e : s2.regs.rax.toBitVec = 0#64 := hres2.trans (if_neg hn)
              have hz := ‹(BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false›
              rw [e] at hz
              exact absurd hz (by decide)
            have hpm2 : pinMatchesM q.x0.hs (pEl q.b) cN.cv.name cN.cv.type cN.cv.lps = true := by
              rw [hb, ← hchs]
              exact pm_true_env hcr hlim (slots_el hrepc.pins true).1.2.2 hC2
            have hfind : q.x0.V.findV q.x0.st (hslot q.x0.hs (sEl q.b)) = some cN := by
              rw [hb, ← hcV, ← hcst, ← hchs]; exact hfv
            xcut (KCutR.guard q { xc with f := f' } cN)
            · exact ⟨⟨hrsp, hbp, h14', h15', (by first | rfl | exact hdf), hkept, hbx, h12, h13, hv32, hcall⟩,
                hspl', checkStep_fuel hcs hf', qrep_fuel hrepc hf', ⟨hpm, hfind, hkind, hpm2⟩,
                by rw [hb, ← hchs]; rfl⟩
            · simp only [KMemR, KStackR, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
              rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), hxS, hxB, hEnv]
              xsep hm
set_option maxHeartbeats 8000000 in
/-- **`guard`, Nat**: `pin_term_guard(BI_VAL_REDUCE_NAT)`, then `val`. -/
theorem krn_guardR : ∀ (q : KG T) (xc : QX T) (cN : CInfoH), q.b = true →
    (kcutsR A x R ra t).Region (KPostR x R ra t) (.guard q xc cN) := by
  intro q xc cN hb
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hbx, h12, h13, hv32, hcall⟩, hspl, hcs, hrepc, hchk, hdi⟩ := hpre
  have hcall' := hcall
  obtain ⟨h14, h15, hk32, hrec, hrr, hname, hlo, hneed, ⟨hAcc, hdacc⟩, hsa, hal⟩ := hcall'
  have hspl' := hspl
  obtain ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hacc0, hclose0, hmake0, -⟩ := hspl
  have hcs' := hcs
  obtain ⟨hcS, hcB, hcst, hcimg, hctv, hcV, hcenv, hce, hchs, hcf, hclim, hcwb, hclo, -⟩ := hcs'
  simp only [calleeNeed] at hneed
  have hroom : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := t.regs.rsp.toBitVec.isLt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have haccc : QAcc xc := qacc_step hcs hacc0
  have hxS : xc.S = s.regs.r14.toBitVec := by rw [hcS, hS0, ← h14, h14']
  have hxB : xc.B = s.regs.r15.toBitVec := by rw [hcB, hB0, ← h15, h15']
  have hxlo : xc.lo = x.lo := hclo.trans hlo0
  simp only [KMemR, KStackR]
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia)]
  have hst : StackAt 32 t.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨-, hwr32⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hhl : xc.hs.length = 4096 := hrepc.pins.1
  have hqh : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * xc.hs.length) := by rw [← hxS]; exact haccc.2.2.2.1
  have hr8544 : RdOK (s.regs.r14.toBitVec + 8544#64) 4 := by
    have := hqh.sub (4 * 88) 4 (by lia); rwa [BitVec.add_assoc] at this
  xrun hk
  xcallHe H.hTG with (⟨xc, hslot xc.hs 88⟩ : QArgs T Handle) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, hxlo]; xnormt; xentU
  case hal => rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hxS.symm, hxB.symm, ⟨?_, nodeE_of_decodeE (slots_val hrepc.pins true)⟩, hrepc, ?_⟩
    · rw [hdi, hb, hchs]
      simp only [hslot, sVal, if_true, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (q.x0.hs.getD 88 0#32).isLt; lia)
    · rw [hxlo, hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hacc =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨haccc, trivial, ?_⟩
    rw [hxlo, show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hsa.below (by lia)
  case hstk =>
    simp only [Reg64s.get64]
    rw [hrsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact (hsa.below (n := 32) (by lia)).guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [termGuardC, qC, sigE, afterCall, MachineData.noMem] at hres1
    simp only [termGuardC, qC, sigE]
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x' hx' => ?_)
    simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj, sepConj_emp]
    obtain ⟨hcs2, hrep2⟩ := hx'
    obtain ⟨bg, hbg, hrb⟩ := hres1
    have h2S : x'.S = s.regs.r14.toBitVec := hcs2.1.trans hxS
    have h2B : x'.B = s.regs.r15.toBitVec := hcs2.2.1.trans hxB
    have h2hs : x'.hs = xc.hs := hcs2.2.2.2.2.2.2.2.2.1
    simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
    rw [h2S, h2B, h2hs, hxlo]
    have hR : RdOK (s.regs.r14.toBitVec + 8544#64) 4 := by
      refine RdOK.within hqh ?_
      have e : s.regs.r14.toBitVec + 8544#64 - (s.regs.r14.toBitVec + 8192#64) = 352#64 := by
        rw [show s.regs.r14.toBitVec + 8544#64 = s.regs.r14.toBitVec + 8192#64 + 352#64 by
          rw [BitVec.add_assoc]; rfl]
        exact X86WP.bv_add_sub_cancel_left _ _
      have e2 : (352#64 : BitVec 64).toNat = 352 := rfl
      rw [e, e2]; lia
    clear hqh hr8544
    xrun hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' (by first | rfl | exact hdf) hkept, by xdrop hm⟩
    ·
      have htg : termGuardM q.x0 (hslot q.x0.hs (sVal q.b)) = some true := by
        cases bg with
        | false =>
          exfalso
          have e : s1.regs.rax.toBitVec = 0#64 := hrb
          have hz := ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false›
          rw [e] at hz
          exact absurd hz (by decide)
        | true =>
          rw [hb, ← hchs, ← termGuardM_congr hcst hcV]
          exact hbg
      xcut (KCutR.val q x' cN)
      · refine ⟨⟨hrsp, hbp, h14', h15', (by first | rfl | exact hdf), hkept, hbx, h12, h13, hv32, hcall⟩,
          hspl', checkStep_trans hcs hcs2, hrep2, hchk, htg, ?_, by rw [hb, ← hchs]; rfl⟩
        show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec) = _
        rw [h13]; exact zext_u32 hv32
      · simp only [KMemR, KStackR, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
        rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), h2S, h2B, h2hs]
        xsep hm
    ·
      exfalso
      have h := ‹BitVec.setWidth 32 s.regs.r12.toBitVec = 0#32›
      rw [h12, hb] at h
      exact absurd h (by decide)
end Regions
end ConLecheX86.F2.Prove.F9.PinsC.ReducePin
