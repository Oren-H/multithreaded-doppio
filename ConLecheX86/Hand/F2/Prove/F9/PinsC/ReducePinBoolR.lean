import ConLecheX86.F2.Prove.F9.PinsC.ReducePinBool
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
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
variable [XHost]
section Regions
variable {A : ArmsIR} {k : Nat} (hk : XInfixAt code k) {T : Tables2} (H : RPHR A T)
  (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H
set_option maxHeartbeats 4000000 in
/-- **The entry** (both cases). -/
theorem kr_entry_pfR : (kcutsR A (T := T) x R ra t).Region (KPostR x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨h14, h15, ⟨⟨hdi, hk32, hrec⟩, cv, v, hr, hname⟩, hlo, hneed⟩ := hargs'
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc'
  simp only [reducePinCR, amCR, ACellsR, MachineData.noMem] at hneed ⊢
  simp only [calleeNeed] at hneed
  have hrec' := hrec
  obtain ⟨hkn, hshape, hrat, hlive⟩ := hrec'
  have hw : 4 * x.a.k + 2 < x.d.dw.length := by
    obtain ⟨h1, h2, h3⟩ := hshape; lia
  have hea : x.d.db + BitVec.ofNat 64 (8 * (4 * x.a.k)) =
      x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 := by
    rw [hdi]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have := hshape.2.2; lia
  refine wpS_held (V := A.V x.S x.B x.σ x.g) (Rest := ?resthH) ?enthH (fun hH => ?_)
  case enthH =>
    try simp only [ACellsR]
    xent
  obtain ⟨x0, F0, hsplit, hS0, hB0, hst0, hV0, hlo0, hrep0, hacc0, hclose0, hmake0⟩ :=
    H.hP.split x.S x.B x.σ x.g x.lo hlo hH
  refine wpS_ent (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right hsplit)))) ?_
  rw [← hsp, stack_split x.lo s.regs.rsp.toBitVec 24 (by lia), region24]
  simp only [DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [decl_split x.d.db _ x.d.dw x.a.k hw hea, hS0, hB0, ← h14, ← h15]
  obtain ⟨hwS, hwD, hwB⟩ := hdacc
  have hr1080 : RdOK (s.regs.r14.toBitVec + 1080#64) 8 := by rw [h14]; exact RdOK.of_wr (hwS.sub 1080 8 (by lia))
  obtain ⟨hqs, hqt, hqe, hqh, hqw⟩ := hacc0 hA
  have hhl : x0.hs.length = 4096 := hrep0.pins.1
  have hr8420 : RdOK (s.regs.r14.toBitVec + 8420#64) 4 := by
    have := hqh.sub (4 * 57) 4 (by rw [hhl]; lia)
    rw [h14, ← hS0]; rwa [BitVec.add_assoc] at this
  have hrD : ∀ o, o + 4 ≤ 24 → RdOK (x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 +
      BitVec.ofNat 64 o) 4 := by
    intro o ho; rw [← hea]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hwD.sub _ 4 (by lia)
  have hr8 := hrD 8 (by decide)
  have hr20 := hrD 20 (by decide)
  have hst32 : StackAt 32 s.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd32, hwr32⟩ := hst32
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hKC : ∀ b, KCallR A x t (⟨b, cv, v, x0, F0⟩ : KG T) := fun b =>
    ⟨by rw [← h14', h14], by rw [← h15', h15], hk32, hrec, hr, hname, hlo, by rw [← hsp]; exact hneed,
      ⟨hA, hwS, hwD, hwB⟩, by rw [← hsp]; exact hsa, by rw [← hsp]; exact hal⟩
  have hSp : SplitOKR A x x.σ x.g x0 F0 := ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hacc0 hA, hclose0, hmake0, hH⟩
  have hv : BitVec.setWidth 64 ((x.d.dw.getD (4 * x.a.k + 2) 0#64).extractLsb' 32 32) = BitVec.ofNat 64 v ∧
      v < 2 ^ 32 := by
    have hrat' := hrat
    rw [hr] at hrat'
    obtain ⟨-, -, hval, -⟩ := hrat'
    have hval' : @Eq Nat ((x.d.dw.getD (4 * x.a.k + 2) 0#64).toNat / 2 ^ 32) v := hval
    have hlt := (x.d.dw.getD (4 * x.a.k + 2) 0#64).isLt
    have hv32 : @LT.lt Nat instLTNat v (2 ^ 32) := by lia
    refine ⟨?_, hv32⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    lia
  have hrbx : x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 =
      x.d.db + BitVec.ofNat 64 (32 * x.a.k) := by
    rw [← hea, show 32 * x.a.k = 8 * (4 * x.a.k) by lia]
  have hrsp : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hsp]
  xrun hk
  ·
    xcut (KCutR.stored (A := A) ⟨true, cv, v, x0, F0⟩)
    · refine ⟨?_, hSp, rfl, ?_⟩
      · exact ⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, rfl, hv.1, hv.2, hKC true⟩
      · show s.regs.r14.toBitVec + 13824#64 = x.S + BitVec.ofNat 64 (8192 + 4 * pOp true)
        rw [h14]; rfl
    · simp only [KMemR, KStackR, DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [decl_split x.d.db _ x.d.dw x.a.k hw hea, hS0, hB0, ← h14, ← h15, ← hbx, ← h12, ← h13,
        show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm
  ·
    xcut (KCutR.stored (A := A) ⟨false, cv, v, x0, F0⟩)
    · refine ⟨?_, hSp, rfl, ?_⟩
      · exact ⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, rfl, hv.1, hv.2, hKC false⟩
      · show s.regs.r14.toBitVec + 13952#64 = x.S + BitVec.ofNat 64 (8192 + 4 * pOp false)
        rw [h14]; rfl
    · simp only [KMemR, KStackR, DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [decl_split x.d.db _ x.d.dw x.a.k hw hea, hS0, hB0, ← h14, ← h15, ← hbx, ← h12, ← h13,
        show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm
set_option maxHeartbeats 4000000 in
/-- **`stored`, Bool**: `pin_matches` against `BI_PIN_REDUCE_BOOL`, then `find`. -/
theorem kr_stored_bool_pfR : ∀ q : KG T, q.b = false → (kcutsR A x R ra t).Region (KPostR x R ra t) (.stored q) := by
  intro q hb
  rcases q with ⟨b, cv, v, x0, F0⟩
  simp only at hb
  subst hb
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hdi, hcx⟩ := hpre
  have hKC' := hKC
  have hSp' := hSp
  obtain ⟨h14t, h15t, hk32, hrec, hr, hname, hlo, hneed, ⟨hA, hdacc⟩, hsa, hal⟩ := hKC
  obtain ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hqacc, hclose0, hmake0, -⟩ := hSp
  dsimp only at h12 h13 hv32 hcx hr hname hS0 hB0 hst0 hV0 hlo0 hrep0 hqacc hclose0 hmake0
  simp only [calleeNeed] at hneed
  have h14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15t
  have hrec' := hrec
  obtain ⟨hkn, hshape, hrat, hlive⟩ := hrec'
  have hw : 4 * x.a.k + 2 < x.d.dw.length := by
    obtain ⟨h1, h2, h3⟩ := hshape; lia
  have hea : x.d.db + BitVec.ofNat 64 (8 * (4 * x.a.k)) = s.regs.rbx.toBitVec := by
    rw [hrbx, show 32 * x.a.k = 8 * (4 * x.a.k) by lia]
  have hsp24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := hsa.1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [KMemR, KStackR, DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia)]
  rw [decl_split x.d.db _ x.d.dw x.a.k hw hea, hS0, hB0, ← h14, ← h15]
  obtain ⟨hwS, hwD, hwB⟩ := hdacc
  have hr1112 : RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by rw [h14]; exact RdOK.of_wr (hwS.sub 1112 8 (by lia))
  obtain ⟨hqs, hqt, hqe, hqh, hqw⟩ := hqacc
  have hhl : x0.hs.length = 4096 := hrep0.pins.1
  have hrD : ∀ o, o + 4 ≤ 24 → RdOK (s.regs.rbx.toBitVec + BitVec.ofNat 64 o) 4 := by
    intro o ho; rw [← hea]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hwD.sub _ 4 (by lia)
  have hr12 := hrD 12 (by decide)
  have hr16 := hrD 16 (by decide)
  have hr8360 : RdOK (s.regs.r14.toBitVec + 8360#64) 4 := by
    have := hqh.sub (4 * 42) 4 (by rw [hhl]; lia)
    rw [h14, ← hS0]; rwa [BitVec.add_assoc] at this
  have hrat' := hrat
  rw [hr] at hrat'
  obtain ⟨hw0, ⟨hnm, hlps, hty⟩, hval, hw3⟩ := hrat'
  have hTop' := H.hTop x hrec
  have hL1 := lps_addr x.d.bb (x.d.dw.getD (4 * x.a.k + 1) 0#64)
  have h12' : s.regs.r12.toBitVec = 0#64 := by simpa using h12
  xrun hk
  xcallHe H.hPM with (⟨⟨nameWR A x,
      (x.d.dw.getD (4 * x.a.k + 2) 0#64).extractLsb' 0 32,
      x.d.bb + BitVec.setWidth 64 ((x.d.dw.getD (4 * x.a.k + 1) 0#64).extractLsb' 32 32) <<< 3,
      s.regs.rcx.toBitVec,
      ((h32 x.d.bw).drop (2 * ((x.d.dw.getD (4 * x.a.k + 1) 0#64).toNat / 2 ^ 32) + 1)).take cv.lps.length,
      x0.hs.getD 1441 0#32, x0.hs.getD 1442 0#32, []⟩,
    DataP2 s.regs.r14.toBitVec s.regs.r15.toBitVec x.d s.regs.rbx.toBitVec x.a.k x0 F0⟩ : PMO)
    (frame := F1)
  case hd => decide
  case hmem =>
    simp only [pinMatchesOC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xentU
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [pinMatchesOC, pinMatchesC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [hdi]; exact sw32_sw64 _, trivial, sw32_sw64 _, trivial, ?_, by simp⟩, ?_⟩
    · rw [lps_cells_len hlps hTop', ← hlps.2.1]
      exact Nat.mod_lt _ (by decide)
    · refine pm_of (B := x.d.bb ↦₆₄* x.d.bw)
        (H := X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x0.hs) (dataP_BH2 _ _ _ _ _ _ _) ?_ ?_
      · dsimp only
        rw [lps_cells_len hlps hTop', hL1]
        exact lps_cells hlps hTop'
      · dsimp only
        have hc := pin_cells (s.regs.r14.toBitVec + 8192#64) x0.hs 1440 (by lia)
        have e1 : s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 1440) = s.regs.rcx.toBitVec := by
          rw [hcx, h14]; simp only [pOp, Bool.false_eq_true, ↓reduceIte]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e0 : x0.hs.getD (1440 + 3) 0#32 = BitVec.ofNat 32 0 := by
          have := (dec_BI_PIN_REDUCE_BOOL hrep0.pins).2.2
          apply BitVec.eq_of_toNat_eq; simpa [hslot] using this
        rw [e1, e0] at hc
        simp only [List.length_nil, X86WP.Heap.pointsToWords32_nil, emp_sepConj]
        exact hc
  case hacc =>
    simp only [pinMatchesOC, pinMatchesC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, ?_, fun j hj => absurd hj (by simp)⟩
    · rw [lps_cells_len hlps hTop', hL1]
      obtain ⟨hb, -, -⟩ := hlps
      simp only [ConLecheX86.Prove.F1.Decl.lpsWords] at hb
      exact hwB.sub _ _ (by lia)
    · have hq : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x0.hs.length) := by rw [h14, ← hS0]; exact hqh
      have := hq.sub 5764 12 (by lia)
      rwa [show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 5764 = s.regs.rcx.toBitVec + 4#64 by
        rw [hcx, h14]; simp only [pOp, Bool.false_eq_true, ↓reduceIte]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  case hstk =>
    simp only [Reg64s.get64]
    have hb := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    exact hb.guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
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
    exfalso
    rename_i hz
    rw [h12'] at hz
    exact absurd hz (by decide)
  ·
    rename_i hax _ _
    xcut (KCutR.find (A := A) ⟨false, cv, v, x0, F0⟩ x0)
    · refine ⟨⟨hrsp, hbp, h14', h15', rfl, hkept, hrbx, h12, h13, hv32, hKC'⟩, hSp',
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl⟩, hrep0, ?_, rfl⟩
      have hc := hres1
      revert hc
      split
      · intro _
        rename_i hcnd _
        refine pm_true_of (n := nameWR A x) (t := (x.d.dw.getD (4 * x.a.k + 2) 0#64).extractLsb' 0 32) ?_ ?_
          (lps_cells_len hlps hTop') ?_ hcnd
        · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]; exact hnm
        · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]; exact hty
        · have := (dec_BI_PIN_REDUCE_BOOL hrep0.pins).2.2
          simpa [hslot, pOp] using this
      · intro hc
        exfalso
        have h0 : s1.regs.rax.toBitVec = 0#64 := hc
        rw [h0] at hax
        exact absurd hax (by decide)
    · simp only [KMemR, KStackR, DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), decl_split x.d.db _ x.d.dw x.a.k hw hea, hS0, hB0,
        ← h14, ← h15]
      xsep hm
set_option maxHeartbeats 4000000 in
/-- **`guard`, Bool**: `pin_term_guard(BI_VAL_REDUCE_BOOL)`, then `val`. -/
theorem kr_guard_bool_pfR : ∀ (q : KG T) (xc : QX T) (cN : CInfoH), q.b = false →
    (kcutsR A x R ra t).Region (KPostR x R ra t) (.guard q xc cN) := by
  intro q xc cN hb
  rcases q with ⟨b, cv, v, x0, F0⟩
  simp only at hb
  subst hb
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hstep, hrepc, hel, hdi⟩ := hpre
  have hKC' := hKC
  have hSp' := hSp
  have hel' := hel
  have hstep' := hstep
  obtain ⟨h14t, h15t, hk32, hrec, hr, hname, hlo, hneed, ⟨hA, hdacc⟩, hsa, hal⟩ := hKC
  obtain ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hqacc, hclose0, hmake0, -⟩ := hSp
  dsimp only at h12 h13 hv32 hr hname hS0 hB0 hst0 hV0 hlo0 hrep0 hqacc hclose0 hmake0 hstep hdi
  simp only [calleeNeed] at hneed
  have h14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15t
  have hsp24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := hsa.1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hqc : QAcc xc := rp_qacc_step hstep hqacc
  obtain ⟨cS, cB, cst, -, -, cV, -, -, chs, -, -, -, clo, -⟩ := hstep
  have h12' : s.regs.r12.toBitVec = 0#64 := by simpa using h12
  have hdi' : s.regs.rdi.toBitVec.toNat = hslot x0.hs (sVal false) := by
    rw [hdi, BitVec.toNat_setWidth]
    have := (x0.hs.getD (sVal false) 0#32).isLt
    exact Nat.mod_eq_of_lt (by lia)
  have hnode : ∃ w, xc.st.node? (hslot x0.hs (sVal false)) = some (.e w) := by
    rw [cst]; exact rp_node_of_decodeE (dec_BI_VAL_REDUCE_BOOL hrep0.pins)
  have hhl : x0.hs.length = 4096 := hrep0.pins.1
  obtain ⟨-, -, -, hqh, -⟩ := hqacc
  have hr8548 : RdOK (s.regs.r14.toBitVec + 8548#64) 4 := by
    have := hqh.sub (4 * 89) 4 (by rw [hhl]; lia)
    rw [h14, ← hS0]; rwa [BitVec.add_assoc] at this
  simp only [KMemR, KStackR]
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia)]
  xrun hk
  xcallHe H.hTG with (⟨xc, hslot x0.hs (sVal false)⟩ : QArgs T Handle) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [clo, hlo0]
    xnormt
    xentU
  case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨by rw [h14, cS, hS0], by rw [h15, cB, hB0], ⟨hdi', hnode⟩, hrepc, ?_⟩
    rw [clo, hlo0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hacc =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hqc, trivial, ?_⟩
    rw [clo, hlo0]
    have hb := hsa.below (n := 32) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
  case hstk =>
    simp only [Reg64s.get64]
    have hb := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    exact hb.guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 hres1
  simp only [termGuardC, qC] at hres1 ⊢
  obtain ⟨bb, hbb, hrax⟩ := hres1
  simp only [resB, afterCall] at hrax
  refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun z hz => ?_)
  obtain ⟨hstep2, hrepz⟩ := hz
  have hstep2' := hstep2
  obtain ⟨zS, zB, -, -, -, -, -, -, zhs, -, -, -, zlo, -⟩ := hstep2
  simp only [sigE, callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero, QCells,
    ConLecheX86.Prove.F9.PinsB.HCells]
  rw [zS, zB, zhs, cS, cB, chs, hS0, hB0, ← h14, ← h15]
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
  ·
    exfalso
    rename_i hz
    rw [h12'] at hz
    exact absurd hz (by decide)
  ·
    rename_i hax _ _
    have hbt : bb = true := rp_b_true hrax hax
    subst hbt
    xcut (KCutR.val (A := A) ⟨false, cv, v, x0, F0⟩ z cN)
    · refine ⟨⟨hrsp, hbp, h14', h15', rfl, hkept, hrbx, h12, h13, hv32, hKC'⟩, hSp',
        rp_step_trans hstep' hstep2', hrepz, hel', ?_, ?_, rfl⟩
      · rw [← rp_tg_step hstep' _]; exact hbb
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec) = BitVec.ofNat 64 v
        rw [h13]; exact rp_zext_v hv32
    · simp only [KMemR, KStackR, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), zS, zB, zhs, cS, cB, chs, hS0, hB0, ← h14, ← h15]
      rw [clo, hlo0] at hm
      xsep hm
set_option maxHeartbeats 4000000 in
/-- **`val`, Bool**: the view closed, `defeq(value, BI_VAL_REDUCE_BOOL, 0)`, the view split again at the new state,
`rsi = BI_CERTVAR_BOOL`, then `app`. -/
theorem kr_val_bool_pfR : ∀ (q : KG T) (xc : QX T) (cN : CInfoH), q.b = false →
    (kcutsR A x R ra t).Region (KPostR x R ra t) (.val q xc cN) := by
  intro q xc cN hb
  rcases q with ⟨b, cv, v, x0, F0⟩
  simp only at hb
  subst hb
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hstep, hrepc, hel, htg, hdi, hsi⟩ :=
    hpre
  have hKC' := hKC
  have hSp' := hSp
  have hel' := hel
  have htg' := htg
  obtain ⟨h14t, h15t, hk32, hrec, hr, hname, hlo, hneed, ⟨hA, hdacc⟩, hsa, hal⟩ := hKC
  obtain ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hqacc, hclose0, hmake0, -⟩ := hSp
  dsimp only at h12 h13 hv32 hr hname hS0 hB0 hst0 hV0 hlo0 hrep0 hqacc hclose0 hmake0 hstep hdi hsi htg
  simp only [calleeNeed] at hneed
  have h14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15t
  have hsp24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := hsa.1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h12' : s.regs.r12.toBitVec = 0#64 := by simpa using h12
  obtain ⟨g', hcl, hgr', hfv', hlo'⟩ := hclose0 xc hstep hrepc
  have hrecl := hrec.2.2.2
  rw [hr] at hrecl
  have hlv : A.LiveH x.σ v := hrecl.2.1
  have hslv : A.LiveH x.σ (hslot x0.hs (sVal false)) := by
    refine H.hP.live_mpr _ _ (by rw [← hst0]; exact hrep0.img.wf2) ?_
    obtain ⟨w, hw⟩ := rp_node_of_decodeE (dec_BI_VAL_REDUCE_BOOL hrep0.pins)
    obtain ⟨ent, hent, -⟩ := node?_eq_some hw
    rw [← hst0]; exact ⟨ent, hent⟩
  have hv32' : @LT.lt Nat instLTNat v (2 ^ 32) := hv32
  have hdi' : s.regs.rdi.toBitVec.toNat = v := by
    rw [hdi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have hsi' : s.regs.rsi.toBitVec.toNat = hslot x0.hs (sVal false) := by
    rw [hsi, BitVec.toNat_setWidth]
    have := (x0.hs.getD (sVal false) 0#32).isLt
    exact Nat.mod_eq_of_lt (by lia)
  simp only [KMemR, KStackR]
  refine wpS_ent (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hcl))) ?_
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia)]
  xrun hk
  xcallHe H.hD with (⟨x.S, x.B, x.d, x.σ, g', x.lo, ⟨0, v, hslot x0.hs (sVal false)⟩⟩ : AArgsR A DArgs)
    (frame := F1)
  case hd => decide
  case hmem =>
    simp only [defeqDCR, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    xnormt
    xentU
  case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have hdv : ((A.C.store x.σ.core).decodeE v).isSome := hrecl.2.2
    have hdsl : ((A.C.store x.σ.core).decodeE (hslot x0.hs (sVal false))).isSome := by
      have hd : (stOR A x.σ).decodeE (hslot x0.hs (sVal false)) = some (reduceDeclPin reduceBoolName) := by
        rw [← hst0]; exact dec_BI_VAL_REDUCE_BOOL hrep0.pins
      show ((stOR A x.σ).decodeE _).isSome
      rw [hd]; rfl
    exact ⟨h14, h15, ⟨hdi', hsi', by first | rfl | simp, ⟨hlv, hdv⟩, ⟨hslv, hdsl⟩⟩, hlo', by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
  case hacc =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hA, hdacc⟩, ?_⟩
    have hb := hsa.below (n := 32) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
  case hstk =>
    simp only [Reg64s.get64]
    have hb := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    exact hb.guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [defeqDCR, amCR]
  refine wpS_open2 (fun bv p1 hp => ?_)
  obtain ⟨hm1, hz1, hg1⟩ := hp
  simp only [resZ, afterCall] at hz1
  have hlo1 := A.lo_grows _ _ _ _ _ hg1 hlo'
  refine wpS_held (V := A.V x.S x.B p1.1 p1.2) (Rest := ?resthH1) ?enthH1 (fun hH1 => ?_)
  case enthH1 =>
    try simp only [ACellsR]
    xent
  obtain ⟨x1, F1, hsplit1, h1S, h1B, h1st, h1V, h1lo, hrep1, hacc1, hclose1, hmake1⟩ :=
    H.hP.split x.S x.B p1.1 p1.2 x.lo hlo1 hH1
  have hhl1 : x1.hs.length = 4096 := hrep1.pins.1
  obtain ⟨-, -, -, hqh1, -⟩ := hacc1 hA
  have hr8564 : RdOK (s.regs.r14.toBitVec + 8564#64) 4 := by
    have := hqh1.sub (4 * 93) 4 (by rw [hhl1]; lia)
    rw [h14, ← h1S]; rwa [BitVec.add_assoc] at this
  simp only [ACellsR, callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
  refine wpS_ent (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
    (sepConj_mono_right hsplit1))))) ?_
  simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [h1S, h1B, ← h14, ← h15]
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
  ·
    exfalso
    rename_i hz
    rw [h12'] at hz
    exact absurd hz (by decide)
  ·
    rename_i hax _ _
    have hbt : bv = true := hz1.mp (fun h0 => by rw [h0] at hax; exact absurd hax (by decide))
    subst hbt
    xcut (KCutR.app (A := A) ⟨false, cv, v, x0, F0⟩ cN p1.1 p1.2 x1 F1)
    · refine ⟨⟨hrsp, hbp, h14', h15', rfl, hkept, hrbx, h12, h13, hv32, hKC'⟩, hSp', hel', htg', ?_,
        A.grows_trans hgr' hg1, hlo1, ?_, ⟨h1S, h1B, h1st, h1V, h1lo, hrep1, hacc1 hA, hclose1, hmake1, hH1⟩, ?_, rfl⟩
      · dsimp only [fvxR] at hm1; rw [hfv'] at hm1; exact hm1
      · rw [H.hfv, H.hfv, rp_liftC_view hm1]
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec) = BitVec.ofNat 64 v
        rw [h13]; exact rp_zext_v hv32
    · simp only [KMemR, KStackR, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), h1S, h1B, ← h14, ← h15]
      xsep hm
set_option maxHeartbeats 4000000 in
/-- **`find`, Bool**: `env_find(BI_N_BOOL)`, the kind check, `pin_matches` against `BI_PIN_BOOL`, then `guard`. -/
theorem kr_find_bool_pfR : ∀ (q : KG T) (xc : QX T), q.b = false →
    (kcutsR A x R ra t).Region (KPostR x R ra t) (.find q xc) := by
  intro q xc hb
  rcases q with ⟨b, cv, v, x0, F0⟩
  simp only at hb
  subst hb
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hstep, hrepc, h1, hdi⟩ := hpre
  have hKC' := hKC
  have hSp' := hSp
  have hstep' := hstep
  obtain ⟨h14t, h15t, hk32, hrec, hr, hname, hlo, hneed, ⟨hA, hdacc⟩, hsa, hal⟩ := hKC
  obtain ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hqacc, hclose0, hmake0, -⟩ := hSp
  dsimp only at h12 h13 hv32 hr hname hS0 hB0 hst0 hV0 hlo0 hrep0 hqacc hclose0 hmake0 hstep hdi h1
  simp only [calleeNeed] at hneed
  have h14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15t
  have hsp24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := hsa.1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hqc : QAcc xc := rp_qacc_step hstep hqacc
  obtain ⟨cS, cB, cst, -, -, cV, -, -, chs, -, -, -, clo, -⟩ := hstep
  have h12' : s.regs.r12.toBitVec = 0#64 := by simpa using h12
  have hdi' : s.regs.rdi.toBitVec.toNat = hslot x0.hs (sEl false) := by
    rw [hdi, BitVec.toNat_setWidth]
    have := (x0.hs.getD (sEl false) 0#32).isLt
    exact Nat.mod_eq_of_lt (by lia)
  have hnodeN : ∃ w, xc.st.node? (hslot x0.hs (sEl false)) = some (.n w) := by
    rw [cst]; exact rp_node_of_decodeN (dec_BI_N_BOOL hrep0.pins)
  have hhl : x0.hs.length = 4096 := hrep0.pins.1
  obtain ⟨-, -, -, hqh, -⟩ := hqacc
  simp only [KMemR, KStackR, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), cS, cB, chs, hS0, hB0, ← h14, ← h15]
  xrun hk
  xcallHe H.hEF with (⟨xc.st, xc.V, xc.img, xc.e, hslot x0.hs (sEl false), 0, xc.f⟩ : ConLecheX86.F2.Prove.Env.FindArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [F2.Prove.Env.envFindC, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    xnormt
    xentU
  case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hrepc.img, hrepc.env, hnodeN, hdi'⟩, hrepc.fuel⟩
  case hacc =>
    simp only [F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15, ← hS0, ← hB0, ← cS, ← cB]
    exact ⟨hqc.1, hqc.2.2.1⟩
  case hstk =>
    simp only [Reg64s.get64]
    have hb := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    exact hb.guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 hres1
  simp only [F2.Prove.Env.envFindC, afterCall, MachineData.noMem] at hres1
  simp only [F2.Prove.Env.envFindC]
  refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun f' hf' => ?_)
  simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
  obtain ⟨hres, hdi1, -, -, -⟩ := hres1
  cases hfv : EnvV.findV xc.st xc.V (hslot x0.hs (sEl false)) with
  | none =>
    rw [hfv] at hres
    obtain ⟨hax, -⟩ := hres
    xrun hk
    all_goals
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
  | some cN =>
    rw [hfv] at hres
    obtain ⟨Aw, ws, Rest, o, lim, hEnv, hax, hdx, hcr, hlim, hgeo, hWA⟩ :=
      rp_crec_split hrepc.env hqc.2.2.1 hres s.regs.r14.toBitVec
    have ho6 : o + 6 ≤ lim := hcr.1
    have hR24 : RdOK s1.regs.rax.toBitVec 24 := by
      rw [hax]; exact RdOK.of_wr (hWA.sub (8 * o) 24 (by lia))
    have hraxN : s1.regs.rax.toBitVec.toNat = Aw.toNat + 8 * o := by rw [hax]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hA0 : (s1.regs.rax.toBitVec - Aw).toNat = 8 * o := by rw [hax]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hA0' : (s1.regs.rax.toBitVec + 0#64 - Aw).toNat = 8 * o := by rw [hax]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hA8 : (s1.regs.rax.toBitVec + 8#64 - Aw).toNat = 8 * o + 8 := by rw [hax]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hA12 : (s1.regs.rax.toBitVec + 12#64 - Aw).toNat = 8 * o + 12 := by rw [hax]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hA16 : (s1.regs.rax.toBitVec + 16#64 - Aw).toNat = 8 * o + 16 := by rw [hax]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hq : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x0.hs.length) := by rw [h14, ← hS0]; exact hqh
    have hr8548 : RdOK (s.regs.r14.toBitVec + 8548#64) 4 := by
      have := hq.sub (4 * 89) 4 (by rw [hhl]; lia)
      rwa [BitVec.add_assoc] at this
    have hr8544 : RdOK (s.regs.r14.toBitVec + 8544#64) 4 := by
      have := hq.sub (4 * 88) 4 (by rw [hhl]; lia)
      rwa [BitVec.add_assoc] at this
    rw [hEnv]
    xrun hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
    ·
      have hk4 : BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD ((s1.regs.rax.toBitVec - Aw).toNat / 8) 0#64)) =
          4#32 := by assumption
      rw [hA0, show 8 * o / 8 = o by lia] at hk4
      have hkind : ckOf cN = 4 := by
        rw [← hcr.kind]
        show fld (ws.getD o 0#64) 0 8 = 4
        have h2 := congrArg BitVec.toNat hk4
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
        simp only [fld, Nat.pow_zero, Nat.div_one]
        lia
      have hlps : LpsAt ws lim (fld (ws.getD (o + 1) 0#64) 32 32) cN.cv.lps := rp_listAt_lps hcr.2.2.1
      rw [hA8, hA12, hA16, show (8 * o + 8) / 8 = o + 1 by lia, show (8 * o + 12) / 8 = o + 1 by lia,
        show 8 * ((8 * o + 12) % 8) = 32 by lia, show (8 * o + 16) / 8 = o + 2 by lia]
      xcallHe H.hPM with (⟨⟨BitVec.setWidth 32 (ws.getD (o + 1) 0#64), BitVec.setWidth 32 (ws.getD (o + 2) 0#64),
          Aw + BitVec.ofNat 64 (8 * fld (ws.getD (o + 1) 0#64) 32 32), s.regs.r14.toBitVec + 13696#64,
          ((h32 ws).drop (2 * fld (ws.getD (o + 1) 0#64) 32 32 + 1)).take cN.cv.lps.length,
          x0.hs.getD 1377 0#32, x0.hs.getD 1378 0#32, []⟩,
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec xc.img ∗ (Aw ↦₆₄* ws ∗ Rest) ∗
            FuelCell s.regs.r14.toBitVec f') ∗
          (DeclCells s.regs.r14.toBitVec x.d ∗
            (T.cells s.regs.r14.toBitVec xc.tv ∗ PinsB.LimitCell s.regs.r14.toBitVec xc.lim ∗
              X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x0.hs ∗
              WalkArea s.regs.r14.toBitVec xc.gen xc.wb xc.ws) ∗ F0)⟩ : PMO)
        (frame := F2)
      case hd => decide
      case hmem =>
        simp only [pinMatchesOC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
        xnormt
        xentU
      case hal => first | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | (dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      case hdf => first | exact hdf | rfl
      case hargs =>
        simp only [pinMatchesOC, pinMatchesC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨sw32_sw64 _, ?_, sw32_sw64 _, trivial, ?_, by simp⟩, ?_⟩
        · rw [hdx, rp_lps_addr]
        · rw [lps_cells_len hlps hlim, ← hlps.2.1]
          exact Nat.mod_lt _ (by decide)
        · refine pm_of (B := Aw ↦₆₄* ws)
            (H := X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x0.hs)
            (comb (drop_l (drop_r pick_l)) (drop_l (drop_r (drop_l (drop_l pick_l))))) ?_ ?_
          · dsimp only
            rw [lps_cells_len hlps hlim]
            exact lps_cells hlps hlim
          · dsimp only
            have hc := pin_cells (s.regs.r14.toBitVec + 8192#64) x0.hs 1376 (by lia)
            have e1 : s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 1376) =
                s.regs.r14.toBitVec + 13696#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            have e0 : x0.hs.getD (1376 + 3) 0#32 = BitVec.ofNat 32 0 := by
              have := (dec_BI_PIN_BOOL hrep0.pins).2.2
              apply BitVec.eq_of_toNat_eq; simpa [hslot] using this
            rw [e1, e0] at hc
            simp only [List.length_nil, X86WP.Heap.pointsToWords32_nil, emp_sepConj]
            exact hc
      case hacc =>
        simp only [pinMatchesOC, pinMatchesC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨?_, ?_, fun j hj => absurd hj (by simp)⟩
        · rw [lps_cells_len hlps hlim]
          obtain ⟨hb, -, -⟩ := hlps
          simp only [ConLecheX86.Prove.F1.Decl.lpsWords] at hb
          exact RdOK.of_wr (hWA.sub _ _ (by lia))
        · have := hq.sub 5508 12 (by lia)
          rwa [show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 5508 = s.regs.r14.toBitVec + 13696#64 + 4#64 by
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      case hstk =>
        simp only [Reg64s.get64]
        have hb := hsa.below (n := 32) (by lia)
        rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
        exact hb.guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      case hend =>
        intro ra' a' s' hends; exact hends.elim
      case hret =>
      intro s2 hres2
      simp only [pinMatchesOC, pinMatchesC] at hres2 ⊢
      rw [← hEnv]
      clear hq
      xrun hk
      ·
        xend
        exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
      ·
        rename_i hax2 _ _
        xcut (KCutR.guard (A := A) ⟨false, cv, v, x0, F0⟩ { xc with f := f' } cN)
        · refine ⟨⟨hrsp, hbp, h14', h15', rfl, hkept, hrbx, h12, h13, hv32, hKC'⟩, hSp',
            rp_step_trans hstep' (rp_step_f hf'), rp_qrep_f hrepc hf', ⟨h1, ?_, hkind, ?_⟩, rfl⟩
          · rw [← cst, ← cV]; exact hfv
          · have hc := hres2
            revert hc
            split
            · intro _
              rename_i hcnd _
              refine pm_true_of (n := BitVec.setWidth 32 (ws.getD (o + 1) 0#64))
                (t := BitVec.setWidth 32 (ws.getD (o + 2) 0#64)) ?_ ?_ (lps_cells_len hlps hlim) ?_ hcnd
              · rw [BitVec.toNat_setWidth]
                have := hcr.2.1
                simp only [fld, Nat.pow_zero, Nat.div_one] at this
                exact this
              · rw [BitVec.toNat_setWidth]
                have := hcr.2.2.2.1
                simp only [fld, Nat.pow_zero, Nat.div_one] at this
                exact this
              · have := (dec_BI_PIN_BOOL hrep0.pins).2.2
                simpa [hslot, pEl] using this
            · intro hc
              exfalso
              have h0 : s2.regs.rax.toBitVec = 0#64 := hc
              rw [h0] at hax2
              exact absurd hax2 (by decide)
        · simp only [KMemR, KStackR, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
          rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), cS, cB, chs, hS0, hB0, ← h14, ← h15]
          xsep hm
    ·
      exfalso
      rename_i hz
      rw [h12'] at hz
      exact absurd hz (by decide)
end Regions
end ConLecheX86.F2.Prove.F9.PinsC.ReducePin
