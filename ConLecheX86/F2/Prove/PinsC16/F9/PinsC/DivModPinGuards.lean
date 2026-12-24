import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinBase
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinGCalls
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.NatPins
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-! ## The model's steps at the length test and at the round's end -/

omit [XHost] in
theorem bind_ok' {σ' α β : Type} {m : WM σ' α} {k : α → WM σ' β} {s s₁ : σ'} {a : α} (h : m s = .ok (a, s₁)) :
    (m >>= k) s = k a s₁ := by
  simp only [bind, StateT.bind, h]
  rfl

omit [XHost] in
/-- The certificate check on two lists of different lengths, from the shorter one's length on: `false`. -/
theorem certs_len_ne (C : CoreI) (V : EnvV) (fl : Bool × Bool × Bool) (l1 : List (List Handle × Handle))
    (l2 : List Handle) (h : l1.length ≠ l2.length) (s : C.CS) :
    checkDivModCertsHF2 C V fl (l1.drop (min l1.length l2.length)) (l2.drop (min l1.length l2.length)) s =
      .ok (false, s) := by
  rcases Nat.lt_or_gt_of_ne h with hl | hl
  · rw [Nat.min_eq_left (Nat.le_of_lt hl), List.drop_length]
    obtain ⟨b, bs, hb⟩ : ∃ b bs, l2.drop l1.length = b :: bs := by
      cases hd : l2.drop l1.length with
      | nil => rw [List.drop_eq_nil_iff] at hd; lia
      | cons b bs => exact ⟨b, bs, rfl⟩
    rw [hb]; rfl
  · rw [Nat.min_eq_right (Nat.le_of_lt hl), List.drop_length]
    obtain ⟨b, bs, hb⟩ : ∃ b bs, l1.drop l2.length = b :: bs := by
      cases hd : l1.drop l2.length with
      | nil => rw [List.drop_eq_nil_iff] at hd; lia
      | cons b bs => exact ⟨b, bs, rfl⟩
    rw [hb]; rfl

omit [XHost] in
/-- The certificate check on two lists of the same length, from that length on: `true`. -/
theorem certs_len_eq (C : CoreI) (V : EnvV) (fl : Bool × Bool × Bool) (l1 : List (List Handle × Handle))
    (l2 : List Handle) (h : l1.length = l2.length) (s : C.CS) :
    checkDivModCertsHF2 C V fl (l1.drop (min l1.length l2.length)) (l2.drop (min l1.length l2.length)) s =
      .ok (true, s) := by
  rw [← h, Nat.min_self, List.drop_length, h, List.drop_length]; rfl

omit [XHost] in
/-- `pinC` of a run that answers `p`. -/
theorem pinC_ok (C : CoreI) {m : WM C.CS Pins.PinSt} {σ : DS C} {p : Pins.PinSt} {c' : C.CS}
    (h : m σ.core = .ok (p, c')) : pinC C m σ = .ok ((), { σ with core := c', pst := p }) := by
  unfold pinC; rw [h]

/-! ## The stack at the return -/

omit [XHost] in
/-- **The stack below the entry's `rsp` back as one region** (the epilogue): the pushes, the frame, the callees'
return cell and the area below it. -/
theorem stack_back (lo fp : BitVec 64) (ra : Int64) (t' : MachineData) (stw spw : List (BitVec 32))
    (off : BitVec 64) (ns np : BitVec 32) (vw : BitVec 64) (h1 : stw.length = 12) (h2 : spw.length = 8)
    (hroom : lo.toNat + 144 ≤ (fp + 136#64).toNat) :
    StackCells lo fp ra t' stw spw off ns np vw ⊢
      ((fp + 136#64) ↦₆₄ ra.toBitVec) ∗ memRegion lo ((fp + 136#64).toNat - lo.toNat) := by
  rw [stack_layout lo (fp + 136#64) hroom]
  have e1 : fp + 136#64 - 144#64 = fp - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : fp + 136#64 - 136#64 = fp := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : fp + 136#64 - 32#64 = fp + 104#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : fp + 136#64 - 24#64 = fp + 112#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : fp + 136#64 - 16#64 = fp + 120#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : fp + 136#64 - 8#64 = fp + 128#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6]
  unfold StackCells
  refine sepConj_mono_right ?_
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (region_of_frame fp stw spw off ns np vw h1 h2)))))) ?_
  exact Entails.of_eq (by ac_rfl)

section Regions

variable {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k)
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (divModCR A).args x t) (hacc : (divModCR A).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
  (hK : ∀ pins pst inl wk V ciF2, A.K.divModPinH pins pst inl wk V ciF2 =
      NatPins.checkDivModPinHF2 A.C pins pst inl V ciF2 ciF2.cv.name)

omit [XHost] in
theorem fp_eq {t s : MachineData} (hsp : s.regs.rsp.toBitVec = fpOf t) :
    t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64 := by
  rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The stack facts at a cut after the entry (`rsp` = the frame's base): the frame and the pushes may be read and
written, the callees' stack area below the return cell. -/
theorem stk_of {x : AArgsR A RecK} {t s : MachineData} (hargs : (divModCR A).args x t) (hacc : (divModCR A).acc x t)
    (hsp : s.regs.rsp.toBitVec = fpOf t) :
    X86WP.RdOK s.regs.rsp.toBitVec 144 ∧ X86WP.WrOK s.regs.rsp.toBitVec 144 ∧
      StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ StackAt 0 (s.regs.rsp.toBitVec - 8#64) ∧
      x.lo.toNat + 1904 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
  obtain ⟨-, -, -, -, hneed⟩ := hargs
  obtain ⟨-, hsa⟩ := hacc
  simp only [calleeNeed] at hneed
  have hrt := t.regs.rsp.toBitVec.isLt
  have ht := fp_eq hsp
  have e136 : t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e144 : t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hs : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by
    rw [hsp]; simp only [fpOf, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 144 := by
    rw [← e144]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hg := (hsa.guard (slack := 136) (by lia))
  unfold StackAt at hg
  rw [e136] at hg
  have hb := hsa.below (n := 144) (by lia)
  rw [e144] at hb
  refine ⟨hg.1, hg.2, hb, hb.guard (by lia), by rw [hs8]; lia⟩

include hk hargs hacc in
/-- **Round `k` failed**: the round counter in the frame goes up, to the variant loop's head at `k + 1`. -/
theorem r_next (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (kr : Nat)
    (stw spw : List (BitVec 32)) (np : BitVec 32) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t) (.next N f σ g stS kr stw spw np) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, hk8, hst, hspw, hlen, hW, hEx⟩ := hpre
  obtain ⟨hsr, hsw, -, -, -⟩ := stk_of hargs hacc hsp
  have ht : fpOf t = s.regs.rsp.toBitVec := hsp.symm
  simp only [MemC, StackCells, FrameCells, ACellsR]
  rw [ht]
  xrun hk
  xcut (.variant N f σ g stS (kr + 1) stw spw np)
  · exact ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, by lia, hst, hspw, hlen, hW, hEx⟩
  · simp only [MemC, StackCells, FrameCells, ACellsR]
    rw [ht, show BitVec.ofNat 64 (kr + 1) = BitVec.ofNat 64 kr + 1#64 by
      rw [BitVec.ofNat_add]]
    xsep hm
  · simp only [rb]; lia

include hk hargs hacc hK in
/-- **The length test, the epilogue and the return**: `ns = np` (every certificate checked): the round's pin state
is the answer; else the next round. -/
theorem r_len (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (kr : Nat)
    (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32)) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t) (.len N f σ g stS kr q sps stw spw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, ⟨hk8, hq, hbp, hst, hspo, hnp⟩, hlen, hW, hEx⟩ := hpre
  obtain ⟨hsr, hsw, -, -, -⟩ := stk_of hargs hacc hsp
  have ht : fpOf t = s.regs.rsp.toBitVec := hsp.symm
  simp only [MemC, StackCells, FrameCells, ACellsR]
  rw [ht]
  have hns : (nsW stS).toNat = stS.length := by
    simp only [nsW, BitVec.toNat_ofNat]; have := hst.2.1; lia
  have hnp' : (npW sps).toNat = sps.length := by
    simp only [npW, BitVec.toNat_ofNat]; have := hspo.2.1; lia
  xrun hk
  ·
    rename_i hne
    have hne' : stS.length ≠ sps.length := by
      intro he; rw [← hns, ← hnp'] at he
      rw [BitVec.eq_of_toNat_eq he] at hne; simp at hne
    xcut (.next N f σ g stS kr stw spw (npW sps))
    · refine ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, hk8, hst, hspo.1, hlen, ?_, hEx.stmts⟩
      rw [hW, bind_ok' (certs_len_ne _ _ _ _ _ hne' _)]
      rfl
    · simp only [MemC, StackCells, FrameCells, ACellsR]
      rw [ht]
      xsep hm
    · simp only [rb]; lia
  ·
    rename_i heq
    have heq' : stS.length = sps.length := by rw [← hns, ← hnp', heq]
    have hrun : Whole A x cv v hh = .ok (σ.pst, σ.core) := by
      rw [hW, bind_ok' (certs_len_eq _ _ _ _ _ heq' _)]
      rfl
    obtain ⟨-, -, -, -, hneed⟩ := hargs
    simp only [calleeNeed] at hneed
    have hroom : x.lo.toNat + 144 ≤ (s.regs.rsp.toBitVec + 136#64).toNat := by
      rw [← fp_eq hsp]; lia
    xend
    unfold divModCR
    refine amC_retR A (v := ()) (σ' := σ) (g' := g) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ trivial
      hkp.grows ?_
    · show s.regs.rsp.toBitVec + 144#64 = _
      rw [fp_eq hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [hkp.hrec, defnCI]
      rw [hK]
      have e := pinC_ok A.C (m := NatPins.checkDivModPinHF2 A.C x.σ.pins x.σ.pst x.σ.inl (fvxR A x)
        (ciOf cv v hh) cv.name) hrun
      refine e.trans ?_
      rw [← hkp.same]
    · have hm' : m ⊨ StackCells x.lo s.regs.rsp.toBitVec ra t stw spw (offOf f) (nsW stS) (npW sps)
          (BitVec.ofNat 64 kr) ∗ (ACellsR A x.S x.B x.d σ g ∗ R) := hm
      have hm2 := Satisfies.mono (sepConj_mono_left (stack_back x.lo s.regs.rsp.toBitVec ra t stw spw
        (offOf f) (nsW stS) (npW sps) (BitVec.ofNat 64 kr) hst.1 hspo.1 hroom)) hm'
      rw [fp_eq hsp]
      exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm2

end Regions

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG
