import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinBase
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinModel
import ConLecheX86.Prove.F9.PinsC.InternHit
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
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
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
open ConLecheX86.Prove.F9.Pin (PinsOK)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-! ## Opening the memory's ghosts under a WP judgement -/

theorem wpS_ex {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ a, wpS p Q E s (Satisfies (P a))) :
    wpS p Q E s (Satisfies (∃∗ a, P a)) :=
  fun m ⟨hp, hh, hk⟩ => let ⟨a, ha⟩ := hh; h a m ⟨hp, ha, hk⟩

theorem wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies (⌜φ⌝ ∗ P)) :=
  fun m ⟨hp, hh, hk⟩ => by
    rw [pure_sepConj] at hh
    exact h hh.1 m ⟨hp, hh.2, hk⟩

omit [XHost] in
/-- The H cell at the literal byte offset `c = 8192 + 4 i` from `S`, split off the H area. -/
theorem hcellL (S : BitVec 64) (hs : List (BitVec 32)) (c i : Nat) (hc : c = 8192 + 4 * i) (hi : i < hs.length) :
    X86WP.Heap.pointsToWords32 (S + 8192#64) hs = ((S + BitVec.ofNat 64 c) ↦₃₂ hs.getD i 0#32) ∗
      (X86WP.Heap.pointsToWords32 (S + 8192#64) (hs.take i) ∗
        X86WP.Heap.pointsToWords32 (S + BitVec.ofNat 64 c + 4#64) (hs.drop (i + 1))) := by
  have e : S + 8192#64 + BitVec.ofNat 64 (4 * i) = S + BitVec.ofNat 64 c := by
    rw [BitVec.add_assoc, show (8192#64 : BitVec 64) = BitVec.ofNat 64 8192 from rfl, BitVec.ofNat_add_ofNat, hc]
  rw [WordList.words32_cell _ hs i hi, e]

omit [XHost] in
theorem sw32 {N : Nat} (h : N < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 N) = BitVec.ofNat 64 N := by
  apply BitVec.eq_of_toNat_eq
  have h' : N < 2 ^ 64 := Nat.lt_trans h (by decide)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h']

omit [XHost] in
theorem natShapeM_check {T : Tables2} {x y : QX T} (h : CheckStep x y) (n kd t lp : Nat) :
    natShapeM y n kd t lp = natShapeM x n kd t lp := by
  obtain ⟨-, -, hst, -, -, hV, -⟩ := h
  simp only [natShapeM, hst, hV]

omit [XHost] in
/-- The op block's offset `128 + 128 f` from entry `7 + f`'s flags (`imul $128` of bits 8..15, then `+ 128`). -/
theorem off_of_flags : ∀ f : Fin 8, BitVec.setWidth 64 (BitVec.ofNat 32 (1 + 256 * f.val) >>> 8 &&& 255#32) * 128#64 +
    128#64 = offOf f.val := by
  decide

omit [XHost] in
theorem rbx_of {db rdi : BitVec 64} {k : Nat} (hdi : rdi = BitVec.ofNat 64 k) (hk : k < 2 ^ 32) :
    db + BitVec.setWidth 64 (BitVec.setWidth 32 rdi) <<< 5 = db + BitVec.ofNat 64 (32 * k) := by
  rw [hdi]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  lia

def WholeEntryS (A : ArmsIR) : Prop :=
  ∀ (_hL : CoreLaws A.C) {T : Tables2} (_hG : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinModel.GuardSpec A.C T)
    (x : AArgsR A RecK) (q : QX T) (a : NOGArgs) {cv : CValH} {v : Handle} {hh : ReducibilityHint} {N : Name}
    {he hT hF hB : Handle},
    a.cv = cv → a.v = v → a.hh = hh → q.st = stOR A x.σ → q.V = fvxR A x → QRep q → q.st.WF2 →
    (∃ ent, q.st.nodes[a.cv.name]? = some ent) → (∃ ent, q.st.nodes[a.cv.type]? = some ent) →
    q.st.decodeN a.cv.name = some N → N ∈ natDivModNames → natOpGuardM q a = some true →
    q.st.decodeN he = some eqName → (q.V.findV q.st he).isSome = true →
    q.st.decodeN hT = some boolTrueName → natShapeM q hT 0 hB 0 = true →
    q.st.decodeN hF = some boolFalseName → natShapeM q hF 0 hB 0 = true →
    q.st.decodeE hB = some (.const boolName []) →
    ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.Whole A x cv v hh =
      (NatPins.stmtsSubstH.goF2 A.C cv.name v ((divModCertStmts N).drop 0) >>= fun tl =>
        NatPins.divModLoopHF2 A.C (fvxR A x) (flOfR A x) N cv.name v ([] ++ tl) x.σ.inl 0 x.σ.pst x.σ.pins)
        x.σ.core

section Regions

variable {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T)
  (hG : (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard"))
  (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
  (hNS : (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape"))
  (hL : CoreLaws A.C) (hGS : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinModel.GuardSpec A.C T)
  (hVal : ∀ x : AArgsR A RecK, RecOKR A x.d x.σ x.a → ∀ cv v hh, x.a.r = .defnDecl cv v hh →
    ((stOR A x.σ).decodeE v).isSome)
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (hrec : x.a.r = .defnDecl cv v hh)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (divModCR A).args x t) (hacc : (divModCR A).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (htr : RdOK tblAddr (4 * natOpWords.length))

include hk hP hG hEF hNS hL hGS hVal hrec hargs hacc hal htr in
set_option maxHeartbeats 8000000 in
theorem r_entry_of (hWE : WholeEntryS A) : (cuts A T W x cv v hh (NatOpTblCells ∗ R) ra t).Region
    ((divModXCR A).Outcome 0 x R ra t) .entry := by
  generalize hRf : NatOpTblCells ∗ R = Rf
  xenter hk
  obtain ⟨hst, hdf, hal8⟩ := hpre
  subst s
  have hkept : Kept t t := ⟨rfl, rfl, rfl, rfl⟩
  have h14 : t.regs.r14 = t.regs.r14 := rfl
  have h15 : t.regs.r15 = t.regs.r15 := rfl
  obtain ⟨h14t, h15t, ⟨⟨hdi, hk32, hrok⟩, cv', v', hh', hrec', hnames⟩, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  simp only [calleeNeed] at hneed
  rw [hrec, DeclH.defnDecl.injEq] at hrec'
  obtain ⟨rfl, rfl, rfl⟩ := hrec'
  have hrt := t.regs.rsp.toBitVec.isLt
  have hroom : x.lo.toNat + 144 ≤ t.regs.rsp.toBitVec.toNat := by lia
  rw [show (divModCR A).pre x t.noMem = ACellsR A x.S x.B x.d x.σ x.g ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) from rfl]
  rw [show ACellsR A x.S x.B x.d x.σ x.g = DeclCells x.S x.d ∗ A.V x.S x.B x.σ x.g from rfl]
  rw [show ((DeclCells x.S x.d ∗ A.V x.S x.B x.σ x.g) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
      Rf = ((DeclCells x.S x.d ∗ (NatOpTblCells ∗ A.V x.S x.B x.σ x.g)) ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R by rw [← hRf]; ac_rfl]
  rw [stack_layout x.lo _ hroom]
  refine wpS_held (V := A.V x.S x.B x.σ x.g) (Rest := ?restH) ?entHF2 (fun hH => ?_)
  case entHF2 => xent
  obtain ⟨x1, F1, hV1, hS1, hB1, hst1, hfv1, hlo1, hrep1, hacc1, hchk1, -⟩ :=
    hP.split x.S x.B x.σ x.g x.lo hlo0 hH
  refine wpS_weaken (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right hV1))))) ?_
  refine wpS_weaken (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (frame_of_region _))))))) ?_
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine wpS_ex (fun stw0 => wpS_ex (fun spw0 => wpS_ex (fun off0 => wpS_ex (fun ns0 => wpS_ex (fun np0 =>
    wpS_ex (fun vw0 => ?_))))))
  simp only [sepConj_assoc, sepConj_pure_left_comm]
  refine wpS_pure (fun ⟨hstw0, hspw0⟩ => ?_)
  have hrok0 := hrok
  obtain ⟨hkn, hshape, hrecat, hreclive⟩ := hrok0
  rw [hrec] at hrecat hreclive
  obtain ⟨⟨hnl, htl⟩, hvl⟩ := hreclive
  have hnn : ∃ ent, x1.st.nodes[cv.name]? = some ent := by rw [hst1]; exact hP.live_mp _ _ hnl.1
  have htn : ∃ ent, x1.st.nodes[cv.type]? = some ent := by rw [hst1]; exact hP.live_mp _ _ htl.1
  have htop : x.d.top ≤ x.d.bw.length := (by obtain ⟨-, hs, -, -⟩ := hrok; obtain ⟨-, -, -, -, ht, -, -⟩ := hs; exact ht)
  have hQA := hacc1 hA
  simp only [FrameCells]
  obtain ⟨hsr, hsw⟩ := hsa.guard (slack := 144) (by lia)
  xrun hk
  have hrsp136 : (t.regs.rsp.toBitVec - 136#64).toNat % 16 = 0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfp8 : t.regs.rsp.toBitVec - 136#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 144 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have he144 : (t.regs.rsp.toBitVec - 136#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 144 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa144 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 144) := hsa.below (by lia)
  have hstk144 : StackAt 0 (t.regs.rsp.toBitVec - BitVec.ofNat 64 144) := hsa144.guard (by have := hsa144.1; lia)
  xcallHe hG with (⟨x1, ⟨x.S, x.d, x.a.k, cv, v, hh⟩⟩ : QArgs T NOGArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [natOpGuardC, qC, sigNOG, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
      hlo1]
    xnormt
    xent
  case hal => exact hrsp136
  case hdf => exact hdf
  case hargs =>
    simp only [natOpGuardC, qC, sigNOG, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨by rw [h14t, hS1], by rw [h15t, hB1], ⟨hS1.symm, hdi, hk32, hkn, hshape, hrecat, hnn, htn, htop⟩, hrep1,
      ?_⟩
    rw [hlo1, he144]; simp only [nogNeed]; lia
  case hacc =>
    simp only [natOpGuardC, qC, sigNOG, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hQA, ⟨hdacc, htr⟩, by rw [hlo1, hfp8]; exact hsa144⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hfp8]; exact hstk144
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 hres2
  simp only [natOpGuardC, qC] at hres2 ⊢
  refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x2 hx2 => ?_)
  obtain ⟨hck2, hrep2⟩ := hx2
  obtain ⟨⟨b1, hb1, hrb1⟩, j, hj, hrdx⟩ := hres2
  simp only [afterCall] at hrdx
  have hQA2 := qacc_of_check hck2 hQA
  have hck2c := hck2
  obtain ⟨hS2, hB2, hst2, -, -, hV2, -, -, hhs2, -, -, -, hlo2, -⟩ := hck2
  have hj15 : j < 15 := by
    obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    simpa [natOpTbl_length] using hlt
  have hS2t : x2.S = t.regs.r14.toBitVec := by rw [hS2, hS1, h14t]
  have hlen2 : x2.hs.length = 4096 := hrep2.pins.1
  have hHr : RdOK (t.regs.r14.toBitVec + 8192#64) 16384 := by
    have := hQA2.2.2.2.1; rw [hS2t, hlen2] at this; exact this
  have h8192 : RdOK (t.regs.r14.toBitVec + 8192#64) 4 := hrd hHr 8192 (by decide) (by decide)
  have hTr : RdOK s2.regs.rdx.toBitVec 48 := by
    rw [hrdx]; exact htr.sub (48 * j) 48 (by rw [natOpWords_length]; lia)
  have hSw : WrOK t.regs.r14.toBitVec 4096 := by rw [h14t]; exact hdacc.1
  simp only [sigNOG, callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero, QCells, HCells,
    ConLecheX86.Prove.F9.PinsB.HCells, DeclCells]
  rw [tbl_cells j hj15 hrdx, hS2t, hlo1, ← h14t]
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  have hnz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
  have hb1t : b1 = true := by
    simp only [resB, afterCall] at hrb1
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrb1
      rw [hrb1] at hnz; exact absurd hnz (by decide)
    · rfl
  subst hb1t
  have hwk1 : WkOK x1.st (fvxR A x).wk := by have := hrep1.okv.wk; rw [hfv1] at this; exact this
  obtain ⟨f, N, hjf, hf8, hfN, hdN⟩ := dm_of_idx hrep1.pins hwk1 hj hnames
  have h136 : (t.regs.rsp.toBitVec - 136#64).toNat = t.regs.rsp.toBitVec.toNat - 136 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfp8' : t.regs.rsp.toBitVec - 136#64 - 8#64 = t.regs.rsp.toBitVec - 144#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa136 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 136) := hsa.below (by lia)
  have hB2t : t.regs.r15.toBitVec = x2.B := by rw [hB2, hB1, h15t]
  have hlo2' : x2.lo = x.lo := by rw [hlo2, hlo1]
  refine dcall_ef (y := x2) (n := hslot x2.hs 0) (F := ?F) (by xtgt) hEF ?m hrsp136 rfl hS2t.symm hB2t
    (sw_hof _ _) (node_of_decodeN (dec_BI_N_EQ hrep2.pins)) hrep2 (by rw [hlo2']; dsimp only; lia) hQA2
    (by rw [hlo2']; exact hsa136) ?e ?k
  case m =>
    dsimp only
    rw [hlo2', area_call (lo := x.lo) (r := t.regs.rsp.toBitVec - 136#64) (by lia), hfp8']
    simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells]
    rw [hS2t]; xnormt; xent
  case e =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case k =>
  intro s3 f3 hf3 hrep3 hz3
  simp only [afterCall] at hz3
  simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, hlo2']
  rw [hS2t]
  have h8364 := hrd hHr 8364 (by decide) (by decide)
  have h8368 := hrd hHr 8368 (by decide) (by decide)
  have h8516 := hrd hHr 8516 (by decide) (by decide)
  simp only [afterCall]
  clear hHr
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  have hnzE : (s3.regs.rax.toBitVec == 0#64) = false := by assumption
  have hfE : (x1.V.findV x1.st (hslot x1.hs 0)).isSome = true := by
    rw [← hst2, ← hV2, ← hhs2]
    cases h : (x2.V.findV x2.st (hslot x2.hs 0)).isSome
    · exact absurd (hz3.mpr h) (beq_eq_false_iff_ne.mp hnzE)
    · rfl
  have hQA3 : QAcc (qf x2 f3) := qacc_of_check (checkStep_qf x2 hf3) hQA2
  refine dcall_ns (y := qf x2 f3) (a := ⟨hslot x2.hs 43, 0, hslot x2.hs 81, 0⟩) (F := ?F1) (by xtgt) hNS ?m1
    hrsp136 rfl hS2t.symm hB2t ?r1 hrep3 (by dsimp only [qf]; rw [hlo2']; lia) hQA3
    (by dsimp only [qf]; rw [hlo2']; exact hsa136) ?e1 ?k1
  case m1 =>
    simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, hlo2']
    rw [hS2t]; xnormt; xent
  case r1 =>
    exact ⟨sw_hof _ _, node_of_decodeN (dec_BI_N_BOOL_TRUE hrep2.pins), rfl, Nat.two_pow_pos 32, sw_ofNat _, BitVec.isLt _,
      rfl, Nat.zero_le 1⟩
  case e1 =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case k1 =>
  intro s4 x4 hck4 hrep4 hres4
  have hb4 := ns_bool hres4
  have hQA4 := qacc_of_check hck4 hQA3
  have hck4c := hck4
  obtain ⟨hS4, hB4, hst4, -, -, hV4, -, -, hhs4, -, -, -, hlo4, -⟩ := hck4
  dsimp only [qf] at hS4 hB4 hst4 hV4 hhs4 hlo4
  have hS4t : x4.S = t.regs.r14.toBitVec := by rw [hS4, hS2t]
  have hB4t : t.regs.r15.toBitVec = x4.B := by rw [hB4, hB2t]
  have hlo4' : x4.lo = x.lo := by rw [hlo4, hlo2']
  have hlen4 : x4.hs.length = 4096 := hrep4.pins.1
  have hHr4 : RdOK (t.regs.r14.toBitVec + 8192#64) 16384 := by
    have := hQA4.2.2.2.1; rw [hS4t, hlen4] at this; exact this
  have h8368' := hrd hHr4 8368 (by decide) (by decide)
  have h8516' := hrd hHr4 8516 (by decide) (by decide)
  clear hHr4
  simp only [afterCall]
  simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, hlo2']
  rw [hS4t]
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  have hnz4 : (BitVec.setWidth 32 s4.regs.rax.toBitVec == 0#32) = false := by assumption
  have hsT : natShapeM (qf x2 f3) (hslot x2.hs 43) 0 (hslot x2.hs 81) 0 = true := hb4.2 hnz4
  refine dcall_ns (y := x4) (a := ⟨hslot x4.hs 44, 0, hslot x4.hs 81, 0⟩) (F := ?F2) (by xtgt) hNS ?m2
    hrsp136 rfl hS4t.symm hB4t ?r2 hrep4 (by rw [hlo4']; dsimp only; lia) hQA4 (by rw [hlo4']; exact hsa136) ?e2 ?k2
  case m2 =>
    simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, hlo4']
    rw [hS4t]; xnormt; xent
  case r2 =>
    exact ⟨sw_hof _ _, node_of_decodeN (dec_BI_N_BOOL_FALSE hrep4.pins), rfl, Nat.two_pow_pos 32, sw_ofNat _,
      BitVec.isLt _, rfl, Nat.zero_le 1⟩
  case e2 =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case k2 =>
  intro s5 x5 hck5 hrep5 hres5
  have hb5 := ns_bool hres5
  have hQA5 := qacc_of_check hck5 hQA4
  have hck5c := hck5
  obtain ⟨hS5, hB5, hst5, -, -, hV5, -, -, hhs5, -, -, -, hlo5, -⟩ := hck5
  have hS5t : x5.S = t.regs.r14.toBitVec := by rw [hS5, hS4t]
  have hlo5' : x5.lo = x.lo := by rw [hlo5, hlo4']
  have hlen5 : x5.hs.length = 4096 := hrep5.pins.1
  have hdat : (ent j).dat = 11392 + 64 * f := by rw [hjf]; exact (ent_dm' hf8).2
  have hHr5 : RdOK (t.regs.r14.toBitVec + 8192#64) 16384 := by
    have := hQA5.2.2.2.1; rw [hS5t, hlen5] at this; exact this
  have hcnt := hrd hHr5 (11392 + 64 * f) (by lia) (by lia)
  clear hHr5
  simp only [afterCall]
  simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, hlo4']
  rw [hS5t, hdat, sw32 (by lia), hcellL t.regs.r14.toBitVec x5.hs (11392 + 64 * f) (800 + 16 * f) (by lia)
    (by lia)]
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14 h15 rfl hkept, by xdrop hm⟩
  have hnz5 : (BitVec.setWidth 32 s5.regs.rax.toBitVec == 0#32) = false := by assumption
  have hsF : natShapeM x4 (hslot x4.hs 44) 0 (hslot x4.hs 81) 0 = true := hb5.2 hnz5
  have hc13 : CheckStep x1 (qf x2 f3) := checkStep_trans hck2c (checkStep_qf x2 hf3)
  have hc14 : CheckStep x1 x4 := checkStep_trans hc13 hck4c
  have hc15 : CheckStep x1 x5 := checkStep_trans hc14 hck5c
  have hsT1 : natShapeM x1 (hslot x1.hs 43) 0 (hslot x1.hs 81) 0 = true := by
    rw [← natShapeM_check hc13, ← hhs2]; exact hsT
  have hsF1 : natShapeM x1 (hslot x1.hs 44) 0 (hslot x1.hs 81) 0 = true := by
    rw [← natShapeM_check hc14, ← hhs2, ← hhs4]; exact hsF
  have hW := hWE hL hGS x x1 ⟨x.S, x.d, x.a.k, cv, v, hh⟩ rfl rfl rfl hst1 hfv1 hrep1
    hrep1.img.wf2 hnn htn hdN (List.mem_of_getElem? hfN) hb1 (dec_BI_N_EQ hrep1.pins) hfE
    (dec_BI_N_BOOL_TRUE hrep1.pins) hsT1 (dec_BI_N_BOOL_FALSE hrep1.pins) hsF1 (dec_BI_BOOL hrep1.pins)
  have hcert := dec_certArea hrep5.pins hrep5.closed (cert_area hfN)
  have hslotc : hslot x5.hs (800 + 16 * f) = (divModCertStmts N).length := hcert.2.1
  have hnsw : x5.hs.getD (800 + 16 * f) 0#32 = BitVec.ofNat 32 (divModCertStmts N).length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hslotc]
    simp only [hslot]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  have hoff : BitVec.setWidth 64 (BitVec.ofNat 32 (ent j).flags >>> 8 &&& 255#32) * 128#64 + 128#64 = offOf f := by
    rw [hjf, (ent_dm' hf8).1]; exact off_of_flags ⟨f, hf8⟩
  have hvD : ∃ e, (stOR A x.σ).decodeE v = some e := Option.isSome_iff_exists.mp (hVal x hrok cv v hh hrec)
  obtain ⟨g', hcl, hgr, hfvg, hlog⟩ := hchk1 x5 hc15 hrep5
  xcut (.stmt N f x.σ g' 0 [] stw0 spw0 np0 vw0)
  · refine ⟨⟨rfl, rfl, rfl, rfl, hkept, rbx_of hdi hk32⟩, ⟨hrec, hf8, hfN, by rw [← hst1]; exact hdN, hvD,
      by rw [← hst1]; exact hrep1.img.wf, ⟨x1.env, by rw [← hst1]; have h := hrep1.okv; rw [hfv1] at h; exact h⟩, rfl, hgr,
      hlog, hfvg⟩, rfl, hspw0, trivial, ?_, Nat.zero_le _, hcert.1, by first | rfl | trivial,
      ⟨hstw0, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, hW, ExOK.nil _⟩
    show t.regs.r14.toBitVec + _ = _
    rw [h14t]
  · simp only [MemC]
    rw [← hcellL t.regs.r14.toBitVec x5.hs (11392 + 64 * f) (800 + 16 * f) (by lia) (by lia)] at hm
    rw [hoff, ← hdat, ← tbl_cells j hj15 hrdx,
      area_call (lo := x.lo) (r := t.regs.rsp.toBitVec - 136#64) (by lia), h14t] at hm
    have hS5x : x5.S = x.S := by rw [hS5t, h14t]
    refine Satisfies.mono (entails_trans (Q := (QCells x5 ∗ F1) ∗ ?cFr) ?cA ?cB) hm
    case cA =>
      simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [hS5x]; xnormt; xent
    case cB =>
      refine entails_trans (sepConj_mono_left hcl) ?_
      rw [show ACellsR A x.S x.B x.d x.σ g' = DeclCells x.S x.d ∗ A.V x.S x.B x.σ g' from rfl, ← hRf]
      rw [← hnsw]
      simp only [StackCells, FrameCells, fpOf, DeclCells]
      have a136 : t.regs.rsp.toBitVec - 136#64 + 136#64 = t.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a128 : t.regs.rsp.toBitVec - 136#64 + 128#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a120 : t.regs.rsp.toBitVec - 136#64 + 120#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a112 : t.regs.rsp.toBitVec - 136#64 + 112#64 = t.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a104 : t.regs.rsp.toBitVec - 136#64 + 104#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a48 : t.regs.rsp.toBitVec - 136#64 + 48#64 = t.regs.rsp.toBitVec - 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a80 : t.regs.rsp.toBitVec - 136#64 + 80#64 = t.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a88 : t.regs.rsp.toBitVec - 136#64 + 88#64 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a92 : t.regs.rsp.toBitVec - 136#64 + 92#64 = t.regs.rsp.toBitVec - 44#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a96 : t.regs.rsp.toBitVec - 136#64 + 96#64 = t.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [a136, a128, a120, a112, a104, a48, a80, a88, a92, a96]
      xnormt; xent

include hk hP hG hEF hNS hL hGS hVal hrec hargs hacc hal htr in
/-- The entry: `r_entry_of` at DivModPinModel's `whole_entry` (whose statement is `WholeEntryS`). -/
theorem r_entry : (cuts A T W x cv v hh (NatOpTblCells ∗ R) ra t).Region
    ((divModXCR A).Outcome 0 x R ra t) .entry :=
  r_entry_of (hk := hk) (hP := hP) (hG := hG) (hEF := hEF) (hNS := hNS) (hL := hL) (hGS := hGS) (hVal := hVal)
    (x := x) (cv := cv) (v := v) (hh := hh) (hrec := hrec) (R := R) (ra := ra) (t := t) (hargs := hargs)
    (hacc := hacc) (hal := hal) (htr := htr) (ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinModel.whole_entry A)

end Regions

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
