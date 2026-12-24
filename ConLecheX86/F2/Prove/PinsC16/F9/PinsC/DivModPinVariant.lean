import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCuts
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinVarLib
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
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.DivModPinVarLibR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclCells)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinV

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin

variable [XHost] {A : ArmsIR}

omit [XHost] in
/-- The stack below a frame at `r` down to `lo`: the callee's room of `r - lo` bytes is the return slot and the
area below it. -/
theorem room_eq (lo r : BitVec 64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion (r - BitVec.ofNat 64 (r.toNat - lo.toNat)) (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have e : r - BitVec.ofNat 64 (r.toNat - lo.toNat) = lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt; have := lo.isLt; lia
  rw [e, ConLecheX86.Prove.F9.Decl.stack_split (n := 8) h, sepConj_comm]

omit [XHost] in
/-- PNSET's records around word `b + 1` (the proof count of an op block at word `b`, `E` its address). -/
theorem recs_cell1 (W : BitVec 64) (recs : List (BitVec 64)) (b : Nat) (hb : b + 1 < recs.length)
    (E : BitVec 64) (hE : E = W + BitVec.ofNat 64 (8 * b)) :
    (W ↦₆₄* recs) = (W ↦₆₄* recs.take (b + 1)) ∗ ((E + 8#64) ↦₆₄ recs.getD (b + 1) 0#64) ∗
      ((E + 16#64) ↦₆₄* recs.drop (b + 2)) := by
  rw [ConLecheX86.WordArrays.words_split W recs (b + 1) hb]
  have e1 : W + BitVec.ofNat 64 (b + 1) * 8#64 = E + 8#64 := by rw [hE]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : E + 8#64 + 8#64 = E + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]

omit [XHost] in
theorem sw32_ofNat (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

def RoundHits (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) : Prop :=
  ∀ (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (k : Nat)
    (q : Pins.PinSetH) (st' : Store) (ps' : Pins.PinSt),
    Keep A x cv v hh N f σ g → PinsDSOKR A σ →
    Pins.pnVariantF2 σ.inl.1 σ.inl.2 k (stOR A σ) σ.pst = .ok (some q, st', ps') →
    loopM A.C (mdOf A x cv v N stS) k σ.pst (x.σ.pins.drop k) σ.core =
      afterHits A.C (mdOf A x cv v N stS) (rdOf k ps' (x.σ.pins.drop (k + 1)) q f) (prfOf q f)
        (withPinR A σ st' ps').core

theorem keep_step {x : AArgsR A RecK} {cv : CValH} {v : Handle} {hh : ReducibilityHint} {N : Name} {f : Nat}
    {σ : DS A.C} {g : A.G} (hK : Keep A x cv v hh N f σ g) {σ' : DS A.C} {g' : A.G}
    (hs : σ' = { σ with core := σ'.core, pst := σ'.pst }) (hg : A.Grows σ g σ' g') (hl : A.LoOK g' x.lo)
    (hf : A.fv σ' g' = A.fv σ g) : Keep A x cv v hh N f σ' g' := by
  refine ⟨hK.hrec, hK.f8, hK.fN, hK.dN, hK.vD, hK.wf0, hK.env0, ?_, A.grows_trans hK.grows hg, hl, hf.trans hK.fv⟩
  rw [hs]
  have h2 := hK.same
  generalize σ'.core = c at *
  generalize σ'.pst = p at *
  rw [h2]

/-- The memory of a `wpS` goal weakened by an entailment. -/
theorem wpS_weaken' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (hw : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => hw m (Satisfies.mono h hm)

set_option maxHeartbeats 4000000 in
/-- **The variant loop's head** (cut `variant` of round `r`): to cut `subst` with no proof done, or a give-up. -/
theorem r_variant {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k)
    (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (r : Nat)
    (stw spw : List (BitVec 32)) (np : BitVec 32)
    (hargs : (divModCR A).args x t) (hacc : (divModCR A).acc x t)
    (hV : PinsVIR A T W) {dPV : Nat}
    (hPV : F2.Prove.PinsC16.pnVariantEC.Meets dPV (Kraken.Labels.label! "pn_variant")) (hdPV : dPV ≤ 1024)
    (hal16 : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hWW : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hRound : RoundHits x cv v hh) (hGE : GrowsExt A) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t) (.variant N f σ g stS r stw spw np) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hK, hr8, hST, hspw, hstS, hW, hEx⟩ := hpre
  obtain ⟨h14t, h15t, ⟨⟨hdi, hk32, hrec⟩, cv', v', h', hr', hnm⟩, hloA, hneed⟩ := hargs
  obtain ⟨⟨hAcc, hDAcc⟩, harea⟩ := hacc
  have e14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have e15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hlo2 : x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hfp : (fpOf t).toNat = t.regs.rsp.toBitVec.toNat - 136 := by
    simp only [fpOf]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwF : WrOK s.regs.rsp.toBitVec 144 := by
    rw [hsp]
    refine harea.2.2.within ?_
    have e : (fpOf t - x.lo).toNat = (fpOf t).toNat - x.lo.toNat := by
      simp only [fpOf] at hfp ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have := harea.1
    lia
  show wpS b4 _ _ s (Satisfies _)
  simp only [StackCells, FrameCells, ACellsR]
  rw [← hsp]
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by rw [hsp, hfp]
  xrun hk
  refine DivModPinVar.wpS_call_pvR A hV hPV X86WP.tgt_label (S := x.S) (B := x.B) (σ := σ) (g := g)
    (lo := x.lo) (v := r) (D := s.regs.rsp.toBitVec.toNat - x.lo.toNat) (Fr := ?Fr) hK.lo (by lia) (by lia)
    ?hm e14 e15 ?hdi ?hal hdf hAcc ?hstk ?hret ?hend
  case hm =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - _) _ ∗ _
    rw [room_eq x.lo s.regs.rsp.toBitVec (by lia)]
    xent
  case hdi =>
    show (BitVec.ofNat 64 r).toNat = r
    rw [BitVec.toNat_ofNat]; lia
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    lia
  case hstk =>
    show StackAt dPV (s.regs.rsp.toBitVec - 8)
    have h1 := harea.below (n := 144) (by lia)
    have h2 := h1.guard (slack := dPV) (by
      have : (t.regs.rsp.toBitVec - BitVec.ofNat 64 144).toNat = t.regs.rsp.toBitVec.toNat - 144 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia)
    have e : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 144 := by
      rw [hsp]; simp only [fpOf]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; exact h2
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (Or.inr ⟨?_, by xdrop hm'⟩))
    exact hg.trans (by simp only [callEntry, Reg64s.set64]; exact h14) (by simp only [callEntry, Reg64s.set64]; exact h15)
      (by simp only [callEntry]; exact hkept)
  case hret =>
    intro s' rv st' ps' gA hpv hres hgr hfv hlo hds
    refine wpS_held (V := A.V x.S x.B (withPinR A σ st' ps') gA) (Rest := ?restH) ?entHF2 (fun hH => ?_)
    case entHF2 => xent
    obtain ⟨x0, recs, F, hS⟩ := splitR_of A T W hV x.S x.B (withPinR A σ st' ps') gA x.lo hlo hH
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hdsA, -, -⟩ := hV.pv x.S x.B (withPinR A σ st' ps') gA x.lo 0 hlo hH
    obtain ⟨hsplit, hRok, hWfit, hWacc, hxS, hxB, hxst, hxV, hxlo, hrep, hqacc, hclC, hclM⟩ := hS
    have hq := hqacc hAcc
    have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [e14, ← hxS]; exact hq.1.1
    refine wpS_weaken' (sepConj_mono_right (sepConj_mono_left hsplit)) ?_
    simp only [QCells, WalkArea, Reg64s.get64]
    rw [hxS, ← e14, room_eq x.lo s.regs.rsp.toBitVec (by lia)]
    xrun hk
    · xend
      exact Or.inr ⟨ConLecheX86.Prove.F9.Decl.giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
    · rename_i hnz
      cases rv with
      | none =>
        have h0 : s'.regs.rax.toBitVec = 0#64 := hres
        simp [h0] at hnz
      | some q =>
        have hrax : s'.regs.rax.toBitVec = W + BitVec.ofNat 64 (2048 * r) := hres
        have hpq := DivModPinVar.pnVariant_parsed hpv
        have hRok' : ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK ps' recs := hRok
        have hr8' : r < 8 := DivModPinVar.parsed_lt8 hRok' hpq
        have hf8 := hK.f8
        have hob := DivModPinVar.opblk_ok hRok' hpq (Nat.lt_of_lt_of_le hf8 (by decide))
        have hlen : recs.length = 2048 := hRok.1
        have hE : offOf f + s'.regs.rax.toBitVec = W + BitVec.ofNat 64 (8 * DivModPinVar.blkW r f) := by
          rw [hrax]; simp only [offOf, DivModPinVar.blkW]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have hbl := DivModPinVar.blkW_lt hr8' (Nat.lt_of_lt_of_le hf8 (by decide)) (j := 1) (by lia)
        rw [recs_cell1 W recs (DivModPinVar.blkW r f) (by lia) _ hE]
        have hWa : WrOK W (8 * 2048) := hWacc hAcc
        have hrd8 : RdOK (offOf f + s'.regs.rax.toBitVec + 8#64) 8 := by
          refine RdOK.within_wr hWa ?_
          rw [hE]; simp only [DivModPinVar.blkW] at hbl ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have hpre1 : ∀ (s2 : MachineData), s2.regs.rsp = s.regs.rsp → s2.regs.r14 = s.regs.r14 →
            s2.regs.r15 = s.regs.r15 → s2.df = false → Kept t s2 → s2.regs.rbx = s.regs.rbx →
            Regs A x t s2 := by
          intro s2 a1 a2 a3 a4 a5 a6
          exact ⟨by rw [a1]; exact hsp, a2.trans h14, a3.trans h15, a4, a5, by rw [a6]; exact hbx⟩
        have hK1 : Keep A x cv v hh N f (withPinR A σ st' ps') gA := keep_step hK rfl hgr hlo hfv
        have hWh := hRound N f σ g stS r q st' ps' hK hds hpv
        have hrbp : offOf f + s'.regs.rax.toBitVec = ConLecheX86.Prove.F9.PinsC.C16.blkAddr W r f := hE.trans (DivModPinVar.blkAddr_eq W r f).symm
        have hSR : SplitR A T W x.S x.B (withPinR A σ st' ps') gA x.lo x0 recs F :=
          ⟨hsplit, hRok, hWfit, hWacc, hxS, hxB, hxst, hxV, hxlo, hrep, hqacc, hclC, hclM⟩
        have hnp : BitVec.setWidth 32 (recs.getD (DivModPinVar.blkW r f + 1) 0#64) = npW (prfOf q f) := by
          rw [show recs.getD (DivModPinVar.blkW r f + 1) 0#64 = BitVec.ofNat 64 (prfOf q f).length from hob.2.1,
            sw32_ofNat]
        xrun hk
        · xend
          exact Or.inr ⟨ConLecheX86.Prove.F9.Decl.giveUpAt_of GiveUp.exhausted h14 h15 rfl hkept, by xdrop hm⟩
        · have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
            have h1 := harea.below (n := 144) (by lia)
            have h2 := h1.guard (slack := 0) (by
              have : (t.regs.rsp.toBitVec - BitVec.ofNat 64 144).toNat = t.regs.rsp.toBitVec.toNat - 144 := by
                ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              lia)
            have e : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 144 := by
              rw [hsp]; simp only [fpOf]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            rw [e]; exact h2
          xcallHe hWW with (⟨x0.ws, x0.wb, x0.gen + 1#32⟩ : ConLecheX86.Prove.Walk.Wrap.WrapArgs) (frame := Fw)
          case hmem =>
            simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64, memRegion_zero, emp_sepConj]
            xent
          case hd => lia
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf => rfl
          case hargs => exact ⟨hrep.wlen, hrep.wfit⟩
          case hacc =>
            exact ⟨hq.2.2.2.2.1, hwS.sub 532 4 (by lia), RdOK.of_wr (hwS.sub 928 8 (by lia))⟩
          case hstk => exact hstk0
          case hend => intro _ _ _ h; exact h.elim
          case hret =>
            intro s2 hres2
            simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, memRegion_zero, emp_sepConj]
            xrun hk
            xcut (.subst N f (withPinR A σ st' ps') gA stS r q x0
              { x0 with gen := 1#32, ws := ConLecheX86.Prove.Walk.clearStamps x0.ws } recs F 0 [] stw spw)
            · refine ⟨hpre1 _ rfl rfl rfl rfl hkept rfl, hK1, hr8', hpq, hrbp, hST, hspw, hob.2.2.2.1, hstS, trivial,
                Nat.zero_le _, rfl, fun j hj => absurd hj (Nat.not_lt_zero _), hSR,
                DivModPinVar.makeStep_walk x0 _ _, DivModPinVar.QRep.wrap hrep, hqacc,
                DivModPinVar.memo15_wrap hrep _, ?_, hWh ▸ hW, ExOK.of_eq hxst.symm (hEx.grows hGE hgr), hdsA⟩
              rw [List.take_zero, hxst]; rfl
            · simp only [StackCells, FrameCells, QCells, WalkArea]
              rw [← hsp, hxS, ← e14, recs_cell1 W recs (DivModPinVar.blkW r f) (by lia) _ hE, ← hnp]
              xsep hm
            · lia
        · rename_i _ hnc0 _
          have hnc : x0.gen.toNat + 1 < 2 ^ 32 := by
            simp only [decide_eq_false_iff_not] at hnc0; lia
          xcut (.subst N f (withPinR A σ st' ps') gA stS r q x0 { x0 with gen := x0.gen + 1#32 } recs F 0 [] stw spw)
          · refine ⟨hpre1 _ rfl rfl rfl rfl hkept rfl, hK1, hr8', hpq, hrbp, hST, hspw, hob.2.2.2.1, hstS, trivial,
              Nat.zero_le _, rfl, fun j hj => absurd hj (Nat.not_lt_zero _), hSR,
              DivModPinVar.makeStep_walk x0 _ x0.ws, DivModPinVar.QRep.bump hrep hnc, hqacc,
              DivModPinVar.memo15_bump hrep hnc _, ?_, hWh ▸ hW, ExOK.of_eq hxst.symm (hEx.grows hGE hgr), hdsA⟩
            rw [List.take_zero, hxst]; rfl
          · simp only [StackCells, FrameCells, QCells, WalkArea]
            rw [← hsp, hxS, ← e14, recs_cell1 W recs (DivModPinVar.blkW r f) (by lia) _ hE, ← hnp]
            xsep hm
          · lia

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinV
