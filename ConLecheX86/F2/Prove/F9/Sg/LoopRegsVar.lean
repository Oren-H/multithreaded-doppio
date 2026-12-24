import ConLecheX86.F2.Prove.F9.Sg.LoopRegsEntry
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.DivModPinVarLibR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws GrowsExt SplitR splitR_of)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinV (recs_cell1 prf_dec)

namespace ConLecheX86.F2.Prove.F9.Sg.Loop

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

theorem Keep.step {x : AArgsR A LoopA} {σ σ' : DS A.C} {g g' : A.G} (hK : Keep A x σ g)
    (hs : σ' = { σ with core := σ'.core, pst := σ'.pst }) (hg : A.Grows σ g σ' g') (hl : A.LoOK g' x.lo)
    (hf : A.fv σ' g' = A.fv σ g) : Keep A x σ' g' := by
  refine ⟨?_, A.grows_trans hK.grows hg, hl, hf.trans hK.fv⟩
  rw [hs]
  have h2 := hK.same
  generalize σ'.core = c at *
  generalize σ'.pst = p at *
  rw [h2]

/-- The word of the substitution's name is 0 exactly without a substitution. -/
theorem sbC_zero {σ : DS A.C} {k : Task} (h : TaskOK A σ k) : BitVec.ofNat 32 (sbC k.s) = 0#32 ↔ k.s = none := by
  obtain ⟨h1, -⟩ := h
  constructor
  · intro h0
    cases hs : k.s with
    | none => rfl
    | some cv =>
      rw [hs] at h1 h0
      have hlt := A.live_lt h1.2.1.1
      have h2 : (BitVec.ofNat 32 cv.1).toNat = 0 := by
        rw [show BitVec.ofNat 32 cv.1 = 0#32 from h0]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h2
      exact absurd h2 h1.1
  · intro h0; rw [h0]; rfl

set_option maxHeartbeats 4000000 in
theorem r_variant {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k) (x : AArgsR A LoopA) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : (loopA A x.S).args x t.noMem) (hacc : (loopA A x.S).acc x t.noMem)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hP : PinsCIR A T) (hV : PinsVIR A T W) (hL : CoreLaws A.C) {dPV : Nat}
    (hPV : F2.Prove.PinsC16.pnVariantEC.Meets dPV (Kraken.Labels.label! "pn_variant")) (hdPV : dPV ≤ 1024)
    (hWW : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (σ : DS A.C) (g : A.G) (v : Nat) (spw : List (BitVec 64)) :
    (cuts A T W x R ra t).Region ((loopA A x.S).Outcome 0 x R ra t) (.variant σ g v spw) := by
  xenter hk
  obtain ⟨hR, hK, hv8, h13, hspw, hW⟩ := hpre
  obtain ⟨e14, e15, hal16, hspn, hroom, hsa, hwr⟩ := call_facts A hargs hacc hal hR
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx⟩ := hR
  obtain ⟨-, -, ⟨-, -, htask, hfld, hfl⟩, -, -⟩ := hargs
  obtain ⟨⟨hA, hDA⟩, hT96, -⟩ := hacc
  have hTw : WrOK s.regs.rbx.toBitVec 96 := by rw [hbx]; exact hT96
  have hsn := s.regs.rsp.toBitVec.isLt
  have hf11 := f11 htask.2.2.2.1
  simp only [MemC, Stk, TX, TaskCells, ACellsR]
  rw [← hbx]
  xrun hk
  refine DivModPinVar.wpS_call_pvR A hV hPV X86WP.tgt_label (S := x.S) (B := x.B) (σ := σ) (g := g)
    (lo := x.lo) (v := v) (D := s.regs.rsp.toBitVec.toNat - x.lo.toNat) (Fr := ?Fr) hK.lo (by lia) (by lia)
    ?hm e14 e15 ?hdi ?hal hdf hA ?hstk ?hret ?hend
  case hm =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - _) _ ∗ _
    rw [low_room x.lo s.regs.rsp.toBitVec (by lia)]
    xent
  case hdi =>
    show s.regs.r13.toBitVec.toNat = v
    rw [h13, BitVec.toNat_ofNat]; lia
  case hal => exact hal16
  case hstk =>
    show StackAt dPV (s.regs.rsp.toBitVec - 8#64)
    exact (hsa.below (n := 8) (by lia)).guard (by
      have : (s.regs.rsp.toBitVec - BitVec.ofNat 64 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia)
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (Or.inr ⟨?_, by xdrop hm'⟩))
    exact hg.trans h14 h15 hkept
  case hret =>
    intro s' rv st' ps' gA hpv hres hgr hfv hlo hds
    refine ConLecheX86.Prove.F9.PinsC.wpS_held (V := A.V x.S x.B (withPinR A σ st' ps') gA) (Rest := ?restH) ?entH
      (fun hH => ?_)
    case entH => xent
    obtain ⟨x0, recs, F, hSR⟩ := splitR_of A T W hV x.S x.B (withPinR A σ st' ps') gA x.lo hlo hH
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hdsA, -, -⟩ := hV.pv x.S x.B (withPinR A σ st' ps') gA x.lo 0 hlo hH
    have hSR' := hSR
    obtain ⟨hsplit, hRok, hWfit, hWacc, hxS, hxB, hxst, hxV, hxlo, hrep, hqacc, hclC, hclM⟩ := hSR'
    have hq := hqacc hA
    have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [e14, ← hxS]; exact hq.1.1
    refine wpS_weak (sepConj_mono_right (sepConj_mono_left hsplit)) ?_
    simp only [QCells, ConLecheX86.Prove.F9.PinsC.WalkArea, Reg64s.get64]
    rw [hxS, ← e14, low_room x.lo s.regs.rsp.toBitVec (by lia)]
    xrun hk
    · xend
      exact Or.inr ⟨ConLecheX86.Prove.F9.Decl.giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
    · rename_i hnz
      cases rv with
      | none =>
        have h0 : s'.regs.rax.toBitVec = 0#64 := hres
        simp [h0] at hnz
      | some q =>
        have hrax : s'.regs.rax.toBitVec = W + BitVec.ofNat 64 (2048 * v) := hres
        have hpq := DivModPinVar.pnVariant_parsed hpv
        have hv8' : v < 8 := DivModPinVar.parsed_lt8 (ps := ps') hRok hpq
        have hrbp : BitVec.ofNat 64 (128 + 128 * x.a.k.f) + s'.regs.rax.toBitVec =
            ConLecheX86.Prove.F9.PinsC.C16.blkAddr W v x.a.k.f := by
          rw [hrax]; unfold ConLecheX86.Prove.F9.PinsC.C16.blkAddr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have hob := blk_ok (A := A) (σ := withPinR A σ st' ps') hRok ⟨hrbp, hv8', htask.2.2.2.1, hpq⟩
        have hE : BitVec.ofNat 64 (128 + 128 * x.a.k.f) + s'.regs.rax.toBitVec =
            W + BitVec.ofNat 64 (8 * (256 * v + 16 + 16 * x.a.k.f)) := by
          rw [hrax]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have hlen : recs.length = 2048 := hRok.1
        rw [recs_cell1 W recs (256 * v + 16 + 16 * x.a.k.f) (by lia) _ hE]
        have hWa : WrOK W (8 * 2048) := hWacc hA
        have hrd8 : RdOK (BitVec.ofNat 64 (128 + 128 * x.a.k.f) + s'.regs.rax.toBitVec + 8#64) 8 := by
          refine RdOK.within_wr hWa ?_
          rw [hE]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have hnpw : recs.getD (256 * v + 16 + 16 * x.a.k.f + 1) 0#64 = BitVec.ofNat 64 (prfOf q x.a.k.f).length :=
          hob.2.1
        have hnp8 : (prfOf q x.a.k.f).length ≤ 8 := hob.2.2.2.1
        have hK1 : Keep A x (withPinR A σ st' ps') gA := hK.step rfl hgr hlo hfv
        have hinl : σ.inl = x.σ.inl := congrArg (·.inl) hK.same
        have hpins : σ.pins = x.σ.pins := congrArg (·.pins) hK.same
        have hWh : Whole A x = afterHits A.C (ldOf A x) (rdOf x.a.k v ps' (x.σ.pins.drop (v + 1)) q) (prfOf q x.a.k.f)
            (withPinR A σ st' ps').core := by
          rw [hW]
          rw [hinl] at hpv
          exact round_some hL (ldOf A x) x.a.k hfld rfl hds.2.2.2.toWF (by have h := hds.2.2.1; rwa [hinl] at h)
            hds.2.1 (hpins ▸ hds.1) hpv
        have hRegs : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.r14 = s.regs.r14 →
            s2.regs.r15 = s.regs.r15 → s2.df = false → Kept t s2 → s2.regs.rbx = s.regs.rbx → Regs A x t s2 := by
          intro s2 a1 a2 a3 a4 a5 a6
          exact ⟨by rw [a1]; exact hsp, a2.trans h14, a3.trans h15, a4, a5, by rw [a6]; exact hbx⟩
        xrun hk
        · xend
          exact Or.inr ⟨ConLecheX86.Prove.F9.Decl.giveUpAt_of GiveUp.exhausted h14 h15 rfl hkept, by xdrop hm⟩
        ·
          rename_i _ hz
          have hs0 : x.a.k.s = none := (sbC_zero htask).mp hz
          obtain ⟨g', hV2, hg2, hf2, hl2⟩ := hclC x0
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl⟩ hrep
          xcut (.att (withPinR A σ st' ps') g' v q (prfOf q x.a.k.f) false spw)
          · refine ⟨hRegs _ rfl rfl rfl rfl hkept rfl, hK1.step rfl hg2 hl2 hf2, hv8', h13, hpq, hrbp, hspw,
              fun h hh => ?_, hnp8, rfl, ?_, fun h => absurd h (by decide), fun _ => rfl,
              hWh.trans (hits_none _ _ _ hs0 _)⟩
            · obtain ⟨E, hE'⟩ := prf_dec hdsA hpq x.a.k.f h hh
              exact live_of_dec hP hdsA.2.2.2 hE'
            · show BitVec.ofNat 64 (128 + 128 * x.a.k.f) + s'.regs.rax.toBitVec + 32#64 = _
              rw [hrbp]
          · simp only [MemC, ACellsR]
            refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hV2))) ?_
            simp only [Stk, TX, TaskCells, QCells, ConLecheX86.Prove.F9.PinsC.WalkArea]
            rw [hxS, ← e14, ← hbx, recs_cell1 W recs (256 * v + 16 + 16 * x.a.k.f) (by lia) _ hE]
            xsep hm
          · lia
        ·
          rename_i _ hz _
          obtain ⟨cv, hcv⟩ : ∃ cv, x.a.k.s = some cv := by
            cases h : x.a.k.s with
            | none => rw [(sbC_zero htask).mpr h] at hz; simp at hz
            | some cv => exact ⟨cv, rfl⟩
          rw [area_call (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
          have hsa8 := hsa.below (n := 8) (by lia)
          xcallHe hWW with (⟨x0.ws, x0.wb, x0.gen + 1#32⟩ : ConLecheX86.Prove.Walk.Wrap.WrapArgs) (frame := Fw)
          case hmem =>
            simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64, memRegion_zero, emp_sepConj]
            xent
          case hd => lia
          case hal => exact hal16
          case hdf => rfl
          case hargs => exact ⟨hrep.wlen, hrep.wfit⟩
          case hacc =>
            exact ⟨hq.2.2.2.2.1, hwS.sub 532 4 (by lia), RdOK.of_wr (hwS.sub 928 8 (by lia))⟩
          case hstk =>
            exact hsa8.guard (slack := 0) (by have := hsa8.1; lia)
          case hend => intro _ _ _ h; exact h.elim
          case hret =>
            intro s2 hres2
            simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, memRegion_zero, emp_sepConj]
            xrun hk
            xcut (.subst (withPinR A σ st' ps') gA v cv q x0
              { x0 with gen := 1#32, ws := ConLecheX86.Prove.Walk.clearStamps x0.ws } recs F 0 [] spw)
            · refine ⟨hRegs _ rfl rfl rfl rfl hkept rfl, hK1, hv8', h13, hcv, hpq, hrbp, hspw, hnp8, trivial,
                Nat.zero_le _, rfl, rfl, hSR, DivModPinVar.makeStep_walk x0 _ _, DivModPinVar.QRep.wrap hrep, hqacc,
                DivModPinVar.memo15_wrap hrep _, ?_, hWh, fun h hh => absurd hh (List.not_mem_nil), hdsA⟩
              rw [List.take_zero, hxst]; rfl
            · simp only [MemO, Stk, TX, TaskCells, QCells, ConLecheX86.Prove.F9.PinsC.WalkArea]
              rw [hxS, ← e14, ← hbx, recs_cell1 W recs (256 * v + 16 + 16 * x.a.k.f) (by lia) _ hE,
                area_call (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
              xsep hm
            · lia
        ·
          rename_i _ hz hnc0 _
          obtain ⟨cv, hcv⟩ : ∃ cv, x.a.k.s = some cv := by
            cases h : x.a.k.s with
            | none => rw [(sbC_zero htask).mpr h] at hz; simp at hz
            | some cv => exact ⟨cv, rfl⟩
          have hnc : x0.gen.toNat + 1 < 2 ^ 32 := by
            simp only [decide_eq_false_iff_not] at hnc0; lia
          xcut (.subst (withPinR A σ st' ps') gA v cv q x0 { x0 with gen := x0.gen + 1#32 } recs F 0 [] spw)
          · refine ⟨hRegs _ rfl rfl rfl rfl hkept rfl, hK1, hv8', h13, hcv, hpq, hrbp, hspw, hnp8, trivial,
              Nat.zero_le _, rfl, rfl, hSR, DivModPinVar.makeStep_walk x0 _ x0.ws, DivModPinVar.QRep.bump hrep hnc,
              hqacc, DivModPinVar.memo15_bump hrep hnc _, ?_, hWh, fun h hh => absurd hh (List.not_mem_nil), hdsA⟩
            rw [List.take_zero, hxst]; rfl
          · simp only [MemO, Stk, TX, TaskCells, QCells, ConLecheX86.Prove.F9.PinsC.WalkArea]
            rw [hxS, ← e14, ← hbx, recs_cell1 W recs (256 * v + 16 + 16 * x.a.k.f) (by lia) _ hE]
            xsep hm
          · lia

end

end ConLecheX86.F2.Prove.F9.Sg.Loop
