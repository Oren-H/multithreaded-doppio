import ConLecheX86.F2.Prove.F9.Sg.LoopRegsSubst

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
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (GrowsExt)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinV (words_cut)

namespace ConLecheX86.F2.Prove.F9.Sg.Loop

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

omit [XHost] in
/-- The caller's eight words hold the proofs, or nothing is asked of them. -/
theorem words_own (T : BitVec 64) (spw : List (BitVec 64)) (sps : List Handle) (own : Bool) (P : BitVec 64)
    (hP : own = true → P = T) (hl : sps.length ≤ spw.length) (h : own = true → spw.take sps.length = prfWords sps) :
    ∃ Rs : SepProp, (T ↦₆₄* spw) = (if own then (P ↦₆₄* prfWords sps) else emp) ∗ Rs := by
  cases own with
  | false => exact ⟨(T ↦₆₄* spw), by simp only [Bool.false_eq_true, ↓reduceIte, emp_sepConj]⟩
  | true =>
    refine ⟨((T + BitVec.ofNat 64 (8 * sps.length)) ↦₆₄* spw.drop sps.length), ?_⟩
    rw [words_cut T spw sps.length hl _ rfl, h rfl, hP rfl]
    rfl

set_option maxHeartbeats 4000000 in
theorem r_att {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k) (x : AArgsR A LoopA) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : (loopA A x.S).args x t.noMem) (hacc : (loopA A x.S).acc x t.noMem)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hGE : GrowsExt A) (hFL : DmCertCheck.FvLiftR A)
    (hT : (tryA A W x.S).Meets 0 (Kraken.Labels.label! "sg_try"))
    (σ : DS A.C) (g : A.G) (v : Nat) (q : Pins.PinSetH) (sps : List Handle) (own : Bool) (spw : List (BitVec 64)) :
    (cuts A T W x R ra t).Region ((loopA A x.S).Outcome 0 x R ra t) (.att σ g v q sps own spw) := by
  xenter hk
  obtain ⟨hR, hK, hv8, h13, hpq, hbp, hspw, hlv, hl8, hln, hdx, hown, hnown, hW⟩ := hpre
  obtain ⟨e14, e15, hal16, hspn, hroom, hsa, hwr⟩ := call_facts A hargs hacc hal hR
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx⟩ := hR
  obtain ⟨-, -, ⟨-, -, htask, hfld, hfl⟩, -, hneed⟩ := hargs
  obtain ⟨⟨hA, hDA⟩, hT96, -⟩ := hacc
  change x.lo.toNat + 1536 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have hsn := s.regs.rsp.toBitVec.isLt
  obtain ⟨P, hPe⟩ : ∃ P, (if own then x.a.T else ConLecheX86.Prove.F9.PinsC.C16.blkAddr W v x.a.k.f) + 32#64 = P :=
    ⟨_, rfl⟩
  rw [hPe] at hdx
  have hPo : own = true → P = x.a.T + 32#64 := by intro h; rw [← hPe, h]; rfl
  obtain ⟨Rs, hRs⟩ := words_own (x.a.T + 32#64) spw sps own P hPo (by lia) hown
  simp only [MemC, Stk, TX]
  rw [hRs]
  xrun hk
  refine wpS_callX (A := A) hT X86WP.tgt_label (x := ⟨x.S, x.B, x.d, σ, g, x.lo,
    ⟨x.a.T, x.a.k, ⟨v, x.a.k.f, q, x.a.fl⟩, P, sps, own⟩⟩) (Fr := ?Fr) ?hm hal16 hdf e14 e15 ?hregs hK.lo ?hneed
    ⟨hA, hDA⟩ ?hx hsa ?hend ?hret
  case hm => simp only [TryX]; xent
  case hregs =>
    refine ⟨rfl, ⟨hbp, hv8, htask.2.2.2.1, hpq⟩, hbx, hdx, rfl, TaskOK.grows hK.grows htask, ?_, hlv, hl8, hln, ?_⟩
    · have h := FlOK.grows hGE hK.grows hfl
      rw [← hK.fv] at h
      exact h
    · intro h
      refine ⟨hnown h, ?_⟩
      show P = _
      rw [← hPe]; simp only at h; rw [h]; rfl
  case hneed => show x.lo.toNat + (1280 + 8) ≤ s.regs.rsp.toBitVec.toNat; lia
  case hx =>
    refine ⟨RdOK.of_wr (hT96.sub 0 32 (by lia)) |> (by simpa using ·), fun h => ?_⟩
    show RdOK P (8 * sps.length)
    rw [hPo h]
    exact RdOK.of_wr (hT96.sub 32 (8 * sps.length) (by lia))
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (Or.inr ⟨?_, by xdrop hm'⟩))
    exact hg.trans h14 h15 hkept
  case hret =>
    intro s2 b σ2 g2 hm2 hres2 hg2 hlo2
    obtain ⟨hrun, hs2⟩ := liftC_ok hm2
    have hfv2 := core_fv hFL hs2 hg2
    have hpst : σ2.pst = σ.pst := by rw [hs2]
    change gateTryHF2 A.C (A.fv σ g) x.a.fl x.a.k.s x.a.k.Q (upOf x.a.k q)
      (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q x.a.k.f) sps σ.core = .ok (b, σ2.core) at hrun
    rw [hK.fv] at hrun
    simp only [TryX]
    xrun hk
    ·
      rename_i hz
      have hb : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd hz (hres2.2 rfl)
      subst hb
      have hWn : Whole A x = loopM A.C (ldOf A x) (v + 1) σ2.pst (x.σ.pins.drop (v + 1)) σ2.core := by
        rw [hW, hpst]
        exact try_false (ldOf A x) (rdOf x.a.k v σ.pst (x.σ.pins.drop (v + 1)) q) hrun
      xcut (.variant σ2 g2 (v + 1) spw)
      · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, hK.step ?_ hg2 hlo2 hfv2, by lia, ?_, hspw, hWn⟩
        · rw [hpst]; exact hs2
        · rw [h13]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · simp only [MemC, Stk, TX]
        rw [hRs]
        xsep hm
      · lia
    ·
      rename_i hz
      have hb : b = true := by
        refine hres2.1 ?_
        intro h0
        simp only [afterCall] at h0
        rw [h0] at hz; simp at hz
      subst hb
      have hWn : Whole A x = .ok (σ.pst, σ2.core) := by
        rw [hW]
        exact try_true (ldOf A x) (rdOf x.a.k v σ.pst (x.σ.pins.drop (v + 1)) q) hrun
      have hσ2 : σ2 = { x.σ with core := σ2.core, pst := σ.pst } := by
        rw [hs2]
        have h2 := hK.same
        generalize σ2.core = c at *
        generalize σ.pst = p at *
        rw [h2]
      have hm0 : pinC A.C (gateLoopHF2 A.C (fvxR A x) x.a.fl x.a.k.s x.a.k.Q x.a.k.u x.a.fld x.σ.inl 0 x.σ.pst
          x.σ.pins) x.σ = .ok ((), σ2) := by
        have h := DivModPinModel.pinC_of (C := A.C) (σ := x.σ) hWn
        rw [← hσ2] at h
        exact h
      xend
      refine DmCertCheck.amXC_ret A (v := ()) (σ' := σ2) (g' := g2) ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hm0
        trivial (A.grows_trans hK.grows hg2) ?_
      · show s.regs.rsp.toBitVec + 48#64 = _
        rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · have h1 : (TaskCells x.a.T x.S x.a.k ∗ if own = true then (P ↦₆₄* prfWords sps) else emp) ∗ Rs ⊢
            LoopX x.S x.a := by
          rw [sepConj_assoc, ← hRs]
          refine sepConj_mono_right ?_
          have h := w64_region (x.a.T + 32#64) spw (by lia)
          rw [hspw] at h
          exact h
        have h2 := stk_back x.lo s.regs.rsp.toBitVec ra t t.regs.rsp.toBitVec hsp (by lia)
        have hm' : m ⊨ Stk x.lo s.regs.rsp.toBitVec ra t ∗ (((TaskCells x.a.T x.S x.a.k ∗
            if own = true then (P ↦₆₄* prfWords sps) else emp) ∗ Rs) ∗ (ACellsR A x.S x.B x.d σ2 g2 ∗ R)) := by
          refine Satisfies.mono (Entails.of_eq ?_) hm
          unfold Stk; ac_rfl
        refine Satisfies.mono (Entails.of_eq ?_) (Satisfies.mono (sepConj_mono h2 (sepConj_mono_left h1)) hm')
        ac_rfl

end

end ConLecheX86.F2.Prove.F9.Sg.Loop
