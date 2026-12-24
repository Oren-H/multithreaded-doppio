import ConLecheX86.F2.Prove.F11.G0.FvarRangeGo
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.Prove.F11.MentionsAny
import ConLecheX86.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarRange
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar
open ConLecheX86.Prove.F11.G0.FvarRange (eOf area_top2)

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords numW)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo KLookRuns bwClearC raise_lt raise_ge)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW leafCode)

variable [XHost]

omit [XHost] in
theorem numW_next (N : Nat) : numW N + 65536#32 = numW (N + 1) := by
  unfold numW
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem area_tail (lo r : BitVec 64) (h : lo.toNat + 112 ≤ r.toNat) :
    memRegion lo ((r - 48#64).toNat - lo.toNat) = memRegion (r - 112#64) 64 ∗ memRegion lo ((r - 112#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e : (r - 48#64).toNat - lo.toNat = ((r - 112#64).toNat - lo.toNat) + 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e, memRegion_split lo _ 64 (by lia)]
  have a1 : lo + BitVec.ofNat 64 ((r - 112#64).toNat - lo.toNat) = r - 112#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1, sepConj_comm]

theorem pre_eqf {σ : Type} [IndCtx σ] (x : FArgs σ) (t : MachineData) : (fvarRangeC σ).pre x t =
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗ KDoorCells t.regs.r14.toBitVec x.lim x.c ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) := rfl

theorem cuts_pre_go {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : NumSt) (s : MachineData) : (cuts x R ra t).pre (.go c) s = GoOK x t c s := rfl

theorem cuts_mem_go {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : NumSt) (s : MachineData) (m : DataMem) :
    (cuts x R ra t).mem (.go c) s m = SepProp.Satisfies (GoMem x R ra t c (memRegion (t.regs.r14.toBitVec + 3920#64) 8)) m := rfl

set_option maxHeartbeats 4000000 in
theorem r_top {σ : Type} [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (hbw : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (FvarFin x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨⟨hwf, har⟩, hve, hok, hlo112, hlim⟩ := id hargs
  obtain ⟨hB, hS4, hNA, hSA⟩ := id hacc
  obtain ⟨hwT, hng, hwW⟩ := id hNA
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h15] at hB
  rw [← h14] at hS4 hwT hng
  have hS3640 : WrOK (s.regs.r14.toBitVec + 3640#64) 4 := hS4.sub 3640 4 (by decide)
  have hR3640 : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr hS3640
  have he32 : eOf t < 2 ^ 32 := Nat.mod_lt _ (by decide)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hve
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hv
  have hw3 := units_e_ge v
  have hlen := har.len
  have hs2' : eOf t + (Node.e v).units ≤ x.img.us.length := hs2
  have hE : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = eOf t := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrdi, Nat.mod_eq_of_lt (by lia)]
  have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x.img.us.length := by
    rw [hE]; lia
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlo := x.lo.isLt
  have hB' : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB
  have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hsp]; exact hal
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hWs : WrOK (s.regs.rsp.toBitVec - 48#64) 56 := by
    have hw := hSA.2.2
    exact hw.within (by rw [← hsN]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hrdiE : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 (eOf t) := by
    apply BitVec.eq_of_toNat_eq; rw [hE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hlo112' : x.lo.toNat + 112 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hlo112
  have hent : FEnt x t := ⟨hal', hargs, hacc, hsp ▸ hrR⟩
  unfold TopEntry
  rw [pre_eqf]
  simp only [KDoorCells, KWalkCells, NumCells, MachineData.noMem]
  rw [← h14, ← h15, ← hsp]
  rw [area_top6 x.lo s.regs.rsp.toBitVec (by lia), area_tail x.lo s.regs.rsp.toBitVec hlo112']
  xrun hk
  ·
    rename_i hfv hc
    have hN := raise_lt hok.num hc
    have hmm : Memo (FvQ (IndCtx.store x.s) (x.c.num + 1)) (x.c.num + 1) { x.c with num := x.c.num + 1 } :=
      Memo.start hok hN fun k r h => Says.oldP (Nat.le_add_left _ _) hN (Nat.lt_succ_self _) k r h
    xcutm (Cut.go { x.c with num := x.c.num + 1 })
    · rw [cuts_pre_go]
      exact ⟨by xnormt; rw [hsp], by xnormt; exact hrdiE, by fxr h14, by fxr h15, by fxr hdf, hent, hmm⟩
    · rw [cuts_mem_go]
      simp only [GoMem, FFrame, KWalkCells, NumCells]
      rw [← hsp, ← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13, area_tail x.lo s.regs.rsp.toBitVec hlo112', ← numW_next, ← hrdiE]
      xsep hm
    · show 1 < 2
      decide
  ·
    rename_i hz _
    xend
    have hfz : (IndCtx.store x.s).hasFV (eOf t) = false := by
      have h1 := bit8_clr32 hz
      rw [hE] at h1
      have h2 := ConLecheX86.F2.Prove.F11.G0.Fvar.fvbit_iff har hv
      cases hh : (IndCtx.store x.s).hasFV (eOf t)
      · rfl
      · exact absurd (h2.2 hh) h1
    have h0 := (fvP_zero_iff hwf.toWF _ hve).2 hfz
    refine fr_ret x.c ?_ ?_ ?_ ?_ hok ⟨_, fvarB_run hwf.toWF hve he32, by xnormt; rw [h0]; try rfl⟩ ?_
    · xnormt; rw [hsp]
    · fxr hdf
    · exact ⟨by fxr hbx, by fxr hbp, by fxr h12, by fxr h13, by fxr h14, by fxr h15⟩
    · exact ⟨by fxr hkept.1, by fxr hkept.2.1, by fxr hkept.2.2.1, by fxr hkept.2.2.2⟩
    · show m ⊨ _
      simp only [StackMem, Arena, KDoorCells, KWalkCells, NumCells]
      rw [← hsp, ← h14, ← h15, area_top6 x.lo s.regs.rsp.toBitVec (by lia), area_tail x.lo s.regs.rsp.toBitVec hlo112']
      xsep hm
  ·
    rename_i hfv hc
    have e48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e112 : s.regs.rsp.toBitVec - 48#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 112#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hstk112 := hSA.guard (slack := 112) (by lia)
    rw [← hsp] at hstk112
    xcallHe hbw with ({ x.c with num := x.c.num + 1 } : NumSt) (frame := F)
    case hd => decide
    case hmem =>
      simp only [bwClearC, NumCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e48, e112, ← numW_next]
      xent
    case hal =>
      xnormt
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    case hdf => fxr hdf
    case hargs => exact ⟨hok.len, hng⟩
    case hacc => exact ⟨hS4, hwT⟩
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hstk112.1.within ?_, hstk112.2.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, h14', h15', hdf', -⟩ := hends
      refine Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨ha ▸ GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', Kept.intro⟩, SepProp.Satisfies.mono (by xaf) hm'⟩)))
    case hret =>
      intro s' _
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
      obtain ⟨-, -, -, hdi', -, -, -, htn⟩ := hφ
      have hmm : Memo (FvQ (IndCtx.store x.s) 1) 1 x.c.cleared := Memo.cleared hok.wk htn fun k r h => Says.oldP (Nat.le_refl _) (by decide) (by decide) k r h
      xrun hk
      xcutm (Cut.go x.c.cleared)
      · rw [cuts_pre_go]
        exact ⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], (congrArg _ hdi').trans hrdiE, h14, h15, by first | rfl | assumption, hent, hmm⟩
      · rw [cuts_mem_go]
        simp only [GoMem, FFrame, KWalkCells]
        rw [← hsp, ← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13, area_tail x.lo s.regs.rsp.toBitVec hlo112', ← hrdiE]
        rw [show ({ x.c with num := x.c.num + 1 } : NumSt).cleared = x.c.cleared from rfl] at hm
        xsep hm
      · show 1 < 2
        decide

theorem ib_fvar_range_met_of {σ : Type} [IndCtx σ] {k kl : Nat} (hk : XInfixAt code k) (hleaf : XInfixAt leafCode kl) (hfvr : ∀ n, Met n) (hbw : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) :
    MeetsW (fvarRangeC σ) FvarDoor 0 (Kraken.Labels.label! "ib_fvar_range__door") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_top hk hbw x R ra t
      | .go c => r_go hk hleaf hfvr x R ra t c
      | .full c => r_full hk x R ra t c hstk) .entry rfl
    ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.G0.FvarRange
