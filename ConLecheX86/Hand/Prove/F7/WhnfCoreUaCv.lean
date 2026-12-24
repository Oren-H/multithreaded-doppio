import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.F2.Prove.F7.UnfoldDefM
import ConLecheX86.F2.Prove.F7.UnfoldWhnfM2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.WhnfCore.R1Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

omit [XHost] in
/-- An empty buffer is its free region. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaCv.buf_nil (a : BitVec 64) (sz : Nat) :
    Buf a [] sz = memRegion a sz := by
  simp only [Buf, List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
  show emp ∗ memRegion a sz = memRegion a sz
  exact emp_sepConj _

omit [XHost] in
/-- A witness and its pure fact give the existential. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaCv.sat_ex_pure {α : Sort _} {φ : α → Prop} {P : α → SepProp}
    {m : DataMem} (x : α) (hφ : φ x) (h : SepProp.Satisfies (P x) m) :
    SepProp.Satisfies (∃∗ y, ⌜φ y⌝ ∗ P y) m := by
  refine sat_sepExists.2 ⟨x, ?_⟩
  obtain ⟨hh, hp, hk⟩ := h
  exact ⟨hh, by rw [pure_sepConj]; exact ⟨hφ, hp⟩, hk⟩

set_option maxHeartbeats 16000000 in
/-- **The region of `.cv`**: to `.k0` (no argument), to `.wm` (the buffer carved, all cells to fill), or a
give-up (no room for the buffer). -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaCv.r_cv {k0 : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre k0) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (kk v : Nat) (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.cv kk v σ1 x1 φ1) := by
  xenter hk
  obtain ⟨hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hbx, hax, hr12, hnum, hle, hHK, hStp, hacc, hlv⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS, hB, -, -, -, -, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hwf := hStp.1.1.wf
  have he32 : y.a.i < 2 ^ 32 := hle.lt32 hwf
  have hv32 : v < 2 ^ 32 := hlv.lt32 hwf
  have hkk : kk ≤ y.a.i := ConLecheX86.F2.Prove.F7.UnfoldDef.numArgs_le y.a.i hnum
  have hk32 : kk < 2 ^ 32 := Nat.lt_of_le_of_lt hkk he32
  have hlo : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  rw [pk_nil] at hsp
  have hS' : y.S = s.regs.r14.toBitVec := by rw [h14, hS]
  have hB' : y.B = s.regs.r15.toBitVec := by rw [h15, hB]
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hlo
  change RdOK (fb t) (120 + 8) at hsr
  change WrOK (fb t) (120 + 8) at hsw
  rw [← hbp] at hsr hsw
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hacc.1.1
  have hbz : s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz kk) := by
    have := bufSz_bv (k := kk) (r := s.regs.r12.toBitVec) (by omega)
      (by rw [hr12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rwa [show BitVec.ofInt 64 (-16) = 18446744073709551600#64 by decide] at this
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
  refine wpS_sepExists (fun l => ?_)
  simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← hbp]
  simp only [hS', hB']
  xrun hk stops ["whnf_core_ua__wm"]
  all_goals first
    | (xend
       exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, by first | rfl | exact hdf, Kept.intro⟩,
         end_any hm (by xent)⟩)
    | skip
  ·
    rename_i _ h0
    have hkk0 : kk = 0 := by
      have h1 : BitVec.ofNat 64 kk = 0#64 := hr12 ▸ h0
      have h2 := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      exact h2
    subst hkk0
    xcut (.k0 σ1 x1 φ1 v)
    · exact ⟨hEnt, ⟨by rw [pk_nil]; exact hsp, hbp, h14, h15, hdf, hkept⟩,
        ⟨hHK [] v σ1 (ConLecheX86.F2.Prove.F7.UnfoldDef.args_zero hnum)
          (ConLecheX86.F2.Prove.F7.UnfoldWhnf.fusedTermHF2_nil v σ1), hStp⟩, hacc, hax, hlv⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
      refine sat_sepExists.2 ⟨l, ?_⟩
      simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← hbp]
      simp only [hS', hB']
      xsep hm
  ·
    rename_i _ hz _ hr1 hr2
    simp only [hbz] at hr2 ⊢
    have hkk1 : 1 ≤ kk := by
      rcases Nat.eq_zero_or_pos kk with h | h
      · subst h; rw [hr12] at hz; exact absurd hz (by decide)
      · exact h
    have hB64 : bufSz kk < 2 ^ 64 := by have := bufSz_lt kk; omega
    have h4 := bufSz_ge kk
    have hroom : y.lim.toNat + bufSz kk ≤ (pk t []).toNat := by
      rw [pk_nil, ← hsp]
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hr1 hr2
      have := s.regs.rsp.toBitVec.isLt; have := y.lim.isLt
      rw [Nat.mod_eq_of_lt hB64] at hr2
      omega
    have hrk : s.regs.r12.toBitVec.toNat = kk := by
      rw [hr12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbb : s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz kk) =
        ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t kk := by
      show _ = pk t [] - _
      rw [pk_nil, hsp]
    xcut (.wm σ1 x1 φ1 v kk [] kk y.a.i)
    · exact ⟨hEnt, ⟨hbb, hbp, h14, h15, hdf, Kept.intro⟩, hStp, hHK, hacc, hroom, hbx, zx32 hbx he32, hrk,
        hbb, hbb, hrk, hnum, hkk1, rfl, rfl, hlv, hle⟩
    · refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaCv.sat_ex_pure
        { l with w16 := s.regs.r12.toBitVec, w24 := BitVec.ofNat 64 (bufSz kk), w32 := s.regs.rax.toBitVec }
        ⟨hrk, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB64], hax⟩ ?_
      rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCv.buf_nil]
      have hlolim : y.lo.toNat ≤ y.lim.toNat := by unfold cStackSlack at hslk; omega
      rw [ConLecheX86.Hand.Prove.F7.WcFill.alloc_split (lo := y.lo)
        (r := pk t []) (B := bufSz kk) (k := kk) (by omega) h4] at hm
      simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]
      simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← hbp]
      simp only [hS', hB']
      xsep hm
    · omega

end ConLecheX86.F2.Prove.F7.WhnfCore
