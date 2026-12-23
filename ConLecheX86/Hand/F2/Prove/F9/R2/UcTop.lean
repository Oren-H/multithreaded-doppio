import ConLecheX86.F2.Prove.F9.UcTopCuts
import ConLecheX86.Hand.F2.Prove.F9.R2.UcTopGo
import ConLecheX86.Hand.F2.Prove.F9.R2.UcTopWrap
import ConLecheX86.Hand.F2.Prove.F9.R2.UcTopWrap2
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.Hand.F2.Prove.F9.R2.UcTopEntry
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.F2.Prove.F9.UcCode
open ConLecheX86.F2.Prove.F9.UcCodeR (code)
open ConLecheX86.Prove.Kit

namespace ConLecheX86.F2.Prove.F9.Uc.R2.Top
open ConLecheX86.F2.Prove.F9.Uc.Top ConLecheX86.F2.Prove.F9.Uc.R2.Top
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

variable [XHost]

/-! ## The regions of `unres_class` -/

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hL : (ConLecheX86.F2.Prove.F7.LitC.litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) .entry := by
  exact UcTopEntry.r_entry hk hL x R ra t

set_option maxHeartbeats 1000000 in
theorem r_str {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) (.str f) := by
  xenter hk
  obtain ⟨hfr, hent, hns, hfl⟩ := hpre
  obtain ⟨hsp, hbp, h12, hbx, h14, h15, hdf, hkept⟩ := id hfr
  obtain ⟨hargsT, haccT, hal16, hretT⟩ := id hent
  obtain ⟨h14t, h15t, hdi, himg, henv, hnode, hHn, hHw, hHs, hSL, halx, hstlx, hlim, hroom, hA, hfx⟩ :=
    id hargsT
  obtain ⟨hsacc, heacc, hrH, hr56, hw532, hr928, hwA, harea⟩ := id haccT
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  rw [← h14s] at hw532
  simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
  rw [← h14s, ← h15s]
  xrun hk
  ·
    xcut (.wrap1 (x.gen + 1#32) x.aws f)
    · exact ⟨hfr, hent, hns, halx, hfl⟩
    · simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
      rw [← h14s, ← h15s]
      xsep hm
  ·
    rename_i hc
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by simp only [decide_eq_false_iff_not] at hc; omega
    have hb := memo_bump hstlx hnc
    xcut (.go1 (x.gen + 1#32) x.aws f)
    · exact ⟨hfr, hent, hns, halx, hb.1 _ _ (by decide), hb.2.1, hfl⟩
    · simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
      rw [← h14s, ← h15s]
      xsep hm

theorem r_wrap1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hW : Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) (.wrap1 gen aws f) :=
  UcTopWrap.r_wrap1 hk hW x R ra t gen aws f

theorem r_go1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hG : ∀ ans, (ucGoC ans).Meets 0 (Kraken.Labels.label! "uc_go"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) (.go1 gen aws f) :=
  UcTopGo.r_go1 hk hG x R ra t gen aws f

set_option maxHeartbeats 1000000 in
theorem r_men {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) (.men gen aws f) := by
  xenter hk
  obtain ⟨hfr, hent, hcls, hlen, hst, hfl⟩ := hpre
  obtain ⟨hsp, hbp, h12, hbx, h14, h15, hdf, hkept⟩ := id hfr
  obtain ⟨hargsT, haccT, hal16, hretT⟩ := id hent
  obtain ⟨h14t, h15t, hdi, himg, henv, hnode, hHn, hHw, hHs, hSL, halx, hstlx, hlim, hroom, hA, hfx⟩ :=
    id hargsT
  obtain ⟨hsacc, heacc, hrH, hr56, hw532, hr928, hwA, harea⟩ := id haccT
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  rw [← h14s] at hw532
  simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
  rw [← h14s, ← h15s]
  xrun hk
  ·
    xcut (.wrap2 (gen + 1#32) aws f)
    · exact ⟨hfr, hent, hcls, hlen, hfl⟩
    · simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
      rw [← h14s, ← h15s]
      xsep hm
  ·
    rename_i hc
    have hnc : gen.toNat + 1 < 2 ^ 32 := by simp only [decide_eq_false_iff_not] at hc; omega
    have hb := memo_bump hst hnc
    xcut (.go2 (gen + 1#32) aws f)
    · exact ⟨hfr, hent, hcls, hlen, hb.1 _ _ (by decide), hb.2.1, hfl⟩
    · simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
      rw [← h14s, ← h15s]
      xsep hm

theorem r_wrap2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hW : Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) (.wrap2 gen aws f) :=
  UcTopWrap2.r_wrap2 hk hW x R ra t gen aws f

theorem r_go2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hG : ∀ ans, (ucGoC ans).Meets 0 (Kraken.Labels.label! "uc_go"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) (.go2 gen aws f) :=
  UcTopGo.r_go2 hk hG x R ra t gen aws f

end ConLecheX86.F2.Prove.F9.Uc.R2.Top

namespace ConLecheX86.F2.Prove.F9.Uc.R2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

open ConLecheX86.F2.Prove.F9.Uc.Top ConLecheX86.F2.Prove.F9.Uc.R2.Top

variable [XHost]

/-! ## `unres_class` meets `ucTopC` -/

theorem unres_class_meets_of {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hL : (ConLecheX86.F2.Prove.F7.LitC.litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (hW : Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hG : ∀ ans, (ucGoC ans).Meets 0 (Kraken.Labels.label! "uc_go"))
    :
    ucTopC.Meets 0 (Kraken.Labels.label! "unres_class") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
    | .entry => r_entry hk hL x R ra t
    | .str f => r_str hk x R ra t f
    | .wrap1 gen aws f => r_wrap1 hk hW x R ra t gen aws f
    | .go1 gen aws f => r_go1 hk hG x R ra t gen aws f
    | .men gen aws f => r_men hk x R ra t gen aws f
    | .wrap2 gen aws f => r_wrap2 hk hW x R ra t gen aws f
    | .go2 gen aws f => r_go2 hk hG x R ra t gen aws f)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hargs, hacc, hal, hstk.ret (by decide)⟩⟩ hmem

end ConLecheX86.F2.Prove.F9.Uc.R2
