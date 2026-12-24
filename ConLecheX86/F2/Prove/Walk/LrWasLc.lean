import ConLecheX86.F2.Prove.Walk.LrLc
import ConLecheX86.F2.Prove.Walk.LrWasLcEntry
import ConLecheX86.F2.Prove.Walk.LrWasLcGx
import ConLecheX86.F2.Prove.Walk.LrWasLcNew

open Kraken.X64

open Kraken.X64.Parser

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open X86WP (XHost XInfixAt)

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open ConLecheX86.Prove.F7 (cStackSlack)

open ConLecheX86.Prove.F5c (StackCells)

open ConLecheX86.Hand.Lx

namespace ConLecheX86.F2.Prove.Walk.Lr.Was

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost] {V : Tables2} {p : PinP}

theorem lr_lc_meets_of {dm k : Nat} (hk : XInfixAt LrCode.code_inst_lr_lc k) (hgx : (ilpGXC V).Meets 0 (Kraken.Labels.label! "inst_lparams_gx"))
    (hlv : (WmLv.wmLvC V).Meets 0 (Kraken.Labels.label! "wm_lv")) (hs : cStackSlack ≤ 48 + dm) (dd : Nat) :
    (lcC V (lvSide p) dm dd).Meets dd (Kraken.Labels.label! "inst_lr_lc") := by
  intro x R ra t hcall hargs hacc hstk
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · have hmem := sysv_call_heap (Nat.le_of_lt hdd) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have G : LcG dm dd x t := ⟨hargs, hacc, hstk, hdd, hal, hs⟩
    refine (lcCuts dm dd x R ra t (poolBase p.lxb) (tblWs (LSt.init x).lxw) (poolWs (LSt.init x).lxw)).runs_label
      (fun | .entry => r_lc_entry hk R ra t G rfl rfl rfl | .new => r_lc_new hk hlv R ra t G rfl rfl rfl | .gx => r_lc_gx hk hgx R ra t G rfl rfl rfl)
      .entry rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf⟩ ?_
    have hl : (LSt.init x).lxw.length = 4194304 := G.side.lx.1
    show Satisfies (lcAt dm dd x R ra t x.img x.vi x.ws _ _ _) t.dmem
    unfold lcAt
    have e := lcMem_eq x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) hl
    rw [G.split, sepConj_assoc (StackCells _ _)] at hmem
    exact e ▸ hmem
  · exact absurd hcall (not_call_of_large hdd)

end ConLecheX86.F2.Prove.Walk.Lr.Was
