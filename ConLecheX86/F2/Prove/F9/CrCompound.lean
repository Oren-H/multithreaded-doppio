import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.F2.Prove.F9.CrCall
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.F9.CrCode
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc IsPlace Place keyP nKey wnSlots)
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

theorem live_lt {x : GArgs} (hok : StoreImgOK2 x.st x.img) {v : NodeE} (hv : x.st.node? x.h = some (.e v)) : (x.h : Nat) < 2 ^ 32 := by
  have h := rd_live2 hok hv
  simp only [Handle] at *; lia

theorem MOK.at_key {ans : Handle → Option Bool} {c : NumSt} {e : Nat} {r : BitVec 32} (h : Wn.Key.Says (2 ^ 32) 65535 c.num (CrP ans) (keyP e 0 c.num) r) (he : e < 2 ^ 32) :
    ans e = some true := h.get he (Nat.zero_le _)

theorem MOK.put {ans : Handle → Option Bool} {c : NumSt} (h : MOK ans c) {i : Place} (hi : IsPlace i) {e : Nat} (he : e < 2 ^ 32) (hans : ans e = some true) (r : BitVec 32) :
    MOK ans (Wn.Key.putK c i (keyP e 0 c.num) r) := by
  have hN := h.ok.num
  have hs : Wn.Key.Says (2 ^ 32) 65535 c.num (CrP ans) (keyP e 0 c.num) r := Wn.Key.Says.mkP he (Nat.zero_le _) h.pos hN hans
  have h1 := Wn.Key.Memo.put h hi (Wn.keyP_of he (Nat.zero_le _) h.pos hN) hs
  unfold MOK
  rw [Wn.Key.putK_num]
  exact h1

theorem SameNum.put (c : NumSt) (i : Place) (k : BitVec 64) (r : BitVec 32) : SameNum c (Wn.Key.putK c i k r) :=
  ⟨Wn.Key.putK_num .., Wn.Key.putK_old .., Wn.Key.putK_mark ..⟩

def AskRest (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S x.f ∗ LitCell x.S x.lr ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R

theorem mem0_eq (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (nst : NumSt) : Mem0 x R ra t nst = NumCells x.S nst ∗ AskRest x R ra t := by
  unfold Mem0 CrCells AskRest
  rw [memRegion_zero, emp_sepConj]
  generalize NumCells x.S nst = N
  ac_rfl

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_compound {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : GArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) :
    (cuts ans x R ra t).Region (OutC ans x R ra t) (.compound v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans, hrax⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hlim, hretT⟩ := id hent
  obtain ⟨h14, h15, h12, hdi, hok, hrep, hve, hhs, hspec, hmo, hlo, hf64⟩ := id hargsT
  obtain ⟨hsacc, heacc, hrH, hrL, hwN, hsa⟩ := id haccT
  have hdiS : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have h14S : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have hspS : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hh32 := live_lt hok hv
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hspS]; exact hretT
  have hrN : RdOK (x.S + 3640#64) 4 := RdOK.of_wr (hsacc.state.sub 3640 4 (by decide))
  rw [mem0_eq]
  refine wpS_label ?_
  refine Wn.Key.wpS_ask0 (S := x.S) (c := x.nst) (e := x.h) (F := AskRest x R ra t) h14S hmo.ok hmo.pos hdiS hh32 hrN hwN.1 (Entails.refl _) fun j hj => ?_
  generalize hK : keyP x.h 0 x.nst.num = K
  generalize hY : (Place.own j).off = Y
  unfold AskRest
  rw [← hspS]
  xstep 1
  ·
    have hke : nKey x.nst.wn j = K := by first | assumption | exact BitVec.eq_of_toNat_eq (congrArg BitVec.toNat (by assumption))
    have hhit : ans x.h = some true := MOK.at_key (r := _) (hK ▸ hmo.hit hj hke) hh32
    xrun hk
    xend
    refine cr_ret0 (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspS]) hdf hsaved hkept (aokf_init hmo) hhit rfl ?_
    show _ ⊨ Mem0 x R ra t x.nst
    rw [mem0_eq]
    unfold AskRest
    rw [← hspS]
    xsep hm
  xrun hk
  ·
    xcut (.over v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans, hK.symm, .own j, hj, hY.symm⟩
    · rw [mem0_eq]
      unfold AskRest
      rw [← hspS]
      xsep hm
  ·
    xcut (.miss v x.nst)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans, hrax, ⟨.own j, hj, hY.symm⟩, (aokf_init hmo).1⟩
    · rw [mem0_eq]
      unfold AskRest
      rw [← hspS]
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_c3 {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : GArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) :
    (cuts ans x R ra t).Region (OutC ans x R ra t) (.c3 v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hlim, hretT⟩ := id hent
  obtain ⟨h14, h15, h12, hdi, hok, hrep, hve, hhs, hspec, hmo, hlo, hf64⟩ := id hargsT
  obtain ⟨hsacc, heacc, hrH, hrL, hwN, hsa⟩ := id haccT
  have hdiS : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have h14S : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have hspS : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hh32 := live_lt hok hv
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hspS]; exact hretT
  have hrN : RdOK (x.S + 3640#64) 4 := RdOK.of_wr (hsacc.state.sub 3640 4 (by decide))
  rw [mem0_eq]
  refine wpS_label ?_
  refine Wn.Key.wpS_ask0 (S := x.S) (c := x.nst) (e := x.h) (F := AskRest x R ra t) h14S hmo.ok hmo.pos hdiS hh32 hrN hwN.1 (Entails.refl _) fun j hj => ?_
  generalize hK : keyP x.h 0 x.nst.num = K
  generalize hY : (Place.own j).off = Y
  unfold AskRest
  rw [← hspS]
  xstep 1
  ·
    have hke : nKey x.nst.wn j = K := by first | assumption | exact BitVec.eq_of_toNat_eq (congrArg BitVec.toNat (by assumption))
    have hhit : ans x.h = some true := MOK.at_key (r := _) (hK ▸ hmo.hit hj hke) hh32
    xrun hk
    xend
    refine cr_ret0 (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspS]) hdf hsaved hkept (aokf_init hmo) hhit rfl ?_
    show _ ⊨ Mem0 x R ra t x.nst
    rw [mem0_eq]
    unfold AskRest
    rw [← hspS]
    xsep hm
  xrun hk
  ·
    xcut (.over3 v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans, hK.symm, .own j, hj, hY.symm⟩
    · rw [mem0_eq]
      unfold AskRest
      rw [← hspS]
      xsep hm
  ·
    xcut (.m3 v x.nst)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans, ⟨.own j, hj, hY.symm⟩, (aokf_init hmo).1⟩
    · rw [mem0_eq]
      unfold AskRest
      rw [← hspS]
      xsep hm

end ConLecheX86.F2.Prove.F9.Cr
