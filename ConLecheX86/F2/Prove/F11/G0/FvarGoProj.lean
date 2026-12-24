import ConLecheX86.F2.Prove.F11.G0.FvarGoCall
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

omit [XHost] in
/-- A unit read zero-extended into a 64-bit register (`movl c(%r15,%rbp,4), %edi`), its value below `2^32`. -/
theorem sw_ofNat {y : Nat} (hy : y < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 y) = BitVec.ofNat 64 y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

theorem cuts_pre_write (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat)
    (mws' : List (BitVec 64)) (s : MachineData) :
    (cuts n x R ra t).pre (.write r mws') s = (Frame n x t s ∧ s.regs.r12.toBitVec.toNat = r ∧
      r = fvP x.st t.regs.rdi.toBitVec.toNat ∧ AreaOK x mws' ∧
      (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v)) := rfl

theorem cuts_mem_write (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat)
    (mws' : List (BitVec 64)) (s : MachineData) (m : DataMem) :
    (cuts n x R ra t).mem (.write r mws') s m = SepProp.Satisfies (FrameMem x R ra t mws') m := rfl

set_option maxHeartbeats 4000000 in
theorem r_proj {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : (fvrGoC n).Meets 0 (Kraken.Labels.label! "ib_fvr_go"))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (sn i y : Nat) :
    (cuts (n + 1) x R ra t).Region ((fvrGoC (n + 1)).Outcome 0 x R ra t) (.proj sn i y) := by
  xenter hk
  unfold Frame EntryOK at hpre
  obtain ⟨⟨hsp, hbp, hbx, h13, h14, h15, hdf, hkept, ⟨hal, hargs, hacc, hg⟩, hfv⟩, hv⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hml0, hmok0, hmst0, hslack, hwb⟩ := id hwk
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hvb : x.st.viewE? s.regs.rbp.toBitVec.toNat = some (.proj sn i y) := by rw [hbp]; exact hv
  have hlen := har.len
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hvb
  have hs2' : s.regs.rbp.toBitVec.toNat + (Node.e (.proj sn i y)).units ≤ x.ws.length := hs2
  have hu : (Node.e (.proj sn i y)).units = 8 := rfl
  have hix : s.regs.rbp.toBitVec.toNat + 3 < x.ws.length := by lia
  obtain ⟨hys, hy3⟩ := echildP hwf.toWF hv
  have hy3' : y + 3 ≤ t.regs.rdi.toBitVec.toNat := hy3
  have hsn : sn < t.regs.rdi.toBitVec.toNat := hwf.toWF.kids_lt (node_of_viewE hv) sn (by simp [Node.kids])
  have hrb : s.regs.rbp.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbp]
  have hfd2 : u64At x.ws (s.regs.rbp.toBitVec.toNat + 2) = pack sn y := (viewE_fields har hvb).1
  have hfd : x.ws.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 y :=
    (u64At_pack hfd2 (by lia) (by lia)).2
  have hfp := fvP_proj hwf.toWF hv
  rw [frameMem_call hsp]
  unfold CallMem
  rw [← h15]
  rw [← h15] at hB
  have hix' : s.regs.rbp.toBitVec.toNat < x.ws.length := by lia
  xrun hk
  rw [hfd, sw_ofNat (by lia)]
  have hS24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine wpS_conseq (M' := Satisfies (CallMem s.regs.rsp.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec
    s.regs.r15.toBitVec t.regs.r14.toBitVec x R ra x.mws)) (fun m hm => by unfold CallMem; xsep hm) ?_
  refine call_go ih (by xtgt) (hS := by xnormt; try rfl) (hdf := by fxs hdf) (hrdi := by xnormt; try rfl)
    (hbx := by xnormt; rw [hbx]; exact hrbx) (hB15 := by xnormt; try rfl) (hT14 := by xnormt; rw [h14])
    (h14 := by fxs h14) (h15 := by fxs h15)
    (hkept := ⟨by fxs hkept.1, by fxs hkept.2.1, by fxs hkept.2.2.1, by fxs hkept.2.2.2⟩)
    (hal := by lia)
    (hSA := by
      rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact hSA.below (by lia))
    hwf har (by lia) (by lia) hys hwk hB h56 h532 h928 hW ?_
  intro σ' mws1 hwa hres
  xrun hk
  fcutm (Cut.write (fvP x.st t.regs.rdi.toBitVec.toNat) mws1)
  · rw [cuts_pre_write]
    unfold Frame EntryOK
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hal, hargs, hacc, hg⟩, hfv⟩, ?_, rfl, hwa, ⟨_, hv, trivial⟩⟩
    · xnormt; exact hsp
    · xnormt; exact hbp
    · fxs hbx
    · fxs h13
    · fxs h14
    · fxs h15
    · xnormt; try rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · fxs hkept.1
      · fxs hkept.2.1
      · fxs hkept.2.2.1
      · fxs hkept.2.2.2
    · xnormt
      rw [hres, hfp]
  · rw [cuts_mem_write, frameMem_call hsp, ← h15]
    exact hm
  · show 0 < 1
    decide

end ConLecheX86.F2.Prove.F11.G0.FvarGo
