import ConLecheX86.Hand.Prove.Lpu.Out
import ConLecheX86.F2.Prove.F9.LpMark

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.F2.Prove.F9.Lp (slot_split2 slot_join2)

namespace ConLecheX86.Hand.Prove.Lpu

open ConLecheX86.Hand.Prove.Lpu.Code

/-- The code of the three entries, block by block. -/
private abbrev codeLB : Program :=
  k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9 ++ k9c ++ k10 ++ k11 ++ k12 ++ k13 ++ k14 ++ k15 ++ k16 ++
    k22 ++ k23 ++ k9a ++ k9b ++ k17 ++ k18 ++ k19 ++ k20 ++ k21a ++ k21

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The region of `lpu_go_m__mark`.** -/
theorem r_mark {k : Nat} (hk : XInfixAt codeL k) (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : Node) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.mark v D dw ws) := by
  have hk : XInfixAt codeLB k := hk
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, h12, ⟨hpD, hdict, hwl, hinv⟩, hcl⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd⟩, hspec, hinv0, hdict0, hwl0, hlo, hRb⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hW : WrOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).2
    rw [e3] at this; exact this
  generalize hhh : t.regs.rdi.toBitVec = hh at h12
  have hu := uslot_words hh
  have hT : 8 * tWords ≤ 2 ^ 64 := by lia
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hk1 : s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 8#64 + tOff = (x.R + tOff) + BitVec.ofNat 64 (16 * uslot hh) := by
    rw [h12, hbxs]; exact slot_key x hh
  have hk2 : s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 8#64 + tOff8 = (x.R + tOff) + BitVec.ofNat 64 (16 * uslot hh) + 8#64 := by
    rw [h12, hbxs]; exact slot_mask x hh
  have hAw1 : WrOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 8#64 + tOff) 8 := by
    rw [hk1]
    refine hwT.within ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  have hAw2 : WrOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 8#64 + tOff8) 8 := by
    rw [hk2]
    refine hwT.within ?_
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hJ16 : (16 * uslot hh) % 16 = 0 := by lia
  have hJl : 16 * uslot hh / 8 + 1 < ws.length := by rw [hwl]; lia
  have hJ8 : 16 * uslot hh / 8 = 2 * uslot hh := by lia
  simp only [Mem3, UCells, RCells]
  rw [e1, e2, e3, e0, slot_split2 (x.R + tOff) ws hJ16 hJl, ← hk2, ← hk1]
  xrun hk
  xend
  have hm2 : m ⊨ Mem3 x R ra t D dw ((ws.set (2 * uslot hh) s.regs.rbp.toBitVec).set (2 * uslot hh + 1)
      s.regs.r13.toBitVec) := by
    simp only [Mem3, UCells, RCells]
    rw [e1, e2, e3, e0, ← hJ8, ← slot_join2 (x.R + tOff) ws hJ16 hJl, ← hk2, ← hk1]
    xsep hm
  have hnode : x.st.nodes[s.regs.rbp.toBitVec.toNat]? ≠ none := by
    rw [hbp]
    intro hn
    simp [Store.node?, hn] at hv
  exact u_ret3 (by lia) (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
    ⟨hbx3, rfl, rfl, rfl, h143, h153⟩ hkept
    ⟨hpD, hdict, by simp only [List.length_set]; exact hwl,
      hinv.write (uslot hh) hnode (by rw [hbp]; exact hcl), hcl⟩ hm2

end ConLecheX86.Hand.Prove.Lpu
