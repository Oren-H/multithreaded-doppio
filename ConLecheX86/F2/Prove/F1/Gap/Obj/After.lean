import ConLecheX86.F2.Prove.F1.Gap.Obj.Mem
import ConLecheX86.Prove.F1.PiObjAfter
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PlacedObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc ConLecheX86.Prove.F1.PiObj
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

variable [XHost]

omit [XHost] in
theorem blockWords_pos {k : Nat} : 1 ≤ blockWords k := by
  rw [blockWords, tabOf_words]
  repeat (any_goals split)
  all_goals lia

theorem r_close {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (x : OArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (kvs : List (String × Json)) (sn : Nat)
    (cc : Cells) :
    (cuts r x Q R ra t).Region ((objC r).Outcome (dObj r) (x, Q) R ra t) (.close c kvs sn cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hbx, hfix, hci⟩ := hpre
  have hk1 := hfix.k1
  have hk5 := hfix.k5
  have hob := hfix.ob
  have hst := hci.st
  obtain ⟨hAb, hAl⟩ := PiObj.areaOf_tr hst.tr
  obtain ⟨hAn, hA64⟩ := PiObj.areaOf_ok (k := x.k) hfix.ok
  have hbw : 1 ≤ blockWords x.k := blockWords_pos
  have hobW : x.ob < (areaOf x.k cc).W.length := by lia
  have hwbp : X86WP.WrOK s.regs.rbp.toBitVec 8 := by
    rw [hbp]; exact (PiObj.areaOf_wr hfix.acc).within (by rw [off_toNat (by lia)]; lia)
  obtain ⟨F, e1, e2⟩ := objCells_cell x.S x.k cc hobW
  have ea : (areaOf x.k cc).b + BitVec.ofNat 64 (8 * x.ob) = s.regs.rbp.toBitVec := by rw [hAb, hbp]
  rw [FMem, e1, ea]
  have hstk := hfix.stk
  have hdo : dObj r = 136 + 96 * r := rfl
  rw [hsp] at hstk
  have hsr : X86WP.RdOK s.regs.rsp.toBitVec 48 := hstk.1.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  have hrd := descAcc_of ⟨hk1, hk5⟩ hfix.acc.2.2.2.2.2
  refine PiObj.wpS_rdw (a := descAddr x.k) (W := descWords x.k) 1 (addr := s.regs.r12.toBitVec + 8#64)
    (desc_in hk1 hk5 (by xent)) (by have := descWords_length x.k; lia) (by rw [h12]) (fun r8 => ?_)
  rw [descWords_get1] at r8
  have hr8 : X86WP.RdOK (s.regs.r12.toBitVec + 8#64) 8 := by
    rw [h12]
    refine hrd.within ?_
    rw [off_toNat (by lia), descWords_length]
    lia
  have hsn := ost_lt hst
  xrun hk
  · xend
    exact ob_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  rename_i heq
  rw [h13] at heq
  have hreq : sn &&& (tabOf x.k).req = (tabOf x.k).req :=
    hreq_of (by lia) (by have := tab_req x.k hk1 hk5; lia) heq
  xend
  have hres := close_res hk1 hk5 hob hci hreq
  refine ob_ret (setW x.k cc x.ob (BitVec.ofNat 64 sn)) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · show ObjRes Q x (s.regs.rbx.toBitVec + 1#64) _
    rw [hbx]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hres
    exact hres
  · show m ⊨ _
    rw [hsp, grantO_lt r _ (by simp only [dObj]; lia), e2, ea, ← h13]
    xnormt
    xsep hm

/-- The stack cells inside the frame, from the entry's stack fact. -/
theorem stk_in {r : Nat} (_hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dObj r) tr) (hq : tr = q + 40#64) :
    X86WP.RdOK (q - 8#64) 56 ∧ X86WP.WrOK (q - 8#64) 56 := by
  have hdo : dObj r = 136 + 96 * r := rfl
  subst hq
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;>
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia

theorem r_after {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : OArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c4 : Nat) (kvs : List (String × Json)) (sn : Nat)
    (cc : Cells) :
    (cuts r x Q R ra t).Region ((objC r).Outcome (dObj r) (x, Q) R ra t) (.after c4 kvs sn cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdx, hfix, hai⟩ := hpre
  obtain ⟨hc4L, hnolf4, hcontA, hst⟩ := hai
  have hLI := hfix.li
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrL := hfix.rdL
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have := hfix.al; rw [hsp] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ := stk_in hr hfix.stk hsp
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have hw64 : X86WP.WrOK (s.regs.r14.toBitVec + 64#64) 8 := by rw [hS]; exact hfix.acc.2.1
  have hrc : X86WP.RdOK s.regs.rdx.toBitVec (x.L.length - c4) := NatList.rd_from hrL hdx hc4L (by lia)
  rw [FMem, ObjCells, ← hS, NatList.ro_split x.p x.L hc4L, ← hdx]
  xrun hk
  xcallHe hws with (⟨s.regs.rdx.toBitVec, x.L.drop c4⟩ : LineArgs) (frame := f1)
  case hd => lia
  case hmem =>
    simp only [SkipWs.skipWsC, memRegion_zero]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨rfl, NatList.lineInv_drop hLI hnolf4⟩
  case hacc =>
    show X86WP.RdOK _ (x.L.drop c4).length
    rw [List.length_drop]; exact hrc
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s2 hres2
    obtain ⟨k2, hk2, hrdx2, hrax2, hnolf2, hws2⟩ := hres2
    simp only [X86WP.afterCall] at hrdx2 hrax2 hk2 hnolf2 hws2
    simp only [List.length_drop] at hk2
    have hrd2 : X86WP.RdOK s2.regs.rdx.toBitVec (x.L.length - (c4 + k2)) :=
      NatList.rd_from hrL (by rw [hrdx2, hdx, NatList.ofNat_add2]) (by lia) (by lia)
    xrun hk
    refine NatList.wpS_rd (a := s.regs.rdx.toBitVec) (L := x.L.drop c4) k2
      (addr := s2.regs.rdx.toBitVec) (by simp only [SkipWs.skipWsC]; xent)
      (by simp only [List.length_drop]; lia) hrdx2 (fun r2 => ?_)
    have hc5L : c4 + k2 < x.L.length := by lia
    have hb2' : x.L[c4 + k2] = (x.L.drop c4).getD k2 0#8 := (NatList.getD_dropk hc5L).symm
    generalize hb2 : (x.L.drop c4).getD k2 0#8 = b2 at r2 hb2'
    have hnolf5 : 0x0A#8 ∉ x.L.take (c4 + k2) := NatList.nolf_add hnolf4 hnolf2
    have hws1 : skipWs (line (x.L.drop c4)) = line (x.L.drop (c4 + k2)) := by
      rw [← hws2, NatList.line_drop_eq (by simp only [List.length_drop]; lia) hnolf2, NatList.drop_drop']
    xrun hk
    ·
      rename_i h44
      simp only [SkipWs.skipWsC]
      rw [NatList.ro_split s.regs.rdx.toBitVec (x.L.drop c4) (c := k2 + 1)
        (by simp only [List.length_drop]; lia), NatList.drop_drop', show c4 + (k2 + 1) = c4 + k2 + 1 by lia]
      have hnolf6 : 0x0A#8 ∉ x.L.take (c4 + k2 + 1) :=
        NatList.nolf_succ hnolf5 hc5L (by rw [hb2', h44]; decide)
      have hcomma : line (x.L.drop (c4 + k2)) = 0x2C :: line (x.L.drop (c4 + k2 + 1)) := by
        rw [NatList.line_cons_of hc5L hb2' (by rw [h44]; decide), h44]; rfl
      xcallHe hws with (⟨s.regs.rdx.toBitVec + BitVec.ofNat 64 (k2 + 1), x.L.drop (c4 + k2 + 1)⟩ : LineArgs)
        (frame := f3)
      case hd => lia
      case hmem =>
        simp only [SkipWs.skipWsC, memRegion_zero]
        xnormt
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, NatList.lineInv_drop hLI hnolf6⟩
        show s2.regs.rdx.toBitVec + 1#64 = _
        rw [hrdx2, NatList.ofNat_add2 _ k2 1]
      case hacc =>
        show X86WP.RdOK _ (x.L.drop (c4 + k2 + 1)).length
        rw [List.length_drop]
        exact NatList.rd_from hrL (by rw [hdx, NatList.ofNat_add2, show c4 + (k2 + 1) = c4 + k2 + 1 by lia])
          (by lia) (by lia)
      case hstk =>
        show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s3 hres3
        obtain ⟨k3, hk3, hrdx3, hrax3, hnolf7, hws3⟩ := hres3
        simp only [X86WP.afterCall] at hrdx3 hrax3 hk3 hnolf7 hws3
        simp only [List.length_drop] at hk3
        have hws4 : skipWs (line (x.L.drop (c4 + k2 + 1))) = line (x.L.drop (c4 + k2 + 1 + k3)) := by
          rw [← hws3, NatList.line_drop_eq (by simp only [List.length_drop]; lia) hnolf7, NatList.drop_drop']
        xrun hk
        ·
          xend
          exact ob_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
        xcut (.member (c4 + k2 + 1 + k3) kvs sn { cc with fuel := cc.fuel - 1#64 })
        · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hfix, ?_⟩
          · show s3.regs.rdx.toBitVec = _
            rw [hrdx3, hdx, NatList.ofNat_add2, NatList.ofNat_add2,
              show c4 + (k2 + 1 + k3) = c4 + k2 + 1 + k3 by lia]
          · refine ⟨by lia, NatList.nolf_add hnolf6 hnolf7, contA_comma hcontA hws1 hcomma hws4,
              PiObj.ost_fuel hst _ ?_⟩
            have hle : cc.fuel.toNat ≤ x.c.fuel.toNat := Obj.Cells.Keep.fuel_le hst.tr
            have hcf : cc.fuel.ult 1#64 = false := by assumption
            have hf1 : (cc.fuel - 1#64).toNat ≤ cc.fuel.toNat := by
              simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.lt_def] at hcf
              rw [BitVec.toNat_sub]
              have := cc.fuel.isLt
              simp only [BitVec.toNat_ofNat] at hcf ⊢
              lia
            lia
        · simp only [SkipWs.skipWsC] at hm
          simp only [FMem, ObjCells]
          rw [← hS, NatList.ro_split x.p x.L hc4L, ← hdx,
            NatList.ro_split s.regs.rdx.toBitVec (x.L.drop c4) (c := k2 + 1)
              (by simp only [List.length_drop]; lia), NatList.drop_drop',
            show c4 + (k2 + 1) = c4 + k2 + 1 by lia]
          xnormt
          xsep hm
        · show 8 * (x.L.length + 1 - (c4 + k2 + 1 + k3)) + 6 < 8 * (x.L.length + 1 - c4) + 1
          lia
    ·
      xend
      exact ob_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
    ·
      rename_i _ h125
      have hnolf6 : 0x0A#8 ∉ x.L.take (c4 + k2 + 1) :=
        NatList.nolf_succ hnolf5 hc5L (by rw [hb2', h125]; decide)
      have hcl : line (x.L.drop (c4 + k2)) = 0x7D :: line (x.L.drop (c4 + k2 + 1)) := by
        rw [NatList.line_cons_of hc5L hb2' (by rw [h125]; decide), h125]; rfl
      xcut (.close (c4 + k2) kvs sn cc)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hfix, ?_⟩
        · show s2.regs.rdx.toBitVec = _
          rw [hrdx2, hdx, NatList.ofNat_add2]
        · exact ⟨hc5L, hnolf6, contA_close hcontA hws1 hcl, hst⟩
      · simp only [SkipWs.skipWsC] at hm
        simp only [FMem, ObjCells]
        rw [← hS, NatList.ro_split x.p x.L hc4L, ← hdx]
        xnormt
        xsep hm
      · show 0 < 8 * (x.L.length + 1 - c4) + 1
        lia

end ConLecheX86.Prove.F1.PlacedObj
