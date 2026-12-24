import ConLecheX86.F2.Prove.F1.Gap.Obj.Mem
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

set_option maxHeartbeats 1600000 in
theorem r_entry {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hdesc : descC.Meets 0 (Kraken.Labels.label! "pi_desc"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : OArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts r x Q R ra t).Region ((objC r).Outcome (dObj r) (x, Q) R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hdi, hLI, hsi, hk1, hk5, hrk, hdx, hS, hok, hob⟩, hqok, hqs⟩, ⟨⟨hrL, hacc⟩, hqa⟩, hstk⟩ :=
    hpre
  replace hdi : s.regs.rdi.toBitVec = x.p := hdi
  replace hS : s.regs.r14.toBitVec = x.S := hS
  replace hrL : X86WP.RdOK x.p x.L.length := hrL
  replace hacc : ObjAcc x.S x.c := hacc
  replace hLI : LineInv x.L := hLI
  replace hsi : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.k := hsi
  replace hk1 : 1 ≤ x.k := hk1
  replace hk5 : x.k ≤ 5 := hk5
  replace hrk : rank x.k ≤ r := hrk
  replace hdx : s.regs.rdx.toBitVec = (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * x.ob) := hdx
  replace hok : x.c.OK := hok
  replace hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n := hob
  have hacc0 := hacc
  obtain ⟨hr56, hw64, ⟨hwLA, hwL760⟩, ⟨hwIA, hwI784⟩, ⟨hwRA, hwR808⟩, hdacc⟩ := hacc0
  rw [← hS] at hr56 hw64 hwL760 hwI784 hwR808
  have hdo : dObj r = 136 + 96 * r := rfl
  have hdi' : dIn r = 88 + 96 * r := rfl
  have hsr : X86WP.RdOK (s.regs.rsp.toBitVec - 48#64) 56 := hstk.1.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hsw : X86WP.WrOK (s.regs.rsp.toBitVec - 48#64) 56 := hstk.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  rw [pre_eq, SepProp.sepConj_assoc (_ ∗ DescImg ∗ _), grantO_lt r _ (by simp only [dObj]; lia), ObjCells, ← hS]
  xrun hk
  · xend
    exact ob_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept
  xcallHe hdesc with x.k (frame := F1)
  case hd => lia
  case hmem =>
    simp only [descC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, memRegion_zero]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat % 2 ^ 32 = x.k
    simp only [BitVec.toNat_setWidth]; lia
  case hacc => trivial
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8#64)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    simp only [descC, X86WP.afterCall] at hres
    simp only [descC, SepProp.emp_sepConj]
    have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hLI; lia
    have hL64 : x.L.length < 2 ^ 64 := hLI.2
    xstep 2
    refine NatList.wpS_rd (a := x.p) (L := x.L) 0 (addr := s.regs.rdi.toBitVec) (by xent) (by lia)
      (by rw [hdi]; simp) (fun r0 => ?_)
    generalize hb0 : x.L.getD 0 0#8 = b0 at r0
    have hrL' : X86WP.RdOK s.regs.rdi.toBitVec x.L.length := hdi ▸ hrL
    xrun hk
    · xend
      exact ob_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) hsaved.2.2.2.2.1
        hsaved.2.2.2.2.2 rfl hkept
    rename_i h123
    have hnolf1 : 0x0A#8 ∉ x.L.take 1 := NatList.nolf_one hL1 (by rw [hb0, h123]; decide)
    have h0 : line x.L = 0x7B :: line (x.L.drop 1) := by
      have := NatList.line_cons_of (L := x.L) (k := 0) (b := 123#8) (by lia)
        (by rw [← NatList.getD_zero (L := x.L) (by lia), hb0, h123]) (by decide)
      rw [List.drop_zero] at this; exact this
    rw [NatList.ro_split x.p x.L (c := 1) (by lia), ← hdi]
    xcallHe hws with (⟨s.regs.rdi.toBitVec + 1#64, x.L.drop 1⟩ : LineArgs) (frame := f1)
    case hd => lia
    case hmem =>
      simp only [SkipWs.skipWsC, memRegion_zero]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs => exact ⟨rfl, NatList.lineInv_drop hLI hnolf1⟩
    case hacc =>
      show X86WP.RdOK (s.regs.rdi.toBitVec + 1#64) (x.L.drop 1).length
      rw [List.length_drop]
      exact NatList.rd_from hrL' rfl hL1 (by decide)
    case hstk =>
      show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8#64)
      exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s'' hres2
      obtain ⟨j, hj, hrdx, hrax, hnolf, hwsd⟩ := hres2
      simp only [X86WP.afterCall] at hrdx hrax hj hnolf hwsd
      simp only [List.length_drop] at hj
      have hrd1 : X86WP.RdOK s''.regs.rdx.toBitVec (x.L.length - (1 + j)) :=
        NatList.rd_from hrL' (by rw [hrdx, BitVec.ofNat_add, BitVec.add_assoc]) (by lia) (by lia)
      xstep 1
      refine NatList.wpS_rd (a := s.regs.rdi.toBitVec + 1#64) (L := x.L.drop 1) j
        (addr := s''.regs.rdx.toBitVec) (by simp only [SkipWs.skipWsC]; xent) (by simp only [List.length_drop]; lia)
        hrdx (fun r1 => ?_)
      generalize hb1 : (x.L.drop 1).getD j 0#8 = b1 at r1
      have hj1 : 1 + j < x.L.length := by lia
      have hb1' : x.L[1 + j] = b1 := by rw [← NatList.getD_drop1 hj1]; exact hb1
      have hnolfj : 0x0A#8 ∉ x.L.take (1 + j) := NatList.nolf_add hnolf1 hnolf
      have hws' : ConLeche.Json.skipWs (line (x.L.drop 1)) = line (x.L.drop (1 + j)) := by
        rw [← hwsd, NatList.line_drop_eq (by simp only [List.length_drop]; lia) hnolf, NatList.drop_drop']
      have hfix : Fix r x Q t := ⟨hLI, hk1, hk5, hrk, hok, hob, hrL, hacc, hsp ▸ hstk, hsp ▸ hal,
        by rw [← hsaved.2.2.2.2.1]; exact hS, hqok, hqs, hqa⟩
      have hrbx : s''.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (1 + j) := by
        rw [hrdx, hdi, BitVec.ofNat_add, BitVec.add_assoc]
      have hrsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64 := by
        rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      xrun hk
      ·
        rename_i h125
        xcut (.close (1 + j) [] 0 x.c)
        · refine ⟨⟨hrsp, hdx, hres, rfl, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept⟩, hrbx, hfix, ?_⟩
          have hcl : line (x.L.drop (1 + j)) = 0x7D :: line (x.L.drop (1 + j + 1)) := by
            rw [NatList.line_cons_of hj1 hb1' (by rw [h125]; decide), h125]; rfl
          exact ⟨hj1, NatList.nolf_succ hnolfj hj1 (by rw [hb1', h125]; decide), valueO_empty h0 hws' hcl,
            ost_nil x hok⟩
        · simp only [SkipWs.skipWsC] at hm
          simp only [FMem, ObjCells]
          rw [← hS, NatList.ro_split x.p x.L (c := 1) (by lia), ← hdi, ← hsaved.1, ← hsaved.2.1,
            ← hsaved.2.2.1, ← hsaved.2.2.2.1]
          xnormt
          xsep hm
        · show 0 < 8 * x.L.length + 15
          lia
      ·
        rename_i h125
        xcut (.member (1 + j) [] 0 x.c)
        · refine ⟨⟨hrsp, hdx, hres, rfl, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept⟩, hrbx, hfix, ?_⟩
          exact ⟨by lia, hnolfj,
            contO_open h0 hws' (NatList.line_ne_cons (c := 125#8) hj1 hb1' (by simpa using h125)),
            ost_nil x hok⟩
        · simp only [SkipWs.skipWsC] at hm
          simp only [FMem, ObjCells]
          rw [← hS, NatList.ro_split x.p x.L (c := 1) (by lia), ← hdi, ← hsaved.1, ← hsaved.2.1,
            ← hsaved.2.2.1, ← hsaved.2.2.2.1]
          xnormt
          xsep hm
        · show 8 * (x.L.length + 1 - (1 + j)) + 6 < 8 * x.L.length + 15
          lia

end ConLecheX86.Prove.F1.PlacedObj
