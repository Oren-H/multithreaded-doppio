import ConLecheX86.F2.Prove.F11.G0.FvarGoProj
import ConLecheX86.Prove.F11.G0.FvarGoMiss
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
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

theorem pre_eq (n : Nat) (x : WalkArgs) (t : MachineData) : (fvrGoC n).pre x t =
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.mws ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) := rfl

theorem cuts_pre_proj (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (sn i y : Nat)
    (s : MachineData) :
    (cuts n x R ra t).pre (.proj sn i y) s =
      (Frame n x t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i y)) := rfl

theorem cuts_mem_proj (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (sn i y : Nat)
    (s : MachineData) (m : DataMem) :
    (cuts n x R ra t).mem (.proj sn i y) s m = SepProp.Satisfies (FrameMem x R ra t x.mws) m := rfl

omit [XHost] in
/-- `CallMem` at `S = r - 24` with its words addressed from `r` (the stack pointer of the miss's entry). -/
theorem callMem_at (r P12 Pbp B T : BitVec 64) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (mws : List (BitVec 64)) :
    CallMem (r - 24#64) P12 Pbp B T x R ra mws = ((r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ Pbp) ∗
      ((r - 16#64) ↦₆₄ P12) ∗ memRegion (r - 24#64) 8 ∗
      ((X86WP.Heap.pointsToWords32 B x.ws ∗ WalkCells T x.lim x.gen x.wbase mws ∗ memRegion (r - 32#64) 8 ∗
        memRegion x.lo ((r - 32#64).toNat - x.lo.toNat)) ∗ R)) := by
  have e1 : r - 24#64 + 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 24#64 + 16#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  unfold CallMem
  rw [e1, e2, e3, e4]

omit [XHost] in
/-- `cmpb $c, %al` equal, `rax` the zero-extended header unit: the tag byte is `c`. -/
theorem tag_rax_eq {u : BitVec 32} {w : BitVec 64} (hw : w = BitVec.setWidth 64 u) {c : Nat}
    (h : BitVec.setWidth 8 w = BitVec.ofNat 8 c) : u.toNat % 256 = c % 256 := by
  subst hw
  have e : BitVec.setWidth 8 (BitVec.setWidth 64 u) = BitVec.setWidth 8 u := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := u.isLt; lia
  rw [e] at h
  exact tag_eq32 h

omit [XHost] in
/-- `cmpb $c, %al` not equal, `rax` the zero-extended header unit: the tag byte is not `c`. -/
theorem tag_rax_ne {u : BitVec 32} {w : BitVec 64} (hw : w = BitVec.setWidth 64 u) {c : Nat}
    (h : (BitVec.setWidth 8 w == BitVec.ofNat 8 c) = false) : u.toNat % 256 ≠ c % 256 := by
  subst hw
  have e : BitVec.setWidth 8 (BitVec.setWidth 64 u) = BitVec.setWidth 8 u := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := u.isLt; lia
  rw [e] at h
  exact tag_ne32 h

omit [XHost] in
/-- **A `letE`'s children as the text reads them**: units `h + 2`, `h + 3` (`u64At us (h + 2) = pack t w`),
`h + 6` (`u64At us (h + 6) = pack b 0`); each a live expression node at least 3 units below `h`; the node's 8 units
inside the arena. -/
theorem kidsL {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h t w b : Nat}
    (hv : st.viewE? h = some (.letE t w b)) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 t ∧ us.getD (h + 3) 0#32 = BitVec.ofNat 32 w ∧
      us.getD (h + 6) 0#32 = BitVec.ofNat 32 b ∧ (st.viewE? t).isSome ∧ (st.viewE? w).isSome ∧
      (st.viewE? b).isSome ∧ t + 3 ≤ h ∧ w + 3 ≤ h ∧ b + 3 ≤ h ∧ h + 8 ≤ us.length := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := echild3 hwf.toWF hv
  have e4' : t + 3 ≤ h := e4
  have e5' : w + 3 ≤ h := e5
  have e6' : b + 3 ≤ h := e6
  obtain ⟨-, hs2⟩ := viewE_span hwf har hv
  have hs2' : h + (Node.e (.letE t w b)).units ≤ us.length := hs2
  have hu : (Node.e (.letE t w b)).units = 8 := rfl
  have hcap := hwf.cap_le
  have hl := har.len
  have hf : u64At us (h + 2) = pack t w ∧ u64At us (h + 6) = pack b 0 := viewE_fields har hv
  have p1 := u64At_pack hf.1 (by lia) (by lia)
  have p2 := u64At_pack hf.2 (by lia) (by decide)
  exact ⟨p1.1, p1.2, p2.1, e1, e2, e3, e4', e5', e6', by lia⟩

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : (fvrGoC n).Meets 0 (Kraken.Labels.label! "ib_fvr_go"))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) :
    (cuts (n + 1) x R ra t).Region ((fvrGoC (n + 1)).Outcome 0 x R ra t) (.miss v) := by
  xenter hk
  obtain ⟨hpr, hlp⟩ := hpre
  unfold Probe EntryOK at hpr
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, ⟨hal, hargs, hacc, hg⟩, hrR, hrax, hv, hcomp, hfv⟩ := hpr
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h15] at hB
  have hals : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  have hgs : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hg
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact hSA
  have hns : s.regs.rdi.toBitVec.toNat < n + 1 := by rw [hrdi]; exact hn
  have h32s : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hrdi]; exact h32
  have htag' : (x.ws.getD t.regs.rdi.toBitVec.toNat 0#32).toNat % 256 = tagOf (.e v) := viewE_tag har hv
  have hlen := har.len
  have hvs : x.st.viewE? s.regs.rdi.toBitVec.toNat = some v := by rw [hrdi]; exact hv
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hvs
  have hw3 := units_e_ge v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.ws.length := hs2
  have hix0 : s.regs.rdi.toBitVec.toNat < x.ws.length := by lia
  have htags : (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32).toNat % 256 = tagOf (.e v) := viewE_tag har hvs
  have hr8 := s.regs.rsp.toBitVec.isLt
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hWst : WrOK x.lo (s.regs.rsp.toBitVec.toNat + 8 - x.lo.toNat) := hSAs.2.2
  rw [pre_eq]
  simp only [MachineData.noMem]
  rw [← h15, ← hsp]
  rw [area_top4 x.lo s.regs.rsp.toBitVec hlo32]
  xrun hk
  ·
    rename_i h11
    have ht11 : tagOf (.e v) = 11 := by have e := tag_rax_eq hrax h11; rw [htag'] at e; exact e
    obtain ⟨sn, i, y, rfl⟩ := proj_of ht11
    fcutm (Cut.proj sn i y)
    · rw [cuts_pre_proj]
      unfold Frame EntryOK
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hal, hargs, hacc, hg⟩, hfv⟩, hv⟩
      · xnormt; rw [hsp]
      · xnormt; rw [hrdi]
      · fxs hbx
      · fxs h13
      · fxs h14
      · fxs h15
      · fxs hdf
      · refine ⟨?_, ?_, ?_, ?_⟩
        · fxs hkept.1
        · fxs hkept.2.1
        · fxs hkept.2.2.1
        · fxs hkept.2.2.2
    · rw [cuts_mem_proj]
      unfold FrameMem
      rw [← hbp, ← h12, ← h15, ← hsp]
      xsep hm
    · show 1 < 2
      decide
  ·
    rename_i h11
    have ht11 : tagOf (.e v) ≠ 11 := by have e := tag_rax_ne hrax h11; rw [htag'] at e; exact e
    obtain ⟨c1, c2, b, rfl⟩ : ∃ c1 c2 b : Nat, v = .letE c1 c2 b := by
      cases v <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd hlp id | exact absurd rfl ht11
    obtain ⟨hrd1, hrd2, hrd3, hc1, hc2, hb3s, hc13, hc23, hb33, hix8⟩ := kidsL hwf har hvs
    rw [hrd1, sw_ofNat (by lia)]
    refine wpS_conseq (M' := Satisfies (CallMem (s.regs.rsp.toBitVec - 24#64) s.regs.r12.toBitVec
      s.regs.rbp.toBitVec s.regs.r15.toBitVec t.regs.r14.toBitVec x R ra x.mws))
      (fun m hm => by rw [callMem_at]; xsep hm) ?_
    refine call_go ih (by xtgt) (hS := by xnormt; try rfl) (hdf := by fxs hdf) (hrdi := by xnormt; try rfl)
      (hbx := by xnormt; rw [hbx]; exact hrbx) (hB15 := by xnormt; try rfl) (hT14 := by xnormt; rw [h14])
      (h14 := by fxs h14) (h15 := by fxs h15)
      (hkept := ⟨by fxs hkept.1, by fxs hkept.2.1, by fxs hkept.2.2.1, by fxs hkept.2.2.2⟩)
      (hal := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      (hSA := by
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact hSAs.below (by lia))
      hwf har (by lia) (by lia) hc1 hwk hB h56 h532 h928 hW ?_
    intro σ1 mws1 hwa1 hres1
    rw [callMem_at]
    xrun hk
    rw [hrd2, sw_ofNat (by lia)]
    refine wpS_conseq (M' := Satisfies (CallMem (s.regs.rsp.toBitVec - 24#64) s.regs.r12.toBitVec
      s.regs.rbp.toBitVec s.regs.r15.toBitVec t.regs.r14.toBitVec x R ra mws1))
      (fun m hm => by rw [callMem_at]; xsep hm) ?_
    refine call_go ih (by xtgt) (hS := by xnormt; try rfl) (hdf := by fxr hdf) (hrdi := by xnormt; try rfl)
      (hbx := by xnormt; rw [hbx]; exact hrbx) (hB15 := by xnormt; try rfl) (hT14 := by xnormt; rw [h14])
      (h14 := by fxr h14) (h15 := by fxr h15)
      (hkept := ⟨by fxr hkept.1, by fxr hkept.2.1, by fxr hkept.2.2.1, by fxr hkept.2.2.2⟩)
      (hal := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      (hSA := by
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact hSAs.below (by lia))
      hwf har (by lia) (by lia) hc2 (area_ok hwk hwa1) hB h56 h532 h928 hW ?_
    intro σ2 mws2 hwa2 hres2
    rw [callMem_at]
    xrun hk
    ·
      rename_i h8
      exfalso
      have e := tag_ne32 h8
      rw [htags] at e
      exact e rfl
    ·
      rw [hrd3, sw_ofNat (by lia)]
      refine wpS_conseq (M' := Satisfies (CallMem (s.regs.rsp.toBitVec - 24#64) s.regs.r12.toBitVec
        s.regs.rbp.toBitVec s.regs.r15.toBitVec t.regs.r14.toBitVec x R ra mws2))
        (fun m hm => by rw [callMem_at]; xsep hm) ?_
      refine call_go ih (by xtgt) (hS := by xnormt; try rfl) (hdf := by fxr hdf) (hrdi := by xnormt; try rfl)
        (hbx := by xnormt; rw [hbx]; exact hrbx) (hB15 := by xnormt; try rfl) (hT14 := by xnormt; rw [h14])
        (h14 := by fxr h14) (h15 := by fxr h15)
        (hkept := ⟨by fxr hkept.1, by fxr hkept.2.1, by fxr hkept.2.2.1, by fxr hkept.2.2.2⟩)
        (hal := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
        (hSA := by
          rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact hSAs.below (by lia))
        hwf har (by lia) (by lia) hb3s (area_ok hwk (area_trans hwa1 hwa2)) hB h56 h532 h928 hW ?_
      intro σ3 mws3 hwa3 hres3
      rw [callMem_at]
      xrun hk
      fcutm (Cut.write (fvP x.st t.regs.rdi.toBitVec.toNat) mws3)
      · rw [cuts_pre_write]
        unfold Frame EntryOK
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hal, hargs, hacc, hg⟩, hfv⟩, ?_, rfl,
          area_trans (area_trans hwa1 hwa2) hwa3, ⟨_, hv, hcomp⟩⟩
        · xnormt; rw [hsp]
        · xnormt; rw [hrdi]
        · fxr hbx
        · fxr h13
        · fxr h14
        · fxr h15
        · fxr hdf
        · refine ⟨?_, ?_, ?_, ?_⟩
          · fxr hkept.1
          · fxr hkept.2.1
          · fxr hkept.2.2.1
          · fxr hkept.2.2.2
        · xnormt
          rw [cmova_max, cmova_max, hres1, hres2, hres3, fvP_let hwf.toWF hv]
      · rw [cuts_mem_write, frameMem_call (r := s.regs.rsp.toBitVec - 24#64) (by rw [hsp]), callMem_at, ← hbp,
          ← h12, ← h15]
        xsep hm
      · show 0 < 2
        decide

end ConLecheX86.F2.Prove.F11.G0.FvarGo
