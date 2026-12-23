import ConLecheX86.F2.Prove.F7.LeafGoProof
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf hiding GoArgs GoMem GoPost GuardArgs GuardMem GuardPost code code_eq_text g0 g1 g2 g3 g4 g5 g6 l0 l1 l10 l11 l12 l13 l2 l3 l4 l5 l6 l7 l8 l9 leafGoC leafGuardNC
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

omit [XHost] in
/-- A unit zero-extended to 64 bits and cut back to 32 is the unit. -/
theorem sw64 (u : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 u) = u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  omega

omit [XHost] in
/-- The header unit's low 32 bits are the unit. -/
theorem sw_hdr (us : List (BitVec 32)) (h : Nat) : BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 := by
  unfold hdrAt
  exact sw64 _

theorem r_entry {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts2 N x R ra t).Region ((leafGoC N).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdit, hsit, h10, h11, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨hdi, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hwf := himg.wf2
  have har := himg.arena
  have hlen := har.len
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hdec
  obtain ⟨hs1, hs2⟩ := F2.Prove.F11.viewE_span hwf har hv
  try simp only [Handle] at hs1 hs2
  have hw3 := ConLecheX86.Prove.F11.words_e_ge v
  have hwu := ConLecheX86.Model.Node.words_le_units (.e v)
  have htag := F2.Prove.F11.viewE_tag har hv
  rw [show (leafGoC N).pre x t.noMem =
    GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.mws x.b from rfl]
  simp only [GoMem, WalkCells]
  rw [← h14, ← h15, ← hsp]
  have hRB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB
  have hcap := hwf.cap_le
  try simp only [Handle] at hdi heN
  have he32 : x.e < 2 ^ 32 := by simp only [Handle]; omega
  have hix : x.e + 3 ≤ x.img.us.length := by simp only [Handle]; omega
  have hdi' : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by omega
  have hz : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = s.regs.rdi.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  xrun hk
  all_goals first
    | (have h1 := hSA.guard (slack := 0) (by have := hSA.1; omega)
       first
         | simpa using h1.1
         | (simp only [Reg64s.get64]; simpa using h1.1))
    | (have hidxW : BitVec.toNat (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64) / 4 = x.e := by
         rw [hz, BitVec.toNat_mul, hdi]
         simp only [BitVec.toNat_ofNat]
         omega
       have hidx4 : (s.regs.rdi.toBitVec * 4#64).toNat / 4 = x.e := by
         rw [BitVec.toNat_mul, hdi]; simp only [BitVec.toNat_ofNat]; omega
       have hfv : x.img.us.getD x.e 0#32 &&& 256#32 = 0#32 := by
         first
           | simpa only [hz, hdi] using
               ‹x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32 &&& 256#32 = 0#32›
           | simpa only [hz, hdi, beq_iff_eq] using
               ‹(x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32 &&& 256#32 == 0#32) = true›
           | simpa only [hidxW, sw64] using
               ‹BitVec.setWidth 32 (BitVec.setWidth 64 (x.img.us.getD (BitVec.toNat (BitVec.setWidth 64
                   (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64) / 4) 0#32)) &&& 256#32 = 0#32›
           | simpa only [hidxW, sw64, beq_iff_eq] using
               ‹(BitVec.setWidth 32 (BitVec.setWidth 64 (x.img.us.getD (BitVec.toNat (BitVec.setWidth 64
                   (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64) / 4) 0#32)) &&& 256#32 == 0#32) = true›
           | simpa only [hidxW] using
               ‹x.img.us.getD (BitVec.toNat (BitVec.setWidth 64
                   (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64) / 4) 0#32 &&& 256#32 = 0#32›
           | simpa only [hidx4, sw64] using
               ‹BitVec.setWidth 32 (BitVec.setWidth 64 (x.img.us.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32)) &&& 256#32 = 0#32›
           | simpa only [hidx4] using
               ‹x.img.us.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32 &&& 256#32 = 0#32›
           | simpa only [hdi, sw64] using
               ‹BitVec.setWidth 32 (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) &&& 256#32 = 0#32›
           | simpa only [hdi] using
               ‹x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 = 0#32›
           | fail "HFV-CLEAR"
       try simp only [hidxW]
       try simp only [hz, hdi]
       try xend
       obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Kept.Fresh.nodes_of_viewE hv
       have hfc := fv_clear har hent
       rw [sw_hdr] at hfc
       have hnf : x.st.hasFV x.e = false := hfc.mp hfv
       refine go_ret x.b x.mws ?_ ?_ ?_ ?_ (by xn h10) (by xn h11) ⟨hbok, ?_, ?_, hml, hst, hdead, hmemo, KeepAbove.refl _ _ _⟩ ?_
       · xnormt; rw [hsp]
       · xn hdf
       · exact ⟨by xn hbx, by xn hbp, by xn h12, by xn h13, by xn h14, by xn h15⟩
       · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
       · rw [Lf_nofv hnf]; exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _
       · rw [Lf_nofv hnf]; exact Done.nil _ _
       · simp only [GoMem, WalkCells]
         rw [← h14, ← h15, ← hsp]
         xsep hm)
    | skip
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hSA.guard (slack := 0) (by have := hSA.1; omega)
    simpa using this.1
  have hidx : (s.regs.rdi.toBitVec * 4#64).toNat / 4 = x.e := by
    rw [BitVec.toNat_mul, hdi]; simp only [BitVec.toNat_ofNat]; omega
  have hrdiB : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.e := by
    apply BitVec.eq_of_toNat_eq; rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  try simp only [hz]
  xrun hk
  ·
    have hfv : (x.img.us.getD x.e 0#32 &&& 256#32 == 0#32) = false := by
      first
        | simpa only [hz, hdi] using
            ‹(x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32 &&& 256#32 == 0#32) = false›
        | simpa only [hz, hidx, sw64] using
            ‹(BitVec.setWidth 32 (BitVec.setWidth 64 (x.img.us.getD (BitVec.toNat (BitVec.setWidth 64
                (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64) / 4) 0#32)) &&& 256#32 == 0#32) = false›
        | simpa only [hidx, sw64] using
            ‹(BitVec.setWidth 32 (BitVec.setWidth 64 (x.img.us.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32)) &&& 256#32 == 0#32) = false›
        | simpa only [hz, hidx] using
            ‹(x.img.us.getD (BitVec.toNat (BitVec.setWidth 64
                (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64) / 4) 0#32 &&& 256#32 == 0#32) = false›
        | simpa only [hidx] using
            ‹(x.img.us.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32 &&& 256#32 == 0#32) = false›
        | simpa only [hdi, sw64] using
            ‹(BitVec.setWidth 32 (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) &&& 256#32 == 0#32) = false›
        | simpa only [hdi] using
            ‹(x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false›
        | fail "HFV-PROBE"
    try simp only [hidx]
    try simp only [hz, hdi]
    obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Kept.Fresh.nodes_of_viewE hv
    have hfvT : x.st.hasFV x.e = true := by
      have hfc := fv_clear har hent
      rw [sw_hdr] at hfc
      have h1 := (not_congr hfc).mp (beq_eq_false_iff_ne.mp hfv)
      simpa using h1
    have hrcx : (11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 44 &&& 18446744073709551600#64 = slotO x := by
      rw [ConLecheX86.Prove.F11.slot_off, hrdiB]
    simp only [hrcx]
    have hj := slotJ_lt x.e
    have hJ16 := slotJ16 x.e
    have hr10 : s.regs.r10.toBitVec = x.wbase := hr10
    have hr11 : BitVec.setWidth 32 s.regs.r11.toBitVec = x.gen := hr11
    have hA : s.regs.r10.toBitVec + slotO x + 12582912#64 = x.wbase + BitVec.ofNat 64 (16 * slotJ x.e) := by
      rw [hr10]; exact slotA_off x
    have hAw : WrOK (x.wbase + BitVec.ofNat 64 (16 * slotJ x.e)) 16 :=
      hW.within (by rw [off_eq' _ (by simp only [aWords, kWords] at hJ16; omega)]; omega)
    rw [← hA] at hAw
    have hAr := RdOK.of_wr hAw
    have hAr8 : RdOK (s.regs.r10.toBitVec + slotO x + 12582920#64) 4 :=
      RdOK.within hAr (by
        rw [show s.regs.r10.toBitVec + slotO x + 12582920#64 - (s.regs.r10.toBitVec + slotO x + 12582912#64) =
          8#64 by bv_omega]; decide)
    rw [slot_cells_at x.wbase (s.regs.r10.toBitVec + slotO x) x.mws (slotJ x.e) hA (by omega)]
    have hstatic : Static0 N x t :=
      ⟨⟨by rw [← hdit]; exact hdi, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim,
          by rw [← h10]; exact hr10, by rw [← h11]; exact hr11⟩,
        ⟨by rw [← h15]; exact hB, by rw [← h14]; exact h56, by rw [← h14]; exact h532, by rw [← h14]; exact h928,
          hW, by rw [← hbp]; exact hWs, by rw [← hsp]; exact hSA⟩,
        by rw [← hsp]; exact hal, hfvT⟩
    generalize hJ : slotO x = J at hAr hAr8 hA ⊢
    xrun hk
    rotate_left 2
    ·
      rename_i hkey hgen
      xend
      have hdone : Done x.m x.b (Lf x.st x.e) :=
        memo_hit_done hmemo (slotOf_lt _) (hkey.trans hrdiB) (by omega) (hgen.trans hr11)
      refine go_ret x.b x.mws ?_ ?_ ?_ ?_ (by xn h10) (by xn h11) ⟨hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, hdone, hml, hst, hdead, hmemo,
        KeepAbove.refl _ _ _⟩ ?_
      · xnormt; rw [hsp]
      · xn hdf
      · exact ⟨by xn hbx, by xn hbp, by xn h12, by xn h13, by xn h14, by xn h15⟩
      · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      · rw [← slot_cells_at x.wbase _ x.mws (slotJ x.e) hA (by omega)] at hm
        simp only [GoMem, WalkCells]
        rw [← h14, ← h15, ← hsp]
        xsep hm
    all_goals
      xcut Cut2.enter
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hsit, hdf, hkept, hstatic, hdi, rfl, hJ.symm, h10, h11⟩
      · rw [← slot_cells_at x.wbase _ x.mws (slotJ x.e) hA (by omega)] at hm
        simp only [GoMem, WalkCells]
        rw [← h14, ← h15, ← hsp]
        xsep hm
      all_goals decide

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
