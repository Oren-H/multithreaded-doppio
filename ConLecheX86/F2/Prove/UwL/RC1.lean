import ConLecheX86.F2.Prove.UwL.RCBase

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

noncomputable section

variable [XHost] {W : KView} {E : Env}

set_option maxHeartbeats 4000000 in
theorem r_peel {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (_hL : Laws W E) (_hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat)
    (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) : Reg W E (.peel g lim v args raw b i) := by
  intro x R ra t hE _
  cases raw with
  | none =>
    xenter hk
    obtain ⟨hB, h10, hAt, hi, hdi, hsi, ty, bb, hv⟩ := hpre
    have h15 := hB.way.rB hE
    have h14 := hB.way.rS hE
    have hrd := hB.way.rdB hE
    have hok := hB.way.rep.1
    have h12 := hB.inb.1.r12
    have hk32 := hB.inb.1.k32
    obtain ⟨htag, hfld, -, hend, -⟩ := live_facts2 hok hv
    have hAt' := hAt.lam hok hv hi
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hAt'.live
    obtain ⟨htb, -, -, hendb, hb32⟩ := live_facts2 hok hbv
    have hu3 : (Node.e (NodeE.lam ty bb)).units = 3 := rfl
    have hup := Node.units_pos (Node.e bv)
    have hd2 : s.regs.rdi.toBitVec.toNat + 2 < g.x.img.us.length := by lia
    have hr : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = bb :=
      unit_val (by rw [hdi]; exact hfld.2) hb32
    have hdb : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < g.x.img.us.length := by lia
    have htb' : fld (hdrAt g.x.img.us (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat) 0 8 = tagOf (Node.e bv) := by
      rw [hr]; exact htb
    have hsi' : s.regs.rsi.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1) - s.regs.r12.toBitVec := by rw [hsi]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hz : s.regs.rsi.toBitVec + 1#64 = 0#64 ↔ i + 1 = args.length := by rw [hsi']; constructor <;> intro h <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [memL_eq, ← h15, ← h14]
    clear hend hendb hup hu3
    xrun hk stops ["unfold_whnf_c__peel_end", "unfold_whnf_c__r_peel_end", "unfold_whnf_c__peel", "unfold_whnf_c__r_peel"]
    ·
      rename_i h0
      have e := hz.mp h0
      xcut (.pend g lim v args none bb (i + 1))
      · refine ⟨hB.nextC ((peel_lam hv hi).trans ?_) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt', hr, hsi'⟩
        rw [e]; exact peel_full _ _
      · rw [memL_eq, ← h15, ← h14]; exact hm
      · lia
    ·
      rename_i h0 h6
      have e : i + 1 ≠ args.length := fun e => absurd (hz.mpr e) (by simpa using h0)
      obtain ⟨ty', bd', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_of_tag ((tag8_iff htb' (by decide)).mp h6)
      xcut (.peel g lim v args none bb (i + 1))
      · exact ⟨hB.nextC (peel_lam hv hi) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt', by lia, hr, hsi', ty', bd', hbv⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      · lia
    ·
      rename_i h0 h6
      have hn := ConLecheX86.Prove.F7.WhnfCore.notlam_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h6)
      xcut (.pend g lim v args none bb (i + 1))
      · exact ⟨hB.nextC ((peel_lam hv hi).trans (peel_end hbv hn)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt', hr, hsi'⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      · lia
  | some c =>
    xenter hk
    obtain ⟨hB, h10, hAt, hi, hdi, hsi, ty, bb, hv⟩ := hpre
    have h15 := hB.way.rB hE
    have h14 := hB.way.rS hE
    have hrd := hB.way.rdB hE
    have hok := hB.way.rep.1
    have h12 := hB.inb.1.r12
    have hk32 := hB.inb.1.k32
    obtain ⟨htag, hfld, -, hend, -⟩ := live_facts2 hok hv
    have hAt' := hAt.lam hok hv hi
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hAt'.live
    obtain ⟨htb, -, -, hendb, hb32⟩ := live_facts2 hok hbv
    have hu3 : (Node.e (NodeE.lam ty bb)).units = 3 := rfl
    have hup := Node.units_pos (Node.e bv)
    have hd2 : s.regs.rdi.toBitVec.toNat + 2 < g.x.img.us.length := by lia
    have hr : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = bb :=
      unit_val (by rw [hdi]; exact hfld.2) hb32
    have hdb : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < g.x.img.us.length := by lia
    have htb' : fld (hdrAt g.x.img.us (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat) 0 8 = tagOf (Node.e bv) := by
      rw [hr]; exact htb
    have hsi' : s.regs.rsi.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1) - s.regs.r12.toBitVec := by rw [hsi]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hz : s.regs.rsi.toBitVec + 1#64 = 0#64 ↔ i + 1 = args.length := by rw [hsi']; constructor <;> intro h <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [memL_eq, ← h15, ← h14]
    clear hend hendb hup hu3
    xrun hk stops ["unfold_whnf_c__peel_end", "unfold_whnf_c__r_peel_end", "unfold_whnf_c__peel", "unfold_whnf_c__r_peel"]
    ·
      rename_i h0
      have e := hz.mp h0
      xcut (.pend g lim v args (some c) bb (i + 1))
      · refine ⟨hB.nextC ((peel_lam hv hi).trans ?_) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt', hr, hsi'⟩
        rw [e]; exact peel_full _ _
      · rw [memL_eq, ← h15, ← h14]; exact hm
      · lia
    ·
      rename_i h0 h6
      have e : i + 1 ≠ args.length := fun e => absurd (hz.mpr e) (by simpa using h0)
      obtain ⟨ty', bd', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_of_tag ((tag8_iff htb' (by decide)).mp h6)
      xcut (.peel g lim v args (some c) bb (i + 1))
      · exact ⟨hB.nextC (peel_lam hv hi) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt', by lia, hr, hsi', ty', bd', hbv⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      · lia
    ·
      rename_i h0 h6
      have hn := ConLecheX86.Prove.F7.WhnfCore.notlam_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h6)
      xcut (.pend g lim v args (some c) bb (i + 1))
      · exact ⟨hB.nextC ((peel_lam hv hi).trans (peel_end hbv hn)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt', hr, hsi'⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      · lia

end

end ConLecheX86.F2.Prove.UwL
