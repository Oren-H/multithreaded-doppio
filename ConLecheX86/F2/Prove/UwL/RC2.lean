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
theorem r_pend {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (_hL : Laws W E) (_hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat)
    (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) : Reg W E (.pend g lim v args raw b i) := by
  intro x R ra t hE _
  cases raw with
  | none =>
    xenter hk
    obtain ⟨hB, h10, hAt, hdi, hsi⟩ := hpre
    have h15 := hB.way.rB hE
    have h14 := hB.way.rS hE
    have hrd := hB.way.rdB hE
    have hok := hB.way.rep.1
    have h12 := hB.inb.1.r12
    have hk32 := hB.inb.1.k32
    have hik := hAt.ik
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hAt.live
    obtain ⟨htb, hfld, -, hendb, hb32⟩ := live_facts2 hok hbv
    have hup := Node.units_pos (Node.e bv)
    have hu3 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e bv)
    have hd0 : s.regs.rdi.toBitVec.toNat < g.x.img.us.length := by lia
    have hd1 : s.regs.rdi.toBitVec.toNat + 1 < g.x.img.us.length := by lia
    have htb' : fld (hdrAt g.x.img.us s.regs.rdi.toBitVec.toNat) 0 8 = tagOf (Node.e bv) := by rw [hdi]; exact htb
    have hsi' : (s.regs.r12.toBitVec + s.regs.rsi.toBitVec).toNat = i := by rw [hsi]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [memL_eq, ← h15, ← h14]
    clear hendb hup hu3
    xrun hk stops ["unfold_whnf_c__inst", "unfold_whnf_c__r_inst", "unfold_whnf_c__look", "unfold_whnf_c__r_look"]
    ·
      rename_i h5
      have hn := notapp_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h5)
      xcut (.inst g args none b i)
      · exact ⟨v, hB.nextC (look_no (look_other hbv hn)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi'⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      all_goals lia
    ·
      rename_i h5
      obtain ⟨f, a, rfl⟩ := app_of_tag ((tag8_iff htb' (by decide)).mp h5)
      obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hbv
      have hr : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f :=
        unit_val (by rw [hdi]; exact hfld.1) (Nat.lt_trans hf hb32)
      xcut (.look g lim v args none b i f)
      · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi', hr, hlf, ⟨f, a, hbv⟩,
          ConLecheX86.F2.Prove.F5.Spine.appFnS_app hbv hf⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      all_goals (have := Nat.lt_trans hf hb32; lia)
  | some c =>
    xenter hk
    obtain ⟨hB, h10, hAt, hdi, hsi⟩ := hpre
    have h15 := hB.way.rB hE
    have h14 := hB.way.rS hE
    have hrd := hB.way.rdB hE
    have hok := hB.way.rep.1
    have h12 := hB.inb.1.r12
    have hk32 := hB.inb.1.k32
    have hik := hAt.ik
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hAt.live
    obtain ⟨htb, hfld, -, hendb, hb32⟩ := live_facts2 hok hbv
    have hup := Node.units_pos (Node.e bv)
    have hu3 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e bv)
    have hd0 : s.regs.rdi.toBitVec.toNat < g.x.img.us.length := by lia
    have hd1 : s.regs.rdi.toBitVec.toNat + 1 < g.x.img.us.length := by lia
    have htb' : fld (hdrAt g.x.img.us s.regs.rdi.toBitVec.toNat) 0 8 = tagOf (Node.e bv) := by rw [hdi]; exact htb
    have hsi' : (s.regs.r12.toBitVec + s.regs.rsi.toBitVec).toNat = i := by rw [hsi]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [memL_eq, ← h15, ← h14]
    clear hendb hup hu3
    xrun hk stops ["unfold_whnf_c__inst", "unfold_whnf_c__r_inst", "unfold_whnf_c__look", "unfold_whnf_c__r_look"]
    ·
      rename_i h5
      have hn := notapp_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h5)
      xcut (.inst g args (some c) b i)
      · exact ⟨v, hB.nextC (look_no (look_other hbv hn)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi'⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      all_goals lia
    ·
      rename_i h5
      obtain ⟨f, a, rfl⟩ := app_of_tag ((tag8_iff htb' (by decide)).mp h5)
      obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hbv
      have hr : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f :=
        unit_val (by rw [hdi]; exact hfld.1) (Nat.lt_trans hf hb32)
      xcut (.look g lim v args (some c) b i f)
      · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi', hr, hlf, ⟨f, a, hbv⟩,
          ConLecheX86.F2.Prove.F5.Spine.appFnS_app hbv hf⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      all_goals (have := Nat.lt_trans hf hb32; lia)

set_option maxHeartbeats 4000000 in
theorem r_look {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (_hL : Laws W E) (_hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat)
    (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) (h : Handle) : Reg W E (.look g lim v args raw b i h) := by
  intro x R ra t hE _
  cases raw with
  | none =>
    xenter hk
    obtain ⟨hB, h10, hAt, hdi, hsi, hax, hlh, hbv, hfn⟩ := hpre
    have h15 := hB.way.rB hE
    have h14 := hB.way.rS hE
    have hrd := hB.way.rdB hE
    have hok := hB.way.rep.1
    obtain ⟨hv, hhv⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htb, hfld, -, hendb, hb32⟩ := live_facts2 hok hhv
    have hup := Node.units_pos (Node.e hv)
    have hu3 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e hv)
    have hd0 : s.regs.rax.toBitVec.toNat < g.x.img.us.length := by lia
    have hd1 : s.regs.rax.toBitVec.toNat + 1 < g.x.img.us.length := by lia
    have htb' : fld (hdrAt g.x.img.us s.regs.rax.toBitVec.toNat) 0 8 = tagOf (Node.e hv) := by rw [hax]; exact htb
    rw [memL_eq, ← h15, ← h14]
    clear hendb hup hu3
    xrun hk stops ["unfold_whnf_c__look_h", "unfold_whnf_c__r_look_h", "unfold_whnf_c__look", "unfold_whnf_c__r_look"]
    ·
      rename_i h5
      have hn := notapp_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h5)
      xcut (.lookh g lim v args none b i h)
      · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, hax, hlh, hbv,
          hfn.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_other hhv hn)⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      all_goals lia
    ·
      rename_i h5
      obtain ⟨f, a, rfl⟩ := app_of_tag ((tag8_iff htb' (by decide)).mp h5)
      obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hhv
      have hr : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f :=
        unit_val (by rw [hax]; exact hfld.1) (Nat.lt_trans hf hb32)
      xcut (.look g lim v args none b i f)
      · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, hr, hlf, hbv,
          hfn.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_app hhv hf)⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      · exact Nat.add_lt_add_left hf _
  | some c =>
    xenter hk
    obtain ⟨hB, h10, hAt, hdi, hsi, hax, hlh, hbv, hfn⟩ := hpre
    have h15 := hB.way.rB hE
    have h14 := hB.way.rS hE
    have hrd := hB.way.rdB hE
    have hok := hB.way.rep.1
    obtain ⟨hv, hhv⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htb, hfld, -, hendb, hb32⟩ := live_facts2 hok hhv
    have hup := Node.units_pos (Node.e hv)
    have hu3 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e hv)
    have hd0 : s.regs.rax.toBitVec.toNat < g.x.img.us.length := by lia
    have hd1 : s.regs.rax.toBitVec.toNat + 1 < g.x.img.us.length := by lia
    have htb' : fld (hdrAt g.x.img.us s.regs.rax.toBitVec.toNat) 0 8 = tagOf (Node.e hv) := by rw [hax]; exact htb
    rw [memL_eq, ← h15, ← h14]
    clear hendb hup hu3
    xrun hk stops ["unfold_whnf_c__look_h", "unfold_whnf_c__r_look_h", "unfold_whnf_c__look", "unfold_whnf_c__r_look"]
    ·
      rename_i h5
      have hn := notapp_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h5)
      xcut (.lookh g lim v args (some c) b i h)
      · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, hax, hlh, hbv,
          hfn.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_other hhv hn)⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      all_goals lia
    ·
      rename_i h5
      obtain ⟨f, a, rfl⟩ := app_of_tag ((tag8_iff htb' (by decide)).mp h5)
      obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hhv
      have hr : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f :=
        unit_val (by rw [hax]; exact hfld.1) (Nat.lt_trans hf hb32)
      xcut (.look g lim v args (some c) b i f)
      · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, hr, hlf, hbv,
          hfn.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_app hhv hf)⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      · exact Nat.add_lt_add_left hf _

end

end ConLecheX86.F2.Prove.UwL
