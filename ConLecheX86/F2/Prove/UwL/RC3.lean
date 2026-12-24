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
theorem r_lookh {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hL : Laws W E) (_hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat)
    (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) (h : Handle) : Reg W E (.lookh g lim v args raw b i h) := by
  intro x R ra t hE _
  cases raw with
  | none =>
    xenter hk
    obtain ⟨hB, h10, hAt, hdi, hsi, hax, hlh, hbv, hfn⟩ := hpre
    have h15 := hB.way.rB hE
    have h14 := hB.way.rS hE
    have hrd := hB.way.rdB hE
    have hok := hB.way.rep.1
    have hacc := hB.way.kacc hE
    obtain ⟨hv, hhv⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htb, -, -, hendb, hb32⟩ := live_facts2 hok hhv
    have hup := Node.units_pos (Node.e hv)
    have hd0 : s.regs.rax.toBitVec.toNat < g.x.img.us.length := by omega
    have htb' : fld (hdrAt g.x.img.us s.regs.rax.toBitVec.toNat) 0 8 = tagOf (Node.e hv) := by rw [hax]; exact htb
    rw [memL_eq, ← h15, ← h14]
    xstep 3
    ·
      rename_i h4
      have hn := notconst_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h4)
      clear h4
      xrun hk stops ["unfold_whnf_c__look_go", "unfold_whnf_c__inst"]
      ·
        rename_i h6
        obtain ⟨ty, bb, rfl⟩ := headLam_of_tag ((tag8_iff htb' (by decide)).mp h6)
        xcut (.go g lim v args none b i)
        · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, look_lam hbv hfn hhv⟩
        · rw [memL_eq, ← h15, ← h14]; exact hm
        all_goals omega
      ·
        rename_i h6
        have hl := headNotlam_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h6)
        xcut (.inst g args none b i)
        · exact ⟨v, hB.nextC (look_no (look_nohead hbv hfn hhv hn hl)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi⟩
        · rw [memL_eq, ← h15, ← h14]; exact hm
        all_goals omega
    ·
      rename_i h4
      obtain ⟨nm, us, rfl⟩ := const_of_tag ((tag8_iff htb' (by decide)).mp h4)
      obtain ⟨⟨vN, hvN⟩, -, hn32, -, hpk⟩ := viewE_const2 hok hhv
      have hn4 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
      have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
      have hd2 : s.regs.rax.toBitVec.toNat + 2 < g.x.img.us.length := by omega
      have hdn : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = nm := by rw [hax]; exact name_unit hpk hn32
      have hdl : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 5 < g.x.img.us.length := by rw [hdn]; omega
      have hdl4 : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 < g.x.img.us.length := by rw [hdn]; omega
      have henv : ConLecheX86.F2.Prove.Env.EnvRep g.σ.store x.fe g.x.img g.x.env := hB.way.rep.2.2.1.rep
      obtain ⟨hl0, hl1⟩ := link_found henv hvN
      have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hacc.1.1
      have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
        refine RdOK.within hSt ?_
        rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega
      have hrdE : RdOK g.x.env.eb (8 * g.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
      have hnum := hL.num hB.way.rep nm vN hvN
      clear hendb hup hu8
      xstep 4
      ·
        rename_i hz
        rw [hdn] at hz
        have hno := look_const (lim := lim) hbv hfn hhv (hl0 (by rw [hz]; rfl))
        xcut (.inst g args none b i)
        · exact ⟨v, hB.nextC (look_no hno) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi⟩
        · rw [memL_eq, ← h15, ← h14]; exact hm
        all_goals omega
      · rename_i hnz
        rw [hdn] at hnz
        obtain ⟨c0, hfc, -, hcr⟩ := hl1 (ConLecheX86.F2.Prove.Env.u32_ne_zero hnz)
        have hans := look_const (lim := lim) hbv hfn hhv hfc
        obtain ⟨ob, hobe, hob⟩ : ∃ ob : BitVec 64, BitVec.setWidth 64 (g.x.img.us.getD
            ((BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32) = ob ∧ ob.toNat = (g.x.img.us.getD (nm + 4) 0#32).toNat := by
          refine ⟨_, rfl, ?_⟩
          rw [hdn, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
        obtain ⟨hidx0, hidx1, hidx3, hw3, -, h8o, ho6⟩ := rec_idx hob hcr.1 henv.et_le henv.ews_cap
        have hgeo := henv.eb_geom.2
        rw [hobe]
        xrun hk stops ["unfold_whnf_c__look_go", "unfold_whnf_c__r_look_go", "unfold_whnf_c__inst", "unfold_whnf_c__r_inst", "unfold_whnf_c__look_c",
          "unfold_whnf_c__r_look_c"]
        ·
          rename_i h6
          obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_rec.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 6) hob h8o hcr h6 (by decide))
          xcut (.go g lim v args none b i)
          · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, hans⟩
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
        ·
          rename_i h6 h2
          have hno : lookAns x.fe lim nm (some c0) = false :=
            lookAns_other (ConLecheX86.Prove.F7.UnfoldDef.ck_ne (k := 6) hob h8o hcr h6 (by decide)) (ConLecheX86.Prove.F7.UnfoldDef.ck_ne (k := 2) hob h8o hcr h2 (by decide))
          rw [hno] at hans
          xcut (.inst g args none b i)
          · exact ⟨v, hB.nextC (look_no hans) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi⟩
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
        ·
          rename_i h6 h2 af hfl
          rw [hdn] at hfl
          obtain ⟨cv, y, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob h8o hcr h2 (by decide))
          have hcd := hnum.mp (Decidable.not_not.mp fun h8 => beq_eq_false_iff_ne.mp hfl ((num_byte _).mpr h8))
          have hno : lookAns x.fe lim nm (some (.defnInfo cv y hint)) = false := by simp only [lookAns, hcd, Bool.not_true, Bool.false_and]
          rw [hno] at hans
          xcut (.inst g args none b i)
          · exact ⟨v, hB.nextC (look_no hans) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi⟩
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
        ·
          rename_i h6 h2 af hfl hh1 hh2
          rw [hdn] at hfl
          obtain ⟨cv, y, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob h8o hcr h2 (by decide))
          have hcd : codedH x.fe nm = false := Bool.eq_false_iff.mpr fun e => (num_byte _).mp hfl (hnum.mpr e)
          have hra := (hint_rank hcr.2.2.2.2.2.2).2.2
          rw [hob] at hh1 hh2
          xcut (.lookc g lim v args none b i (rankOf hint))
          · refine ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, rank_nat (hra hh1 hh2), ?_⟩
            rw [hans, lookAns, hcd, Bool.not_false, Bool.true_and]
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
        ·
          rename_i h6 h2 af hfl hh1 hh2 af3 of3
          rw [hdn] at hfl
          obtain ⟨cv, y, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob h8o hcr h2 (by decide))
          have hcd : codedH x.fe nm = false := Bool.eq_false_iff.mpr fun e => (num_byte _).mp hfl (hnum.mpr e)
          have hra := (hint_rank hcr.2.2.2.2.2.2).2.1
          rw [hob] at hh2
          xcut (.lookc g lim v args none b i (rankOf hint))
          · refine ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, rank_nat (by rw [hw3]; exact hra hh2), ?_⟩
            rw [hans, lookAns, hcd, Bool.not_false, Bool.true_and]
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
        ·
          rename_i h6 h2 af hfl hh1 af3 of3
          rw [hdn] at hfl
          obtain ⟨cv, y, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob h8o hcr h2 (by decide))
          have hcd : codedH x.fe nm = false := Bool.eq_false_iff.mpr fun e => (num_byte _).mp hfl (hnum.mpr e)
          have hra := (hint_rank hcr.2.2.2.2.2.2).1
          rw [hob] at hh1
          xcut (.lookc g lim v args none b i (rankOf hint))
          · refine ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, rank_nat (hra hh1), ?_⟩
            rw [hans, lookAns, hcd, Bool.not_false, Bool.true_and]
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
  | some c =>
    xenter hk
    obtain ⟨hB, h10, hAt, hdi, hsi, hax, hlh, hbv, hfn⟩ := hpre
    have h15 := hB.way.rB hE
    have h14 := hB.way.rS hE
    have hrd := hB.way.rdB hE
    have hok := hB.way.rep.1
    have hacc := hB.way.kacc hE
    obtain ⟨hv, hhv⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htb, -, -, hendb, hb32⟩ := live_facts2 hok hhv
    have hup := Node.units_pos (Node.e hv)
    have hd0 : s.regs.rax.toBitVec.toNat < g.x.img.us.length := by omega
    have htb' : fld (hdrAt g.x.img.us s.regs.rax.toBitVec.toNat) 0 8 = tagOf (Node.e hv) := by rw [hax]; exact htb
    rw [memL_eq, ← h15, ← h14]
    xstep 3
    ·
      rename_i h4
      have hn := notconst_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h4)
      clear h4
      xrun hk stops ["unfold_whnf_c__r_look_go", "unfold_whnf_c__r_inst"]
      ·
        rename_i h6
        obtain ⟨ty, bb, rfl⟩ := headLam_of_tag ((tag8_iff htb' (by decide)).mp h6)
        xcut (.go g lim v args (some c) b i)
        · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, look_lam hbv hfn hhv⟩
        · rw [memL_eq, ← h15, ← h14]; exact hm
        all_goals omega
      ·
        rename_i h6
        have hl := headNotlam_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h6)
        xcut (.inst g args (some c) b i)
        · exact ⟨v, hB.nextC (look_no (look_nohead hbv hfn hhv hn hl)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi⟩
        · rw [memL_eq, ← h15, ← h14]; exact hm
        all_goals omega
    ·
      rename_i h4
      obtain ⟨nm, us, rfl⟩ := const_of_tag ((tag8_iff htb' (by decide)).mp h4)
      obtain ⟨⟨vN, hvN⟩, -, hn32, -, hpk⟩ := viewE_const2 hok hhv
      have hn4 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
      have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
      have hd2 : s.regs.rax.toBitVec.toNat + 2 < g.x.img.us.length := by omega
      have hdn : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = nm := by rw [hax]; exact name_unit hpk hn32
      have hdl : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 5 < g.x.img.us.length := by rw [hdn]; omega
      have hdl4 : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 < g.x.img.us.length := by rw [hdn]; omega
      have henv : ConLecheX86.F2.Prove.Env.EnvRep g.σ.store x.fe g.x.img g.x.env := hB.way.rep.2.2.1.rep
      obtain ⟨hl0, hl1⟩ := link_found henv hvN
      have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hacc.1.1
      have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
        refine RdOK.within hSt ?_
        rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega
      have hrdE : RdOK g.x.env.eb (8 * g.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
      have hnum := hL.num hB.way.rep nm vN hvN
      clear hendb hup hu8
      xstep 4
      ·
        rename_i hz
        rw [hdn] at hz
        have hno := look_const (lim := lim) hbv hfn hhv (hl0 (by rw [hz]; rfl))
        xcut (.inst g args (some c) b i)
        · exact ⟨v, hB.nextC (look_no hno) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi⟩
        · rw [memL_eq, ← h15, ← h14]; exact hm
        all_goals omega
      · rename_i hnz
        rw [hdn] at hnz
        obtain ⟨c0, hfc, -, hcr⟩ := hl1 (ConLecheX86.F2.Prove.Env.u32_ne_zero hnz)
        have hans := look_const (lim := lim) hbv hfn hhv hfc
        obtain ⟨ob, hobe, hob⟩ : ∃ ob : BitVec 64, BitVec.setWidth 64 (g.x.img.us.getD
            ((BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32) = ob ∧ ob.toNat = (g.x.img.us.getD (nm + 4) 0#32).toNat := by
          refine ⟨_, rfl, ?_⟩
          rw [hdn, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
        obtain ⟨hidx0, hidx1, hidx3, hw3, -, h8o, ho6⟩ := rec_idx hob hcr.1 henv.et_le henv.ews_cap
        have hgeo := henv.eb_geom.2
        rw [hobe]
        xrun hk stops ["unfold_whnf_c__look_go", "unfold_whnf_c__r_look_go", "unfold_whnf_c__inst", "unfold_whnf_c__r_inst", "unfold_whnf_c__look_c",
          "unfold_whnf_c__r_look_c"]
        ·
          rename_i h6
          obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_rec.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 6) hob h8o hcr h6 (by decide))
          xcut (.go g lim v args (some c) b i)
          · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, hans⟩
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
        ·
          rename_i h6 h2
          have hno : lookAns x.fe lim nm (some c0) = false :=
            lookAns_other (ConLecheX86.Prove.F7.UnfoldDef.ck_ne (k := 6) hob h8o hcr h6 (by decide)) (ConLecheX86.Prove.F7.UnfoldDef.ck_ne (k := 2) hob h8o hcr h2 (by decide))
          rw [hno] at hans
          xcut (.inst g args (some c) b i)
          · exact ⟨v, hB.nextC (look_no hans) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi⟩
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
        ·
          rename_i h6 h2 af hfl
          rw [hdn] at hfl
          obtain ⟨cv, y, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob h8o hcr h2 (by decide))
          have hcd := hnum.mp (Decidable.not_not.mp fun h8 => beq_eq_false_iff_ne.mp hfl ((num_byte _).mpr h8))
          have hno : lookAns x.fe lim nm (some (.defnInfo cv y hint)) = false := by simp only [lookAns, hcd, Bool.not_true, Bool.false_and]
          rw [hno] at hans
          xcut (.inst g args (some c) b i)
          · exact ⟨v, hB.nextC (look_no hans) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi⟩
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
        ·
          rename_i h6 h2 af hfl hh1 hh2
          rw [hdn] at hfl
          obtain ⟨cv, y, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob h8o hcr h2 (by decide))
          have hcd : codedH x.fe nm = false := Bool.eq_false_iff.mpr fun e => (num_byte _).mp hfl (hnum.mpr e)
          have hra := (hint_rank hcr.2.2.2.2.2.2).2.2
          rw [hob] at hh1 hh2
          xcut (.lookc g lim v args (some c) b i (rankOf hint))
          · refine ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, rank_nat (hra hh1 hh2), ?_⟩
            rw [hans, lookAns, hcd, Bool.not_false, Bool.true_and]
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
        ·
          rename_i h6 h2 af hfl hh1 hh2 af3 of3
          rw [hdn] at hfl
          obtain ⟨cv, y, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob h8o hcr h2 (by decide))
          have hcd : codedH x.fe nm = false := Bool.eq_false_iff.mpr fun e => (num_byte _).mp hfl (hnum.mpr e)
          have hra := (hint_rank hcr.2.2.2.2.2.2).2.1
          rw [hob] at hh2
          xcut (.lookc g lim v args (some c) b i (rankOf hint))
          · refine ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, rank_nat (by rw [hw3]; exact hra hh2), ?_⟩
            rw [hans, lookAns, hcd, Bool.not_false, Bool.true_and]
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega
        ·
          rename_i h6 h2 af hfl hh1 af3 of3
          rw [hdn] at hfl
          obtain ⟨cv, y, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob h8o hcr h2 (by decide))
          have hcd : codedH x.fe nm = false := Bool.eq_false_iff.mpr fun e => (num_byte _).mp hfl (hnum.mpr e)
          have hra := (hint_rank hcr.2.2.2.2.2.2).1
          rw [hob] at hh1
          xcut (.lookc g lim v args (some c) b i (rankOf hint))
          · refine ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, rank_nat (hra hh1), ?_⟩
            rw [hans, lookAns, hcd, Bool.not_false, Bool.true_and]
          · rw [memL_eq, ← h15, ← h14]; exact hm
          all_goals omega

end

end ConLecheX86.F2.Prove.UwL
