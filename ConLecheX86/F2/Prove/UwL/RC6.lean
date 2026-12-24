import ConLecheX86.F2.Prove.UwL.RCMem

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

omit [XHost] in
/-- A closed lambda's body has its variables below 1. -/
theorem lam_closed {st : Store} (hwf : st.WF) {v ty b : Handle} (hv : st.viewE? v = some (.lam ty b)) (h0 : st.lbr v = 0) :
    ∃ T, st.decodeE b = some T ∧ GdS 1 T := by
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hs : st.lbr v < satLbr := by rw [h0]; decide
  have hb : V.looseBVarsBounded 0 = true := bounded_iff.mpr (by rw [← (lbr_spec hwf hV).2 hs, h0]; exact Nat.le_refl _)
  have hn := (noSat_iff hwf hV).mp hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hV
  obtain ⟨et, eb, -, hb', rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hV
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
  exact ⟨eb, hb', hb.2, hn.2⟩

omit [XHost] in
/-- The end of the peel, the number of arguments by an equation. -/
theorem peel_full' {L : Lim2} {C : EnvV → Bool → KnotH → WmFns} {fe : EnvV} {eg : Bool} {k : KnotH} {lr : Handle → Handle → Array Handle → RM Handle} {d : Nat}
    {lim : Option Nat} {e v : Handle} {args : List Handle} {raw : Option Handle} {i : Nat} (h : i = args.length) (σ : RState) (t : Handle) :
    someR (peelR (L := L) (C := C) (fe := fe) (eg := eg) (k := k) (lr := lr) (d := d) (lim := lim) (e := e) (v := v) (args := args) (raw := raw) t i) σ =
      someR (lookR L C fe eg k lr d lim e v args raw t i) σ := by
  subst h; exact peel_full σ t

set_option maxHeartbeats 4000000 in
theorem r_wgo {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (_hL : Laws W E) (_hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (hd v b : Handle)
    (args : List Handle) : Reg W E (.wgo g hd v b args) := by
  intro x R ra t hE _
  xenter hk
  obtain ⟨hw, ⟨hsp, hbx⟩, h10, hdx, hbp, h12, h9, hl1, hl2, hst, hargs, hfn, ⟨ty, hv⟩, he0, hv0, nm, us, cv, hint, hcst, hfh, hfv, hlen⟩ := hpre
  have h15 := hw.rB hE
  have h14 := hw.rS hE
  have hrd := hw.rdB hE
  have hok := hw.rep.1
  have hφt : g.φ ≤ fuelTop := Nat.le_trans hw.fuel hE.args.1.2.2.2.2.2.1
  have hφ : g.φ < 2 ^ 63 := Nat.lt_of_le_of_lt hφt (by decide)
  have hSt : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact (hw.kacc hE).1.1
  rw [memW_go, ← h15, ← h14]
  xstep 3
  ·
    xend
    refine Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, hw.r14, hw.r15, hw.df, Kept.intro⟩, ?_⟩
    exact end_any_h hm (by rw [GoRest]; xent)
  · rename_i hf
    have hφ2 : 2 ≤ g.φ := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at hf; lia
    have hfu : BitVec.ofNat 64 g.φ - 2#64 = BitVec.ofNat 64 (g.φ - 2) := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [hfu]
    have hge := bufSz_ge args.length
    have hbs : bufSz args.length ≤ 1024 := by unfold bufSz; lia
    xstep 5
    rw [bufSz_bv95 (k := args.length) (by lia) h12]
    have hneed : x.lo.toNat + E.nu ≤ t.regs.rsp.toBitVec.toNat := hE.args.1.2.2.2.2.2.2.2
    have hnu := hE.nu
    obtain ⟨ha1, ha2, ha3⟩ := hE.acc.2.2
    have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 1144 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    obtain ⟨X, hX⟩ : ∃ X, BitVec.ofNat 64 (80 + bufSz args.length) = X := ⟨_, rfl⟩
    have hXN : X.toNat = 80 + bufSz args.length := by rw [← hX, BitVec.toNat_ofNat]; lia
    rw [hX]
    obtain ⟨p, hp⟩ : ∃ p, s.regs.rsp.toBitVec - (X - 1104#64) = p := ⟨_, rfl⟩
    have hpN : p.toNat + 80 + bufSz args.length = s.regs.rsp.toBitVec.toNat + 1104 := by rw [← hp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hpX : p + X = s.regs.rsp.toBitVec + 1104#64 := by rw [← hp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hcell : s.regs.rsp.toBitVec + 1048#64 = p + X - 56#64 := by rw [hpX]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hwc : WrOK (p + X - 56#64) 8 := by
      rw [← hcell]
      refine ha3.within ?_
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [hp, hcell]
    have hrbd : s.regs.rbp.toBitVec.toNat + 2 < g.x.img.us.length := by
      rw [hbp]
      have h := (live_facts2 hok (show g.σ.store.viewE? v = some (.lam ty b) by rw [hst]; exact hv)).2.2.2.1
      have hu3 : (Node.e (NodeE.lam ty b)).units = 3 := rfl
      lia
    have hv' : g.σ.store.viewE? v = some (.lam ty b) := by rw [hst]; exact hv
    have hB : ∀ {run : RM (Option (Handle × Nat))} {s' : MachineData}, goX E x x.a.lim v args (some hd) b g.σ = run g.σ → s'.regs.rsp.toBitVec = p →
        s'.regs.r13.toBitVec = X → s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r9 = s.regs.r9 → s'.regs.r12 = s.regs.r12 →
        s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df → Body E x t ⟨g.σ, g.x, g.φ - 2⟩ run v args (some hd) s' := by
      intro run s' e e1 e2 e3 e4 e5 e6 e7 e8 e9
      have hw' := hw.nextC e e7 e8 e9
      refine ⟨⟨hw'.step, hw'.rep, hw'.geo, hw'.ext, Nat.le_trans (Nat.sub_le _ _) hw'.fuel, hw'.pads, hw'.r14, hw'.r15, hw'.df⟩,
        ⟨⟨?_, ?_, ?_, hl1, by lia, ?_, ?_⟩, ?_, ?_, ?_⟩, Option.isSome_iff_exists.mpr ⟨_, hv'⟩, by show Red.appArgsAccS g.σ.store _ _ = _; rw [hst]; exact hargs, ?_⟩
      · rw [e1, e2, hpX, hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [e2]; exact hXN
      · rw [e6]; exact h12
      · rw [e1]; lia
      · rw [e1]; lia
      · rw [e3]; exact hbx
      · rw [e4]; exact hbp
      · rw [e5, e1, e2, hpX, h9]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · intro c hc
        cases hc
        show g.σ.store.lbr _ = 0 ∧ _
        rw [hst]
        exact ⟨he0, hv0, hfn, nm, us, cv, hint, hcst, hfh, hfv, hlen⟩
    have hAt : At ⟨g.σ, g.x, g.φ - 2⟩ v b 1 args.length := by
      refine ⟨Nat.le_refl _, hl1, (ConLecheX86.Prove.F7.WhnfCore.lam_kids_live hok.wf hv').2, fun h0 => lam_closed hok.wf hv' h0⟩
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hAt.live
    obtain ⟨htb, -, -, hendb, hb32⟩ := live_facts2 hok hbv
    have hup := Node.units_pos (Node.e bv)
    have hr : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = b :=
      unit_val (by rw [hbp]; exact (live_facts2 hok hv').2.1.2) hb32
    have hdb : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat < g.x.img.us.length := by lia
    have htb' : fld (hdrAt g.x.img.us (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat) 0 8 = tagOf (Node.e bv) := by
      rw [hr]; exact htb
    have hz : 1#64 = s.regs.r12.toBitVec ↔ 1 = args.length := by constructor <;> intro h <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 hd := by rw [← hdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hmem' : ∀ {m : DataMem}, m ⊨ (((p + X - 56#64) ↦₆₄ s.regs.rdx.toBitVec) ∗ (((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 (g.φ - 2)) ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.x.img.us ∗ GoRest x R ra t g.x args s.regs.rsp.toBitVec))) →
        m ⊨ MemL x R ra t ⟨g.σ, g.x, g.φ - 2⟩ args.length (Args args (p + X)) (some hd) (p + X) p := by
      intro m hm
      rw [hpX, memL_go x R ra t _ args s.regs.rsp.toBitVec p hd (by lia) (by lia) (by lia) hpN, ← h15, ← h14, hcell, ← hrdx]
      refine Satisfies.mono ?_ hm
      xent
    clear hendb hup
    xrun hk stops ["unfold_whnf_c__r_peel_end", "unfold_whnf_c__r_peel"]
    ·
      rename_i h0
      xcut (.pend ⟨g.σ, g.x, g.φ - 2⟩ x.a.lim v args (some hd) b 1)
      · exact ⟨hB ((go_peel _ _).trans (peel_full' (hz.mp h0) _ _)) rfl rfl rfl rfl rfl rfl rfl rfl rfl, h10, hAt, hr, rfl⟩
      · exact hmem' hm
      all_goals lia
    ·
      rename_i h0 h6
      have hn := ConLecheX86.Prove.F7.WhnfCore.notlam_of_tag fun e => absurd ((tag8_iff htb' (by decide)).mpr e) (by simpa using h6)
      xcut (.pend ⟨g.σ, g.x, g.φ - 2⟩ x.a.lim v args (some hd) b 1)
      · exact ⟨hB ((go_peel _ _).trans (peel_end hbv hn)) rfl rfl rfl rfl rfl rfl rfl rfl rfl, h10, hAt, hr, rfl⟩
      · exact hmem' hm
      all_goals lia
    ·
      rename_i h0 h6
      have e : 1 ≠ args.length := fun e => absurd (hz.mpr e) (by simpa using h0)
      obtain ⟨ty', bd', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_of_tag ((tag8_iff htb' (by decide)).mp h6)
      xcut (.peel ⟨g.σ, g.x, g.φ - 2⟩ x.a.lim v args (some hd) b 1)
      · exact ⟨hB (go_peel _ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl, h10, hAt, by lia, hr, rfl, ty', bd', hbv⟩
      · exact hmem' hm
      all_goals lia

end

end ConLecheX86.F2.Prove.UwL
