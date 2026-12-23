import ConLecheX86.F2.Prove.UwL.RBBase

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

namespace RB end RB
open RB

variable [XHost] {W : KView} {E : Env}

omit [XHost] in
/-- The body of a closed lambda has one variable. -/
theorem RB.gds_body {st : Store} (hwf : st.WF) {v ty b : Handle} (hv : st.viewE? v = some (.lam ty b)) (h0 : st.lbr v = 0) :
    ∃ T, st.decodeE b = some T ∧ GdS 1 T := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (decodeE_isSome_of_view hwf hv)
  have hT' := hT
  rw [decodeE_of_view hwf hv] at hT'
  obtain ⟨et, eb, -, hb, rfl⟩ := opt2_eq_some.1 hT'
  have hns : NoSat (.lam et eb) := (noSat_iff hwf hT).mp (by rw [h0]; decide)
  have hbd : (Expr.lam et eb).looseBVarsBounded 0 = true := bounded_iff.mpr (by rw [← (lbr_spec hwf hT).2 (by rw [h0]; decide), h0]; exact Nat.le_refl _)
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hbd
  exact ⟨eb, hb, hbd.2, hns.2⟩

set_option maxHeartbeats 4000000 in
theorem r_lbody {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat)
    (v b : Handle) (args : List Handle) : Reg W E (.lbody g lim v b args) := by
  intro x R ra t hE hU
  have F := hE.factsB
  xenter hk
  obtain ⟨hB, hr10, ty, hvl⟩ := hpre
  have hw := hB.way
  have hok := hw.rep.1
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hw.r15, F.B]
  have hB1 : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15]; exact RdOK.of_wr (hw.accB F).1.2.1
  obtain ⟨hinl, hrbx, hrbp, hr9⟩ := hB.inb
  obtain ⟨-, hfldv, -, hendv, -⟩ := live_facts2 hok hvl
  have hu3 : (Node.e (NodeE.lam ty b)).units = 3 := rfl
  obtain ⟨-, hlb⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_kids_live hok.wf hvl
  obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hlb
  obtain ⟨htagb, -, -, hendb, hb32⟩ := live_facts2 hok hbv
  have hbp2 : s.regs.rbp.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have hdi1 : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = b := by rw [hrbp]; exact unit_val hfldv.2 hb32
  have hdb : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat < g.x.img.us.length := by
    have := Node.units_pos (Node.e bv); omega
  have hr12 := hinl.r12
  have hat : ∀ hk : 1 ≤ args.length, At g v b 1 args.length := fun hk => ⟨Nat.le_refl _, hk, hlb, fun h0 => gds_body hok.wf hvl h0⟩
  have hbody : ∀ run', goX E x lim v args none b g.σ = run' g.σ → ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.r13 = s.regs.r13 →
      s'.regs.r12 = s.regs.r12 → s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r9 = s.regs.r9 → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.df = s.df → Body E x t g run' v args none s' := fun run' he s' => hB.atB he
  simp only [MemL, Knot, KCells, StoreCells2]
  rw [← h15]
  xrun hk stops ["unfold_whnf_c__peel", "unfold_whnf_c__peel_end"]
  ·
    have h12 : 1#64 = s.regs.r12.toBitVec := by assumption
    have h1 : args.length = 1 := by rw [← hr12, ← h12]; rfl
    have hrun : goX E x lim v args none b g.σ = lookX E x lim v args none b 1 g.σ := by
      refine (go_peel _ _).trans ?_
      have h := peel_full (L := E.L) (C := E.C) (fe := x.fe) (eg := x.e) (k := kn E x) (lr := E.lr x.fe) (d := x.a.d) (lim := lim) (e := x.a.i) (v := v)
        (args := args) (raw := none) g.σ b
      rw [h1] at h; exact h
    xcut (.pend g lim v args none b 1)
    · exact ⟨hbody _ hrun _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hr10, hat (by omega), hdi1, rfl⟩
    · simp only [MemL, Knot, KCells, StoreCells2]
      rw [← h15]
      xsep hm
  ·
    have hn6 : (BitVec.setWidth 8 (g.x.img.us.getD (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat 0#32) == 6#8) = false := by
      assumption
    rw [hdi1] at hn6
    have hnl : ∀ ty' b', bv ≠ .lam ty' b' := fun ty' b' he => absurd ((tag_lam htagb).mpr ⟨ty', b', he⟩) (beq_eq_false_iff_ne.mp hn6)
    xcut (.pend g lim v args none b 1)
    · exact ⟨hbody _ ((go_peel _ _).trans (peel_end hbv hnl)) _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hr10, hat hinl.k1, hdi1, rfl⟩
    · simp only [MemL, Knot, KCells, StoreCells2]
      rw [← h15]
      xsep hm
  ·
    have hn1 : (1#64 == s.regs.r12.toBitVec) = false := by assumption
    have h6 : BitVec.setWidth 8 (g.x.img.us.getD (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat 0#32) = 6#8 := by assumption
    rw [hdi1] at h6
    obtain ⟨ty', b', rfl⟩ := (tag_lam htagb).mp h6
    have hk1 := hinl.k1
    have hne : args.length ≠ 1 := by
      intro h1; rw [h1] at hr12
      exact absurd (BitVec.eq_of_toNat_eq hr12).symm (beq_eq_false_iff_ne.mp hn1)
    xcut (.peel g lim v args none b 1)
    · exact ⟨hbody _ (go_peel _ _) _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hr10, hat hk1, by omega, hdi1, rfl, ty', b', hbv⟩
    · simp only [MemL, Knot, KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · have := hinl.k32
      omega

end ConLecheX86.F2.Prove.UwL
