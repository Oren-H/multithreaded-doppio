import ConLecheX86.F2.Prove.UwL.RABase
import X86WP.Loop.Tactic

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack LimitCell FuelCell TowerCell)
open ConLecheX86.F2.Prove.F5.HLB (live_facts2 tag32u)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.UwL

variable {W : KView} {E : Env} {nc nd nm k : Nat} [XHost]

set_option maxHeartbeats 4000000 in
/-- The name's link word is 0: `env_find` finds the definition (the contract's fact), `r10` stands. -/
theorem r_ef0 (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (hd nn : Handle) (j : Nat) : Reg W E (.ef0 hd nn j) := by
  intro x R ra t hE hu
  xenter hk
  have hF := hE.facts
  obtain ⟨hW, ⟨hrsp, hrbx⟩, hr10, hNR, hbp, hdi, hr12, hnum, hfn, us, hv⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hW.r14]; exact hF.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hW.r15]; exact hF.r15
  obtain ⟨harea, hlo, hal⟩ := callA hE hrsp
  obtain ⟨hnd, -, -, -, -⟩ := viewE_const2 hF.rep.1 hv
  obtain ⟨hd', nm', us', cv, v, hint, hf', hv', hfv, -⟩ := ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_facts hu
  obtain rfl : hd = hd' := by rw [hfn] at hf'; exact Option.some.inj hf'
  rw [hv] at hv'
  injection hv' with hv'; injection hv' with h1 h2
  subst h1
  xrun hk
  refine ConLecheX86.Hand.Lx.KEnvP.wpS_callEnvFindP W (by xtgt) hC.find x x.x x.σ x.φ emp nn ?_ h14 h15 hdi hnd hF.rep
    (Nat.lt_of_le_of_lt hF.φt (by decide)) hF.acc harea (by omega) hal hW.df ?_ ?_ (F := TailFr ra t s.regs.rsp.toBitVec ∗ R)
  · simp only [MemA, Knot, g0, KAt]
    xent
  · intro s2 φ2 hφ2 hans hdi2 h92 h102 h112 _
    simp only [ConLecheX86.Prove.F7.FindAns, hfv] at hans
    have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hF.rep.2.2.1.rep hans
    have hr10' : (afterCall s s2).regs.r10.toBitVec = limW x.a.lim := by rw [h102]; exact hr10
    simp only [KAt]
    xrun hk
    xcut (.efk φ2 hd j)
    · exact ⟨(hW.to φ2 hφ2 rfl).regs rfl rfl rfl, ⟨hrsp, hrbx⟩, hr10', hNR, hbp, hr12, hnum, hfn⟩
    · simp only [MemA, Knot, g0]
      xsep hm
  · intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (out_of hg hW.r14 hW.r15 (ConLecheX86.Prove.F7.UnfoldDef.any_drop hm' (by xent))))

set_option maxHeartbeats 4000000 in
/-- The value kept at the constant's node, or `const_val_at` and no limit. -/
theorem r_efk (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (φ : Nat) (hd : Handle) (j : Nat) :
    Reg W E (.efk φ hd j) := by
  intro x R ra t hE hu
  xenter hk
  have hF := hE.facts
  obtain ⟨hW, ⟨hrsp, hrbx⟩, hr10, hNR, hbp, hr12, hnum, hfn⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hW.r14]; exact hF.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hW.r15]; exact hF.r15
  have hB := hF.rdB
  rw [← h15] at hB
  obtain ⟨nn, hH⟩ := head_at hF hu hfn
  have h32 := hH.h32
  have h8 := hH.h8
  obtain ⟨us, hv⟩ := hH.view
  obtain ⟨args, hargs, hlen⟩ := args_of_num (acc := []) hnum
  have hlen' : args.length = j := by simpa using hlen
  subst hlen'
  have hst := start_const (E := E) hu hH hargs
  obtain ⟨hK0, hK1⟩ := kept_word hL hF hH
  obtain ⟨harea, hlo, hal⟩ := callA hE hrsp
  have hφ : φ ≤ x.φ := hW.fuel
  simp only [MemA, Knot, g0, KCells, StoreCells2]
  rw [← h15]
  xrun hk
  ·
    have hne := ‹(x.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 7) 0#32 == 0#32) = false›
    rw [hbp] at hne
    obtain ⟨hp, hlv⟩ := hK1 (beq_eq_false_iff_ne.mp hne)
    xcut (.cvk (g0 x φ) x.a.lim (x.x.img.us.getD (hd + 7) 0#32).toNat args)
    · refine ⟨(hW.to φ (Nat.le_refl _) (hst.trans (const_kept hp))).regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, ?_, hr12, hlv, hargs⟩
      rw [hbp]
      exact unit64 _
    · simp only [MemA, Knot, g0, KCells, StoreCells2]
      rw [← h15]
      xsep hm
  ·
    have h0 := ‹x.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 7) 0#32 = 0#32›
    rw [hbp] at h0
    have hp := hK0 h0
    refine ConLecheX86.F2.Prove.F7.wpS_callK (KView.withEnv W) (by xtgt) hC.cval
      (⟨x.S, x.B, x.fe, x.x, x.σ, φ, x.e, x.lo, x.lim, ⟨hd⟩⟩ : KArgs (KView.withEnv W) ConLecheX86.Prove.F5c.CK) ?_ h14 h15
      ⟨ConLecheX86.Prove.F7.UnfoldDef.zext32 hbp h32, nn, us, hv⟩ hF.rep (Nat.le_trans hφ hF.φt) (Nat.le_trans hφ hF.φt) hF.slack hlo hF.acc trivial harea hal hW.df
      ?_ ?_ (F := TailFr ra t s.regs.rsp.toBitVec ∗ R)
    · simp only [KAt, KCells, StoreCells2]
      rw [← h15]
      xent
    · intro s2 v σ2 x2 φ2 hrun hres hrep2 hgeo2 hext2 hφ2 hpads2
      simp only [KAt]
      xrun hk
      xcut (.cvk ⟨σ2, x2, φ2⟩ none v args)
      · refine ⟨⟨(hst.trans (hNR args hd nn us hargs hfn hv hp)).trans (copy_val hrun), hrep2, hgeo2, hext2, Nat.le_trans hφ2 hφ, hpads2, hW.r14, hW.r15, rfl⟩,
          ⟨hrsp, hrbx⟩, ?_, hres.1, hr12, hres.2, args_ext hext2 _ _ hargs⟩
        first | rfl | decide
      · simp only [MemA, Knot]
        xsep hm
    · intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (out_of hg hW.r14 hW.r15 (ConLecheX86.Prove.F7.UnfoldDef.any_drop hm' (by xent))))

end ConLecheX86.F2.Prove.UwL
