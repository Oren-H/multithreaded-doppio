import ConLecheX86.F2.Prove.F9.LpMiss

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.LpCode

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

/-- A compound node that is none of `sort`, `succ`, a level list has a second child. -/
theorem k2_of_compound {v : Node} (hc : Compound v) (h3 : tagOf v ≠ 3) (h17 : tagOf v ≠ 17) (h21 : tagOf v ≠ 21) :
    K2 v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    first | trivial | exact absurd rfl h3 | exact absurd rfl h17 | exact absurd rfl h21 | exact hc.elim

/-- The caller's frame around a call of `lp_go` from a cut with three words pushed (`s` = the state at the cut,
`s.rsp = t.rsp - 24`; the third pushed word is the slot address `padT t`). -/
def G3 (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ padT t) ∗ R

theorem anyG3 {R : SepProp} {ra : Int64} {t s : MachineData} {m : Mem 64} (hm : m ⊨ anyHeap ∗ G3 R ra t s) :
    m ⊨ anyHeap ∗ R := by
  simp only [G3] at hm; exact anyAbs (anyAbs (anyAbs (anyAbs hm)))

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_second {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs)
    (hc : (lpGoQ ans fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lp_go")) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : Node) (aws : List (BitVec 64)) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) (.second v aws) := by
  xenter hk
  obtain ⟨⟨hrs, hbx3, h123, h143, h153, hbp, hdf, hkept⟩, hent, hv, hcp, h3, h17, h21, hlp, hans2, haok⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hwf, har, ⟨v', hv', hkd⟩, hps, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h12s : s.regs.r12.toBitVec = x.ps := by rw [h123]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 6291456#64 := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hk2 := k2_of_compound hcp h3 h17 h21
  have hlive := rd_live2 hwf har hv
  have hw2 : 2 ≤ v.words := by unfold Node.words; split <;> (try split) <;> lia
  have hu := compound_units hcp
  have hh : s.regs.rbp.toBitVec.toNat < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh3 : s.regs.rbp.toBitVec.toNat + 3 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hrB0 := hrB
  have hrP0 := hrP
  have hrL0 := hrL
  have hwG0 := hwG
  simp only [Mem3, LpCells]
  rw [e1, e2, e3, e0, ← h14s, ← h15s, ← h12s]
  rw [← h12s] at hrP
  rw [← h14s] at hrL hwG
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hW : WrOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).2
    rw [e3] at this; exact this
  have hrdT : BitVec.setWidth 8 (x.us.getD s.regs.rbp.toBitVec.toNat 0#32) = BitVec.ofNat 8 (tagOf v) := by
    rw [hbp]; exact rd_tag2 har hv
  have htk' : ∀ k, k < 256 → BitVec.setWidth 8 (x.us.getD s.regs.rbp.toBitVec.toNat 0#32) = BitVec.ofNat 8 k →
      tagOf v = k :=
    fun k hk h => tag_eq (hrdT.symm.trans h) hk
  have htn' : ∀ k, k < 256 → (BitVec.setWidth 8 (x.us.getD s.regs.rbp.toBitVec.toNat 0#32) == BitVec.ofNat 8 k) = false →
      tagOf v ≠ k := by
    intro k hk h e; rw [hrdT, e] at h; simp at h
  have hmem3 : ∀ (aws' : List (BitVec 64)) m, m ⊨ LpCells x aws' s.regs.rsp.toBitVec ∗ G3 R ra t s →
      m ⊨ Mem3 x R ra t aws' := by
    intro aws' m hm
    simp only [Mem3, LpCells, G3] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r12 = s.regs.r12 → s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → Kept t s2 → Fr3 x t s2 := by
    intro s2 h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨by rw [h1, hrs], h2.trans hbx3, h3.trans h123, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp,
      h7, h8⟩
  xrun hk
  obtain ⟨hk2r, hk2lt⟩ := kid2_read hwf.toWF har hv hcp hk2
  have hkv := kid2_kind hwf.toWF hv hk2
  rw [hbp, hk2r]
  refine wpS_callLp (y := { x with h := kid2 v }) (aws := aws) (F := G3 R ra t s) (by xtgt) hc ?_ h14s h15s
    hbxs h12s ?_ hwf har hkv hps hspec haok.1 haok.2.1 haok.2.2.1 hlo hA (fun _ => hk2lt) hrB0 hrP0 hrL0 hwG0 hwA hneed harea
    hal0 hdf ?_ ?_
  · simp only [LpCells, G3]
    rw [← h14s, ← h15s, ← h12s]
    xent
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid2 v))).toNat = kid2 v
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Handle] at hk2lt hh32 ⊢; lia
  · intro s2 aws' hb hl' hm' hs' hlive'
    have haok' := AOK.trans haok hl' hm' hs' hlive'
    simp only [LpCells, G3]
    rw [← h14s, ← h15s, ← h12s]
    rcases hb.split with ⟨hr0, hb⟩ | ⟨hr1, hb⟩
    · have hr0 : s2.regs.rax.toBitVec = 0#64 := hr0
      have hans : LpNo ans x.h s2.regs := hb.imp_left fun hb => by rw [hans2, rest2_eq]; rw [show ans (kid2 v) = some false from hb]; rfl
      xrun hk
      all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xend
      exact lp_retA3 (aws := aws') (by lia)
        (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx3, rfl, h123, rfl, h143, h153⟩ hkept
        haok' (LpNo.ans hans hr0) (hmem3 aws' m (by simp only [LpCells, G3]; rw [← h14s, ← h15s, ← h12s]; xsep hm))
    · have hr1 : s2.regs.rax.toBitVec = 1#64 := hr1
      xstep 4
      all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      · have h8 := htn' 8 (by decide) (by assumption)
        have hlet : isLet v = false := by rw [isLet_eq]; simp [h8]
        xcut (.mark v aws')
        · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, ?_, haok'⟩
          rw [hans2, rest2_eq, show ans (kid2 v) = some true from hb, andA_true, hlet]; rfl
        · exact hmem3 aws' m (by simp only [LpCells, G3]; rw [← h14s, ← h15s, ← h12s]; xsep hm)
      · have h8 := htk' 8 (by decide) (by assumption)
        have hlet : isLet v = true := by rw [isLet_eq, h8]; rfl
        obtain ⟨tl, wl, bl, hvl⟩ := tag8 h8
        have hw4 : 4 ≤ v.words := by rw [hvl]; exact Nat.le_refl 4
        have hh6 : s.regs.rbp.toBitVec.toNat + 6 < x.us.length := by
          rw [hbp]; simp only [Handle] at *; lia
        obtain ⟨hk3r, hk3lt⟩ := kid3_read hwf.toWF har hv hlet
        have hkv3 := kid3_kind hwf.toWF hv hlet
        xrun hk
        rw [hbp, hk3r]
        refine wpS_callLp (y := { x with h := kid3 v }) (aws := aws') (F := G3 R ra t s) (by xtgt) hc ?_ h14s h15s
          hbxs h12s ?_ hwf har hkv3 hps hspec hl' hm' hs' hlo hA (fun _ => hk3lt) hrB0 hrP0 hrL0 hwG0 hwA hneed harea
          hal0 rfl ?_ ?_
        · simp only [LpCells, G3]
          rw [← h14s, ← h15s, ← h12s]
          xent
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid3 v))).toNat = kid3 v
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          simp only [Handle] at hk3lt hh32 ⊢; lia
        · intro s3 aws'' hb2 hl'' hm'' hs'' hlive''
          have haok'' := AOK.trans haok' hl'' hm'' hs'' hlive''
          simp only [LpCells, G3]
          rw [← h14s, ← h15s, ← h12s]
          rcases hb2.split with ⟨hr0, hb2⟩ | ⟨hr1, hb2⟩
          · have hr0 : s3.regs.rax.toBitVec = 0#64 := hr0
            have hans : LpNo ans x.h s3.regs := hb2.imp_left fun hb2 => by
              rw [hans2, rest2_eq, show ans (kid2 v) = some true from hb, andA_true, hlet]
              exact hb2
            xrun hk
            all_goals try (exfalso; have h : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
                           rw [hr0] at h; exact absurd h (by decide))
            xend
            exact lp_retA3 (aws := aws'') (by lia)
              (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx3, rfl, h123, rfl, h143, h153⟩
              hkept haok'' (LpNo.ans hans hr0) (hmem3 aws'' m (by simp only [LpCells, G3]; rw [← h14s, ← h15s, ← h12s]; xsep hm))
          · have hr1 : s3.regs.rax.toBitVec = 1#64 := hr1
            xrun hk
            all_goals try (exfalso; have h : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
                           rw [hr1] at h; exact absurd h (by decide))
            xcut (.mark v aws'')
            · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, ?_, haok''⟩
              rw [hans2, rest2_eq, show ans (kid2 v) = some true from hb, andA_true, hlet]
              exact hb2
            · exact hmem3 aws'' m (by simp only [LpCells, G3]; rw [← h14s, ← h15s, ← h12s]; xsep hm)
        · intro ra' a' s' hg ha hm'
          exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩, anyG3 hm'⟩))
  · intro ra' a' s' hg ha hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩, anyG3 hm'⟩))

end ConLecheX86.F2.Prove.F9.Lp
