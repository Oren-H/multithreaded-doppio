import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Call
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind LpP LpKind lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN lpGoC LpCells LArgs wpS_callLp LpAns LpNo)
open ConLecheX86.Hand.Lp (usedN allLP_of_usedN LpInvU DictOK Claim)
open ConLecheX86.Hand.Prove.Lpu (UArgs RCells tOff tOff8 tWords uslot uidx slotA slot_key slot_mask uslot_words idx_eq)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu2.Top (TArgs2 RInv2 TCells2 TArgsOK2 TPost2 TAcc2 allLPU2 firstC firstW FirstSays)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

variable [XHost]

omit [XHost] in
/-- The memory at the call of `lp_mark`: the callee's cells and the frame. -/
theorem goA {x : NArgs} {S B L r a1 a2 a3 c bx b12 vsi : BitVec 64} {g : BitVec 32} {aws : List (BitVec 64)} {h : Handle} {X : SepProp} :
    (a1 ↦₆₄ c) ∗ (a2 ↦₆₄ bx) ∗ (a3 ↦₆₄ b12) ∗ (r ↦₆₄ vsi) ∗ (NCells x S B L g aws r ∗ X) ⊢
    LpCells ⟨S, B, x.st, x.us, L, x.pv, x.A, aws, g, x.lo, x.lim, h⟩ aws r ∗ ((a1 ↦₆₄ c) ∗ (a2 ↦₆₄ bx) ∗ (a3 ↦₆₄ b12) ∗ (r ↦₆₄ vsi) ∗ ((S + 928#64) ↦₆₄ x.A) ∗ X) := by
  simp only [LpCells, NCells]
  xent

omit [XHost] in
/-- The account's word out of the memory of `names_first`. -/
theorem acct_at {b sm : BitVec 64} {C1 C2 C3 C4 C5 C6 C7 N LW X : SepProp} : C1 ∗ C2 ∗ C3 ∗ C4 ∗ (C5 ∗ C6 ∗ C7 ∗ (N ∗ (b ↦₆₄ sm) ∗ LW) ∗ X) ⊢ (b ↦₆₄ sm) ∗ (C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ C7 ∗ N ∗ LW ∗ X) :=
  Entails.of_eq (by ac_rfl)

omit [XHost] in
/-- The walk table's address out of it. -/
theorem walk_at {b A : BitVec 64} {C1 C2 C3 C4 D1 D2 D3 D4 D5 X : SepProp} : C1 ∗ C2 ∗ C3 ∗ C4 ∗ ((D1 ∗ D2 ∗ D3 ∗ D4 ∗ (b ↦₆₄ A) ∗ D5) ∗ X) ⊢ (b ↦₆₄ A) ∗ (C1 ∗ C2 ∗ C3 ∗ C4 ∗ D1 ∗ D2 ∗ D3 ∗ D4 ∗ D5 ∗ X) :=
  Entails.of_eq (by ac_rfl)

omit [XHost] in
/-- The term's slot out of it. -/
theorem slot_at {b h : BitVec 64} {C1 C2 C3 X : SepProp} : C1 ∗ C2 ∗ C3 ∗ (b ↦₆₄ h) ∗ X ⊢ (b ↦₆₄ h) ∗ (C1 ∗ C2 ∗ C3 ∗ X) := Entails.of_eq (by ac_rfl)

omit [XHost] in
/-- The account's word behind the walk. -/
theorem acct_back {b sm : BitVec 64} {L C1 C2 C3 C4 C5 C6 C7 N LW X : SepProp} :
    L ∗ (C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ (C6 ∗ (C7 ∗ ((N ∗ (b ↦₆₄ sm) ∗ LW) ∗ X)))) ⊢ (b ↦₆₄ sm) ∗ (L ∗ C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ C7 ∗ N ∗ LW ∗ X) := Entails.of_eq (by ac_rfl)

/-- The five instructions before the walk, over a state without a name for any of its words: the table's address stands under one name behind them. -/
theorem go_head {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F1 F2 F3 : SepProp} {S A h v : BitVec 64} (h14 : s.regs.r14.toBitVec = S)
    (h1 : P ⊢ ((S + 928#64) ↦₆₄ A) ∗ F1) (h2 : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ h) ∗ F2) (h3 : P ⊢ ((S + 58265672#64) ↦₆₄ v) ∗ F3)
    (r1 : RdOK (S + 928#64) 8) (r2 : RdOK s.regs.rsp.toBitVec 8) (r3 : RdOK (S + 58265672#64) 8)
    (k : ∀ Ab fl, A + 6291456#64 = Ab → wpS rest Q E { s with regs := { s.regs with rbx := ⟨Ab⟩, rdi := ⟨h⟩, r10 := ⟨v⟩ }, status := fl } (Satisfies P)) :
    wpS (⸨prog|
      movq 928(%r14), %rbx
      addq $6291456, %rbx
      movq 0(%rsp), %rdi
      movq 58265672(%r14), %r10
      addq $0, %r10⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  obtain ⟨Ab, hAb⟩ : ∃ Ab, A + 6291456#64 = Ab := ⟨_, rfl⟩
  have K : Unit → (∀ fl, wpS rest Q E { s with regs := { s.regs with rbx := ⟨Ab⟩, rdi := ⟨h⟩, r10 := ⟨v⟩ }, status := fl } (Satisfies P)) ∧ A + 6291456#64 = Ab ∧
      (MemRd (Satisfies P) s.regs.rsp.toBitVec .W64 h ∧ RdOK s.regs.rsp.toBitVec 8) ∧ (MemRd (Satisfies P) (s.regs.r14.toBitVec + 58265672#64) .W64 v ∧ RdOK (s.regs.r14.toBitVec + 58265672#64) 8) :=
    fun _ => ⟨fun fl => k Ab fl hAb, hAb, ⟨MemRd.of_pts64 h2, r2⟩, MemRd.of_pts64 h3, r3⟩
  have m1 := MemRd.of_pts64 h1
  clear h1 h2 h3 r2 r3 k hAb
  simp only [List.cons_append, List.nil_append]
  xstep 2
  rw [(K ()).2.1]
  generalize Flags.add (6291456#64) A = fl0
  clear m1 r1
  have m2 := (K ()).2.2.1.1
  have r2 := (K ()).2.2.1.2
  xstep 1
  clear m2 r2
  have m3 := (K ()).2.2.2.1
  have r3 := (K ()).2.2.2.2
  xstep 2
  exact (K ()).1 _

/-- The account is compared with what is left of the count. -/
theorem acct_cmp {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S v : BitVec 64}
    (hP : P ⊢ ((S + 58265672#64) ↦₆₄ v) ∗ F) (hr : RdOK (S + 58265672#64) 8) (h14 : s.regs.r14.toBitVec = S)
    (k : wpS rest Q E { s with status := Flags.sub s.regs.r10.toBitVec v } (Satisfies P)) :
    wpS (⸨prog|
      cmpq 58265672(%r14), %r10⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  have m := MemRd.of_pts64 hP
  simp only [List.cons_append, List.nil_append]
  xstep 1
  exact k

/-- What is left of the count is the account. -/
theorem acct_st {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S v : BitVec 64}
    (hP : P ⊢ ((S + 58265672#64) ↦₆₄ v) ∗ F) (hr : WrOK (S + 58265672#64) 8) (h14 : s.regs.r14.toBitVec = S)
    (k : wpS rest Q E s (Satisfies (((S + 58265672#64) ↦₆₄ s.regs.r10.toBitVec) ∗ F))) :
    wpS (⸨prog|
      movq %r10, 58265672(%r14)⸩ ++ rest) Q E s (Satisfies P) := by
  subst h14
  have m := MemWr.of_ptsW (w := .W64) (v := s.regs.r10.toBitVec) hP
  simp only [List.cons_append, List.nil_append]
  xstep 1
  exact k

set_option maxHeartbeats 1000000 in
/-- The walk is tried with what the account allows: a yes goes into the list, whatever else it says leads to the questions asked now. -/
theorem f_go {k : Nat} (hk : XInfixAt firstCode k) (hlp : ∀ ans, (LpMark.lpMarkC ans).Meets 0 (Kraken.Labels.label! "lp_mark")) (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : BitVec 32) (aws : List (BitVec 64)) : (fcuts x R ra t).Region (firstC.Outcome 0 x R ra t) (.go g aws) := by
  xenter hk
  obtain ⟨hmid, hwk, hfr⟩ := hpre
  obtain ⟨hsp, ⟨hbp, h13, h14, h15⟩, hr12, hdf, hkept, hargs, hacc, hal16, hretT, hlpT⟩ := id hmid
  obtain ⟨hargsN, ⟨hR1, hRb, hR2, hRb2, hlo48, hq0⟩, hlo64⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS, hqa⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.n.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hRd : RdOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
    exact this
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← e0]; exact hretT
  obtain ⟨hl, hsg, hlive⟩ := id hwk
  obtain ⟨ve, hvE⟩ := Option.isSome_iff_exists.mp hve
  have hkind := ConLecheX86.Prove.F9.Lp.kind_of_viewE ⟨ve, hvE⟩
  have hsumW : Unit → WrOK (s.regs.r14.toBitVec + 58265672#64) 8 := fun _ => by rw [h14]; exact hqa.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hsumR : Unit → RdOK (s.regs.r14.toBitVec + 58265672#64) 8 := fun u => RdOK.of_wr (hsumW u)
  simp only [FMem, FrLater.cells, acct]
  rw [← hsp, e1, e2, e0, ← h14, ← h15]
  simp only [NCells]
  rw [← h14] at hrL hwG hr928
  rw [← h15] at hrB
  generalize hLW : ((s.regs.r14.toBitVec + 58265680#64) ↦₆₄ x.q.cnt) ∗ X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 58720320#64) x.q.ws = LW
  xstep 1
  refine go_head (S := s.regs.r14.toBitVec) (A := x.n.A) (h := t.regs.rsi.toBitVec) (v := x.q.sum) rfl walk_at slot_at acct_at hr928 hR0 (hsumR ()) fun Ab fl hAb => ?_
  refine LpMark.wpS_callMk (ans := lpAns x.n.st (names x.n.pv))
    (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗
      ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗ (RCells (s.regs.r14.toBitVec + rOff) x.D x.dw x.ws ∗
        (R2Cells (s.regs.r14.toBitVec + rOff) x.D2 x.dw2 x.ws2 ∗ ((((s.regs.r14.toBitVec + 58265664#64) ↦₆₄ x.q.n) ∗ ((s.regs.r14.toBitVec + 58265672#64) ↦₆₄ x.q.sum) ∗
          LW) ∗ R)))) ?_ (hlp _)
    ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.n.st, x.n.us, t.regs.rdi.toBitVec, x.n.pv, x.n.A, aws, g, x.n.lo, x.n.lim, t.regs.rsi.toBitVec.toNat⟩ aws ?_ ?_ ?_ ?_ ?_ ?_
    hwf har hkind hlpT hps (ConLecheX86.Prove.F9.Lp.lpAns_spec hwf.toWF) hl hfr hsg hslack hA hrB hrP hrL (RdOK.of_wr hwG) hwA ?_ ?_ ?_ ?_ ?_ ?_
  · xtgt
  · xnormt
    refine SepProp.entails_trans ?_ goA
    simp only [NCells]
    xent
  · xnormt <;> rfl
  · xnormt <;> rfl
  · xnormt <;> exact hAb.symm
  · xnormt <;> exact congrArg _ hr12
  · xnormt <;> rfl
  · xnormt
    lia
  · xnormt
    exact hsa8
  · xnormt
    lia
  · xnormt <;> exact hdf
  ·
    intro s2 aws' hans hl' hs' hlive'
    clear hAb
    have hwk' : Walked x g aws' := ⟨hl', hs', fun j hj hne => (hlive j hj hne).trans (hlive' j hj hne)⟩
    have hmid' : ∀ s3 : MachineData, s3.regs.rsp = s.regs.rsp → s3.regs.rbp = s.regs.rbp → s3.regs.r12 = s.regs.r12 → s3.regs.r13 = s.regs.r13 → s3.regs.r14 = s.regs.r14 →
        s3.regs.r15 = s.regs.r15 → s3.df = false → Kept t s3 → FMid x t s3 := fun s3 a1 a2 a3 a4 a5 a6 a7 a8 =>
      ⟨(congrArg _ a1).trans hsp, ⟨a2.trans hbp, a4.trans h13, a5.trans h14, a6.trans h15⟩, a3.trans hr12, a7, a8, hargs, hacc, hal16, hretT, hlpT⟩
    rcases hans.symm with hr0 | ⟨hr1, hyes⟩
    ·
      have hr0 : s2.regs.rax.toBitVec = 0#64 := hr0
      simp only [LpCells]
      xrun hk
      all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xcut (.late g aws' x.q.sum)
      · exact ⟨hmid' _ rfl rfl rfl rfl rfl rfl rfl hkept, hwk'⟩
      · simp only [FMem, FrLater.cells, acct, NCells]
        rw [← hsp, e1, e2, e0, ← h14, ← h15, hLW]
        xsep hm
    ·
      have hr1 : s2.regs.rax.toBitVec = 1#64 := hr1
      have hall : allLPDefinedH x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat = some true := by
        rw [ConLecheX86.Prove.F9.Lp.allLPDefinedH_eq hwf.toWF ⟨ve, hvE⟩]; exact hyes
      xstep 2
      all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      refine acct_cmp (S := s.regs.r14.toBitVec) (v := x.q.sum) acct_back (hsumR ()) ?_ ?_
      · xnormt <;> rfl
      xstep 1
      rotate_left
      · refine acct_st (S := s.regs.r14.toBitVec) (v := x.q.sum) acct_back (hsumW ()) ?_ ?_
        · xnormt <;> rfl
        xrun hk
        xcut (.keep g aws' s2.regs.r10.toBitVec)
        · exact ⟨hmid' _ rfl rfl rfl rfl rfl rfl rfl hkept, hwk', hall⟩
        · simp only [FMem, FrLater.cells, acct, NCells, LpCells] at hm ⊢
          rw [← hsp, e1, e2, e0, ← h14, ← h15, hLW]
          xsep hm
      · xcut (.keep g aws' x.q.sum)
        · exact ⟨hmid' _ rfl rfl rfl rfl rfl rfl rfl hkept, hwk', hall⟩
        · simp only [FMem, FrLater.cells, acct, NCells, LpCells] at hm ⊢
          rw [← hsp, e1, e2, e0, ← h14, ← h15, hLW]
          xsep hm
  ·
    intro ra' a' s' hg hcl hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg h14 h15 hkept, hcl⟩, any1 (any1 (any1 (any1 (any1 (any1 (any1 (any1 hm')))))))⟩))

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
