import ConLecheX86.F2.Walk.Text
import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.Isa.LinkTopHeap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts bytesOf SliceOk textImage)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Top
open ConLecheX86.Prove.F9.ClCheck (padOf pre_frame pre_frame2 keep_tail ret_tail wr_at addr_zero exitCells_def
  exit_cells_open boot_of_ult wr_from BootOK Wof Lof ExitsAt wbase_aligned)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE frontOutE_eq)
open ConLecheX86.F2.Prove.F9.ClCheckCap (PartsCE)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2 fold_pre)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)

namespace ConLecheX86.F2.Walk.Fold

/-! ## Memory lemmas -/

theorem rsplit8 (a : BitVec 64) (o n N o' : Nat) (hN : 8 + n = N) (h : N ≤ 2 ^ 64) (h' : o + 8 = o') :
    memRegion (a + BitVec.ofNat 64 o) N =
      memRegion (a + BitVec.ofNat 64 o) 8 ∗ memRegion (a + BitVec.ofNat 64 o') n := by
  subst hN h'
  rw [memRegion_split _ 8 n h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem region56' (S : BitVec 64) :
    memRegion (S + BitVec.ofNat 64 0) 56 =
      memRegion (S + BitVec.ofNat 64 0) 8 ∗ memRegion (S + BitVec.ofNat 64 8) 8 ∗
      memRegion (S + BitVec.ofNat 64 16) 8 ∗ memRegion (S + BitVec.ofNat 64 24) 8 ∗
      memRegion (S + BitVec.ofNat 64 32) 8 ∗ memRegion (S + BitVec.ofNat 64 40) 8 ∗
      memRegion (S + BitVec.ofNat 64 48) 8 := by
  rw [rsplit8 S 0 48 56 8 rfl (by omega) rfl, rsplit8 S 8 40 48 16 rfl (by omega) rfl,
    rsplit8 S 16 32 40 24 rfl (by omega) rfl, rsplit8 S 24 24 32 32 rfl (by omega) rfl,
    rsplit8 S 32 16 24 40 rfl (by omega) rfl, rsplit8 S 40 8 16 48 rfl (by omega) rfl]

/-- The 56 bytes of saves as seven 8-byte regions. -/
theorem region56 (S : BitVec 64) :
    memRegion S 56 ⊢ memRegion S 8 ∗ memRegion (S + 8#64) 8 ∗ memRegion (S + 16#64) 8 ∗
      memRegion (S + 24#64) 8 ∗ memRegion (S + 32#64) 8 ∗ memRegion (S + 40#64) 8 ∗
      memRegion (S + 48#64) 8 := by
  have h := region56' S
  rw [← addr_zero S] at h
  rw [h]
  exact entails_refl _

variable [XHost]

/-- A pure fact in front of the memory, opened. -/
theorem wpS_pureL {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies (⌜φ⌝ ∗ P)) :=
  fun m ⟨hp, hh, hk⟩ => by
    rw [pure_sepConj] at hh
    exact h hh.1 m ⟨hp, hh.2, hk⟩

/-! ## The cut of `cl_fold` and the exits -/

inductive Cut | entry

/-- The one cut: `cl_fold`'s entry. -/
def cutsF (code ro : Program) (k0 k1 : Nat) (Inv : CallArgs → List (BitVec 8) → Prop) (x : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "cl_fold"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (clFoldC code ro k0 k1 Inv).args x s ∧ (clFoldC code ro k0 k1 Inv).acc x s ∧
        Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (callPreFold code ro k0 k1 Inv x ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- **A callee's give-up continues through the exits to `cl_fold`'s return**. -/
theorem exit_contF (X : ExitsAt) {code ro : Program} {k0 k1 : Nat} {Inv : CallArgs → List (BitVec 8) → Prop}
    {x : CallArgs} {R : SepProp} {ra : Int64}
    {t e s' : MachineData} {a' : Int64} {S : BitVec 64} {w : Saved} {A Y : SepProp} {n : Nat}
    (hg : GiveUpAt e a' s') (hS : e.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hrR : RdOK w.ersp 8)
    (hw : w.Of t) (hkept : Kept t e)
    (hm : s'.dmem ⊨ anyHeap ∗ (A ∗ (ExitCells S w ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ (Y ∗ R))))) :
    Runs a' s' ((cutsF code ro k0 k1 Inv x R ra t).Tgt ((clFoldC code ro k0 k1 Inv).Outcome 0 x R ra t) n) := by
  have hm' : s'.dmem ⊨ ExitCells S w ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ ((anyHeap ∗ A) ∗ (Y ∗ R))) := by
    refine Satisfies.mono ?_ hm
    xent
  refine (ConLecheX86.Prove.Exit.GiveUpAt.runs X.hr X.hd X.he hg hS hrS hrR hm').mono fun st ⟨v, hv, hp⟩ => ?_
  have hkept' : Kept t s' := ConLecheX86.Prove.Exit.kept_trans hkept hg.2.2.2.2
  obtain ⟨hpc, hret, hk, hax⟩ := ConLecheX86.Prove.Exit.ExitPost.ret hp hw hg.2.2.2.1 hkept'
    (Q := anyHeap ∗ R) (by
      rw [← sepConj_assoc, ← sepConj_assoc]
      exact sepConj_mono (entails_anyHeap _) (entails_refl _))
  rw [Int64.ofBitVec_toBitVec] at hpc hret
  have hc := ConLecheX86.Hand.Own.Claim.exit_claimOwn x hv
  rw [← hax] at hc
  exact Or.inl (Or.inl ⟨hpc, hret, hk, hc.1, hc.2⟩)

/-! ## The region of `cl_fold` -/

set_option hygiene false in
/-- A NO_CLAIM return with nothing written (the boot check's and every guard's give-up). -/
macro "noclaim_end" : tactic => `(tactic| (
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, hsaved, ?_⟩, hkept, show (3#64 : BitVec 64).toNat < 4 by decide,
      fun h => absurd h (show (3#64 : BitVec 64) ≠ 0#64 by decide)⟩
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · apply sysv_ret_mem (by omega)
      rw [memRegion_zero, emp_sepConj, ← hsp]
      refine Satisfies.mono ?_ hm
      exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_anyHeap _) (entails_refl _))))

set_option maxHeartbeats 4000000 in
theorem r_fold {k : Nat} (hk : XInfixAt codeF k) {code' ro : Program} {k0 k1 : Nat} [HostOf code' ro]
    (P : PartsF2 code' ro k0 k1) (J : ∀ [XHost], CallArgs → SepProp) (hJ : ∀ a, J a ⊢ JP P.toPartsCE a)
    (htbl2 : ∀ a, RO2 code' ro k0 k1 a ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code' ro k0 k1 a)
    (htrd : RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length))
    (X : ExitsAt) (x : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsF code' ro k0 k1 (InvOfH code' ro k0 k1 J) x R ra t).Region
      ((clFoldC code' ro k0 k1 (InvOfH code' ro k0 k1 J)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hcin, hapart⟩, hacc, hal⟩ := hpre
  obtain ⟨hrP, hrW, hwW, hrR, hwR, hrImg⟩ := hacc
  xrun hk
  · rename_i hge
    obtain ⟨hdi, hsi, -, -, hw8, hr9, hsI, hsP, hsW, -⟩ := hcin
    have hboot8 : (BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat + 2097152 ≤ s.regs.r9.toBitVec.toNat := boot_of_ult _ _ hge
    have hwl : x.wlen < 2 ^ 64 := hr9 ▸ s.regs.r9.toBitVec.isLt
    have hboot : (padOf x.work).toNat + 2097152 ≤ x.wlen := by
      rw [← hw8, ← hr9]; exact hboot8
    have hbootR : (padOf s.regs.r8.toBitVec).toNat + 2097152 ≤ x.wlen := by rw [hw8]; exact hboot
    have hwW8 : WrOK s.regs.r8.toBitVec x.wlen := hw8 ▸ hwW
    have hwF := wr_from s.regs.r8.toBitVec hwW8 (by rw [hw8]; omega)
    have hWofE : Wof x = s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32) := by
      show x.work + padOf x.work = _; rw [← hw8]
    have hWofP : Wof x = s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec := hWofE
    have hWal := wbase_aligned s.regs.r8.toBitVec x.wlen (hw8 ▸ hsW) (by omega)
    have hsW8 : s.regs.r8.toBitVec.toNat + x.wlen ≤ 2 ^ 64 := hw8 ▸ hsW
    have hr56 : RdOK (Wof x) 56 := hWofE ▸ RdOK.of_wr (wr_at hwF 0 56 (by omega) (addr_zero _))
    have hacc' : CallAccFold code' ro k0 k1 x s := ⟨hrP, hrW, hwW, hrR, hwR, hrImg⟩
    have hdupRO : RO2 code' ro k0 k1 x ⊢ RO2 code' ro k0 k1 x ∗ RO2 code' ro k0 k1 x :=
      Lend.dup ((ROPlain.pointsToBytesRO _ _).sepConj (ConLecheX86.Engine.TopHeap.roPlain_textImage _ _ _ _))
    have hcpf : callPreFold code' ro k0 k1 (InvOfH code' ro k0 k1 J) x =
        RO2 code' ro k0 k1 x ∗ (∃∗ w : List (BitVec 8),
          ⌜w.length = x.wlen ∧ InvOfH code' ro k0 k1 J x w⌝ ∗ pointsToBytes x.work w) := by
      unfold callPreFold RO2; ac_rfl
    have hdup : callPreFold code' ro k0 k1 (InvOfH code' ro k0 k1 J) x ⊢
        RO2 code' ro k0 k1 x ∗ callPreFold code' ro k0 k1 (InvOfH code' ro k0 k1 J) x := by
      rw [hcpf]
      exact entails_trans (sepConj_mono_left hdupRO) (Entails.of_eq (sepConj_assoc _ _ _))
    have hbackR : ∀ e : MachineData, e.regs.rsp.toBitVec = P.top x - 8#64 →
        FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ⊢
          FrontOutE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) e := by
      intro e he
      rw [frontOutE_eq, he]
      exact entails_refl _
    have hEC : ExtraCells x (P.top x) (P.B x) ⊢
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1216#64) ↦₆₄ P.top x) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 2144#64) ↦₆₄ P.B x) ∗
        (memRegion (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) 8 ∗
          memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 8#64) 8 ∗
          memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 16#64) 8 ∗
          memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 24#64) 8 ∗
          memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 32#64) 8 ∗
          memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 40#64) 8 ∗
          memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 48#64) 8) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 4088#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 512#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1408#64) ↦₆₄ x.inp) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
        memRegion (P.top x - 8#64) 8 := by
      unfold ExtraCells
      rw [hWofP]
      exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (region56 _)))
    have hJ2 := entails_trans (hJ x) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hEC)))
    have hpre1 := entails_trans hdup (sepConj_mono (htbl2 x)
      (entails_trans (fold_pre (J := J) hacc') (sepConj_mono_left hJ2)))
    have hent : (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ callPreFold code' ro k0 k1 (InvOfH code' ro k0 k1 J) x ∗ R ⊢
        ⌜P.ElOK x⌝ ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 4088#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 512#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1408#64) ↦₆₄ x.inp) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1216#64) ↦₆₄ P.top x) ∗
        (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 2144#64) ↦₆₄ P.B x) ∗
        memRegion (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 8#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 16#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 24#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 32#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 40#64) 8 ∗
        memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 48#64) 8 ∗
        memRegion (P.top x - 8#64) 8 ∗
        FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗
        P.TierIn x ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code' ro k0 k1 x ∗ anyHeap) ∗ R)) := by
      refine entails_trans (sepConj_mono_right (sepConj_mono_left hpre1)) ?_
      xent
    refine wpS_conseq (M' := SepProp.Satisfies _) (fun m hm => Satisfies.mono hent hm) ?_
    refine wpS_pureL (fun hok => ?_)
    xrun hk
    all_goals try noclaim_end
    let wS : Saved := ⟨s.regs.rsp.toBitVec, s.regs.rbx.toBitVec, s.regs.rbp.toBitVec, s.regs.r12.toBitVec,
      s.regs.r13.toBitVec, s.regs.r14.toBitVec, s.regs.r15.toBitVec⟩
    let Y4 : SepProp :=
      (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 4088#64) ↦₆₄ 0#64) ∗
      (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 512#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
      (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗
      (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1408#64) ↦₆₄ x.inp) ∗
      (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
      (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1216#64) ↦₆₄ P.top x) ∗
      (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 2144#64) ↦₆₄ P.B x) ∗
      RO2 code' ro k0 k1 x
    have hwS : wS.Of t := ⟨congrArg (·.toBitVec) hsp, congrArg (·.toBitVec) hsaved.1,
        congrArg (·.toBitVec) hsaved.2.1, congrArg (·.toBitVec) hsaved.2.2.1,
        congrArg (·.toBitVec) hsaved.2.2.2.1, congrArg (·.toBitVec) hsaved.2.2.2.2.1,
        congrArg (·.toBitVec) hsaved.2.2.2.2.2⟩
    have anyTbl : ∀ F : SepProp, ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ (anyHeap ∗ F) ⊢ anyHeap ∗ F :=
      fun F => entails_trans (sepConj_mono_left (entails_anyHeap _)) ConLecheX86.Prove.F9.ClCheckCap.any2
    obtain ⟨hSA, hroom, htal, hw8t⟩ := P.stk x hboot hok hsW hwW
    xcallHe P.ct with (P.ctx x) (frame := F4)
    case F4 => exact P.CtF x ∗ (anyHeap ∗ (ExitCells (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) wS ∗
      ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Y4 ∗ (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ R)))))
    case hmem =>
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right
        (pre_frame (P.ct_pre x _ (by rw [hWofE] <;> rfl) rfl rfl hok hboot hsW))))
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (sepConj_mono_left (hbackR _ (by rfl))))))
      simp only [exitCells_def, wS, Y4]
      xnormt
      xent
    case hd => exact Nat.zero_le _
    case hal => exact htal
    case hdf => exact hdf
    case hargs => exact P.ct_args x _ (by rw [hWofE] <;> rfl) rfl rfl hok hboot hsW
    case hacc =>
      exact P.ct_acc2 x _ (by rw [hWofE] <;> rfl) rfl rfl hok hboot hsW
        (by show WrOK (x.work + padOf x.work) (x.wlen - (padOf x.work).toNat); rw [← hw8]; exact hwF)
    case hstk =>
      have h0 : WrOK (P.top x - 8#64 - 0#64) (0 + 8) := by simpa using hw8t
      exact ⟨RdOK.of_wr h0, h0⟩
    case hend =>
      intro ra' a' s' hends hm'
      have hg := P.ct_ends _ _ _ _ hends
      exact exit_contF X (s' := s') (w := wS) (S := Wof x) (A := P.CtF x ∗ anyHeap)
        (Y := Y4 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) hg
        (by rw [hWofE] <;> rfl) hr56 hrR hwS hkept (by rw [hWofP]; simpa only [sepConj_assoc] using hm')
    case hret =>
      intro s3 hres3
      have hco := P.ct_post2 x _ _ (by rw [hWofE] <;> rfl) rfl rfl hok hboot hsW hres3
      refine wpS_conseq (M' := SepProp.Satisfies _)
        (fun m hm => Satisfies.mono (sepConj_mono_right (sepConj_mono_right
          (entails_trans (pre_frame2 hco) (sepConj_mono_right ConLecheX86.Prove.F9.ClCheckCap.any2)))) hm) ?_
      unfold ConLecheX86.Prove.F9.ClCheckCap.FrontOutT
      refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun q hq => ?_)
      obtain ⟨⟨σf, hfront, htok, hσ⟩, hshape, hlen, hrecs, hlive, hlo, hacD, hob, htl⟩ := hq
      xcallHe (P.fold x) with (⟨Wof x, P.B x, q.d, q.σ0, q.g0, q.ob, q.os, q.rs, P.lo x⟩ :
        ConLecheX86.Prove.F9.Decl.DArgs (P.M x).I) (frame := F3)
      case F3 => exact anyHeap ∗ (ExitCells (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) wS ∗
        ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Y4 ∗ R)))
      case hmem =>
        simp only [ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC]
        rw [ConLecheX86.Prove.F9.ArmX.withTbl_pre]
        simp only [ConLecheX86.Prove.F9.Decl.Cap16Fold.foldFC, ConLecheX86.Prove.F9.Decl.StackCells]
        xnormt
        xent
      case hd => exact Nat.zero_le _
      case hal => exact htal
      case hdf => rfl
      case hargs =>
        exact ⟨by show _ = Wof x; rw [hWofE] <;> rfl, rfl, hshape, hlen, hrecs, hlive, hlo, hroom, htl⟩
      case hacc => exact ⟨⟨hacD, hob, hSA⟩, htrd⟩
      case hstk =>
        have h0 : WrOK (P.top x - 8#64 - 0#64) (0 + 8) := by simpa using hw8t
        exact ⟨RdOK.of_wr h0, h0⟩
      case hend =>
        intro ra' a' s' hends hm'
        have hg : GiveUpAt _ a' s'.noMem := hends
        exact exit_contF X (s' := s') (w := wS) (S := Wof x) (A := anyHeap) (Y := Y4) hg
          (by rw [hWofE] <;> rfl) hr56 hrR hwS hkept (by rw [hWofP]; exact hm')
      case hret =>
        intro s4 hres4
        simp only [ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC, ConLecheX86.Prove.F9.ArmX.withTbl,
          ConLecheX86.Prove.F9.ArmX.withRO, ConLecheX86.Prove.F9.PinsC.TblX,
          ConLecheX86.Prove.F9.Decl.Cap16Fold.foldFC]
        rw [sepConj_assoc]
        refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun p hp => ?_)
        refine wpS_conseq (M' := SepProp.Satisfies (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) ↦₆₄ s.regs.rsp.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 40#64) ↦₆₄ s.regs.r14.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 48#64) ↦₆₄ s.regs.r15.toBitVec) ∗
            ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (anyHeap ∗ R))))
          (fun m hm => Satisfies.mono (entails_trans
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (anyTbl _))))
            (entails_trans keep_tail (exit_cells_open _ wS _))) hm) ?_
        xrun hk
        xend
        refine Or.inl ⟨rfl, ⟨?_, rfl, hsaved, ?_⟩, hkept, show (0#64 : BitVec 64).toNat < 4 by decide,
          fun _ => P.acceptT x σf q.rs q.g0 _ _ hfront htok (by rw [← hσ]; exact hlive) (by rw [← hσ]; exact hp)⟩
        · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
          rw [hsp]
        · apply sysv_ret_mem (by omega)
          rw [memRegion_zero, emp_sepConj, ← hsp]
          refine Satisfies.mono ?_ hm
          exact entails_trans ret_tail (sepConj_mono_left (pointsTo64_memRegion _ _))
  ·
    noclaim_end

/-- **`cl_fold` meets `clFoldC (InvOfH J)`** relative to its callees' contracts and the junction facts (`PartsF2`),
the junction `J` that gives the parts' junction (`hJ`), the table carve without the input (`htbl2`), the table
readable (`htrd`) and the exits' placement (`X`), on the code typed above. -/
theorem fold_meets_code {k : Nat} (hk : XInfixAt codeF k) {code' ro : Program} {k0 k1 : Nat}
    [HostOf code' ro] (P : PartsF2 code' ro k0 k1) (J : ∀ [XHost], CallArgs → SepProp)
    (hJ : ∀ a, J a ⊢ JP P.toPartsCE a)
    (htbl2 : ∀ a, RO2 code' ro k0 k1 a ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code' ro k0 k1 a)
    (htrd : RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length))
    (X : ExitsAt) :
    GoalFold code' ro k0 k1 (InvOfH code' ro k0 k1 J) := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide : 0 ≤ 2 ^ 64) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsF code' ro k0 k1 (InvOfH code' ro k0 k1 J) x R ra t).runs_label
    (fun | .entry => r_fold hk P J hJ htbl2 htrd X x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Walk.Fold

namespace ConLecheX86.F2.Walk.Fold

theorem foldWalkF2 : ConLecheX86.F2.Compose.C.FoldWalkF2 := by
  intro _ _ k hk k0 k1 _ _ P J hJ htbl2 htrd X
  exact fold_meets_code (ConLecheX86.F2.Walk.infixF_of_tail hk) P J hJ htbl2 htrd X

end ConLecheX86.F2.Walk.Fold
