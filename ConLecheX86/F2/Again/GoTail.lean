import ConLecheX86.F2.Walk.Fold
import ConLecheX86.F2.Again.Exits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts bytesOf SliceOk textImage)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Top
open ConLecheX86.Prove.F9.ClCheck (padOf pre_frame pre_frame2 Wof Lof BootOK)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE FrontOutT frontOutE_eq)
open ConLecheX86.F2.Prove.F9.ClCheckCap (PartsCE)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)

namespace ConLecheX86.F2.Again

def drvCall : Program := ⸨prog|
  callq drv_fold⸩

def outTail : Program := ⸨prog|
  movl $0, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

def foldRest : Program := drvCall ++ outTail

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem wpS_call_at {l : String} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ F) (hw : WrOK (s.regs.rsp.toBitVec - 8#64) 8) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (h : ∀ j, XInfixAt rest j → ∀ m, m ⊨ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ F → E (Kraken.Labels.label! l) { callEntry s 0 with dmem := m }) :
    wpS (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) :: rest) Q E s (Satisfies P) := by
  intro m hm k hk
  have hrest : XInfixAt rest (k + 1) := XInfixAt.append_right (a := [_]) hk
  have h0 : m ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0) 0 ∗ F) := by
    rw [memRegion_zero, emp_sepConj]; exact Satisfies.mono hP hm
  have h1 := sysv_ret_mem (d := 0) (by decide) h0
  refine call_step (i := 0) (s := { s with dmem := m }) hk rfl (X86WP.tgt_label (M := fun _ => True) m trivial _) h1 hw ?_
  refine Eventually.done _ (Or.inr ?_)
  rw [Int64.ofBitVec_toBitVec]
  have hc := sysv_call_heap (d := 0) (by decide) (callEntry_call (s := { s with dmem := m }) (ra := Host.addrOf (k + 0 + 1)) (d := 0) h1 hal hdf)
  rw [memRegion_zero, emp_sepConj] at hc
  exact h (k + 1) hrest _ hc

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem absorb {A B C : SepProp} (h : B ⊢ anyHeap ∗ C) : A ∗ B ⊢ anyHeap ∗ C := by
  refine entails_trans (sepConj_mono (entails_anyHeap A) h) ?_
  rw [← sepConj_assoc]
  exact sepConj_mono_left (entails_anyHeap _)

/-- The memory from which a fold starts, the frame left out: the junction's view at the stack's top, the words of the tiers, the return cell below the top, the lent table, and anything. -/
def GoMem {code' ro : Program} {k0 k1 : Nat} (P : PartsF2 code' ro k0 k1) (x : CallArgs) : SepProp :=
  FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ P.TierIn x ∗ memRegion (P.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap

/-- What must be known of the host and of the call. -/
structure GoOK {code' ro : Program} {k0 k1 : Nat} (P : PartsF2 code' ro k0 k1) (x : CallArgs) : Prop where
  boot : BootOK x
  el : P.ElOK x
  slice : SliceOk x.work x.wlen
  area : StackArea (P.lo x) (P.top x - 8#64)
  room : (P.lo x).toNat + (ConLecheX86.Prove.F9.Decl.room + 80) ≤ (P.top x - 8#64).toNat
  al : (P.top x).toNat % 16 = 0
  cell : WrOK (P.top x - 8#64) 8
  acc : ∀ e : MachineData, e.regs.r14.toBitVec = Wof x → e.regs.r15.toBitVec = P.B x → e.regs.rsp.toBitVec = P.top x - 8#64 → P.ctC.acc (P.ctx x) e
  tbl : RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length)
  saves : RdOK (Wof x) 56

/-- The registers at a fold's start. -/
def GoRegs {code' ro : Program} {k0 k1 : Nat} (P : PartsF2 code' ro k0 k1) (x : CallArgs) (s : MachineData) : Prop :=
  s.regs.r14.toBitVec = Wof x ∧ s.regs.r15.toBitVec = P.B x ∧ s.regs.rsp.toBitVec = P.top x ∧ s.df = false

/-- **The end of a fold that has judged every record**: the return to `ra` with the answer 0 and the registers of the entry's caller, and the claim. -/
def GoBack (x : CallArgs) (w : Saved) (ra : BitVec 64) (F : SepProp) (a : Int64) (s : MachineData) : Prop :=
  a = Int64.ofBitVec ra ∧ s.regs.rax.toBitVec = 0#64 ∧ s.regs.rsp.toBitVec = w.ersp + 8#64 ∧ s.regs.rbx.toBitVec = w.rbx ∧ s.regs.rbp.toBitVec = w.rbp ∧ s.regs.r12.toBitVec = w.r12 ∧
    s.regs.r13.toBitVec = w.r13 ∧ s.regs.r14.toBitVec = w.r14 ∧ s.regs.r15.toBitVec = w.r15 ∧ s.df = false ∧ ConLecheX86.Hand.Own.Claim.AccPins x.b x.pb ∧
    s.dmem ⊨ (w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F)

/-- **The end of a fold that gives up**: one of the three exits, the pinned registers as at the start, the frame as it was. -/
def GoUp (x : CallArgs) (B : BitVec 64) (Fr : SepProp) (a : Int64) (s : MachineData) : Prop :=
  ConLecheX86.Prove.Exit.GiveUp a ∧ s.regs.r14.toBitVec = Wof x ∧ s.regs.r15.toBitVec = B ∧ s.df = false ∧ s.dmem ⊨ anyHeap ∗ Fr

/-- Where a fold ends. -/
def GoEnd (x : CallArgs) (B : BitVec 64) (w : Saved) (ra : BitVec 64) (F Fr : SepProp) (st : MachineState) : Prop :=
  GoBack x w ra F st.pc st.data ∨ GoUp x B Fr st.pc st.data

def OutRegs (w : Saved) (ra : BitVec 64) (a : Int64) (s : MachineData) : Prop :=
  a = Int64.ofBitVec ra ∧ s.regs.rax.toBitVec = 0#64 ∧ s.regs.rsp.toBitVec = w.ersp + 8#64 ∧ s.regs.rbx.toBitVec = w.rbx ∧ s.regs.rbp.toBitVec = w.rbp ∧ s.regs.r12.toBitVec = w.r12 ∧
    s.regs.r13.toBitVec = w.r13 ∧ s.regs.r14.toBitVec = w.r14 ∧ s.regs.r15.toBitVec = w.r15 ∧ s.df = false

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
def TailOK (tl : Program) : Prop :=
  ∀ {k : Nat}, XInfixAt tl k → ∀ {w : Saved} {ra : BitVec 64} {F : SepProp} {Q : MachineData → Prop} {T : MachineState → Prop} {s : MachineData}, s.df = false → RdOK s.regs.r14.toBitVec 56 → RdOK w.ersp 8 →
    (∀ a s', OutRegs w ra a s' → s'.dmem ⊨ (w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F) → T ⟨s', a⟩) →
    wpS tl Q (fun a s' => Runs a s' T) s (Satisfies (ExitCells s.regs.r14.toBitVec w ∗ ((w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F))))

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem outTail_ok : TailOK outTail := by
  intro k hk w ra F Q T s hdf hrs hrR hT
  unfold ExitCells outTail
  unfold outTail at hk
  xrun hk
  intro m hm
  refine Runs.done (hT _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf⟩ (Satisfies.mono ?_ hm))
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = (w.ersp ↦₆₄ ra) ∗ (((s.regs.r14.toBitVec ↦₆₄ w.ersp) ∗ ((s.regs.r14.toBitVec + 8#64) ↦₆₄ w.rbx) ∗
    ((s.regs.r14.toBitVec + 16#64) ↦₆₄ w.rbp) ∗ ((s.regs.r14.toBitVec + 24#64) ↦₆₄ w.r12) ∗ ((s.regs.r14.toBitVec + 32#64) ↦₆₄ w.r13) ∗
    ((s.regs.r14.toBitVec + 40#64) ↦₆₄ w.r14) ∗ ((s.regs.r14.toBitVec + 48#64) ↦₆₄ w.r15) ∗ anyHeap) ∗ F))) ?_
  exact sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))

/-- The memory behind the first routine's return; `e` is the state at its entry. -/
def Tiered {code' ro : Program} {k0 k1 : Nat} (P : PartsF2 code' ro k0 k1) (x : CallArgs) (e : MachineData) (Fr : SepProp) : SepProp :=
  memRegion (P.top x - 8#64) 8 ∗ (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ (FrontOutT (P.M x).I (P.tier x) (P.TierOk x) (P.L x).LiveF
    (fun σ g => ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldStart (P.M x).I (P.L x) (Wof x) (P.B x) σ g) x.b x.pb (Wof x) (P.B x) (P.lo x) e ∗ (anyHeap ∗ Fr)))

set_option maxHeartbeats 4000000 in
/-- **The walk behind the first routine**: `drv_fold` and the return. -/
theorem rest_walk {code' ro : Program} {k0 k1 : Nat} [HostOf code' ro] {tl : Program} (hTl : TailOK tl) {k : Nat} (hk : XInfixAt (drvCall ++ tl) k) (P : PartsF2 code' ro k0 k1) {x : CallArgs} (H : GoOK P x) {w : Saved} {ra : BitVec 64} {Fr F : SepProp}
    (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8) {Q : MachineData → Prop} {T : MachineState → Prop} {s e : MachineData} (hs : GoRegs P x s)
    (he : e.regs.rsp.toBitVec = P.top x - 8#64) (hb : ∀ a s', GoBack x w ra F a s' → T ⟨s', a⟩) (hu : ∀ a s', GoUp x (P.B x) Fr a s' → T ⟨s', a⟩) :
    wpS (drvCall ++ tl) Q (fun a s' => Runs a s' T) s (Satisfies (Tiered P x e Fr)) := by
  obtain ⟨g14, g15, gsp, gdf⟩ := hs
  have hkt : XInfixAt tl (k + 1) := XInfixAt.append_right (a := drvCall) hk
  unfold Tiered ConLecheX86.Prove.F9.ClCheckCap.FrontOutT drvCall
  simp only [List.cons_append, List.nil_append]
  refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun q hq => ?_)
  obtain ⟨⟨σf, hfront, htok, hσ⟩, hshape, hlen, hrecs, hlive, hlo, hacD, hob, htl⟩ := hq
  xcallHe (P.fold x) with (⟨Wof x, P.B x, q.d, q.σ0, q.g0, q.ob, q.os, q.rs, P.lo x⟩ : ConLecheX86.Prove.F9.Decl.DArgs (P.M x).I) (frame := F3)
  case F3 => exact anyHeap ∗ Fr
  case hd => exact Nat.zero_le _
  case hmem =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - 0#64) 0 ∗ (_ ∗ _)
    rw [gsp, memRegion_zero, emp_sepConj]
    refine sepConj_mono_right ?_
    simp only [ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC]
    rw [ConLecheX86.Prove.F9.ArmX.withTbl_pre]
    simp only [ConLecheX86.Prove.F9.Decl.Cap16Fold.foldFC, ConLecheX86.Prove.F9.Decl.StackCells, he]
    rw [← gsp]
    xnormt
    xent
  case hal => rw [gsp]; exact H.al
  case hdf => exact gdf
  case hargs => exact ⟨g14, g15, hshape, hlen, hrecs, hlive, hlo, by show _ ≤ (s.regs.rsp.toBitVec - 8#64).toNat; rw [gsp]; exact H.room, htl⟩
  case hacc => exact ⟨⟨hacD, hob, by show StackArea _ (s.regs.rsp.toBitVec - 8#64); rw [gsp]; exact H.area⟩, H.tbl⟩
  case hstk =>
    have h0 : WrOK (s.regs.rsp.toBitVec - 8#64 - 0#64) (0 + 8) := by rw [gsp]; simpa using H.cell
    exact ⟨RdOK.of_wr h0, h0⟩
  case hend =>
    intro ra' a' s' hends hm'
    have hg : GiveUpAt _ a' s'.noMem := hends
    refine Runs.done (hu a' s' ⟨hg.1, ?_, ?_, hg.2.2.2.1, ?_⟩)
    · rw [show s'.regs.r14 = s.regs.r14 from hg.2.1]; exact g14
    · rw [show s'.regs.r15 = s.regs.r15 from hg.2.2.1]; exact g15
    · refine Satisfies.mono ?_ hm'
      refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
      exact sepConj_mono_left (entails_anyHeap _)
  case hret =>
    intro s4 hres4
    simp only [ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC, ConLecheX86.Prove.F9.ArmX.withTbl,
      ConLecheX86.Prove.F9.ArmX.withRO, ConLecheX86.Prove.F9.PinsC.TblX,
      ConLecheX86.Prove.F9.Decl.Cap16Fold.foldFC]
    rw [sepConj_assoc]
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun p hp => ?_)
    have k14 : (afterCall s s4).regs.r14.toBitVec = Wof x := g14
    refine wpS_conseq (M' := Satisfies (ExitCells (afterCall s s4).regs.r14.toBitVec w ∗ ((w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F)))) (fun m hm => Satisfies.mono ?_ hm) ?_
    · rw [k14]
      refine entails_trans (?_ : _ ⊢ anyHeap ∗ Fr) (entails_trans (sepConj_mono_right hFr) (Entails.of_eq (by ac_rfl)))
      repeat first | exact entails_refl _ | refine absorb ?_
    have hrs : RdOK (afterCall s s4).regs.r14.toBitVec 56 := by rw [k14]; exact H.saves
    refine hTl hkt rfl hrs hrR fun a s' ho hm => hb a s' ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2,
      P.acceptT x σf q.rs q.g0 _ _ hfront htok (by rw [← hσ]; exact hlive) (by rw [← hσ]; exact hp), hm⟩

/-- The memory at the first routine's entry: `GoMem` with the return address on the stack. -/
def GoMemAt {code' ro : Program} {k0 k1 : Nat} (P : PartsF2 code' ro k0 k1) (x : CallArgs) (rb : BitVec 64) : SepProp :=
  FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ P.TierIn x ∗ ((P.top x - 8#64) ↦₆₄ rb) ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap

/-- The registers at the first routine's entry. -/
def GoRegsAt {code' ro : Program} {k0 k1 : Nat} (P : PartsF2 code' ro k0 k1) (x : CallArgs) (s : MachineData) : Prop :=
  s.regs.r14.toBitVec = Wof x ∧ s.regs.r15.toBitVec = P.B x ∧ s.regs.rsp.toBitVec = P.top x - 8#64 ∧ s.df = false

/-- **A fold, from the entry of its first routine**, whose return address is the place of what stands behind it. -/
theorem fold_runs {code' ro : Program} {k0 k1 : Nat} [HostOf code' ro] {tl : Program} (hTl : TailOK tl) {k : Nat} (hk : XInfixAt (drvCall ++ tl) k) (P : PartsF2 code' ro k0 k1) {x : CallArgs} (H : GoOK P x) {w : Saved} {ra : BitVec 64} {Fr F : SepProp}
    (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8) {s : MachineData} (hs : GoRegsAt P x s) (hm : s.dmem ⊨ GoMemAt P x (Host.addrOf k).toBitVec ∗ Fr) :
    Runs (Kraken.Labels.label! ConLecheX86.F2.Flush.Tiers.tiersLab) s (GoEnd x (P.B x) w ra F Fr) := by
  obtain ⟨h14, h15, hsp, hdf⟩ := hs
  have hbackR : FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ⊢ FrontOutE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) s.noMem := by
    rw [frontOutE_eq, show s.noMem.regs.rsp.toBitVec = P.top x - 8#64 from hsp]
    exact entails_refl _
  have hpre := entails_trans (sepConj_mono_left hbackR) (P.ct_pre x s.noMem h14 h15 hsp H.el H.boot H.slice)
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 8 := by
    have h16 := H.al
    rw [hsp]
    have := (P.top x).isLt
    rw [BitVec.toNat_sub, show (8#64 : BitVec 64).toNat = 8 from rfl]; lia
  have h0 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) (0 + 8) := by rw [hsp]; simpa using H.cell
  refine Contract.Meets.use P.ct (x := P.ctx x) (R := P.CtF x ∗ (anyHeap ∗ (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ Fr))) (ra := Host.addrOf k) ⟨hal, hdf, ?_⟩
    (P.ct_args x s.noMem h14 h15 hsp H.el H.boot H.slice) (H.acc s.noMem h14 h15 hsp) ⟨RdOK.of_wr h0, h0⟩ ?_
  · refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (n := 0) (by decide) h) (sat_split_retCell ?_)
    refine Satisfies.mono ?_ hm
    rw [memRegion_zero, emp_sepConj, hsp]
    unfold GoMemAt
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((P.top x - 8#64) ↦₆₄ (Host.addrOf k).toBitVec) ∗ ((FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ P.TierIn x) ∗
      (anyHeap ∗ (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ Fr))))) ?_
    refine sepConj_mono_right (entails_trans (sepConj_mono_left hpre) (Entails.of_eq ?_))
    ac_rfl
  · rintro ⟨s', pc⟩ (⟨hpc, ⟨rsp', df', ⟨-, -, -, -, r14', r15'⟩, hm'⟩, -, hres⟩ | ⟨hends, hm'⟩)
    · dsimp only at hpc rsp' df' r14' r15' hm' hres
      subst hpc
      have hgo : GoRegs P x s' := ⟨by rw [r14']; exact h14, by rw [r15']; exact h15, by rw [rsp', hsp]; exact BitVec.sub_add_cancel _ _, df'⟩
      have hco := P.ct_post2 x s.noMem s'.noMem h14 h15 hsp H.el H.boot H.slice hres
      have hm2 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_join_owned (n := 0) (by decide) h) hm')
      have hm3 : s'.dmem ⊨ Tiered P x s.noMem Fr := by
        refine Satisfies.mono ?_ hm2
        rw [memRegion_zero, emp_sepConj, hsp]
        unfold Tiered
        refine sepConj_mono_right ?_
        refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (entails_trans (sepConj_mono_left hco) ?_)
        refine entails_trans (Entails.of_eq (by ac_rfl : _ = ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ (FrontOutT (P.M x).I (P.tier x) (P.TierOk x) (P.L x).LiveF
          (fun σ g => ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldStart (P.M x).I (P.L x) (Wof x) (P.B x) σ g) x.b x.pb (Wof x) (P.B x) (P.lo x) s.noMem ∗ ((anyHeap ∗ anyHeap) ∗ Fr)))) ?_
        exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _)))
      exact runs_of_wpS_cont hk (s := s') hm3 (rest_walk hTl hk P H hFr hrR hgo hsp (fun a s2 h => Or.inl h) (fun a s2 h => Or.inr h))
    · have hg := P.ct_ends _ _ _ _ hends
      dsimp only at hg hm'
      refine Eventually.done _ (Or.inr ⟨hg.1, ?_, ?_, hg.2.2.2.1, ?_⟩)
      · rw [show s'.regs.r14 = s.regs.r14 from hg.2.1]; exact h14
      · rw [show s'.regs.r15 = s.regs.r15 from hg.2.2.1]; exact h15
      · refine Satisfies.mono ?_ hm'
        refine entails_trans (Entails.of_eq (by ac_rfl : _ = (anyHeap ∗ P.CtF x ∗ anyHeap ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ Fr)) ?_
        exact sepConj_mono_left (entails_anyHeap _)

end ConLecheX86.F2.Again
