import ConLecheX86.F2.Again.Exits
import ConLecheX86.F2.Again.RestartC
import X86WP.Mech.CallRoom

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Again

def againHead : Program := ⸨prog|
cl_again:
  movq $0, 57741312(%r14)
  cmpq $0, 64(%r14)
  jl cl_leave
  cmpq 56(%r14), %rsp
  jb cl_leave
  movq 57738432(%r14), %rsp
  jmp cl_again_more⸩

def againGo : Program := ⸨prog|
cl_again__go:
  callq cap_tiers_2
  callq drv_fold
  movl $0, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

def codeAgain : Program := againHead ++ againGo

def moreCall : Program := ⸨prog|
cl_again_more:
  callq cap_restart⸩

def moreWide : Program := ⸨prog|
cl_again_more__wide:
  cmpq $50331648, 224(%r14)
  jne cl_again__go
  cmpq $50331648, 288(%r14)
  jne cl_again__go
  cmpq $50331648, 352(%r14)
  jne cl_again__go
  addq $14680064, 216(%r14)
  addq $14680064, 224(%r14)
  addq $14680064, 280(%r14)
  addq $14680064, 288(%r14)
  addq $14680064, 352(%r14)
  addq $14680064, 2072(%r14)
  addq $14680064, 2080(%r14)
  jmp cl_again__go⸩

def codeMore : Program := moreCall ++ moreWide

/-- The saved registers are the first seven words of the block. -/
theorem exitCells_of_words {S : BitVec 64} {vs : List (BitVec 64)} (hl : vs.length = 512) (w : Saved)
    (h0 : vs.getD 0 0#64 = w.ersp) (h1 : vs.getD 1 0#64 = w.rbx) (h2 : vs.getD 2 0#64 = w.rbp) (h3 : vs.getD 3 0#64 = w.r12) (h4 : vs.getD 4 0#64 = w.r13)
    (h5 : vs.getD 5 0#64 = w.r14) (h6 : vs.getD 6 0#64 = w.r15) : (S ↦₆₄* vs) ⊢ ExitCells S w ∗ anyHeap := by
  match vs, hl with
  | a :: b :: c :: d :: e :: f :: g :: l, _ =>
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5 h6
    subst h0 h1 h2 h3 h4 h5 h6
    unfold ExitCells
    simp only [pointsToWords64_cons]
    rw [show S + 8#64 + 8#64 = S + 16#64 by rw [BitVec.add_assoc]; rfl, show S + 16#64 + 8#64 = S + 24#64 by rw [BitVec.add_assoc]; rfl,
      show S + 24#64 + 8#64 = S + 32#64 by rw [BitVec.add_assoc]; rfl, show S + 32#64 + 8#64 = S + 40#64 by rw [BitVec.add_assoc]; rfl,
      show S + 40#64 + 8#64 = S + 48#64 by rw [BitVec.add_assoc]; rfl]
    simp only [sepConj_assoc]
    exact sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right (entails_anyHeap _)

/-- What the memory holds at `cl_again`. -/
structure HeadArgs extends RsArgs where
  /-- the block's words at the give-up -/
  vs : List (BitVec 64)
  /-- the flag -/
  v : BitVec 64
  /-- the registers of the entry's caller -/
  w : Saved
  /-- the stack's top -/
  top : BitVec 64

variable [XHost]

/-- The memory at `cl_again`, the frame left out. -/
def HeadArgs.mem (x : HeadArgs) : SepProp :=
  (x.S ↦₆₄* x.vs) ∗ ((x.S + 57737216#64) ↦₆₄* x.ws) ∗ Flag x.S x.v ∗ memRegion (x.top - 40#64) 40 ∗ (anyAreas x.S restartAreas ∗ memRegion x.ib x.n ∗
    StoreArrays x.B x.img ∗ (x.g.base ↦₆₄* x.g.slots))

/-- What must be known at `cl_again`: the arguments and accesses of `cap_restart`, the saved registers in the block, the stack. -/
structure HeadArgs.OK (x : HeadArgs) (t : MachineData) : Prop where
  args : capRestartC.args x.toRsArgs t
  acc : capRestartC.acc x.toRsArgs t
  len : x.vs.length = 512
  s0 : x.vs.getD 0 0#64 = x.w.ersp
  s1 : x.vs.getD 1 0#64 = x.w.rbx
  s2 : x.vs.getD 2 0#64 = x.w.rbp
  s3 : x.vs.getD 3 0#64 = x.w.r12
  s4 : x.vs.getD 4 0#64 = x.w.r13
  s5 : x.vs.getD 5 0#64 = x.w.r14
  s6 : x.vs.getD 6 0#64 = x.w.r15
  top : x.ws.getD 152 0#64 = x.top
  al : x.top.toNat % 16 = 0
  lo : 40 ≤ x.top.toNat
  stk : WrOK (x.top - 40#64) 40
  flag : WrOK (x.S + 57741312#64) 8
  back : RdOK x.w.ersp 8
  df : t.df = false

def AtGo (x : HeadArgs) (F : SepProp) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "cl_again_more__wide" ∧ st.data.regs.r14.toBitVec = x.S ∧ st.data.regs.r15.toBitVec = x.B ∧ st.data.regs.rsp.toBitVec = x.top ∧ st.data.df = false ∧
    st.data.dmem ⊨ capRestartC.post x.toRsArgs st.data st.data ∗ (Flag x.S 0#64 ∗ (memRegion (x.top - 40#64) 40 ∗ F))

inductive HCut | again | go

def hcuts (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : Cuts HCut where
  lab | .again => "cl_again" | .go => "cl_again_more__wide"
  pre
    | .again => fun s => x.OK s
    | .go => fun s => s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.rsp.toBitVec = x.top ∧ s.df = false
  mem
    | .again => fun _ m => m ⊨ x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ F)
    | .go => fun s m => m ⊨ capRestartC.post x.toRsArgs s s ∗ (Flag x.S 0#64 ∗ (memRegion (x.top - 40#64) 40 ∗ ((x.w.ersp ↦₆₄ ra) ∗ F)))
  meas
    | .again => fun _ => 1
    | .go => fun _ => 0

/-- Where the runs from `cl_again` end. -/
def HeadEnd (x : HeadArgs) (F : SepProp) (ra : BitVec 64) (st : MachineState) : Prop :=
  (∃ s, ExitPost 3#64 x.S x.w ra (anyHeap ∗ F) s st ∧ s.df = false) ∨ AtGo x ((x.w.ersp ↦₆₄ ra) ∗ F) st

theorem hr_go (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : (hcuts x F ra).Region (HeadEnd x F ra) .go := by
  intro s hp m hm
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact Runs.done (Or.inl (Or.inr ⟨rfl, h1, h2, h3, h4, hm⟩))

set_option maxHeartbeats 1000000 in
theorem hr_again {k km kl : Nat} (hk : XInfixAt codeAgain k) (hkm : XInfixAt codeMore km) (hl : XInfixAt leaveCode kl) (hr : capRestartC.Meets 32 (Kraken.Labels.label! "cap_restart"))
    (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : (hcuts x F ra).Region (HeadEnd x F ra) .again := by
  xenter hk
  have H := hpre
  have h14 : s.regs.r14.toBitVec = x.S := H.args.1
  have hlen := H.len
  have hlw : x.ws.length = 512 := H.args.2.2.1
  have rS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr H.acc.1
  have rC : RdOK (s.regs.r14.toBitVec + 57738432#64) 8 := by
    rw [h14, show x.S + 57738432#64 = x.S + 57737216#64 + 1216#64 by rw [BitVec.add_assoc]; rfl]; exact H.acc.2.1.sub 1216 8 (by decide)
  have wF : WrOK (s.regs.r14.toBitVec + 57741312#64) 8 := by rw [h14]; exact H.flag
  have oT : (s.regs.r14.toBitVec + 57738432#64 - (s.regs.r14.toBitVec + 57737216#64)).toNat = 1216 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbT : 1216 / 8 < x.ws.length := by lia
  unfold HeadArgs.mem Flag
  rw [← h14]
  generalize hC : s.regs.r14.toBitVec + 57737216#64 = C at oT ⊢
  have leave : ∀ (s' : MachineData) (m : DataMem), s'.regs.r14 = s.regs.r14 → s'.df = false → s'.dmem = m →
      m ⊨ (s.regs.r14.toBitVec ↦₆₄* x.vs) ∗ ((x.w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F)) →
      Runs (Kraken.Labels.label! "cl_leave") s' ((hcuts x F ra).Tgt (HeadEnd x F ra) 1) := by
    intro s' m e14 hdf hm' h
    subst hm'
    have hx : s'.dmem ⊨ ExitCells s.regs.r14.toBitVec x.w ∗ (x.w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F) := by
      refine Satisfies.mono ?_ h
      refine entails_trans (sepConj_mono_left (exitCells_of_words hlen x.w H.s0 H.s1 H.s2 H.s3 H.s4 H.s5 H.s6)) ?_
      refine entails_trans (Entails.of_eq (by ac_rfl : _ = ExitCells s.regs.r14.toBitVec x.w ∗ (x.w.ersp ↦₆₄ ra) ∗ ((anyHeap ∗ anyHeap) ∗ F))) ?_
      exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _)))
    refine (leave_runs (s := s') (s0 := s') hl (by rw [e14]) rfl (by exact rS.sub 0 56 (by decide) |> fun h => by simpa using h) H.back hx).mono fun st hp => Or.inl (Or.inl ⟨s', ?_, hdf⟩)
    rw [← h14]; exact hp
  xrun hk
  ·
    intro m hm
    refine leave _ m rfl H.df rfl (Satisfies.mono ?_ hm)
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = (s.regs.r14.toBitVec ↦₆₄* x.vs) ∗ (x.w.ersp ↦₆₄ ra) ∗ (((s.regs.r14.toBitVec + 57741312#64) ↦₆₄ 0#64) ∗ ((C ↦₆₄* x.ws) ∗
      memRegion (x.top - 40#64) 40 ∗ (anyAreas s.regs.r14.toBitVec restartAreas ∗ memRegion x.ib x.n ∗ StoreArrays x.B x.img ∗ (x.g.base ↦₆₄* x.g.slots)))) ∗ F)) ?_
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _)))
  ·
    intro m hm
    refine leave _ m rfl H.df rfl (Satisfies.mono ?_ hm)
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = (s.regs.r14.toBitVec ↦₆₄* x.vs) ∗ (x.w.ersp ↦₆₄ ra) ∗ (((s.regs.r14.toBitVec + 57741312#64) ↦₆₄ 0#64) ∗ ((C ↦₆₄* x.ws) ∗
      memRegion (x.top - 40#64) 40 ∗ (anyAreas s.regs.r14.toBitVec restartAreas ∗ memRegion x.ib x.n ∗ StoreArrays x.B x.img ∗ (x.g.base ↦₆₄* x.g.slots)))) ∗ F)) ?_
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _)))
  · have htop : x.ws.getD ((s.regs.r14.toBitVec + 57738432#64 - C).toNat / 8) 0#64 = x.top := by rw [oT]; exact H.top
    rw [htop]
    xrun hkm
    xcallRe hr with x.toRsArgs
    case room => exact 40
    case frame => exact ((s.regs.r14.toBitVec + 57741312#64) ↦₆₄ 0#64) ∗ ((x.w.ersp ↦₆₄ ra) ∗ F)
    case hroom => decide
    case hD => decide
    case hmem =>
      show _ ⊢ memRegion (x.top - 40#64) 40 ∗ (((∃∗ vs : List (BitVec 64), ⌜vs.length = 512⌝ ∗ (x.S ↦₆₄* vs)) ∗ ((x.S + 57737216#64) ↦₆₄* x.ws) ∗ anyAreas x.S restartAreas ∗
        memRegion x.ib x.n ∗ StoreArrays x.B x.img ∗ (x.g.base ↦₆₄* x.g.slots)) ∗ _)
      rw [← h14, hC]
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (entails_trans (pure_intro hlen) (sepExists_intro (P := fun vs : List (BitVec 64) =>
        ⌜vs.length = 512⌝ ∗ (s.regs.r14.toBitVec ↦₆₄* vs)) x.vs)))))
      exact Entails.of_eq (by ac_rfl)
    case hal => exact H.al
    case hdf => exact H.df
    case hargs => exact ⟨h14, H.args.2.1, H.args.2.2⟩
    case hacc => exact H.acc
    case hstk =>
      have h0 : WrOK (x.top - 8#64 - BitVec.ofNat 64 32) (32 + 8) := by
        rw [show x.top - 8#64 - BitVec.ofNat 64 32 = x.top - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact H.stk
      exact ⟨RdOK.of_wr h0, h0⟩
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' _
      xrun hkm
      xcut .go
      · exact ⟨h14, H.args.2.1, rfl, rfl⟩
      · unfold Flag
        rw [← h14]
        refine Satisfies.mono ?_ hm
        exact Entails.of_eq (by ac_rfl)

/-- **From `cl_again` every run leaves with the answer 3, or stands at the start of the second fold.** -/
theorem again_runs {k km kl : Nat} (hk : XInfixAt codeAgain k) (hkm : XInfixAt codeMore km) (hl : XInfixAt leaveCode kl) (hr : capRestartC.Meets 32 (Kraken.Labels.label! "cap_restart"))
    {x : HeadArgs} {F : SepProp} {ra : BitVec 64} {s : MachineData} (h : x.OK s) (hm : s.dmem ⊨ x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ F)) :
    Runs (Kraken.Labels.label! "cl_again") s (HeadEnd x F ra) :=
  (hcuts x F ra).runs_label (fun | .again => hr_again hk hkm hl hr x F ra | .go => hr_go x F ra) .again rfl h hm

end ConLecheX86.F2.Again
