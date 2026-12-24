import ConLecheX86.F2.Again.Exits
import ConLecheX86.F2.Again.RestartC
import ConLecheX86.F2.Again.GoTail
import ConLecheX86.F2.Prove.Walk.ClFirstCode
import ConLecheX86.Pilot.WordArrays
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
  jmp cl_first⸩

def againGap : Program := ⸨prog|
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq⸩

def againTail : Program := ⸨prog|
cl_again__out:
  movl $0, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

def againGo : Program := ⸨prog|
cl_again__go:
  callq cap_tiers_2
  callq drv_fold
cl_again__out:
  movl $0, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

theorem againGo_eq : againGo = ⸨prog|
cl_again__go:
  callq cap_tiers_2⸩ ++ (drvCall ++ againTail) := rfl

def codeAgain : Program := againHead ++ againGap ++ againGo

def wasTail : Program := ⸨prog|
  jmp cl_again__out⸩

def wasCall : Program := ⸨prog|
  callq cap_tiers⸩ ++ (drvCall ++ wasTail)

def restWide : Program := ⸨prog|
  testl $4, %eax
  jne cl_again_more__wide⸩ ++ wasCall

def restWas : Program := ⸨prog|
  testl $2, %eax
  je cl_first__no2
  movq $1, 96(%r14)
  movq $0, 3976(%r14)
cl_first__no2:⸩ ++ restWide

def firstRest : Program := ⸨prog|
  movq 57741312(%r14), %rax
  testl $8, %eax
  je cl_first__no8
  subq $1, 96(%r14)
cl_first__no8:⸩ ++ restWas

open ConLecheX86.F2.Prove.Walk.ClFirstCode (code_cl_first)

def unused (v : BitVec 64) (b : Nat) : Nat := if v.getLsbD b = true then 0 else 1

def left (v : BitVec 64) : Nat := unused v 1 + unused v 2 + unused v 3

theorem left_or {v : BitVec 64} {m : BitVec 32} {b : Nat} (hb : b = 1 ∨ b = 2 ∨ b = 3) (hm : m = 1#32 <<< b) (h : BitVec.setWidth 32 v &&& m = 0#32) :
    left (BitVec.setWidth 64 (BitVec.setWidth 32 v ||| m)) < left v := by
  subst hm
  have e : ∀ i, i < 32 → (BitVec.setWidth 64 (BitVec.setWidth 32 v ||| 1#32 <<< b)).getLsbD i = (v.getLsbD i || (1#32 <<< b).getLsbD i) := by
    intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
    simp [hi, show i < 64 by omega]
  have hv := congrArg (fun w => w.getLsbD b) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth] at hv
  unfold left unused
  rw [e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  rcases hb with rfl | rfl | rfl <;> simp at hv <;> simp [hv] <;> omega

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

def AtGo (x : HeadArgs) (v' : BitVec 64) (F : SepProp) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "cl_again_more__wide" ∧ st.data.regs.r14.toBitVec = x.S ∧ st.data.regs.r15.toBitVec = x.B ∧ st.data.regs.rsp.toBitVec = x.top ∧ st.data.df = false ∧
    st.data.dmem ⊨ capRestartC.post x.toRsArgs st.data st.data ∗ (Flag x.S v' ∗ (memRegion (x.top - 40#64) 40 ∗ F))

theorem HeadArgs.OK.to {x : HeadArgs} {t s : MachineData} (h : x.OK t) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) : x.OK s :=
  ⟨⟨by rw [h14]; exact h.args.1, by rw [h15]; exact h.args.2.1, h.args.2.2⟩, h.acc, h.len, h.s0, h.s1, h.s2, h.s3, h.s4, h.s5, h.s6, h.top, h.al, h.lo, h.stk, h.flag, h.back, hdf⟩

def Next (v v' : BitVec 64) : Prop := left v' < left v

inductive HCut | again | first | old | spent | walks | stack | block | start (v' : BitVec 64)

def hcuts (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : Cuts HCut where
  lab | .again => "cl_again" | .first => "cl_first" | .old => "cl_first__old" | .spent => "cl_first__spent" | .walks => "cl_first__walks" | .stack => "cl_first__stack" | .block => "cl_first__block" | .start _ => "cl_first__start"
  pre
    | .again => fun s => x.OK s ∧ x.v ≠ 0#64
    | .first => fun s => x.OK s ∧ x.v ≠ 0#64
    | .old => fun s => x.OK s ∧ s.regs.rax.toBitVec = x.v
    | .spent | .walks | .stack => fun s => x.OK s ∧ BitVec.setWidth 32 x.v &&& 2#32 = 0#32 ∧ s.regs.rax.toBitVec = x.v
    | .block => fun s => x.OK s ∧ BitVec.setWidth 32 x.v &&& 8#32 = 0#32 ∧ s.regs.rax.toBitVec = x.v
    | .start v' => fun s => x.OK s ∧ Next x.v v' ∧ s.regs.rax.toBitVec = v'
  mem _ := fun _ m => m ⊨ x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ F)
  meas
    | .again => fun _ => 5
    | .first => fun _ => 4
    | .spent | .stack => fun _ => 3
    | .old | .walks | .block => fun _ => 1
    | .start _ => fun _ => 0

def HeadEnd (x : HeadArgs) (F : SepProp) (ra : BitVec 64) (st : MachineState) : Prop :=
  (∃ s, ExitPost 3#64 x.S x.w ra (anyHeap ∗ F) s st ∧ s.df = false) ∨
    ∃ (v' : BitVec 64) (k : Nat), Next x.v v' ∧ XInfixAt firstRest k ∧ st.pc = Host.addrOf k ∧ st.data.regs.r14.toBitVec = x.S ∧ st.data.regs.r15.toBitVec = x.B ∧ st.data.regs.rsp.toBitVec = x.top ∧
      st.data.df = false ∧ st.data.dmem ⊨ capRestartC.post x.toRsArgs st.data st.data ∗ (Flag x.S v' ∗ (memRegion (x.top - 40#64) 40 ∗ ((x.w.ersp ↦₆₄ ra) ∗ F)))

theorem wpS_stop {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : ∀ k, XInfixAt p k → ∀ m, M m → E (Host.addrOf k) { s with dmem := m }) : wpS p Q E s M :=
  fun m hm k hk => Eventually.done _ (Or.inr (h k hk m hm))

theorem head_leave {kl : Nat} (hl : XInfixAt leaveCode kl) {x : HeadArgs} {F : SepProp} {ra : BitVec 64} {n : Nat} {s : MachineData} (H : x.OK s) (hm : s.dmem ⊨ x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ F)) :
    Runs (Kraken.Labels.label! "cl_leave") s ((hcuts x F ra).Tgt (HeadEnd x F ra) n) := by
  have hx : s.dmem ⊨ ExitCells x.S x.w ∗ (x.w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F) := by
    unfold HeadArgs.mem at hm
    refine Satisfies.mono ?_ hm
    refine entails_trans (sepConj_mono_left (sepConj_mono_left (exitCells_of_words H.len x.w H.s0 H.s1 H.s2 H.s3 H.s4 H.s5 H.s6))) ?_
    refine entails_trans (sepConj_mono_left (sepConj_mono_right (entails_anyHeap _))) ?_
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = ExitCells x.S x.w ∗ (x.w.ersp ↦₆₄ ra) ∗ ((anyHeap ∗ anyHeap) ∗ F))) ?_
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _)))
  exact (leave_runs (s := s) (s0 := s) hl H.args.1 rfl (by have h := (RdOK.of_wr H.acc.1).sub 0 56 (by decide); simpa using h) H.back hx).mono fun st hp => Or.inl (Or.inl ⟨s, hp, H.df⟩)

theorem hr_enter {k : Nat} (hk : XInfixAt codeAgain k) (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : (hcuts x F ra).Region (HeadEnd x F ra) .again := by
  xenter hk
  obtain ⟨H, hv⟩ := hpre
  xrun hk
  xcut .first
  · exact ⟨H.to rfl rfl H.df, hv⟩
  · exact hm

omit [XHost] in
theorem word_halves (S : BitVec 64) (vs : List (BitVec 64)) (n : Nat) (hn : n < vs.length) :
    ∃ a b : BitVec 32, (S ↦₆₄* vs) = (S ↦₆₄* vs.take n) ∗ (((S + BitVec.ofNat 64 (8 * n)) ↦₃₂ a) ∗ ((S + BitVec.ofNat 64 (8 * n + 4)) ↦₃₂ b) ∗ ((S + BitVec.ofNat 64 (8 * n + 8)) ↦₆₄* vs.drop (n + 1))) := by
  refine ⟨(vs.getD n 0#64).extractLsb' 0 32, (vs.getD n 0#64).extractLsb' 32 32, ?_⟩
  have e : vs = vs.take n ++ (vs.getD n 0#64 :: vs.drop (n + 1)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some, ← List.drop_eq_getElem_cons hn, List.take_append_drop]
  have h2 := ConLecheX86.WordArrays.pointsToWords64_append S (vs.take n) (vs.getD n 0#64 :: vs.drop (n + 1))
  rw [← e] at h2
  rw [h2, pointsToWords64_cons, List.length_take, Nat.min_eq_left (Nat.le_of_lt hn), pointsTo64_halves, sepConj_assoc,
    show S + BitVec.ofNat 64 (8 * n) + 8#64 = S + BitVec.ofNat 64 (8 * n + 8) by rw [BitVec.add_assoc, BitVec.ofNat_add], show S + BitVec.ofNat 64 (8 * n) + 4#64 = S + BitVec.ofNat 64 (8 * n + 4) by rw [BitVec.add_assoc, BitVec.ofNat_add]]

def BlockIn (S : BitVec 64) (vs : List (BitVec 64)) (a b c d : BitVec 32) (D : BitVec 64) : SepProp :=
  (S ↦₆₄* vs.take 487) ∗ (((S + 3896#64) ↦₃₂ a) ∗ ((S + 3900#64) ↦₃₂ b) ∗ ((S + 3904#64) ↦₃₂ c) ∗ ((S + 3908#64) ↦₃₂ d) ∗ (D ↦₆₄* vs.drop 489))

omit [XHost] in
theorem block_in (S : BitVec 64) {vs : List (BitVec 64)} (h : vs.length = 512) : ∃ a b c d : BitVec 32, (S ↦₆₄* vs) = BlockIn S vs a b c d (S + 3912#64) := by
  obtain ⟨a, b, e1⟩ := word_halves S vs 487 (by omega)
  obtain ⟨c, d, e2⟩ := word_halves (S + BitVec.ofNat 64 (8 * 487 + 8)) (vs.drop (487 + 1)) 0 (by rw [List.length_drop]; omega)
  refine ⟨a, b, c, d, ?_⟩
  rw [e1, e2, List.take_zero, pointsToWords64_nil, emp_sepConj, List.drop_drop, show S + BitVec.ofNat 64 (8 * 487 + 8) + BitVec.ofNat 64 (8 * 0) = S + 3904#64 by rw [BitVec.add_assoc]; rfl,
    show S + BitVec.ofNat 64 (8 * 487 + 8) + BitVec.ofNat 64 (8 * 0 + 4) = S + 3908#64 by rw [BitVec.add_assoc]; rfl, show S + BitVec.ofNat 64 (8 * 487 + 8) + BitVec.ofNat 64 (8 * 0 + 8) = S + 3912#64 by rw [BitVec.add_assoc]; rfl]
  rfl

def HeadRest (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : SepProp :=
  (((x.S + 57737216#64) ↦₆₄* x.ws) ∗ memRegion (x.top - 40#64) 40 ∗ (anyAreas x.S restartAreas ∗ memRegion x.ib x.n ∗ StoreArrays x.B x.img ∗ (x.g.base ↦₆₄* x.g.slots))) ∗ ((x.w.ersp ↦₆₄ ra) ∗ F)

theorem head_in {x : HeadArgs} {t : MachineData} (H : x.OK t) (F : SepProp) (ra : BitVec 64) : ∃ a b c d : BitVec 32,
    x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ F) = BlockIn t.regs.r14.toBitVec x.vs a b c d (t.regs.r14.toBitVec + 3912#64) ∗ (((t.regs.r14.toBitVec + 57741312#64) ↦₆₄ x.v) ∗ HeadRest x F ra) := by
  have h14 : t.regs.r14.toBitVec = x.S := H.args.1
  obtain ⟨a, b, c, d, e⟩ := block_in t.regs.r14.toBitVec H.len
  refine ⟨a, b, c, d, ?_⟩
  rw [← e, h14]; unfold HeadArgs.mem Flag HeadRest; ac_rfl

set_option maxHeartbeats 1000000 in
theorem hr_first {k kl : Nat} (hk : XInfixAt code_cl_first k) (hl : XInfixAt leaveCode kl) (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : (hcuts x F ra).Region (HeadEnd x F ra) .first := by
  xenter hk
  obtain ⟨H, hv⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := H.args.1
  have rS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr H.acc.1
  have rF : RdOK (s.regs.r14.toBitVec + 57741312#64) 8 := by rw [h14]; exact RdOK.of_wr H.flag
  obtain ⟨a, b, c, d, back⟩ := head_in H F ra
  have bk : ∀ m, m ⊨ BlockIn s.regs.r14.toBitVec x.vs a b c d (s.regs.r14.toBitVec + 3912#64) ∗ (((s.regs.r14.toBitVec + 57741312#64) ↦₆₄ x.v) ∗ HeadRest x F ra) → m ⊨ x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ F) :=
    fun m h => back.symm ▸ h
  rw [back]
  have hlt : (x.vs.take 487).length = 487 := by rw [List.length_take, H.len]; rfl
  have hld : (x.vs.drop 489).length = 23 := by rw [List.length_drop, H.len]
  have o1 : (s.regs.r14.toBitVec + 3936#64 - (s.regs.r14.toBitVec + 3912#64)).toNat = 24 := by bv_omega
  have o2 : (s.regs.r14.toBitVec + 3944#64 - (s.regs.r14.toBitVec + 3912#64)).toNat = 32 := by bv_omega
  have b1 : 24 / 8 < (x.vs.drop 489).length := by omega
  have b2 : 32 / 8 < (x.vs.drop 489).length := by omega
  generalize HeadRest x F ra = Rst at bk ⊢
  generalize hD : s.regs.r14.toBitVec + 3912#64 = D at bk o1 o2 ⊢
  unfold BlockIn at bk ⊢
  xrun hk
  all_goals first
    | exact fun m' hm => head_leave hl (H.to rfl rfl H.df) (bk _ hm)
    | (xcut .old
       · exact ⟨H.to rfl rfl H.df, rfl⟩
       · exact bk _ hm)
    | (xcut .stack
       · exact ⟨H.to rfl rfl H.df, by with_reducible assumption, rfl⟩
       · exact bk _ hm)
    | (xcut .spent
       · exact ⟨H.to rfl rfl H.df, by with_reducible assumption, rfl⟩
       · exact bk _ hm)

set_option maxHeartbeats 1000000 in
theorem hr_old {k kl : Nat} (hk : XInfixAt code_cl_first k) (hl : XInfixAt leaveCode kl) (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : (hcuts x F ra).Region (HeadEnd x F ra) .old := by
  xenter hk
  obtain ⟨H, hax⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := H.args.1
  have rS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr H.acc.1
  obtain ⟨a, b, c, d, back⟩ := head_in H F ra
  have bk : ∀ m, m ⊨ BlockIn s.regs.r14.toBitVec x.vs a b c d (s.regs.r14.toBitVec + 3912#64) ∗ (((s.regs.r14.toBitVec + 57741312#64) ↦₆₄ x.v) ∗ HeadRest x F ra) → m ⊨ x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ F) :=
    fun m h => back.symm ▸ h
  rw [back]
  have hlt : (x.vs.take 487).length = 487 := by rw [List.length_take, H.len]; rfl
  generalize HeadRest x F ra = Rst at bk ⊢
  unfold BlockIn at bk ⊢
  xrun hk
  all_goals first
    | exact fun m' hm => head_leave hl (H.to rfl rfl H.df) (bk _ hm)
    | (have hc : BitVec.setWidth 32 x.v &&& 4#32 = 0#32 := by rw [← hax]; with_reducible assumption
       xcut (.start (BitVec.setWidth 64 (BitVec.setWidth 32 x.v ||| 4#32)))
       · exact ⟨H.to rfl rfl H.df, left_or (b := 2) (by decide) rfl hc, by rw [← hax]⟩
       · exact bk _ hm)

set_option maxHeartbeats 1000000 in
theorem hr_spent {k : Nat} (hk : XInfixAt code_cl_first k) (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : (hcuts x F ra).Region (HeadEnd x F ra) .spent := by
  xenter hk
  obtain ⟨H, h2, hax⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := H.args.1
  have rS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr H.acc.1
  obtain ⟨a, b, c, d, back⟩ := head_in H F ra
  have bk : ∀ m, m ⊨ BlockIn s.regs.r14.toBitVec x.vs a b c d (s.regs.r14.toBitVec + 3912#64) ∗ (((s.regs.r14.toBitVec + 57741312#64) ↦₆₄ x.v) ∗ HeadRest x F ra) → m ⊨ x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ F) :=
    fun m h => back.symm ▸ h
  rw [back]
  have hlt : (x.vs.take 487).length = 487 := by rw [List.length_take, H.len]; rfl
  generalize HeadRest x F ra = Rst at bk ⊢
  unfold BlockIn at bk ⊢
  xrun hk
  all_goals first
    | (xcut .walks
       · exact ⟨H.to rfl rfl H.df, h2, hax⟩
       · exact bk _ hm)
    | (xcut .block
       · exact ⟨H.to rfl rfl H.df, by rw [← hax]; with_reducible assumption, hax⟩
       · exact bk _ hm)

theorem hr_walks {k : Nat} (hk : XInfixAt code_cl_first k) (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : (hcuts x F ra).Region (HeadEnd x F ra) .walks := by
  xenter hk
  obtain ⟨H, h2, hax⟩ := hpre
  xrun hk
  xcut (.start (BitVec.setWidth 64 (BitVec.setWidth 32 x.v ||| 2#32)))
  · exact ⟨H.to rfl rfl H.df, left_or (b := 1) (by decide) rfl h2, by rw [← hax]⟩
  · exact hm

theorem hr_stack {k : Nat} (hk : XInfixAt code_cl_first k) (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : (hcuts x F ra).Region (HeadEnd x F ra) .stack := by
  xenter hk
  obtain ⟨H, h2, hax⟩ := hpre
  xrun hk
  all_goals first
    | (xcut .walks
       · exact ⟨H.to rfl rfl H.df, h2, hax⟩
       · exact hm)
    | (xcut .block
       · exact ⟨H.to rfl rfl H.df, by rw [← hax]; with_reducible assumption, hax⟩
       · exact hm)

theorem hr_block {k : Nat} (hk : XInfixAt code_cl_first k) (x : HeadArgs) (F : SepProp) (ra : BitVec 64) : (hcuts x F ra).Region (HeadEnd x F ra) .block := by
  xenter hk
  obtain ⟨H, h8, hax⟩ := hpre
  xrun hk
  xcut (.start (BitVec.setWidth 64 (BitVec.setWidth 32 x.v ||| 8#32)))
  · exact ⟨H.to rfl rfl H.df, left_or (b := 3) (by decide) rfl h8, by rw [← hax]⟩
  · exact hm

set_option maxHeartbeats 1000000 in
theorem hr_start {k : Nat} (hk : XInfixAt code_cl_first k) (hr : capRestartC.Meets 32 (Kraken.Labels.label! "cap_restart")) (x : HeadArgs) (F : SepProp) (ra : BitVec 64) (v' : BitVec 64) :
    (hcuts x F ra).Region (HeadEnd x F ra) (.start v') := by
  xenter hk
  obtain ⟨H, hn, hax⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := H.args.1
  have hlen := H.len
  have hlw : x.ws.length = 512 := H.args.2.2.1
  have rC : RdOK (s.regs.r14.toBitVec + 57738432#64) 8 := by
    rw [h14, show x.S + 57738432#64 = x.S + 57737216#64 + 1216#64 by rw [BitVec.add_assoc]; rfl]; exact H.acc.2.1.sub 1216 8 (by decide)
  have wF : WrOK (s.regs.r14.toBitVec + 57741312#64) 8 := by rw [h14]; exact H.flag
  have oT : (s.regs.r14.toBitVec + 57738432#64 - (s.regs.r14.toBitVec + 57737216#64)).toNat = 1216 := by bv_omega
  have hbT : 1216 / 8 < x.ws.length := by omega
  unfold HeadArgs.mem Flag
  rw [← h14]
  generalize hC : s.regs.r14.toBitVec + 57737216#64 = C at oT ⊢
  xstep 3
  have htop : x.ws.getD ((s.regs.r14.toBitVec + 57738432#64 - C).toNat / 8) 0#64 = x.top := by rw [oT]; exact H.top
  rw [htop]
  xcallRe hr with x.toRsArgs
  case room => exact 40
  case frame => exact ((s.regs.r14.toBitVec + 57741312#64) ↦₆₄ s.regs.rax.toBitVec) ∗ ((x.w.ersp ↦₆₄ ra) ∗ F)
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
      rw [show x.top - 8#64 - BitVec.ofNat 64 32 = x.top - 40#64 by bv_omega]; exact H.stk
    exact ⟨RdOK.of_wr h0, h0⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' _
    refine wpS_stop (p := firstRest) fun k' hk' m hm => ?_
    refine Runs.done (Or.inl (Or.inr ⟨v', k', hn, hk', rfl, h14, H.args.2.1, rfl, rfl, ?_⟩))
    unfold Flag
    rw [← h14, ← hax]
    refine Satisfies.mono ?_ hm
    exact Entails.of_eq (by ac_rfl)

theorem again_runs {k kf kl : Nat} (hk : XInfixAt codeAgain k) (hf : XInfixAt code_cl_first kf) (hl : XInfixAt leaveCode kl) (hr : capRestartC.Meets 32 (Kraken.Labels.label! "cap_restart"))
    {x : HeadArgs} {F : SepProp} {ra : BitVec 64} {s : MachineData} (h : x.OK s) (hv : x.v ≠ 0#64) (hm : s.dmem ⊨ x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ F)) :
    Runs (Kraken.Labels.label! "cl_again") s (HeadEnd x F ra) :=
  (hcuts x F ra).runs_label (fun | .again => hr_enter hk x F ra | .first => hr_first hf hl x F ra | .old => hr_old hf hl x F ra | .spent => hr_spent hf x F ra | .walks => hr_walks hf x F ra | .stack => hr_stack hf x F ra | .block => hr_block hf x F ra | .start v' => hr_start hf hr x F ra v') .again rfl ⟨h, hv⟩ hm

theorem againTail_ok : TailOK againTail := by
  intro k hk w ra F Q T s hdf hrs hrR hT
  unfold ExitCells againTail
  unfold againTail at hk
  xrun hk
  intro m hm
  refine Runs.done (hT _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf⟩ (Satisfies.mono ?_ hm))
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = (w.ersp ↦₆₄ ra) ∗ (((s.regs.r14.toBitVec ↦₆₄ w.ersp) ∗ ((s.regs.r14.toBitVec + 8#64) ↦₆₄ w.rbx) ∗
    ((s.regs.r14.toBitVec + 16#64) ↦₆₄ w.rbp) ∗ ((s.regs.r14.toBitVec + 24#64) ↦₆₄ w.r12) ∗ ((s.regs.r14.toBitVec + 32#64) ↦₆₄ w.r13) ∗
    ((s.regs.r14.toBitVec + 40#64) ↦₆₄ w.r14) ∗ ((s.regs.r14.toBitVec + 48#64) ↦₆₄ w.r15) ∗ anyHeap) ∗ F))) ?_
  exact sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))

inductive OCut | out

def ocuts (w : Saved) (ra : BitVec 64) (F : SepProp) : Cuts OCut where
  lab _ := "cl_again__out"
  pre _ s := s.df = false ∧ RdOK s.regs.r14.toBitVec 56 ∧ RdOK w.ersp 8
  mem _ s m := m ⊨ ExitCells s.regs.r14.toBitVec w ∗ ((w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F))
  meas _ _ := 0

theorem out_runs {k : Nat} (hk : XInfixAt againTail k) {w : Saved} {ra : BitVec 64} {F : SepProp} {T : MachineState → Prop} {s : MachineData} (hdf : s.df = false) (hrs : RdOK s.regs.r14.toBitVec 56)
    (hrR : RdOK w.ersp 8) (hm : s.dmem ⊨ ExitCells s.regs.r14.toBitVec w ∗ ((w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F)))
    (hT : ∀ a s', OutRegs w ra a s' → s'.dmem ⊨ (w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F) → T ⟨s', a⟩) : Runs (Kraken.Labels.label! "cl_again__out") s T := by
  refine (ocuts w ra F).runs_label (fun .out => ?_) .out rfl ⟨hdf, hrs, hrR⟩ hm
  xenter hk
  obtain ⟨hdf, hrs, hrR⟩ := hpre
  unfold ExitCells
  xrun hk
  intro m hm
  refine Runs.done (Or.inl (hT _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf⟩ (Satisfies.mono ?_ hm)))
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = (w.ersp ↦₆₄ ra) ∗ (((s.regs.r14.toBitVec ↦₆₄ w.ersp) ∗ ((s.regs.r14.toBitVec + 8#64) ↦₆₄ w.rbx) ∗
    ((s.regs.r14.toBitVec + 16#64) ↦₆₄ w.rbp) ∗ ((s.regs.r14.toBitVec + 24#64) ↦₆₄ w.r12) ∗ ((s.regs.r14.toBitVec + 32#64) ↦₆₄ w.r13) ∗
    ((s.regs.r14.toBitVec + 40#64) ↦₆₄ w.r14) ∗ ((s.regs.r14.toBitVec + 48#64) ↦₆₄ w.r15) ∗ anyHeap) ∗ F))) ?_
  exact sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))

theorem wasTail_ok (h : ∃ k, XInfixAt againTail k) : TailOK wasTail := by
  obtain ⟨ko, ho⟩ := h
  intro k hk w ra F Q T s hdf hrs hrR hT
  unfold wasTail
  unfold wasTail at hk
  xrun hk
  intro m hm
  exact out_runs ho hdf hrs hrR hm hT

end ConLecheX86.F2.Again
