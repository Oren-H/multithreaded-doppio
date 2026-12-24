import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.CallSet
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Code
import ConLecheX86.Prove.Kept.ResWalkLemmas

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.E
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

/-- The walk of the child `c` from the R set `vis`. -/
abbrev Kid (x : RArgs) (c : Handle) (vis : HSet) : Option (Bool × HSet) := crGo { x.st with res := {} } x.V x.lN x.lS {} c vis

variable [XHost]

/-- What an activation keeps from its entry `t`: the arguments, the access facts, the guard passed, `h` new, the alignment. -/
structure Static (n : Nat) (x : RArgs) (t : MachineData) : Prop where
  wf : x.st.WF2
  ar : ArenaOK2 { x.st with res := x.vis } x.us
  name : NameOK x.st x.V x.us
  l0 : x.lit.getLsbD 0 = x.lN
  l1 : (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.lS
  dec : (x.st.decodeE x.h).isSome = true
  lim : x.lo.toNat + 16 ≤ x.lim.toNat
  low : t.regs.rsp.toBitVec.toNat < n
  wrB : RdOK t.regs.r15.toBitVec (4 * x.us.length)
  rdS : RdOK t.regs.r14.toBitVec 4096
  stk : StackArea x.lo t.regs.rsp.toBitVec
  ge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  new : x.vis.contains x.h = false
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  rdi : t.regs.rdi.toBitVec.toNat = x.h
  kw : ConLecheX86.Prove.Store.KeptWr t.regs.r15.toBitVec x.st

/-- The registers behind the push. -/
structure ArmR (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  rdx : s.regs.rdx = t.regs.rdx
  rax : s.regs.rax.toBitVec = 1#64

/-- The memory behind the push: the return cell, the node, the slot of a call's return address, the walk's cells with the words `ws` below it, the frame. -/
def ArmMem (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ws : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
    (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x ws (t.regs.rsp.toBitVec - 16#64) ∗ R))

/-- The memory behind the push given back below the entry's stack pointer. -/
theorem armMem_back {x : RArgs} {R : SepProp} {ra : Int64} {t : MachineData} {ws : List (BitVec 32)} (hl : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat) :
    ArmMem x R ra t ws ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x ws t.regs.rsp.toBitVec ∗ R) := by
  unfold ArmMem rwCells
  rw [area_split16 hl]
  refine sepConj_mono_right (entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_)
  xent

omit [XHost] in
/-- A give-up says nothing of the memory but the frame. -/
theorem any_front {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- **The call for a child.** -/
theorem wpS_callKid {n : Nat} (hih : ∀ m, m < n → SetRuns m) {x : RArgs} {R : SepProp} {ra : Int64} {t : MachineData} (hst : Static n x t) {c : Handle} {vis : HSet} {us : List (BitVec 32)}
    (hdc : (x.st.decodeE c).isSome = true) (hnc : vis.contains c = false) (har : ArenaOK2 { x.st with res := vis } us) (hfw : FreshW x.st x.us us)
    {T : MachineState → Prop} (hT : ∀ st, SetOut x R ra t st → T st) (hF : ∀ vis', Kid x c vis = some (false, vis') → RwRes x false vis')
    {aw : Width} {rest : Program} {Q : MachineData → Prop} {s : MachineData} (hs : ArmR t s) (hdi : s.regs.rdi.toBitVec.toNat = c)
    (hyes : ∀ (s' : MachineData) (vis' : HSet) (us' : List (BitVec 32)), Kid x c vis = some (true, vis') → ArenaOK2 { x.st with res := vis' } us' → FreshW x.st x.us us' → ArmR t s' →
      wpS rest Q (fun a s' => Runs a s' T) s' (Satisfies (ArmMem x R ra t us'))) :
    wpS (.instr (.regular aw .W64 (.call (.rel (.sub (.label "res_walk_set") .after_current_instruction)))) :: rest) Q (fun a s' => Runs a s' T) s (Satisfies (ArmMem x R ra t us)) := by
  have hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := Nat.le_trans hst.lim hst.ge
  have hlen : us.length = x.us.length := hfw.1
  have e8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hs.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hstk16 : StackArea x.lo (t.regs.rsp.toBitVec - 16#64) := hst.stk.below (n := 16) hlo
  have hsp16 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hs.rsp]; have := hst.al; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hn16 : (t.regs.rsp.toBitVec - 16#64).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
  have hw : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [e8]; exact (hst.stk.guard (slack := 16) hlo).2.sub 0 8 (by lia) |> fun h => by simpa using h
  have hback : ∀ us' : List (BitVec 32), memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (rwCells s.regs.r15.toBitVec s.regs.r14.toBitVec { x with h := c, vis := vis, us := us } us'
      (s.regs.rsp.toBitVec - 8#64) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ R)) ⊢ ArmMem x R ra t us' := by
    intro us'
    rw [e8, hs.r14, hs.r15]
    unfold ArmMem rwCells
    xent
  refine wpS_callSet (hih t.regs.rsp.toBitVec.toNat hst.low) ({ x with h := c, vis := vis, us := us } : RArgs)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ R) tgt_label ?_ hsp16 hs.df hs.rax ?_ hnc ?_ hw ?_ ?_ ?_
  · rw [e8, hs.r14, hs.r15]
    unfold ArmMem rwCells
    xent
  · refine ⟨hdi, hst.wf, har, NameOK.fresh hst.name hfw hst.wf, hst.l0, hst.l1, hdc, hst.lim, ?_⟩
    show (callEntry s 0).regs.rsp.toBitVec.toNat < _
    rw [callEntry_rsp]
    show (s.regs.rsp.toBitVec - 8#64).toNat < _
    rw [e8, hn16]; lia
  · refine ⟨?_, ?_, ?_, by show ConLecheX86.Prove.Store.KeptWr s.regs.r15.toBitVec x.st; rw [hs.r15]; exact hst.kw⟩
    · show RdOK s.regs.r15.toBitVec (4 * us.length)
      rw [hs.r15, hlen]; exact hst.wrB
    · show RdOK s.regs.r14.toBitVec 4096
      rw [hs.r14]; exact hst.rdS
    · show StackArea x.lo (callEntry s 0).regs.rsp.toBitVec
      rw [callEntry_rsp]
      show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
      rw [e8]; exact hstk16
  ·
    intro s' vis' us' h1 h2 h3 hdx hax
    refine X86WP.wpS_conseq (fun m hm => Satisfies.mono (hback us') hm) ?_
    exact hyes _ vis' us' h1 h2 (hfw.trans h3) ⟨hs.rsp, hs.rbx, hs.rbp, hs.r12, hs.r13, hs.r14, hs.r15, rfl, hdx.trans hs.rdx, hax⟩
  ·
    intro s' vis' us' h1 h2 h3 hsv hdf' hdx hm
    refine Runs.done (hT _ (.inr (.inl ⟨rfl, ?_, hdf', hdx.trans hs.rdx, vis', us', hF vis' h1, h2, hfw.trans h3, ?_⟩)))
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsv
      exact ⟨a1.trans hs.rbx, a2.trans hs.rbp, a3.trans hs.r12, a4.trans hs.r13, a5.trans hs.r14, a6.trans hs.r15⟩
    · exact Satisfies.mono (entails_trans (hback us') (armMem_back hlo)) hm
  ·
    intro ra' a' s' hg ha hm
    refine Runs.done (hT _ (.inr (.inr ⟨?_, ha, any_front (any_front hm)⟩)))
    exact ⟨hg.1, hg.2.1.trans hs.r14, hg.2.2.1.trans hs.r15, hg.2.2.2.1, ⟨rfl, rfl, rfl, rfl⟩⟩

end ConLecheX86.F2.Prove.Kept.Fresh.E
