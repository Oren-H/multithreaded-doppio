import ConLecheX86.Prove.F11.Blk.InstallView
import ConLecheX86.Prove.F11.TierCall
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IPfx

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

variable [XHost]

/-! ## The text -/

def b0 : Program := ⸨prog|
ib_install_prefix:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdx, %rbx
  xorl %edi, %edi
  callq ovl_pop_to
  movq 1256(%r14), %rbp
  subq 1248(%r14), %rbp
  shrq $3, %rbp
  movq 0(%rbx), %r13
  leaq 8(%rbx), %r12⸩

def b1 : Program := ⸨prog|
ib_install_prefix__make:
  testq %r13, %r13
  je ib_install_prefix__done
  movl $1, %edi
  movq %r12, %rsi
  callq ib_crec_make
  addq $64, %r12
  decq %r13
  jmp ib_install_prefix__make⸩

def b2 : Program := ⸨prog|
ib_install_prefix__done:
  movq %rbp, %rdi
  movq 0(%rbx), %rsi
  callq env_install_block
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## Helpers -/

omit [XHost] in
/-- **The stack area at a frame of five words** (four pushes and a pad slot, `[r - 40, r)`). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + 32) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + 32) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

omit [XHost] in
theorem sat_ex2_pure {α β : Type} {P : α → β → Prop} {A : α → β → SepProp} {F : SepProp} {m : Mem 64}
    (h : m ⊨ (∃∗ a, ∃∗ b, ⌜P a b⌝ ∗ A a b) ∗ F) : ∃ a b, P a b ∧ m ⊨ A a b ∗ F := by
  simp only [sepExists_sepConj_left, sepConj_assoc] at h
  obtain ⟨hh, hp, hm⟩ := h
  rw [holds_sepExists_iff] at hp
  obtain ⟨a, hp⟩ := hp
  rw [holds_sepExists_iff] at hp
  obtain ⟨b, hp⟩ := hp
  rw [pure_sepConj] at hp
  exact ⟨a, b, hp.1, hh, hp.2, hm⟩

/-- **A call to a plain contract that uses no stack** (`Meets 0`) from a function whose stack area is
`[lo, rsp)`: the return slot from the area's top, the area back whole after the return. -/
theorem wpS_callP {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {f : Int64} {α : Type} {c : Contract α}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : c.Meets 0 f) (x : α) {F : SepProp} (lo : BitVec 64)
    (hmem : P ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (c.pre x (callEntry s 0).noMem ∗ F))
    (harea : StackArea lo (s.regs.rsp.toBitVec - 8#64)) (hlo : lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : c.args x (callEntry s 0).noMem) (hacc : c.acc x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies
        (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
          (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) := by
    rw [memRegion_split_below (n := 8) hlo, hsub]
  refine wpS_callR' htgt hc (x := x) (F := memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗ F)
    (D := 8) (by lia) (by decide) ?_ hal hdf hargs ?_ ?_ hacc ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ _
    rw [hsplit]
    xent
  · intro s' hres
    refine X86WP.wpS_conseq ?_ (hret s' hres)
    intro mm hmm
    refine SepProp.Satisfies.mono ?_ hmm
    show memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ _ ⊢ _
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg (any_absorb hm')
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

omit [XHost] in
/-- The DL words around descriptor `j`. -/
theorem dl_split (dl : BitVec 64) (dws : List (BitVec 64)) (j : Nat) (h : 1 + 8 * j + 8 ≤ dws.length) :
    (dl ↦₆₄* dws) = (dl ↦₆₄* dws.take (1 + 8 * j)) ∗ ((dl + BitVec.ofNat 64 (8 + 64 * j)) ↦₆₄* dlDesc dws j) ∗
      ((dl + BitVec.ofNat 64 (8 + 64 * j) + 64#64) ↦₆₄* dws.drop (1 + 8 * j + 8)) := by
  conv => lhs; rw [← List.take_append_drop (1 + 8 * j) dws, ← List.take_append_drop 8 (dws.drop (1 + 8 * j))]
  rw [WordList.words_append, WordList.words_append, List.drop_drop]
  have hl1 : (dws.take (1 + 8 * j)).length = 1 + 8 * j := by rw [List.length_take]; lia
  have hl2 : ((dws.drop (1 + 8 * j)).take 8).length = 8 := by rw [List.length_take, List.length_drop]; lia
  rw [hl1, hl2, show 8 * (1 + 8 * j) = 8 + 64 * j by lia, show 1 + 8 * j + 8 = 8 + (1 + 8 * j) by lia]
  rfl

omit [XHost] in
theorem sat_ex2_pure' {α β : Type} {P : α → β → Prop} {A : α → β → SepProp} {L F : SepProp} {m : Mem 64}
    (h : m ⊨ L ∗ ((∃∗ a, ∃∗ b, ⌜P a b⌝ ∗ A a b) ∗ F)) : ∃ a b, P a b ∧ m ⊨ L ∗ (A a b ∗ F) := by
  rw [sepConj_left_comm] at h
  obtain ⟨a, b, hp, hm⟩ := sat_ex2_pure h
  exact ⟨a, b, hp, by rw [sepConj_left_comm]; exact hm⟩

theorem wpS_ex2_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {α β : Type} {P : α → β → Prop} {A : α → β → SepProp} {L F : SepProp}
    (h : ∀ a b, P a b → wpS p Q E s (SepProp.Satisfies (L ∗ (A a b ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (L ∗ ((∃∗ a, ∃∗ b, ⌜P a b⌝ ∗ A a b) ∗ F))) := by
  intro m hm
  obtain ⟨a, b, hp, hm'⟩ := sat_ex2_pure' hm
  exact h a b hp m hm'

/-! ## ENV's two top cells -/

/-- ENV's cells other than `S_ENV_BASE` and `S_ENV_TOP`. -/
def envRest (S : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) : SepProp :=
  ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

omit [XHost] in
theorem envCells_split (S : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) :
    ConLecheX86.Prove.Env.EnvCells S e = ((S + 1248#64) ↦₆₄ e.eb) ∗
      (((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗ envRest S e) := rfl

omit [XHost] in
/-- `frame5` from the frame's bottom `r` (the stack pointer inside the frame). -/
theorem frame5s {lo r : BitVec 64} (h : lo.toNat + 40 ≤ (r + 40#64).toNat) :
    memRegion lo ((r + 40#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        memRegion lo (r.toNat - lo.toNat))))) := by
  rw [frame5 h]
  have e1 : r + 40#64 - 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 40#64 - 32#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 40#64 - 24#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 40#64 - 16#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 40#64 - 8#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

omit [XHost] in
/-- The heap layer's 32-bit word lists are the store layer's. -/
theorem pw32_eq (a : BitVec 64) (l : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a l = ConLecheX86.Prove.Store.pointsToWords32 a l := by
  induction l generalizing a with
  | nil => rfl
  | cons v l ih => exact congrArg _ (ih _)

omit [XHost] in
theorem ce_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem ce_r15 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r15 = s.regs.r15 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- **A call to a plain contract at reservation `d`** from a function whose stack area is `[lo, rsp)`: the return
slot and the `d` bytes below it from the area's top, the area back whole after the return (`wpS_callP` at `d`). -/
theorem wpS_callPd {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {f : Int64} {α : Type} {c : Contract α}
    {d : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : c.Meets d f) (x : α) {F : SepProp} (lo : BitVec 64)
    (hmem : P ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (c.pre x (callEntry s 0).noMem ∗ F))
    (harea : StackArea lo (s.regs.rsp.toBitVec - 8#64)) (hlo : lo.toNat + 8 + d ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : c.args x (callEntry s 0).noMem) (hacc : c.acc x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies
        (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
          (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + d)).toNat = s.regs.rsp.toBitVec.toNat - (8 + d) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + d)) (8 + d) ∗
        memRegion lo ((s.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + d)).toNat - lo.toNat) := by
    rw [memRegion_split_below (n := 8 + d) (by lia), hsub]
  refine wpS_callR' htgt hc (x := x)
    (F := memRegion lo ((s.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + d)).toNat - lo.toNat) ∗ F)
    (D := 8 + d) (by lia) (by lia) ?_ hal hdf hargs ?_ ?_ hacc ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + d)) (8 + d) ∗ _
    rw [hsplit]
    first | xent | exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  · intro s' hres
    refine X86WP.wpS_conseq ?_ (hret s' hres)
    intro mm hmm
    refine SepProp.Satisfies.mono ?_ hmm
    show memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + d)) (8 + d) ∗ _ ⊢ _
    rw [hsplit]
    first | xent | exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg (any_absorb hm')
  · show StackAt d (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := d) harea (by rw [hsub8]; lia)

/-! ## The cut table -/

section Proof

variable (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false)
  (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)) (nd : Nat)

omit [XHost] in
/-- `EnvV.pushAll` leaves the base table. -/
theorem ipfx_pushAll_base : ∀ (L : List CInfoH) (V : EnvV), (EnvV.pushAll L V).base = V.base
  | [], _ => rfl
  | c :: L, V => (ipfx_pushAll_base L (V.push c)).trans (by first | rfl | simp only [EnvV.push, EnvV.pushOvl])

omit [XHost] in
theorem envGrow_prefix {e : ConLecheX86.Prove.Env.EnvImg} {ws : List (BitVec 64)} {et : Nat} {L : List CInfoH}
    (hwl : ws.length = e.ews.length) (hag : ConLecheX86.Prove.Env.AgreeBelow e.ews ws e.et) (hle : e.et ≤ et)
    (hBA : ConLecheX86.Prove.Env.Block.BlockAt ws et e.et L) :
    ConLecheX86.Prove.Env.EnvGrow e
      { e with ews := ws, et := et, off := e.off ++ ConLecheX86.Prove.Env.Block.chainOffs ws e.et L.length } := by
  refine ⟨⟨rfl, hwl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hle, fun j hj => hag j hj, List.prefix_append _ _, ?_⟩
  cases L with
  | nil =>
    have h0 := hBA.last
    simp only [List.length_nil, ConLecheX86.Prove.Env.Block.chainEnd] at h0
    simp [ConLecheX86.Prove.Env.Block.chainOffs, h0]
  | cons c L =>
    simp [ConLecheX86.Prove.Env.Block.chainOffs]

end Proof

end ConLecheX86.Prove.F11.Blk.IPfx
