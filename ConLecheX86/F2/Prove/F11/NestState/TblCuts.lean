import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.NestState.Code
import ConLecheX86.Prove.F11.NestState.Freeze
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import X86WP.Heap.Lend
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestSt.Tbl
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NsCells NsAcc NfsChain)
open ConLecheX86.Prove.F11.NestState.Code (code code_eq_text)

variable [XHost]

/-! ## Helpers -/

theorem wpS_sat_ex {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

theorem wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem wpS_sat_conv {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  exact h m (SepProp.Satisfies.mono he hm)

omit [XHost] in
theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]

/-- A give-up's memory: the frame `R` beside anything. -/
theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
/-- The room after an allocation of `n` bytes (`n ≤ lim - top`, a multiple of 8). -/
theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; omega
  · have := h.le2; omega
  · have := h.al_top; omega

/-- A word of the assertion seen as its eight bytes, any contents. -/
theorem sat_pts_mr {m : Mem 64} {P Q : SepProp} (a v : BitVec 64) (hm : m ⊨ P) (he : P ⊢ (a ↦₆₄ v) ∗ Q) :
    m ⊨ memRegion a 8 ∗ Q :=
  SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion a v)) (SepProp.Satisfies.mono he hm)

theorem ent_conv {P A B Q : SepProp} (he : P ⊢ A ∗ Q) (hab : A ⊢ B) : P ⊢ B ∗ Q :=
  entails_trans he (sepConj_mono_left hab)

theorem sat_conv {m : Mem 64} {P A B Q : SepProp} (hm : m ⊨ P) (he : P ⊢ A ∗ Q) (hab : A ⊢ B) : m ⊨ B ∗ Q :=
  SepProp.Satisfies.mono (ent_conv he hab) hm

theorem close_cell {c : BitVec 64} {e : NestCtorNf} {nw : List (BitVec 64)} (hok : NfsOK e nw) (hrd : RdOK c 40) :
    ((c ↦₆₄ᵣ* nw) ∗ HsRO (nw.getD 2 0#64) e.ds) ⊢ NfsRO c e := by
  unfold NfsRO
  refine entails_trans ?_ (sepExists_intro nw)
  rw [pure_sepConj_of_true ⟨hok, hrd⟩]
  exact entails_refl _

/-! ## Helpers of this proof -/

omit [XHost] in
/-- The guarded stack area as the frame word just below `r` and the area below it. -/
theorem frame1 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

omit [XHost] in
theorem take_rev_succ {β : Type} (es : List β) (i : Nat) (hi : i < es.length) :
    (es.take (i + 1)).reverse = es[i] :: (es.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.reverse_append]
  rfl

theorem nfsCellsRO_nil (es : List NestCtorNf) : nfsCellsRO [] es = emp := by
  cases es <;> rfl

/-- The NestState's cells, closed again. -/
theorem close_ns {C kh ah nh nn : BitVec 64} {ns : NestState} (hnn : nn.toNat = ns.ctorNfs.size) :
    (((C + 88#64) ↦₆₄ kh) ∗ ((C + 96#64) ↦₆₄ ah) ∗ ((C + 104#64) ↦₆₄ nh) ∗ ((C + 112#64) ↦₆₄ nn) ∗
      Nest.KChain kh ns.keys.toList.reverse ∗ Nest.KChain ah ns.active ∗ NfsChain nh ns.ctorNfs.toList.reverse) ⊢
      NsCells C ns := by
  unfold NsCells
  refine entails_trans ?_ (sepExists_intro kh)
  refine entails_trans ?_ (sepExists_intro ah)
  refine entails_trans ?_ (sepExists_intro nh)
  refine entails_trans ?_ (sepExists_intro nn)
  rw [pure_sepConj_of_true hnn]
  exact entails_refl _

/-! ## The cuts -/

section Proof

variable (T : TierI)

/-- The constructors' records, oldest first. -/
abbrev es (a : IArgs T TbArgs) : List NestCtorNf := a.a.ns.ctorNfs.toList

/-- Their number. -/
abbrev nn (a : IArgs T TbArgs) : Nat := a.a.ns.ctorNfs.size

/-- The room's top after the table. -/
abbrev top8 (a : IArgs T TbArgs) : BitVec 64 := a.rt + BitVec.ofNat 64 (8 * nn T a)

inductive Cut | entry | loop (j : Nat) (as : List (BitVec 64))

/-- The facts of the loop head, `rcx = j` slots left, `as` the words written. -/
def LoopRegs (a : IArgs T TbArgs) (t s : MachineData) (j : Nat) (as : List (BitVec 64)) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
    s.regs.rbx.toBitVec = a.a.C ∧ s.regs.rax.toBitVec = a.rt ∧ s.regs.rcx.toBitVec.toNat = j ∧
    j ≤ nn T a ∧ as.length = nn T a - j ∧
    s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    nn T a < 2 ^ 61 ∧ KRep T.V a.fe a.x a.σ ∧ KAcc T.V a.S a.B a.x ∧ NsAcc a.a.C ∧
    a.rt.toNat + 8 * nn T a ≤ a.rl.toNat ∧ IbRoomOK a.rb (top8 T a) a.rl ∧ WrOK a.rt (8 * nn T a) ∧
    StackArea a.lo t.regs.rsp.toBitVec ∧ a.lo.toNat + cStackSlack ≤ a.lim.toNat ∧
    a.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The memory of the loop head. -/
def loopMem (a : IArgs T TbArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (j : Nat)
    (as : List (BitVec 64)) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗
    KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb (top8 T a) a.rl ∗
    NsCells a.a.C a.a.ns ∗
    memRegion a.rt (8 * j) ∗ ((a.rt + BitVec.ofNat 64 (8 * j)) ↦₆₄* as) ∗ nfsCellsRO as ((es T a).drop j) ∗
    NfsChain s.regs.rdx.toBitVec ((es T a).take j).reverse ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (a : IArgs T TbArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_nest_tbl" | .loop .. => "ib_nest_tbl__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (tblC T).args a s ∧ (tblC T).acc a s
    | .loop j as => fun s => LoopRegs T a t s j as
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((tblC T).pre a t.noMem ∗ R))
    | .loop j as => fun s => SepProp.Satisfies (loopMem T a R ra t s j as)
  meas
    | .entry => fun _ => nn T a + 1
    | .loop j _ => fun _ => j

end Proof

end ConLecheX86.F2.Prove.F11.NestSt.Tbl
