import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.DabsArms
import ConLecheX86.F2.Prove.F11.DabsLeft
import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.Prove.F11.DabsSlot
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.Store.MakerC

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

namespace Go152

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs (code)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells Place IsPlace keyP keyP_of)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says.mkP putK putK_old putK_mark)
open ConLecheX86.F2.Prove.Walk.Whole (OutcomeW MeetsW wpS_callW)

/-! ## The node's tag, read from the header byte -/

/-- The node shapes the walk memoises (tags 5, 6, 7, 8, 11). -/
def IsComp : NodeE → Prop
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True
  | _ => False

variable {names : List Handle} {lvls : Handle} {holes : List Handle}

/-! ## Addresses and words -/

theorem pack_lo32 {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (pack p q >>> 0)) = BitVec.ofNat 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  lia

/-- The low half of a packed register read without a shift (`movl %r12d, %edi`). -/
theorem pack_lo32' {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (pack p q)) = BitVec.ofNat 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- The stack area below `r` as the six words of a miss's frame (five pushes and the callee's return cell) and
the area below them. -/
theorem area_top6 (lo r : BitVec 64) (h : lo.toNat + 48 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - 48#64).toNat - lo.toNat) ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
          (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8))))) := by
  have hr := r.isLt
  have hA : (r - 48#64).toNat = r.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e : r.toNat - lo.toNat = ((r - 48#64).toNat - lo.toNat) + 48 := by lia
  rw [e, memRegion_split lo _ 48 (by lia)]
  have a0 : lo + BitVec.ofNat 64 ((r - 48#64).toNat - lo.toNat) = r - 48#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [a0]
  have s1 : memRegion (r - 48#64) 48 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 40 := by
    have h := memRegion_split (r - 48#64) 8 40 (by lia)
    rw [show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    exact h
  have s2 : memRegion (r - 40#64) 40 = memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 32 := by
    have h := memRegion_split (r - 40#64) 8 32 (by lia)
    rw [show r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    exact h
  have s3 : memRegion (r - 32#64) 32 = memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 24 := by
    have h := memRegion_split (r - 32#64) 8 24 (by lia)
    rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    exact h
  have s4 : memRegion (r - 24#64) 24 = memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 16 := by
    have h := memRegion_split (r - 24#64) 8 16 (by lia)
    rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    exact h
  have s5 : memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
    have h := memRegion_split (r - 16#64) 8 8 (by lia)
    rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    exact h
  rw [s1, s2, s3, s4, s5]

/-- The `dm` bytes a maker's call needs, taken off the top of the area left below the miss's frame. -/
theorem area_dm (lo A : BitVec 64) (dm : Nat) (h : lo.toNat + dm ≤ A.toNat) :
    memRegion lo (A.toNat - lo.toNat) =
      memRegion (A - BitVec.ofNat 64 dm) dm ∗ memRegion lo ((A - BitVec.ofNat 64 dm).toNat - lo.toNat) := by
  have hA := A.isLt
  have hd : dm < 2 ^ 64 := by lia
  have e : (A - BitVec.ofNat 64 dm).toNat = A.toNat - dm := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]; lia
  rw [e, memRegion_split_below (n := dm) h]

/-! ## Opening a callee's post -/

private theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) :
    ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

private theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

private theorem sat_open4 {α β γ δ : Type} {A B F : SepProp} {φ : α → β → γ → δ → Prop}
    {C : α → β → γ → δ → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F)) :
    ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ (C a b c d ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c d⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, hh.1, h, hh.2, hk⟩

variable [XHost]

theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → Prop}
    {C : α → β → SepProp} (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

theorem wpS_open4 {α β γ δ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → δ → Prop}
    {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c d ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4 hm; h a b c d hφ m hm'

theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-! ## The contract at a bound, and what the cuts carry -/

def goCn (V : Tables2) (dm : Nat) (n : Nat) : Contract (GoArgs V) where
  pre := (goC V dm).pre
  args x t := (goC V dm).args x t ∧ t.regs.rdi.toBitVec.toNat < n
  post := (goC V dm).post
  res := (goC V dm).res
  ends := (goC V dm).ends
  acc := (goC V dm).acc

def AfterW {V : Tables2} (x : GoArgs V) (st' : Store) (c' : NumSt) : Prop :=
  AbsM x.names x.lvls x.holes st' x.num c' ∧ c'.old = x.nst.old ∧ c'.wk.mark = x.nst.wk.mark

theorem AfterW.put {V : Tables2} {x : GoArgs V} {st' : Store} {c : NumSt} (h : AfterW x st' c) {i : Place} (hi : IsPlace i) {e : Nat} (he : e < 2 ^ 32) {res : BitVec 32}
    (hp : AbsP x.names x.lvls x.holes st' e 0 res) : AfterW x st' (putK c i (keyP e 0 x.num) res) :=
  ⟨h.1.put hi (keyP_of he (Nat.zero_le _) h.1.pos h.1.lt) (Says.mkP he (Nat.zero_le _) h.1.pos h.1.lt hp), (putK_old ..).trans h.2.1, (putK_mark ..).trans h.2.2⟩

def AbsWhole {V : Tables2} (x : GoArgs V) (B S rsp : BitVec 64) (e : Nat) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ nst' : NumSt,
    ⌜AbsLeft x.names x.lvls x.holes e x.st st' ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧ Grow2 x.img img' ∧ AfterW x st' nst'⌝ ∗
    (StoreCells2 B S img' ∗ V.cells S vi' ∗ KWalkCells S x.lim nst' ∗ x.ctxCells ∗ memRegion x.lo (rsp.toNat - x.lo.toNat))

def AbsFull {V : Tables2} (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧
    (st.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (AbsWhole x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec t.regs.rdi.toBitVec.toNat ∗ R))

abbrev AbsOut (V : Tables2) (dm : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW (goC V dm) AbsFull 0 x R ra t st

abbrev keyA {V : Tables2} (x : GoArgs V) (t : MachineData) : BitVec 64 := keyP t.regs.rdi.toBitVec.toNat 0 x.num

/-- The memory while a miss is worked: the five pushed words, the return cell, the store's cells with the image
`img1`, the other tables with `vi1`, the walk words with `mws1`, the lent records, the callee's return cell and
the stack area below it, the frame. -/
def MissMem {V : Tables2} (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img1 : StoreImg2)
    (vi1 : V.Img) (mws1 : NumSt) : SepProp :=
  ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ x.pl.off) ∗
    ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyA x t) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
      V.cells t.regs.r14.toBitVec vi1 ∗
      KWalkCells t.regs.r14.toBitVec x.lim mws1 ∗ x.ctxCells ∗
      memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat)) ∗ R)

/-- `MissMem` with the five pushed words and the return cell addressed from the stack pointer `r` of the miss. -/
theorem missMem_at {V : Tables2} {x : GoArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {img1 : StoreImg2} {vi1 : V.Img} {mws1 : NumSt} {r : BitVec 64}
    (hr : r = t.regs.rsp.toBitVec - 40#64) :
    MissMem x R ra t img1 vi1 mws1 = ((r ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 24#64) ↦₆₄ x.pl.off) ∗ ((r + 32#64) ↦₆₄ keyA x t) ∗
      ((r + 40#64) ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
        V.cells t.regs.r14.toBitVec vi1 ∗
        KWalkCells t.regs.r14.toBitVec x.lim mws1 ∗ x.ctxCells ∗
        memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat)) ∗ R)) := by
  have e1 : r + 8#64 = t.regs.rsp.toBitVec - 32#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 16#64 = t.regs.rsp.toBitVec - 24#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 = t.regs.rsp.toBitVec - 16#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 32#64 = t.regs.rsp.toBitVec - 8#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 40#64 = t.regs.rsp.toBitVec := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, hr]; rfl

/-- At the return: the five pushed words and the callee's return cell go back into the stack area. -/
theorem missMem_ret {V : Tables2} {x : GoArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {img1 : StoreImg2} {vi1 : V.Img} {mws1 : NumSt} {m : DataMem}
    (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ MissMem x R ra t img1 vi1 mws1) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
        V.cells t.regs.r14.toBitVec vi1 ∗
        KWalkCells t.regs.r14.toBitVec x.lim mws1 ∗ x.ctxCells ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  rw [area_top6 _ _ hlo]
  unfold MissMem at h
  have h' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
    (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
      (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) h
  xsep h'

/-- **A return of `ib_target_abs_go`**: what the outcome asks, from the cells after the walk. -/
theorem go_ret {V : Tables2} {dm : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) (mws1 : NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
      some (st.regs.rax.toBitVec.toNat, st1))
    (hok : StoreImgOK2 st1 img1) (hvok : V.ok st1 img1 vi1) (hva : V.acc t.regs.r14.toBitVec vi1)
    (hgr : Grow2 x.img img1) (haf : AfterW x st1 mws1) (hres : st.regs.rax.toBitVec.toNat < 2 ^ 32)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
        V.cells t.regs.r14.toBitVec vi1 ∗
        KWalkCells t.regs.r14.toBitVec x.lim mws1 ∗ x.ctxCells ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    AbsOut V dm x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact fun h hp => ⟨st1, img1, vi1, mws1, (pure_intro ⟨hrun, hok, hvok, hva, hgr, haf.1, haf.2.1, haf.2.2⟩) h hp⟩

/-- A give-up of the walk: its end. -/
theorem go_end {V : Tables2} {dm : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    AbsOut V dm x R ra t ⟨st, a⟩ := Or.inl (Or.inr ⟨h, hm⟩)

theorem abs_left {V : Tables2} {x : GoArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState} {st1 : Store} {img1 : StoreImg2} {vi1 : V.Img} {ws1 : NumSt}
    (hpc : st.pc = Kraken.Labels.label! "wk_own_full") (h14 : st.data.regs.r14 = t.regs.r14) (h15 : st.data.regs.r15 = t.regs.r15) (hdf : st.data.df = false)
    (hl : AbsLeft x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st st1) (hok : StoreImgOK2 st1 img1) (hvok : V.ok st1 img1 vi1) (hva : V.acc t.regs.r14.toBitVec vi1) (hgr : Grow2 x.img img1)
    (haf : AfterW x st1 ws1)
    (hm : st.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗ V.cells t.regs.r14.toBitVec vi1 ∗
      KWalkCells t.regs.r14.toBitVec x.lim ws1 ∗ x.ctxCells ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) : AbsFull x R ra t st := by
  refine ⟨hpc, h14, h15, hdf, ?_⟩
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact fun h hp => ⟨st1, img1, vi1, ws1, (pure_intro ⟨hl, hok, hvok, hva, hgr, haf⟩) h hp⟩

theorem abs_left_up {V : Tables2} {x : GoArgs V} {R F : SepProp} {ra ra' : Int64} {t t' : MachineData} {st : MachineState} {st1 : Store} {img1 : StoreImg2} {vi1 : V.Img} {ws1 : NumSt} {c : Handle}
    (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) (hsp : t'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 48#64) (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15)
    (hc : t'.regs.rdi.toBitVec.toNat = c) (hl : ∀ stp, AbsLeft x.names x.lvls x.holes c st1 stp → AbsLeft x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st stp)
    (hgr : Grow2 x.img img1) (hold : ws1.old = x.nst.old) (hmark : ws1.wk.mark = x.nst.wk.mark)
    (hF : F ⊢ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ x.pl.off) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyA x t) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
    (h : AbsFull { x with st := st1, img := img1, vi := vi1, nst := ws1 } F ra' t' st) : AbsFull x R ra t st := by
  obtain ⟨hpc, hr14, hr15, hdf, hm⟩ := h
  rw [hsp, h14, h15, hc] at hm
  obtain ⟨st2, img2, vi2, ws2, ⟨hl2, hok2, hvok2, hva2, hgr2, haf2⟩, hm⟩ := sat_open4 hm
  refine abs_left hpc (hr14.trans h14) (hr15.trans h15) hdf (hl st2 hl2) hok2 hvok2 hva2 (ConLecheX86.Prove.Store.Grow2.comp hgr hgr2)
    ⟨haf2.1, haf2.2.1.trans hold, haf2.2.2.trans hmark⟩ (missMem_ret hlo ?_)
  refine Satisfies.mono (entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right hF))) ?_) hm
  rw [memRegion_zero, emp_sepConj]
  unfold MissMem
  show _ ∗ ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img2 ∗ V.cells t.regs.r14.toBitVec vi2 ∗ KWalkCells t.regs.r14.toBitVec x.lim ws2 ∗ x.ctxCells ∗ _) ∗ _) ⊢ _
  exact Entails.of_eq (by ac_rfl)

theorem wpS_callGo {α : Type} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} (hc : MeetsW c X 0 e) {x : α} {F : SepProp}
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - 8) 8 ∗ memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 0) 0 ∗ (c.pre x (callEntry s 0).noMem ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem → wpS rest Q E (afterCall s s') (Satisfies
      (memRegion (s.regs.get64 .rsp - 8) 8 ∗ memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 0) 0 ∗ (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hway : ∀ (m : Mem 64) (ra : Int64) (st : MachineState), X x F ra (callEntry { s with dmem := m } ra) st → E st.pc st.data)
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt 0 (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have e8 : memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 8) 8 = memRegion (s.regs.get64 .rsp - 8) 8 := rfl
  simp only [memRegion_zero, emp_sepConj] at hmem hret
  refine wpS_callW htgt hc (x := x) (F := F) (D := 8) (by decide) (by decide) (by rw [e8]; exact hmem) hal hdf hargs (fun s' hr => by rw [e8]; exact hret s' hr) hend (fun m ra st h => hway m ra st ?_)
    hacc hstk
  rw [show 8 - 8 - 0 = 0 from rfl, memRegion_zero, emp_sepConj] at h
  exact h

/-! ## The cut table -/

inductive Cut (V : Tables2)
  | entry
  | «name» (j : Nat)
  | memo
  | miss
  | armProj
  | armApp
  | armLam
  | armPi
  | armLet
  | out (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) (mws1 : NumSt)

/-- What every cut of `ib_target_abs_go` keeps: the entry's stack pointer, handle and saved registers; the
arguments and access facts at the entry `t`; the handle below the bound. -/
def Keeps (V : Tables2) (dm : Nat) (n : Nat) (x : GoArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
    Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goC V dm).args x t ∧ (goC V dm).acc x t ∧
    RdOK s.regs.rsp.toBitVec 8 ∧ t.regs.rdi.toBitVec.toNat < n

/-- What holds at the head of an arm (after the five pushes): the stack pointer, the handle in `rbx`, the
registers the arms keep, the arguments and access facts at the entry `t`. -/
def InnerOK (V : Tables2) (dm : Nat) (n : Nat) (x : GoArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbx.toBitVec = t.regs.rdi.toBitVec ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
    Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goC V dm).args x t ∧ (goC V dm).acc x t ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rdi.toBitVec.toNat < n

def OutOK (V : Tables2) (dm : Nat) (x : GoArgs V) (t s : MachineData) (st1 : Store) (img1 : StoreImg2)
    (vi1 : V.Img) (mws1 : NumSt) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goC V dm).args x t ∧ (goC V dm).acc x t ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
    taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st1) ∧
    s.regs.rax.toBitVec.toNat < 2 ^ 32 ∧ StoreImgOK2 st1 img1 ∧ V.ok st1 img1 vi1 ∧
    V.acc t.regs.r14.toBitVec vi1 ∧ Grow2 x.img img1 ∧ AfterW x st1 mws1

def cuts (V : Tables2) (dm : Nat) (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .entry => "ib_target_abs_go"
    | .name _ => "ib_target_abs_go__name"
    | .memo => "ib_target_abs_go__memo"
    | .miss => "ib_target_abs_go__miss"
    | .armProj => "ib_target_abs_go__proj"
    | .armApp => "ib_target_abs_go__app"
    | .armLam => "ib_target_abs_go__lam"
    | .armPi => "ib_target_abs_go__pi"
    | .armLet => "ib_target_abs_go__let"
    | .out .. => "ib_target_abs_go__out"
  pre
    | .entry => fun s => Keeps V dm n x t s
    | .name j => fun s => Keeps V dm n x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        (∃ nm, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.const nm x.lvls) ∧
          s.regs.rdx.toBitVec = BitVec.ofNat 64 nm ∧ nm < 2 ^ 32 ∧
          ∀ i, i < j → x.names.getD i 0 ≠ nm) ∧
        s.regs.rcx.toBitVec = x.ms + BitVec.ofNat 64 (40 * j) ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 j ∧ j ≤ x.p.k
    | .memo => fun s => Keeps V dm n x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rax.toBitVec.toNat % 256 =
          ConLecheX86.Prove.Store.tagOf (.e (x.st.viewE? t.regs.rdi.toBitVec.toNat).get!) ∧
        (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v ∧
          s.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.Store.tagOf (.e v)))
    | .miss => fun s => Keeps V dm n x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v ∧
          s.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.Store.tagOf (.e v))) ∧
        s.regs.rdx.toBitVec = keyA x t ∧ s.regs.rcx.toBitVec = x.pl.off
    | .armProj => fun s => InnerOK V dm n x t s ∧
        ∃ sn i y, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i y)
    | .armApp => fun s => InnerOK V dm n x t s ∧
        ∃ f a, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a)
    | .armLam => fun s => InnerOK V dm n x t s ∧
        ∃ f a, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.lam f a)
    | .armPi => fun s => InnerOK V dm n x t s ∧
        ∃ f a, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.forallE f a)
    | .armLet => fun s => InnerOK V dm n x t s ∧
        ∃ tt vv bb, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE tt vv bb)
    | .out st1 img1 vi1 mws1 => fun s => OutOK V dm x t s st1 img1 vi1 mws1
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goC V dm).pre x t.noMem ∗ R))
    | .name _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goC V dm).pre x t.noMem ∗ R))
    | .memo => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goC V dm).pre x t.noMem ∗ R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goC V dm).pre x t.noMem ∗ R))
    | .armProj => fun _ => SepProp.Satisfies (MissMem x R ra t x.img x.vi x.nst)
    | .armApp => fun _ => SepProp.Satisfies (MissMem x R ra t x.img x.vi x.nst)
    | .armLam => fun _ => SepProp.Satisfies (MissMem x R ra t x.img x.vi x.nst)
    | .armPi => fun _ => SepProp.Satisfies (MissMem x R ra t x.img x.vi x.nst)
    | .armLet => fun _ => SepProp.Satisfies (MissMem x R ra t x.img x.vi x.nst)
    | .out st1 img1 vi1 mws1 => fun s => SepProp.Satisfies (MissMem x R ra t img1 vi1 mws1)
  meas
    | .entry => fun _ => 2 * x.p.k + 8
    | .name j => fun _ => 2 * (x.p.k - j) + 4
    | .memo => fun _ => 3
    | .miss => fun _ => 2
    | .armProj => fun _ => 1
    | .armApp => fun _ => 1
    | .armLam => fun _ => 1
    | .armPi => fun _ => 1
    | .armLet => fun _ => 1
    | .out .. => fun _ => 0

theorem cuts_pre_name (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (j : Nat) :
    (cuts V dm n x R ra t).pre (.name j) s = (Keeps V dm n x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
      (∃ nm, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.const nm x.lvls) ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 nm ∧ nm < 2 ^ 32 ∧
        ∀ i, i < j → x.names.getD i 0 ≠ nm) ∧
      s.regs.rcx.toBitVec = x.ms + BitVec.ofNat 64 (40 * j) ∧
      s.regs.r8.toBitVec = BitVec.ofNat 64 j ∧ j ≤ x.p.k) := rfl

theorem cuts_pre_memo (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) :
    (cuts V dm n x R ra t).pre .memo s = (Keeps V dm n x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
      s.regs.rax.toBitVec.toNat % 256 =
        ConLecheX86.Prove.Store.tagOf (.e (x.st.viewE? t.regs.rdi.toBitVec.toNat).get!) ∧
      (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.Store.tagOf (.e v)))) :=
  rfl

theorem cuts_pre_miss (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) :
    (cuts V dm n x R ra t).pre .miss s = (Keeps V dm n x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
      (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.Store.tagOf (.e v))) ∧
      s.regs.rdx.toBitVec = keyA x t ∧ s.regs.rcx.toBitVec = x.pl.off) := rfl

theorem cuts_pre_proj (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) :
    (cuts V dm n x R ra t).pre .armProj s = (InnerOK V dm n x t s ∧
      ∃ sn i y, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i y)) := rfl

theorem cuts_pre_app (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) :
    (cuts V dm n x R ra t).pre .armApp s = (InnerOK V dm n x t s ∧
      ∃ f a, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a)) := rfl

theorem cuts_pre_lam (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) :
    (cuts V dm n x R ra t).pre .armLam s = (InnerOK V dm n x t s ∧
      ∃ f a, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.lam f a)) := rfl

theorem cuts_pre_pi (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) :
    (cuts V dm n x R ra t).pre .armPi s = (InnerOK V dm n x t s ∧
      ∃ f a, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.forallE f a)) := rfl

theorem cuts_pre_let (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) :
    (cuts V dm n x R ra t).pre .armLet s = (InnerOK V dm n x t s ∧
      ∃ tt vv bb, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE tt vv bb)) := rfl

theorem cuts_pre_out (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) (mws1 : NumSt) :
    (cuts V dm n x R ra t).pre (.out st1 img1 vi1 mws1) s = OutOK V dm x t s st1 img1 vi1 mws1 := rfl

theorem cuts_mem_name (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (j : Nat) (m : DataMem) :
    (cuts V dm n x R ra t).mem (.name j) s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goC V dm).pre x t.noMem ∗ R)) m := rfl

theorem cuts_mem_memo (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (m : DataMem) :
    (cuts V dm n x R ra t).mem .memo s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goC V dm).pre x t.noMem ∗ R)) m := rfl

theorem cuts_mem_miss (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (m : DataMem) :
    (cuts V dm n x R ra t).mem .miss s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goC V dm).pre x t.noMem ∗ R)) m := rfl

theorem cuts_mem_out (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) (mws1 : NumSt)
    (m : DataMem) : (cuts V dm n x R ra t).mem (.out st1 img1 vi1 mws1) s m =
      SepProp.Satisfies (MissMem x R ra t img1 vi1 mws1) m := rfl

omit [XHost] in
/-- Two growths compose. -/
theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := ConLecheX86.Prove.Store.Grow2.comp h1 h2

omit [XHost] in
/-- A kid of a node is below it. -/
theorem kid_lt' {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    {c : Handle} (hc : c ∈ (Node.e v).kids) : c < h :=
  hwf.kids_lt (node_of_viewE hv) c hc

theorem AfterW.ext {V : Tables2} {x : GoArgs V} {st' st'' : Store} {m : NumSt} (h : AfterW x st' m) (hwf : st'.WF) (hl : HolesLive x.holes st') (hx : Ext st' st'') (hwf2 : st''.WF) :
    AfterW x st'' m := ⟨h.1.mono hwf hl hx hwf2, h.2⟩

omit [XHost] in
/-- The two units of a packed word. -/
theorem g1_u64At_pack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD j 0 = BitVec.ofNat 32 a ∧ us.getD (j + 1) 0 = BitVec.ofNat 32 b := by
  have hn := congrArg BitVec.toNat h
  rw [pack_toNat ha hb] at hn
  unfold u64At at hn
  rw [BitVec.toNat_append_eq_mul_add] at hn
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  constructor
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; lia
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- A unit read widened to 64 bits (`movl c(%r15,%rbx,4), %edi`), as the field's value. -/
theorem g1_unit64 {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a)
    (ha : a < 2 ^ 32) : BitVec.setWidth 64 (us.getD j 0#32) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, hf]
  simp only [BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- A 64-bit field (two units) below the old top is kept by a growth. -/
theorem g1_u64At_old {a b : StoreImg2} (h : Grow2 a b) {j : Nat} (hj : j + 1 < a.top) :
    u64At b.us j = u64At a.us j := by
  unfold u64At
  rw [h.old j (by lia), h.old (j + 1) hj]

omit [XHost] in
theorem g1_units_proj (sn i y : Nat) : (Node.e (.proj sn i y)).units = 8 := rfl

omit [XHost] in
theorem g1_units_let (a b c : Nat) : (Node.e (.letE a b c)).units = 8 := rfl

end Go152

end ConLecheX86.F2.Prove.F11.TargetAbs
