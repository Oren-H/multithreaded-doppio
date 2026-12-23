import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.DabsArms
import ConLecheX86.Prove.F11.DabsSlot
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86Text.F2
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
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs (code code_eq_text)

/-! ## The node's tag, read from the header byte -/

/-- The node shapes the walk memoises (tags 5, 6, 7, 8, 11). -/
def IsComp : NodeE → Prop
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True
  | _ => False

variable {names : List Handle} {lvls : Handle} {holes : List Handle}

/-! ## Addresses and words -/

/-- The slot offset of kind 13 as one offset from the area's base. -/
theorem slot13 (wbase key : BitVec 64) :
    wbase + BitVec.ofNat 64 (16 * slotOf key) + 13631488#64 =
      wbase + BitVec.ofNat 64 (16 * slotOf key + 13631488) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem off_eq (wbase : BitVec 64) {J : Nat} (hJ : J < 2 ^ 64) :
    (wbase + BitVec.ofNat 64 J - wbase).toNat = J := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ]

theorem pack_lo32 {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (pack p q >>> 0)) = BitVec.ofNat 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

/-- The low half of a packed register read without a shift (`movl %r12d, %edi`). -/
theorem pack_lo32' {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (pack p q)) = BitVec.ofNat 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The stack area below `r` as the six words of a miss's frame (five pushes and the callee's return cell) and
the area below them. -/
theorem area_top6 (lo r : BitVec 64) (h : lo.toNat + 48 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - 48#64).toNat - lo.toNat) ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
          (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8))))) := by
  have hr := r.isLt
  have hA : (r - 48#64).toNat = r.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e : r.toNat - lo.toNat = ((r - 48#64).toNat - lo.toNat) + 48 := by omega
  rw [e, memRegion_split lo _ 48 (by omega)]
  have a0 : lo + BitVec.ofNat 64 ((r - 48#64).toNat - lo.toNat) = r - 48#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [a0]
  have s1 : memRegion (r - 48#64) 48 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 40 := by
    have h := memRegion_split (r - 48#64) 8 40 (by omega)
    rw [show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 from by bv_omega] at h
    exact h
  have s2 : memRegion (r - 40#64) 40 = memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 32 := by
    have h := memRegion_split (r - 40#64) 8 32 (by omega)
    rw [show r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 from by bv_omega] at h
    exact h
  have s3 : memRegion (r - 32#64) 32 = memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 24 := by
    have h := memRegion_split (r - 32#64) 8 24 (by omega)
    rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 from by bv_omega] at h
    exact h
  have s4 : memRegion (r - 24#64) 24 = memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 16 := by
    have h := memRegion_split (r - 24#64) 8 16 (by omega)
    rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 from by bv_omega] at h
    exact h
  have s5 : memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
    have h := memRegion_split (r - 16#64) 8 8 (by omega)
    rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 from by bv_omega] at h
    exact h
  rw [s1, s2, s3, s4, s5]

/-- The `dm` bytes a maker's call needs, taken off the top of the area left below the miss's frame. -/
theorem area_dm (lo A : BitVec 64) (dm : Nat) (h : lo.toNat + dm ≤ A.toNat) :
    memRegion lo (A.toNat - lo.toNat) =
      memRegion (A - BitVec.ofNat 64 dm) dm ∗ memRegion lo ((A - BitVec.ofNat 64 dm).toNat - lo.toNat) := by
  have hA := A.isLt
  have hd : dm < 2 ^ 64 := by omega
  have e : (A - BitVec.ofNat 64 dm).toNat = A.toNat - dm := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]; omega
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

private theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → Prop}
    {C : α → β → SepProp} (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

private theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

private theorem wpS_open4 {α β γ δ : Type} {p : Program} {Q : MachineData → Prop}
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

def AfterW {V : Tables2} (x : GoArgs V) (st' : Store) (mws' : List (BitVec 64)) : Prop :=
  mws'.length = aWords ∧ MemoOK (AbsP x.names x.lvls x.holes st') absKind x.gen mws' ∧
    StampsLe x.gen mws' ∧ ∀ k, k < 16 → k ≠ absKind → LiveFrom k x.gen x.ws x.gen mws'

/-- **The put of a finished visit keeps `AfterW`**: kind 13's slot `i` takes the key and the result, every
other kind's slots are untouched, and the stamp written is the generation. -/
theorem AfterW.put {V : Tables2} {x : GoArgs V} {st' : Store} {m : List (BitVec 64)} (h : AfterW x st' m)
    {i : Nat} (hi : i < kSlots) {key : BitVec 64} {res : BitVec 32}
    (hp : AbsP x.names x.lvls x.holes st' key res) :
    AfterW x st' (wPut m (kslot absKind i) key x.gen res) := by
  obtain ⟨hl, hmo, hs, hlv⟩ := h
  have hj : 2 * kslot absKind i + 1 < m.length := by
    rw [hl]; simp only [kslot, kSlots, aWords, kWords, absKind] at *; omega
  refine ⟨by rw [length_wPut]; exact hl, memo_put hmo hl (by decide) hi hp,
    stamps_put hs _ hj key res, ?_⟩
  intro j hj16 hjk
  exact LiveFrom.put_ne (hlv j hj16 hjk) hjk hi key x.gen res

/-- The memo slot of the entry's handle (kind 13). -/
abbrev slotA {V : Tables2} (x : GoArgs V) (t : MachineData) : BitVec 64 :=
  x.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec + 13631488)

/-- The memory while a miss is worked: the five pushed words, the return cell, the store's cells with the image
`img1`, the other tables with `vi1`, the walk words with `mws1`, the lent records, the callee's return cell and
the stack area below it, the frame. -/
def MissMem {V : Tables2} (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img1 : StoreImg2)
    (vi1 : V.Img) (mws1 : List (BitVec 64)) : SepProp :=
  ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotA x t) ∗
    ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
      V.cells t.regs.r14.toBitVec vi1 ∗
      WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws1 ∗ x.ctxCells ∗
      memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat)) ∗ R)

/-- `MissMem` with the five pushed words and the return cell addressed from the stack pointer `r` of the miss. -/
theorem missMem_at {V : Tables2} {x : GoArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {img1 : StoreImg2} {vi1 : V.Img} {mws1 : List (BitVec 64)} {r : BitVec 64}
    (hr : r = t.regs.rsp.toBitVec - 40#64) :
    MissMem x R ra t img1 vi1 mws1 = ((r ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 24#64) ↦₆₄ slotA x t) ∗ ((r + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
      ((r + 40#64) ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
        V.cells t.regs.r14.toBitVec vi1 ∗
        WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws1 ∗ x.ctxCells ∗
        memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat)) ∗ R)) := by
  have e1 : r + 8#64 = t.regs.rsp.toBitVec - 32#64 := by subst hr; bv_omega
  have e2 : r + 16#64 = t.regs.rsp.toBitVec - 24#64 := by subst hr; bv_omega
  have e3 : r + 24#64 = t.regs.rsp.toBitVec - 16#64 := by subst hr; bv_omega
  have e4 : r + 32#64 = t.regs.rsp.toBitVec - 8#64 := by subst hr; bv_omega
  have e5 : r + 40#64 = t.regs.rsp.toBitVec := by subst hr; bv_omega
  rw [e1, e2, e3, e4, e5, hr]; rfl

/-- At the return: the five pushed words and the callee's return cell go back into the stack area. -/
theorem missMem_ret {V : Tables2} {x : GoArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {img1 : StoreImg2} {vi1 : V.Img} {mws1 : List (BitVec 64)} {m : DataMem}
    (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ MissMem x R ra t img1 vi1 mws1) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
        V.cells t.regs.r14.toBitVec vi1 ∗
        WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws1 ∗ x.ctxCells ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  rw [area_top6 _ _ hlo]
  unfold MissMem at h
  have h' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
    (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
      (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) h
  xsep h'

/-- **A return of `ib_target_abs_go`**: what the outcome asks, from the cells after the walk. -/
theorem go_ret {V : Tables2} {dm : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) (mws1 : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
      some (st.regs.rax.toBitVec.toNat, st1))
    (hok : StoreImgOK2 st1 img1) (hvok : V.ok st1 img1 vi1) (hva : V.acc t.regs.r14.toBitVec vi1)
    (hgr : Grow2 x.img img1) (haf : AfterW x st1 mws1) (hres : st.regs.rax.toBitVec.toNat < 2 ^ 32)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
        V.cells t.regs.r14.toBitVec vi1 ∗
        WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws1 ∗ x.ctxCells ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (goC V dm).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact fun h hp => ⟨st1, img1, vi1, mws1, (pure_intro ⟨hrun, hok, hvok, hva, hgr, haf.1, haf.2.1,
    haf.2.2.1, haf.2.2.2⟩) h hp⟩

/-- A give-up of the walk: its end. -/
theorem go_end {V : Tables2} {dm : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (goC V dm).Outcome 0 x R ra t ⟨st, a⟩ := Or.inr ⟨h, hm⟩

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
  | out (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) (mws1 : List (BitVec 64))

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
    (vi1 : V.Img) (mws1 : List (BitVec 64)) : Prop :=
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
        s.regs.rdx.toBitVec = t.regs.rdi.toBitVec ∧ s.regs.rcx.toBitVec = slotA x t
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
    | .armProj => fun _ => SepProp.Satisfies (MissMem x R ra t x.img x.vi x.ws)
    | .armApp => fun _ => SepProp.Satisfies (MissMem x R ra t x.img x.vi x.ws)
    | .armLam => fun _ => SepProp.Satisfies (MissMem x R ra t x.img x.vi x.ws)
    | .armPi => fun _ => SepProp.Satisfies (MissMem x R ra t x.img x.vi x.ws)
    | .armLet => fun _ => SepProp.Satisfies (MissMem x R ra t x.img x.vi x.ws)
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
      s.regs.rdx.toBitVec = t.regs.rdi.toBitVec ∧ s.regs.rcx.toBitVec = slotA x t) := rfl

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
    (t s : MachineData) (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) (mws1 : List (BitVec 64)) :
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
    (t s : MachineData) (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) (mws1 : List (BitVec 64))
    (m : DataMem) : (cuts V dm n x R ra t).mem (.out st1 img1 vi1 mws1) s m =
      SepProp.Satisfies (MissMem x R ra t img1 vi1 mws1) m := rfl

omit [XHost] in
private theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c :=
  ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

omit [XHost] in
/-- A kid of a node is below it. -/
private theorem kid_lt' {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    {c : Handle} (hc : c ∈ (Node.e v).kids) : c < h :=
  hwf.kids_lt (node_of_viewE hv) c hc

/-- The memo area a finished visit left is still right at a larger store (`AbsP.mono`). -/
theorem AfterW.ext {V : Tables2} {x : GoArgs V} {st' st'' : Store} {m : List (BitVec 64)}
    (h : AfterW x st' m) (hwf : st'.WF) (hl : HolesLive x.holes st') (hx : Ext st' st'')
    (hwf2 : st''.WF) : AfterW x st'' m :=
  ⟨h.1, fun i hi hg => (h.2.1 i hi hg).mono hwf hl hx hwf2, h.2.2.1, h.2.2.2⟩

omit [XHost] in
theorem g1_u64At_pack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD j 0 = BitVec.ofNat 32 a ∧ us.getD (j + 1) 0 = BitVec.ofNat 32 b := by
  have hn := congrArg BitVec.toNat h
  rw [pack_toNat ha hb] at hn
  unfold u64At at hn
  rw [BitVec.toNat_append_eq_mul_add] at hn
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  constructor
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- (g1) A unit read widened to 64 bits (`movl c(%r15,%rbx,4), %edi`), as the field's value. -/
theorem g1_unit64 {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a)
    (ha : a < 2 ^ 32) : BitVec.setWidth 64 (us.getD j 0#32) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, hf]
  simp only [BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- (g1) A 64-bit field (two units) below the old top is kept by a growth. -/
theorem g1_u64At_old {a b : StoreImg2} (h : Grow2 a b) {j : Nat} (hj : j + 1 < a.top) :
    u64At b.us j = u64At a.us j := by
  unfold u64At
  rw [h.old j (by omega), h.old (j + 1) hj]

omit [XHost] in
theorem g1_units_proj (sn i y : Nat) : (Node.e (.proj sn i y)).units = 8 := rfl

omit [XHost] in
theorem g1_units_let (a b c : Nat) : (Node.e (.letE a b c)).units = 8 := rfl

theorem r_proj {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (ih : (goCn V dm n).Meets 0 (Kraken.Labels.label! "ib_target_abs_go"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm (n + 1) x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .armProj := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hn1⟩, sn, i, y, hv⟩ := hpre
  obtain ⟨hctx, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hwf := hok.wf
  have hwf2 := hok.wf2
  have har := hok.arena
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hlo : x.lo.toNat + 48 + dm ≤ t.regs.rsp.toBitVec.toNat := by omega
  have h48 : (t.regs.rsp.toBitVec - 48#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hsp8' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hdmlt : dm < 2 ^ 64 := by omega
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  obtain ⟨hs1, hs2⟩ := viewE_span hwf2 har hv
  have hs2' : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by
    rw [g1_units_proj] at hs2; exact hs2
  have htop : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.top := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have h2 := (hwf2.span _ ent he).2
    rw [hn, g1_units_proj] at h2
    rw [hok.top]
    exact h2
  obtain ⟨hfv, hiv⟩ := (viewE_fields har hv : FieldsOK2 x.img.us _ (.e (.proj sn i y)))
  have hdp := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hdp
  have hsnd : (x.st.decodeN sn).isSome := ((opt2_isSome_iff _ _ _).1 hdp).1
  have hyd : (x.st.decodeE y).isSome := ((opt2_isSome_iff _ _ _).1 hdp).2
  obtain ⟨hys, hy3⟩ := echildP hwf hv
  have hy3' : (y : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hy3
  have hsnlt : (sn : Nat) < t.regs.rdi.toBitVec.toNat := kid_lt' hwf hv (by simp [Node.kids])
  simp only [Handle] at hy3' hsnlt
  have hfit : i < 2 ^ 64 := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have hf := hwf.fits _ ent he
    rw [hn] at hf
    simpa only [Node.fits, decide_eq_true_eq] using hf
  have hyN : (BitVec.ofNat 64 y).toNat = y := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsnN : (BitVec.ofNat 64 sn).toNat = sn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hiN : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
  have hsn32 : @LT.lt Nat instLTNat sn (2 ^ 32) := by omega
  have hy32 : @LT.lt Nat instLTNat y (2 ^ 32) := by omega
  obtain ⟨hu2, hu3⟩ := g1_u64At_pack hfv hsn32 hy32
  have hu2' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 sn := by
    rw [hbxN]; exact hu2
  have hu3' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0 = BitVec.ofNat 32 y := by
    rw [hbxN]; exact hu3
  have hiv' : u64At x.img.us (s.regs.rbx.toBitVec.toNat + 6) = BitVec.ofNat 64 i := by
    rw [hbxN]; exact hiv
  have hbx4 : s.regs.rbx.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hbxN]; exact hs2'
  have hbxtop : s.regs.rbx.toBitVec.toNat + 8 ≤ x.img.top := by rw [hbxN]; exact htop
  have hAW : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hAR : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hsa.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  simp only [MissMem, StoreCells2, WalkCells]
  rw [← h14, ← h15]
  xrunH hk
  rw [g1_unit64 hu3' hy32]
  xcallHe ih with x (frame := F)
  case hd => omega
  case hmem =>
    simp only [goCn, goC, StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; bv_omega
  case hdf => xn hdf
  case hargs =>
    simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [h13]; exact hctx, hok, hvok, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb,
      hmok, hmst, hslack⟩, ?_⟩
    · rw [hyN]; omega
    · rw [hyN]; exact hyd
    · rw [hyN]; omega
  case hacc =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8']
    exact ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA.below (by omega)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8']
    exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hrun1, hok1, hvok1, hva1, hgr1, hl1, hmok1, hmst1, hlive1⟩ := hφ
    simp only [StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    have hres' : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goCn, goC] at h; xnorm_at h; exact h
    have hrun1' : taw x.names x.lvls x.holes y x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
      rw [← hyN]; exact hrun1
    have hgt := taw_grows x.names x.lvls x.holes y x.st _ st1 hwf hhl hyd hrun1'
    have hu21 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 sn := by
      rw [← hu2']; exact hgr1.old _ (by omega)
    have hiv1 : u64At img1.us (s.regs.rbx.toBitVec.toNat + 6) = BitVec.ofNat 64 i := by
      rw [← hiv']; exact g1_u64At_old hgr1 (by omega)
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hbx41 : s.regs.rbx.toBitVec.toNat + 8 ≤ img1.us.length := by rw [hlen1]; exact hbx4
    have hsnd1 : (st1.decodeN sn).isSome := by
      obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hsnd
      rw [Link.decodeN_ext hgt.2.1 hnm]; rfl
    have hAW1 : WrOK s.regs.r15.toBitVec (4 * img1.us.length) := by
      rw [hlen1]; exact hsa.2.1
    have hAR1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := RdOK.of_wr hAW1
    rw [area_dm x.lo (t.regs.rsp.toBitVec - 48#64) dm (by rw [h48]; omega)]
    xrunH hk
    rw [g1_unit64 hu21 hsn32, hiv1]
    xcallHe hproj with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      first | xent | xentU
    case hal => xnormt; rw [hsp]; bv_omega
    case hdf => xnormt; try rfl
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨StoreAcc2.of_geom hsa hlen1 hgr1.tabs, hva1, trivial⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hok1, hvok1, hdecl _ _ _ hvok1, ?_, ?_⟩
      · rw [hsnN]; exact hsnd1
      · xnormt
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        exact hgt.2.2
    case hend =>
      intro ra' a' s'' hends hm'
      have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' := by
        refine ⟨Or.inr (Or.inr hends.1), ?_, ?_, hends.2.2.2.2.1, ?_⟩
        · rw [hends.2.2.1]; xn h14
        · rw [hends.2.2.2.1]; xn h15
        · exact ConLecheX86.Prove.Exit.kept_trans
            ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
            hends.2.2.2.2.2
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 _
      refine wpS_open3 (fun st2 img2 vi2 hψ => ?_)
      obtain ⟨hmk, hok2, hvok2, hva2, hgr2, -⟩ := hψ
      simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      xrunH hk
      have hmk' : st1.mkProj2 sn i s'.regs.rax.toBitVec.toNat = some (s2.regs.rax.toBitVec.toNat, st2) := by
        have h := hmk
        xnorm_at h
        rw [hsnN, hiN, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at h
        exact h
      obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hsnd1
      obtain ⟨ee, hee⟩ := Option.isSome_iff_exists.1 hgt.2.2
      obtain ⟨hwf2, hX2, hdec2⟩ := ConLecheX86.Link.mkProj2_spec hgt.1 hnm hee hmk'
      have hrun2 : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
          some (s2.regs.rax.toBitVec.toNat, st2) :=
        taw_proj hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hy3') hrun1' hmk'
      have hres2 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 :=
        handle_lt32 hwf2 (by rw [hdec2]; rfl)
      xcutm (Cut.out st2 img2 vi2 ws1)
      · rw [cuts_pre_out]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hlim, ?_, ?_, hok2, hvok2, ?_,
          grow_trans hgr1 hgr2, ?_⟩
        · xnormt; rw [hsp]
        · xn h13
        · xn h14
        · xn h15
        · xnormt; try rfl
        · refine ⟨?_, ?_, ?_, ?_⟩
          · xn hkept.1
          · xn hkept.2.1
          · xn hkept.2.2.1
          · xn hkept.2.2.2
        · xn hrun2
        · xnormt; omega
        · rw [← h14]; exact hva2
        · exact AfterW.ext ⟨hl1, hmok1, hmst1, hlive1⟩ hgt.1 (HolesLive.ext hhl hgt.2.1) hX2 hwf2
      · rw [cuts_mem_out]
        simp only [MissMem, StoreCells2, WalkCells]
        rw [← h14, ← h15, area_dm x.lo (t.regs.rsp.toBitVec - 48#64) dm (by rw [h48]; omega)]
        xsep hm
      · show 0 < 1
        decide

/-- (g2) A 32-bit field read widened to 64 bits (`movl 4(%r15,%rbx,4), %edi`): the handle itself. -/
theorem g2_widen {f : Nat} (hf : f < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 f) = BitVec.ofNat 64 f := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The app arm** (`ib_target_abs_go__app`): the two children are walked in order (the first result parked in
`r12`), then `st_mk_app` builds the node; the memo area of the second walk is the one the put writes into. -/
theorem r_app {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (hkeep : TablesKeep2 V)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (ih : (goCn V dm n).Meets 0 (Kraken.Labels.label! "ib_target_abs_go"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm (n + 1) x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .armApp := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hn1⟩, f, a, hv⟩ := hpre
  obtain ⟨hctx, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hwf := hok.wf
  have har := hok.arena
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva
  have hAW : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hlo : x.lo.toNat + 48 + dm ≤ t.regs.rsp.toBitVec.toNat := by omega
  have h48 : (t.regs.rsp.toBitVec - 48#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hsp8' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  obtain ⟨hs1, hs2⟩ := viewE_span hok.wf2 har hv
  have hs2' : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hs2
  have htop : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.top := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have h2 := (hwf.span _ ent he).2
    rw [hn] at h2
    rw [hok.top]
    exact h2
  obtain ⟨hw1, hw2⟩ : x.img.us.getD (t.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
      x.img.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := viewE_fields har hv
  have hd2 := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd2
  have hfd : (x.st.decodeE f).isSome := ((opt2_isSome_iff _ _ _).1 hd2).1
  have had : (x.st.decodeE a).isSome := ((opt2_isSome_iff _ _ _).1 hd2).2
  obtain ⟨hfs, has, hf3, ha3⟩ := echild2 hwf hv (Or.inl rfl)
  have hf3' : (f : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hf3
  have ha3' : (a : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := ha3
  simp only [Handle] at hf3' ha3'
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw1' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by rw [hbxN]; exact hw1
  have hw2' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hbxN]; exact hw2
  have hbx3 : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by rw [hbxN]; exact hs2'
  have hbxtop : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.top := by rw [hbxN]; exact htop
  simp only [MissMem, StoreCells2, WalkCells]
  rw [← h14, ← h15]
  xrun hk
  rw [hw1', g2_widen (by omega)]
  xcallHe ih with x (frame := F)
  case hd => omega
  case hmem =>
    simp only [goCn, goC, StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; bv_omega
  case hdf => xn hdf
  case hargs =>
    simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [h13]; exact hctx, hok, hvok, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb,
      hmok, hmst, hslack⟩, ?_⟩
    · rw [hfN]; omega
    · rw [hfN]; exact hfd
    · rw [hfN]; omega
  case hacc =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8']
    exact ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA.below (by omega)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8']
    exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hrun1, hok1, hvok1, hva1, hgr1, hl1, hmok1, hmst1, hlive1⟩ := hφ
    simp only [StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goCn, goC] at h; xnorm_at h; exact h
    have hrun1' : taw x.names x.lvls x.holes f x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
      rw [← hfN]; exact hrun1
    have hgt1 := taw_grows x.names x.lvls x.holes f x.st _ st1 hwf hhl hfd hrun1'
    have hfv1 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
      rw [← hw2']; exact hgr1.old _ (by omega)
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hbx31 : s.regs.rbx.toBitVec.toNat + 3 ≤ img1.us.length := by rw [hlen1]; exact hbx3
    have hAW1 : WrOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hsa.2.1
    have had1 : (st1.decodeE a).isSome := isSome_ext hgt1.2.1 had
    have hhl1 : HolesLive x.holes st1 := HolesLive.ext hhl hgt1.2.1
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs
    xrun hk
    rw [hfv1, g2_widen (by omega)]
    xcallHe ih with ({ x with st := st1, img := img1, vi := vi1, ws := ws1 } : GoArgs V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [goCn, goC, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; rw [hsp]; bv_omega
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨by rw [h13]; exact hctx, hok1, hvok1, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl1, hl1, hwb,
        hmok1, hmst1, hslack⟩, ?_⟩
      · rw [haN]; omega
      · rw [haN]; exact had1
      · rw [haN]; omega
    case hacc =>
      simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      exact ⟨hsa1, hva1, hW, hrctx, hrms, hrhl, hSA.below (by omega)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine wpS_open4 (fun st2 img2 vi2 ws2 hφ2 => ?_)
      obtain ⟨hrun2, hok2, hvok2, hva2, hgr2, hl2, hmok2, hmst2, hlive2⟩ := hφ2
      simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      have hres2' : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by
        have h := hres2; simp only [goCn, goC] at h; xnorm_at h; exact h
      have hrun2' : taw x.names x.lvls x.holes a st1 = some (s2.regs.rax.toBitVec.toNat, st2) := by
        rw [← haN]; exact hrun2
      have hgt2 := taw_grows x.names x.lvls x.holes a st1 _ st2 hgt1.1 hhl1 had1 hrun2'
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs
      have hfd2 : (st2.decodeE s'.regs.rax.toBitVec.toNat).isSome := isSome_ext hgt2.2.1 hgt1.2.2
      xrun hk
      xcallHe happ with
        (⟨st2, img2, s'.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
        (frame := F3)
      case hd => omega
      case hmem =>
        simp only [MkApp.mkAppC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; rw [hsp]; bv_omega
      case hdf => xnormt; try rfl
      case hacc =>
        simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact hsa2
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp8']
        exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
      case hargs =>
        simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hfd2, hgt2.2.2, ?_, ?_⟩
        · xnormt
          simp only [BitVec.toNat_setWidth]
          omega
        · xnormt
          simp only [BitVec.toNat_setWidth]
          omega
      case hend =>
        intro ra' a' s'' hends hm'
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' := by
          refine ⟨Or.inr (Or.inr hends.1), ?_, ?_, hends.2.2.2.2.1, ?_⟩
          · rw [hends.2.2.1]; xn h14
          · rw [hends.2.2.2.1]; xn h15
          · exact ConLecheX86.Prove.Exit.kept_trans
              ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
              hends.2.2.2.2.2
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        refine wpS_open2 (fun st3 img3 hψ => ?_)
        obtain ⟨hmk, hok3, hgr3'⟩ := hψ
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp8']
        xrun hk
        have hmk' : st2.mkApp s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := by
          have h := hmk; xnorm_at h; exact h
        obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd2
        obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hgt2.2.2
        obtain ⟨hwf3, hX3, hdec3⟩ := ConLecheX86.Link.mkApp2_spec hgt2.1 hef hea hmk'
        have hrun3 : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
            some (s3.regs.rax.toBitVec.toNat, st3) :=
          taw_app hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3')
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ha3') hrun1' hrun2' hmk'
        have hres3 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hwf3 (by rw [hdec3]; rfl)
        xcutm (Cut.out st3 img3 vi2 ws2)
        · rw [cuts_pre_out]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hlim, ?_, ?_, hok3, ?_, ?_,
            grow_trans (grow_trans hgr1 hgr2) hgr3', ?_⟩
          · xnormt; rw [hsp]
          · xn h13
          · xn h14
          · xn h15
          · xnormt; try rfl
          · refine ⟨?_, ?_, ?_, ?_⟩
            · xn hkept.1
            · xn hkept.2.1
            · xn hkept.2.2.1
            · xn hkept.2.2.2
          · xn hrun3
          · xnormt; omega
          · exact hkeep.app hmk' hok2 hok3 hgr3' hvok2
          · rw [← h14]; exact hva2
          · exact AfterW.ext ⟨hl2, hmok2, hmst2,
              fun kk hk16 hkk => LiveFrom.trans (hlive1 kk hk16 hkk) (hlive2 kk hk16 hkk)⟩
              hgt2.1 (HolesLive.ext hhl1 hgt2.2.1) hX3 hwf3
        · rw [cuts_mem_out]
          simp only [MissMem, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells]
          rw [← h14, ← h15]
          xsep hm
        · show 0 < 1
          decide

/-- **The lam arm** (`ib_target_abs_go__lam`): the app arm's proof with `st_mk_lam` and `taw_lam`. -/
theorem r_lam {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (hkeep : TablesKeep2 V)
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (ih : (goCn V dm n).Meets 0 (Kraken.Labels.label! "ib_target_abs_go"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm (n + 1) x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .armLam := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hn1⟩, f, a, hv⟩ := hpre
  obtain ⟨hctx, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hwf := hok.wf
  have har := hok.arena
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva
  have hAW : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hlo : x.lo.toNat + 48 + dm ≤ t.regs.rsp.toBitVec.toNat := by omega
  have h48 : (t.regs.rsp.toBitVec - 48#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hsp8' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  obtain ⟨hs1, hs2⟩ := viewE_span hok.wf2 har hv
  have hs2' : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hs2
  have htop : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.top := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have h2 := (hwf.span _ ent he).2
    rw [hn] at h2
    rw [hok.top]
    exact h2
  obtain ⟨hw1, hw2⟩ : x.img.us.getD (t.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
      x.img.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := viewE_fields har hv
  have hd2 := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd2
  have hfd : (x.st.decodeE f).isSome := ((opt2_isSome_iff _ _ _).1 hd2).1
  have had : (x.st.decodeE a).isSome := ((opt2_isSome_iff _ _ _).1 hd2).2
  obtain ⟨hfs, has, hf3, ha3⟩ := echild2 hwf hv (Or.inr (Or.inl rfl))
  have hf3' : (f : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hf3
  have ha3' : (a : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := ha3
  simp only [Handle] at hf3' ha3'
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw1' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by rw [hbxN]; exact hw1
  have hw2' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hbxN]; exact hw2
  have hbx3 : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by rw [hbxN]; exact hs2'
  have hbxtop : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.top := by rw [hbxN]; exact htop
  simp only [MissMem, StoreCells2, WalkCells]
  rw [← h14, ← h15]
  xrun hk
  rw [hw1', g2_widen (by omega)]
  xcallHe ih with x (frame := F)
  case hd => omega
  case hmem =>
    simp only [goCn, goC, StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; bv_omega
  case hdf => xn hdf
  case hargs =>
    simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [h13]; exact hctx, hok, hvok, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb,
      hmok, hmst, hslack⟩, ?_⟩
    · rw [hfN]; omega
    · rw [hfN]; exact hfd
    · rw [hfN]; omega
  case hacc =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8']
    exact ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA.below (by omega)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8']
    exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hrun1, hok1, hvok1, hva1, hgr1, hl1, hmok1, hmst1, hlive1⟩ := hφ
    simp only [StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goCn, goC] at h; xnorm_at h; exact h
    have hrun1' : taw x.names x.lvls x.holes f x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
      rw [← hfN]; exact hrun1
    have hgt1 := taw_grows x.names x.lvls x.holes f x.st _ st1 hwf hhl hfd hrun1'
    have hfv1 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
      rw [← hw2']; exact hgr1.old _ (by omega)
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hbx31 : s.regs.rbx.toBitVec.toNat + 3 ≤ img1.us.length := by rw [hlen1]; exact hbx3
    have hAW1 : WrOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hsa.2.1
    have had1 : (st1.decodeE a).isSome := isSome_ext hgt1.2.1 had
    have hhl1 : HolesLive x.holes st1 := HolesLive.ext hhl hgt1.2.1
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs
    xrun hk
    rw [hfv1, g2_widen (by omega)]
    xcallHe ih with ({ x with st := st1, img := img1, vi := vi1, ws := ws1 } : GoArgs V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [goCn, goC, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; rw [hsp]; bv_omega
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨by rw [h13]; exact hctx, hok1, hvok1, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl1, hl1, hwb,
        hmok1, hmst1, hslack⟩, ?_⟩
      · rw [haN]; omega
      · rw [haN]; exact had1
      · rw [haN]; omega
    case hacc =>
      simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      exact ⟨hsa1, hva1, hW, hrctx, hrms, hrhl, hSA.below (by omega)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine wpS_open4 (fun st2 img2 vi2 ws2 hφ2 => ?_)
      obtain ⟨hrun2, hok2, hvok2, hva2, hgr2, hl2, hmok2, hmst2, hlive2⟩ := hφ2
      simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      have hres2' : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by
        have h := hres2; simp only [goCn, goC] at h; xnorm_at h; exact h
      have hrun2' : taw x.names x.lvls x.holes a st1 = some (s2.regs.rax.toBitVec.toNat, st2) := by
        rw [← haN]; exact hrun2
      have hgt2 := taw_grows x.names x.lvls x.holes a st1 _ st2 hgt1.1 hhl1 had1 hrun2'
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs
      have hfd2 : (st2.decodeE s'.regs.rax.toBitVec.toNat).isSome := isSome_ext hgt2.2.1 hgt1.2.2
      xrun hk
      xcallHe hlam with
        (⟨st2, img2, s'.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
        (frame := F3)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; rw [hsp]; bv_omega
      case hdf => xnormt; try rfl
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact hsa2
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp8']
        exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hfd2, hgt2.2.2, ?_, ?_⟩
        · xnormt
          simp only [BitVec.toNat_setWidth]
          omega
        · xnormt
          simp only [BitVec.toNat_setWidth]
          omega
      case hend =>
        intro ra' a' s'' hends hm'
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' := by
          refine ⟨Or.inr (Or.inr hends.1), ?_, ?_, hends.2.2.2.2.1, ?_⟩
          · rw [hends.2.2.1]; xn h14
          · rw [hends.2.2.2.1]; xn h15
          · exact ConLecheX86.Prove.Exit.kept_trans
              ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
              hends.2.2.2.2.2
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        refine wpS_open2 (fun st3 img3 hψ => ?_)
        obtain ⟨hmk, hok3, hgr3'⟩ := hψ
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp8']
        xrun hk
        have hmk' : st2.mkLam s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := by
          have h := hmk; xnorm_at h; exact h
        obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd2
        obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hgt2.2.2
        obtain ⟨hwf3, hX3, hdec3⟩ := ConLecheX86.Link.mkLam2_spec hgt2.1 hef hea hmk'
        have hrun3 : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
            some (s3.regs.rax.toBitVec.toNat, st3) :=
          taw_lam hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3')
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ha3') hrun1' hrun2' hmk'
        have hres3 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hwf3 (by rw [hdec3]; rfl)
        xcutm (Cut.out st3 img3 vi2 ws2)
        · rw [cuts_pre_out]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hlim, ?_, ?_, hok3, ?_, ?_,
            grow_trans (grow_trans hgr1 hgr2) hgr3', ?_⟩
          · xnormt; rw [hsp]
          · xn h13
          · xn h14
          · xn h15
          · xnormt; try rfl
          · refine ⟨?_, ?_, ?_, ?_⟩
            · xn hkept.1
            · xn hkept.2.1
            · xn hkept.2.2.1
            · xn hkept.2.2.2
          · xn hrun3
          · xnormt; omega
          · exact hkeep.lam hmk' hok2 hok3 hgr3' hvok2
          · rw [← h14]; exact hva2
          · exact AfterW.ext ⟨hl2, hmok2, hmst2,
              fun kk hk16 hkk => LiveFrom.trans (hlive1 kk hk16 hkk) (hlive2 kk hk16 hkk)⟩
              hgt2.1 (HolesLive.ext hhl1 hgt2.2.1) hX3 hwf3
        · rw [cuts_mem_out]
          simp only [MissMem, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells]
          rw [← h14, ← h15]
          xsep hm
        · show 0 < 1
          decide

/-- **The pi arm** (`ib_target_abs_go__pi`): the app arm's proof with `st_mk_pi` and `taw_pi`. -/
theorem r_pi {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (hkeep : TablesKeep2 V)
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (ih : (goCn V dm n).Meets 0 (Kraken.Labels.label! "ib_target_abs_go"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm (n + 1) x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .armPi := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hn1⟩, f, a, hv⟩ := hpre
  obtain ⟨hctx, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hwf := hok.wf
  have har := hok.arena
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva
  have hAW : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hlo : x.lo.toNat + 48 + dm ≤ t.regs.rsp.toBitVec.toNat := by omega
  have h48 : (t.regs.rsp.toBitVec - 48#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hsp8' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  obtain ⟨hs1, hs2⟩ := viewE_span hok.wf2 har hv
  have hs2' : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hs2
  have htop : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.top := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have h2 := (hwf.span _ ent he).2
    rw [hn] at h2
    rw [hok.top]
    exact h2
  obtain ⟨hw1, hw2⟩ : x.img.us.getD (t.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
      x.img.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := viewE_fields har hv
  have hd2 := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd2
  have hfd : (x.st.decodeE f).isSome := ((opt2_isSome_iff _ _ _).1 hd2).1
  have had : (x.st.decodeE a).isSome := ((opt2_isSome_iff _ _ _).1 hd2).2
  obtain ⟨hfs, has, hf3, ha3⟩ := echild2 hwf hv (Or.inr (Or.inr rfl))
  have hf3' : (f : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hf3
  have ha3' : (a : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := ha3
  simp only [Handle] at hf3' ha3'
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw1' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by rw [hbxN]; exact hw1
  have hw2' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hbxN]; exact hw2
  have hbx3 : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by rw [hbxN]; exact hs2'
  have hbxtop : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.top := by rw [hbxN]; exact htop
  simp only [MissMem, StoreCells2, WalkCells]
  rw [← h14, ← h15]
  xrun hk
  rw [hw1', g2_widen (by omega)]
  xcallHe ih with x (frame := F)
  case hd => omega
  case hmem =>
    simp only [goCn, goC, StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; bv_omega
  case hdf => xn hdf
  case hargs =>
    simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [h13]; exact hctx, hok, hvok, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb,
      hmok, hmst, hslack⟩, ?_⟩
    · rw [hfN]; omega
    · rw [hfN]; exact hfd
    · rw [hfN]; omega
  case hacc =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8']
    exact ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA.below (by omega)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8']
    exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hrun1, hok1, hvok1, hva1, hgr1, hl1, hmok1, hmst1, hlive1⟩ := hφ
    simp only [StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goCn, goC] at h; xnorm_at h; exact h
    have hrun1' : taw x.names x.lvls x.holes f x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
      rw [← hfN]; exact hrun1
    have hgt1 := taw_grows x.names x.lvls x.holes f x.st _ st1 hwf hhl hfd hrun1'
    have hfv1 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
      rw [← hw2']; exact hgr1.old _ (by omega)
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hbx31 : s.regs.rbx.toBitVec.toNat + 3 ≤ img1.us.length := by rw [hlen1]; exact hbx3
    have hAW1 : WrOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hsa.2.1
    have had1 : (st1.decodeE a).isSome := isSome_ext hgt1.2.1 had
    have hhl1 : HolesLive x.holes st1 := HolesLive.ext hhl hgt1.2.1
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs
    xrun hk
    rw [hfv1, g2_widen (by omega)]
    xcallHe ih with ({ x with st := st1, img := img1, vi := vi1, ws := ws1 } : GoArgs V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [goCn, goC, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; rw [hsp]; bv_omega
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨by rw [h13]; exact hctx, hok1, hvok1, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl1, hl1, hwb,
        hmok1, hmst1, hslack⟩, ?_⟩
      · rw [haN]; omega
      · rw [haN]; exact had1
      · rw [haN]; omega
    case hacc =>
      simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      exact ⟨hsa1, hva1, hW, hrctx, hrms, hrhl, hSA.below (by omega)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine wpS_open4 (fun st2 img2 vi2 ws2 hφ2 => ?_)
      obtain ⟨hrun2, hok2, hvok2, hva2, hgr2, hl2, hmok2, hmst2, hlive2⟩ := hφ2
      simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      have hres2' : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by
        have h := hres2; simp only [goCn, goC] at h; xnorm_at h; exact h
      have hrun2' : taw x.names x.lvls x.holes a st1 = some (s2.regs.rax.toBitVec.toNat, st2) := by
        rw [← haN]; exact hrun2
      have hgt2 := taw_grows x.names x.lvls x.holes a st1 _ st2 hgt1.1 hhl1 had1 hrun2'
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs
      have hfd2 : (st2.decodeE s'.regs.rax.toBitVec.toNat).isSome := isSome_ext hgt2.2.1 hgt1.2.2
      xrun hk
      xcallHe hpi with
        (⟨st2, img2, s'.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
        (frame := F3)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; rw [hsp]; bv_omega
      case hdf => xnormt; try rfl
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact hsa2
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp8']
        exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hfd2, hgt2.2.2, ?_, ?_⟩
        · xnormt
          simp only [BitVec.toNat_setWidth]
          omega
        · xnormt
          simp only [BitVec.toNat_setWidth]
          omega
      case hend =>
        intro ra' a' s'' hends hm'
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' := by
          refine ⟨Or.inr (Or.inr hends.1), ?_, ?_, hends.2.2.2.2.1, ?_⟩
          · rw [hends.2.2.1]; xn h14
          · rw [hends.2.2.2.1]; xn h15
          · exact ConLecheX86.Prove.Exit.kept_trans
              ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
              hends.2.2.2.2.2
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        refine wpS_open2 (fun st3 img3 hψ => ?_)
        obtain ⟨hmk, hok3, hgr3'⟩ := hψ
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp8']
        xrun hk
        have hmk' : st2.mkForallE s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := by
          have h := hmk; xnorm_at h; exact h
        obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd2
        obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hgt2.2.2
        obtain ⟨hwf3, hX3, hdec3⟩ := ConLecheX86.Link.mkForallE2_spec hgt2.1 hef hea hmk'
        have hrun3 : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
            some (s3.regs.rax.toBitVec.toNat, st3) :=
          taw_pi hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3')
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ha3') hrun1' hrun2' hmk'
        have hres3 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hwf3 (by rw [hdec3]; rfl)
        xcutm (Cut.out st3 img3 vi2 ws2)
        · rw [cuts_pre_out]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hlim, ?_, ?_, hok3, ?_, ?_,
            grow_trans (grow_trans hgr1 hgr2) hgr3', ?_⟩
          · xnormt; rw [hsp]
          · xn h13
          · xn h14
          · xn h15
          · xnormt; try rfl
          · refine ⟨?_, ?_, ?_, ?_⟩
            · xn hkept.1
            · xn hkept.2.1
            · xn hkept.2.2.1
            · xn hkept.2.2.2
          · xn hrun3
          · xnormt; omega
          · exact hkeep.pi hmk' hok2 hok3 hgr3' hvok2
          · rw [← h14]; exact hva2
          · exact AfterW.ext ⟨hl2, hmok2, hmst2,
              fun kk hk16 hkk => LiveFrom.trans (hlive1 kk hk16 hkk) (hlive2 kk hk16 hkk)⟩
              hgt2.1 (HolesLive.ext hhl1 hgt2.2.1) hX3 hwf3
        · rw [cuts_mem_out]
          simp only [MissMem, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells]
          rw [← h14, ← h15]
          xsep hm
        · show 0 < 1
          decide

/-- Two 32-bit halves in one register (`shlq $32, %rax; orq %rax, %r12`), as `pack`. -/
private theorem or_pack {A B : BitVec 64} (ha : A.toNat < 2 ^ 32) (hb : B.toNat < 2 ^ 32) :
    B <<< 32 ||| A = pack A.toNat B.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hv' : B.toNat * 2 ^ 32 < 2 ^ 64 := by
    have : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos 32)
    omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, pack, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hv', Nat.mod_eq_of_lt (by omega : A.toNat + B.toNat * 2 ^ 32 < 2 ^ 64),
    Nat.mul_comm B.toNat (2 ^ 32), ← Nat.two_pow_add_eq_or_of_lt ha]
  omega

/-- The high half of a packed register (`movq %r12, %rsi; shrq $32, %rsi`). -/
private theorem pack_shr32 {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    (pack p q) >>> 32 = BitVec.ofNat 64 q := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, pack_toNat hp hq, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]
  omega

/-- The two halves as the text leaves them in `r12` (`movl %eax, %r12d`, `shlq $32`, `orq`). -/
private theorem r12_pack {u v : BitVec 64} (hu : u.toNat < 2 ^ 32) (hv : v.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 u) ||| v <<< 32 = pack u.toNat v.toNat := by
  have e : BitVec.setWidth 64 (BitVec.setWidth 32 u) = u := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  rw [e]
  first
    | (rw [BitVec.or_comm]; exact or_pack hu hv)
    | (apply BitVec.eq_of_toNat_eq
       rw [BitVec.toNat_or, Nat.lor_comm, ← BitVec.toNat_or]
       exact congrArg BitVec.toNat (or_pack hu hv))

/-- **The let arm** (`ib_target_abs_go__let`): the three children are walked in order (the first two results
packed into `r12`), then `st_mk_let` builds the node. -/
theorem r_let {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (ih : (goCn V dm n).Meets 0 (Kraken.Labels.label! "ib_target_abs_go"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm (n + 1) x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .armLet := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hn1⟩, ty, vv, bb, hv⟩ := hpre
  obtain ⟨hctx, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hwf := hok.wf
  have hwf2 := hok.wf2
  have har := hok.arena
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva
  have hAW : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hAR : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hsa.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hlo : x.lo.toNat + 48 + dm ≤ t.regs.rsp.toBitVec.toNat := by omega
  have h48 : (t.regs.rsp.toBitVec - 48#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hsp8' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; bv_omega
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  obtain ⟨hs1, hs2⟩ := viewE_span hwf2 har hv
  have hs2' : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by
    rw [g1_units_let] at hs2; exact hs2
  have htop : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.top := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have h2 := (hwf2.span _ ent he).2
    rw [hn, g1_units_let] at h2
    rw [hok.top]
    exact h2
  obtain ⟨hfv, hbv⟩ := (viewE_fields har hv : FieldsOK2 x.img.us _ (.e (.letE ty vv bb)))
  have hd3 := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd3
  obtain ⟨htd, hvd, hbd⟩ := (opt3_isSome_iff _ _ _ _).1 hd3
  obtain ⟨hts, hvs, hbs, ht3, hv3, hb3⟩ := echild3 hwf hv
  have ht3' : (ty : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := ht3
  have hv3' : (vv : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hv3
  have hb3' : (bb : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hb3
  simp only [Handle] at ht3' hv3' hb3'
  have htN : (BitVec.ofNat 64 ty).toNat = ty := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvN : (BitVec.ofNat 64 vv).toNat = vv := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbN : (BitVec.ofNat 64 bb).toNat = bb := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ht32 : @LT.lt Nat instLTNat ty (2 ^ 32) := by omega
  have hv32 : @LT.lt Nat instLTNat vv (2 ^ 32) := by omega
  have hb32 : @LT.lt Nat instLTNat bb (2 ^ 32) := by omega
  obtain ⟨hu2, hu3⟩ := g1_u64At_pack hfv ht32 hv32
  obtain ⟨hu6, -⟩ := g1_u64At_pack hbv hb32 (by decide)
  have hu2' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 ty := by
    rw [hbxN]; exact hu2
  have hu3' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0 = BitVec.ofNat 32 vv := by
    rw [hbxN]; exact hu3
  have hu6' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0 = BitVec.ofNat 32 bb := by
    rw [hbxN]; exact hu6
  have hbx4 : s.regs.rbx.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hbxN]; exact hs2'
  have hbxtop : s.regs.rbx.toBitVec.toNat + 8 ≤ x.img.top := by rw [hbxN]; exact htop
  simp only [MissMem, StoreCells2, WalkCells]
  rw [← h14, ← h15]
  xrunH hk
  rw [g1_unit64 hu2' ht32]
  xcallHe ih with x (frame := F)
  case hd => omega
  case hmem =>
    simp only [goCn, goC, StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; bv_omega
  case hdf => xn hdf
  case hargs =>
    simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [h13]; exact hctx, hok, hvok, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb,
      hmok, hmst, hslack⟩, ?_⟩
    · rw [htN]; omega
    · rw [htN]; exact htd
    · rw [htN]; omega
  case hacc =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8']
    exact ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA.below (by omega)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8']
    exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hrun1, hok1, hvok1, hva1, hgr1, hl1, hmok1, hmst1, hlive1⟩ := hφ
    simp only [StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goCn, goC] at h; xnorm_at h; exact h
    have hrun1' : taw x.names x.lvls x.holes ty x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
      rw [← htN]; exact hrun1
    have hgt1 := taw_grows x.names x.lvls x.holes ty x.st _ st1 hwf hhl htd hrun1'
    have hu31 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0 = BitVec.ofNat 32 vv := by
      rw [← hu3']; exact hgr1.old _ (by omega)
    have hu61 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0 = BitVec.ofNat 32 bb := by
      rw [← hu6']; exact hgr1.old _ (by omega)
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hbx41 : s.regs.rbx.toBitVec.toNat + 8 ≤ img1.us.length := by rw [hlen1]; exact hbx4
    have hAW1 : WrOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hsa.2.1
    have hAR1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := RdOK.of_wr hAW1
    have hvd1 : (st1.decodeE vv).isSome := isSome_ext hgt1.2.1 hvd
    have hbd1 : (st1.decodeE bb).isSome := isSome_ext hgt1.2.1 hbd
    have hhl1 : HolesLive x.holes st1 := HolesLive.ext hhl hgt1.2.1
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs
    xrunH hk
    rw [g1_unit64 hu31 hv32]
    xcallHe ih with ({ x with st := st1, img := img1, vi := vi1, ws := ws1 } : GoArgs V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [goCn, goC, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; rw [hsp]; bv_omega
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨by rw [h13]; exact hctx, hok1, hvok1, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl1, hl1,
        hwb, hmok1, hmst1, hslack⟩, ?_⟩
      · rw [hvN]; omega
      · rw [hvN]; exact hvd1
      · rw [hvN]; omega
    case hacc =>
      simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      exact ⟨hsa1, hva1, hW, hrctx, hrms, hrhl, hSA.below (by omega)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine wpS_open4 (fun st2 img2 vi2 ws2 hφ2 => ?_)
      obtain ⟨hrun2, hok2, hvok2, hva2, hgr2, hl2, hmok2, hmst2, hlive2⟩ := hφ2
      simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      have hres2' : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by
        have h := hres2; simp only [goCn, goC] at h; xnorm_at h; exact h
      have hrun2' : taw x.names x.lvls x.holes vv st1 = some (s2.regs.rax.toBitVec.toNat, st2) := by
        rw [← hvN]; exact hrun2
      have hgt2 := taw_grows x.names x.lvls x.holes vv st1 _ st2 hgt1.1 hhl1 hvd1 hrun2'
      have htop1 : x.img.top ≤ img1.top := hgr1.top
      have hgr2' : Grow2 img1 img2 := hgr2
      have hu62 : img2.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0 = BitVec.ofNat 32 bb := by
        rw [← hu61]; exact hgr2'.old (s.regs.rbx.toBitVec.toNat + 6) (by omega)
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hbx42 : s.regs.rbx.toBitVec.toNat + 8 ≤ img2.us.length := by rw [hlen2]; exact hbx41
      have hAW2 : WrOK s.regs.r15.toBitVec (4 * img2.us.length) := by rw [hlen2]; exact hAW1
      have hAR2 : RdOK s.regs.r15.toBitVec (4 * img2.us.length) := RdOK.of_wr hAW2
      have hbd2 : (st2.decodeE bb).isSome := isSome_ext hgt2.2.1 hbd1
      have hhl2 : HolesLive x.holes st2 := HolesLive.ext hhl1 hgt2.2.1
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs
      xrunH hk
      rw [g1_unit64 hu62 hb32]
      xcallHe ih with ({ x with st := st2, img := img2, vi := vi2, ws := ws2 } : GoArgs V) (frame := F3)
      case hd => omega
      case hmem =>
        simp only [goCn, goC, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; rw [hsp]; bv_omega
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨by rw [h13]; exact hctx, hok2, hvok2, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl2, hl2,
          hwb, hmok2, hmst2, hslack⟩, ?_⟩
        · rw [hbN]; omega
        · rw [hbN]; exact hbd2
        · rw [hbN]; omega
      case hacc =>
        simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp8']
        exact ⟨hsa2, hva2, hW, hrctx, hrms, hrhl, hSA.below (by omega)⟩
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp8']
        exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
      case hend =>
        intro ra' a' s'' hends hm'
        have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
          ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 hres3
        refine wpS_open4 (fun st3 img3 vi3 ws3 hφ3 => ?_)
        obtain ⟨hrun3, hok3, hvok3, hva3, hgr3, hl3, hmok3, hmst3, hlive3⟩ := hφ3
        simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
        have hres3' : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := by
          have h := hres3; simp only [goCn, goC] at h; xnorm_at h; exact h
        have hrun3' : taw x.names x.lvls x.holes bb st2 = some (s3.regs.rax.toBitVec.toNat, st3) := by
          rw [← hbN]; exact hrun3
        have hgt3 := taw_grows x.names x.lvls x.holes bb st2 _ st3 hgt2.1 hhl2 hbd2 hrun3'
        have hlen3 : img3.us.length = img2.us.length := hgr3.len
        have hsa3 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img3 :=
          StoreAcc2.of_geom hsa2 hlen3 hgr3.tabs
        have htd3 : (st3.decodeE s'.regs.rax.toBitVec.toNat).isSome :=
          isSome_ext hgt3.2.1 (isSome_ext hgt2.2.1 hgt1.2.2)
        have hvd3 : (st3.decodeE s2.regs.rax.toBitVec.toNat).isSome := isSome_ext hgt3.2.1 hgt2.2.2
        have hgr3' : Grow2 img2 img3 := hgr3
        have hu64 : (BitVec.ofNat 64 s'.regs.rax.toBitVec.toNat).toNat = s'.regs.rax.toBitVec.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hv64 : (BitVec.ofNat 64 s2.regs.rax.toBitVec.toNat).toNat = s2.regs.rax.toBitVec.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hw64 : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat =
            s3.regs.rax.toBitVec.toNat := by
          simp only [BitVec.toNat_setWidth]; omega
        rw [area_dm x.lo (t.regs.rsp.toBitVec - 48#64) dm (by rw [h48]; omega)]
        xrunH hk
        rw [r12_pack hres1 hres2', pack_lo32' (by omega) (by omega),
          pack_shr32 (by omega) (by omega)]
        xcallHe hlet with (⟨st3, img3, vi3⟩ : MkArgs2 V) (frame := F4)
        case hd => omega
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          rw [hsp8']
          first | xent | xentU
        case hal => xnormt; rw [hsp]; bv_omega
        case hdf => xnormt; try rfl
        case hacc =>
          simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hsa3, hva3, trivial⟩
        case hstk =>
          simp only [Reg64s.get64]
          rw [hsp8']
          exact (hSA.below (n := 48) (by omega)).guard (by rw [h48]; omega)
        case hargs =>
          simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hok3, hvok3, ?_, ?_, ?_⟩
          · xnormt; rw [hu64]; exact htd3
          · xnormt; rw [hv64]; exact hvd3
          · xnormt; rw [hw64]; exact hgt3.2.2
        case hend =>
          intro ra' a' s'' hends hm'
          have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' := by
            refine ⟨Or.inr (Or.inr hends.1), ?_, ?_, hends.2.2.2.2.1, ?_⟩
            · rw [hends.2.2.1]; xn h14
            · rw [hends.2.2.2.1]; xn h15
            · exact ConLecheX86.Prove.Exit.kept_trans
                ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
                hends.2.2.2.2.2
          refine Runs.done (Or.inl (go_end hg ?_))
          repeat (replace hm' := any_absorb hm')
          exact hm'
        case hret =>
          intro s4 _
          refine wpS_open3 (fun st4 img4 vi4 hψ => ?_)
          obtain ⟨hmk, hok4, hvok4, hva4, hgr4, -⟩ := hψ
          simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [hsp8']
          xrunH hk
          have hmk' : st3.mkLetE2 s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat
              s3.regs.rax.toBitVec.toNat = some (s4.regs.rax.toBitVec.toNat, st4) := by
            have h := hmk
            xnorm_at h
            rw [hu64, hv64, hw64] at h
            exact h
          obtain ⟨et, het⟩ := Option.isSome_iff_exists.1 htd3
          obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hvd3
          obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 hgt3.2.2
          obtain ⟨hwf4, hX4, hdec4⟩ := ConLecheX86.Link.mkLetE2_spec hgt3.1 het hev heb hmk'
          have hrun4 : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
              some (s4.regs.rax.toBitVec.toNat, st4) :=
            taw_let hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ht3')
              (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hv3')
              (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hb3')
              hrun1' hrun2' hrun3' hmk'
          have hres4 : s4.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hwf4 (by rw [hdec4]; rfl)
          xcutm (Cut.out st4 img4 vi4 ws3)
          · rw [cuts_pre_out]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hlim, ?_, ?_, hok4, hvok4, ?_,
              grow_trans (grow_trans (grow_trans hgr1 hgr2') hgr3') hgr4, ?_⟩
            · xnormt; rw [hsp]
            · xn h13
            · xn h14
            · xn h15
            · xnormt; try rfl
            · refine ⟨?_, ?_, ?_, ?_⟩
              · xn hkept.1
              · xn hkept.2.1
              · xn hkept.2.2.1
              · xn hkept.2.2.2
            · xn hrun4
            · xnormt; omega
            · rw [← h14]; exact hva4
            · exact AfterW.ext ⟨hl3, hmok3, hmst3,
                fun kk hk16 hkk => LiveFrom.trans (hlive1 kk hk16 hkk)
                  (LiveFrom.trans (hlive2 kk hk16 hkk) (hlive3 kk hk16 hkk))⟩
                hgt3.1 (HolesLive.ext hhl2 hgt3.2.1) hX4 hwf4
          · rw [cuts_mem_out]
            simp only [MissMem, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells]
            rw [← h14, ← h15, area_dm x.lo (t.regs.rsp.toBitVec - 48#64) dm (by rw [h48]; omega)]
            xsep hm
          · show 0 < 1
            decide

/-- **The out region** (`ib_target_abs_go__out`): the five pops put the caller's registers and the miss's two
words (the handle, the slot address) back, the three stores write the key, the generation and the result into
the slot, and the return meets the contract — the area after the put still holds kind 13's invariant
(`AfterW.put`) because the visit's result satisfies `AbsP` (`AbsP.of_run`). -/
theorem r_out {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st1 : Store) (img1 : StoreImg2)
    (vi1 : V.Img) (mws1 : List (BitVec 64)) :
    (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) (.out st1 img1 vi1 mws1) := by
  xenter hk
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hrun, hres32, hok1, hvok1, hva1,
    hgr, haf⟩ := hpre
  obtain ⟨-, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb, hmok, hmst, hslack⟩ := id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlo48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hS : WrOK t.regs.r14.toBitVec 4096 := hsa.state
  have hWs : WrOK s.regs.rsp.toBitVec 48 :=
    hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hRs : RdOK s.regs.rsp.toBitVec 48 := RdOK.of_wr hWs
  rw [← h14] at hS
  rw [missMem_at hsp]
  simp only [WalkCells, slotA]
  rw [← h14]
  have hsl : slotOf t.regs.rdi.toBitVec < 65536 := slotOf_lt t.regs.rdi.toBitVec
  have hml' : mws1.length = 2097152 := haf.1
  have hW' : WrOK x.wbase 16777216 := hW
  have hwb' : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  have hJ16 : (16 * slotOf t.regs.rdi.toBitVec + 13631488) % 16 = 0 := by omega
  have hJ2 : 16 * slotOf t.regs.rdi.toBitVec + 13631488 + 16 ≤ 16777216 := by omega
  generalize hJ : 16 * slotOf t.regs.rdi.toBitVec + 13631488 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < mws1.length := by omega
  have hj : J / 16 = kslot absKind (slotOf t.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, absKind]; omega
  rw [tslot_split x.wbase mws1 hJ16 hJl]
  have hAw : WrOK (x.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by omega)]; omega)
  have hAr : RdOK (x.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  xend
  have hm2 : m ⊨ MissMem x R ra t img1 vi1 (wPut mws1 (J / 16) t.regs.rdi.toBitVec x.gen
      (BitVec.setWidth 32 s.regs.rax.toBitVec)) := by
    rw [missMem_at hsp]
    simp only [WalkCells, slotA]
    rw [← h14, hJ, ← tslot_join x.wbase mws1 hJ16 hJl, hA]
    xsep hm
  have hp : AbsP x.names x.lvls x.holes st1 t.regs.rdi.toBitVec
      (BitVec.setWidth 32 s.regs.rax.toBitVec) := by
    have hkey : t.regs.rdi.toBitVec = BitVec.ofNat 64 t.regs.rdi.toBitVec.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt t.regs.rdi.toBitVec.isLt]
    have hr : BitVec.setWidth 32 s.regs.rax.toBitVec =
        BitVec.ofNat 32 s.regs.rax.toBitVec.toNat := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [hkey, hr]
    exact AbsP.of_run hok.wf hhl hrun (Ext.refl st1) hok1.wf hn32 hres32
  refine go_ret st1 img1 vi1 _ ?_ ?_ ?_ ?_ ?_ hok1 hvok1 hva1 hgr
    (hj ▸ AfterW.put haf hsl hp) ?_ (missMem_ret hlo48 hm2)
  · xnormt; rw [hsp]; bv_omega
  · xn hdf
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · xnormt; try rfl
    · xnormt; try rfl
    · xnormt; try rfl
    · xn h13
    · xn h14
    · xn h15
  · refine ⟨?_, ?_, ?_, ?_⟩
    · xn hkept.1
    · xn hkept.2.1
    · xn hkept.2.2.1
    · xn hkept.2.2.2
  · xn hrun
  · xnormt; omega

private theorem tagOf_lt (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) < 256 := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

/-- The tag byte, zero-extended by `movzbl` and then written to a 32-bit register, is the whole of `rax`. -/
private theorem widen_tag {c : Nat} (hc : c < 256) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 c)) = BitVec.ofNat 64 c := by
  first
  | (apply BitVec.eq_of_toNat_eq
     simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc])
  | (apply BitVec.eq_of_toNat_eq
     simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
     omega)

private theorem tag_eq_of {X : BitVec 32} {c d : Nat} (hX : X = BitVec.ofNat 32 c) (hc : c < 256)
    (hd : d < 256) (h : X = BitVec.ofNat 32 d) : c = d := by
  rw [hX] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem tag_ne_of {X : BitVec 32} {c d : Nat} (hX : X = BitVec.ofNat 32 c) (hc : c < 256)
    (hd : d < 256) (h : (X == BitVec.ofNat 32 d) = false) : c ≠ d := by
  intro e; subst e; rw [hX] at h; simp at h

/-- A compound shape from its tag. -/
private theorem comp_of_tag' {v : NodeE} (h : ConLecheX86.Prove.Store.tagOf (.e v) = 5 ∨
    ConLecheX86.Prove.Store.tagOf (.e v) = 6 ∨ ConLecheX86.Prove.Store.tagOf (.e v) = 7 ∨
    ConLecheX86.Prove.Store.tagOf (.e v) = 8 ∨ ConLecheX86.Prove.Store.tagOf (.e v) = 11) :
    IsComp v := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp]

private theorem const_of_tag {v : NodeE} (h : ConLecheX86.Prove.Store.tagOf (.e v) = 4) :
    ∃ nm us, v = .const nm us := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

private theorem zext32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 r) = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

private theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The node behind a view, as the cut's `.get!` reads it. -/
private theorem view_get {st : Store} {v : NodeE} {s t : MachineData}
    (hv : st.viewE? s.regs.rdi.toBitVec.toNat = some v) (hrdi : s.regs.rdi = t.regs.rdi) :
    (st.viewE? t.regs.rdi.toBitVec.toNat).get! = v := by
  rw [← hrdi, hv]; rfl

/-- The tag byte of unit `h` as a 32-bit value (`movzbl 0(%r15,%rdi,4), %eax`). -/
theorem g3_tag32 {us : List (BitVec 32)} {h c : Nat} (ht : (us.getD h 0).toNat % 256 = c) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 c := by
  have hc : c < 256 := by rw [← ht]; exact Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem g3_setWidth8_eq (w : BitVec 32) : BitVec.setWidth 8 w = BitVec.ofNat 8 (w.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

/-- An expression node takes at least three units. -/
theorem g3_units_ge (v : NodeE) : 3 ≤ (Node.e v).units := by
  have := words_e_ge v
  unfold Node.units; split <;> omega

/-- A unit read by `movl c(%r15,%rdi,4)`, zero-extended into the 64-bit register. -/
theorem g3_unit64 {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a)
    (ha : a < 2 ^ 32) : BitVec.setWidth 64 (us.getD j 0#32) = BitVec.ofNat 64 a := by
  rw [show (0#32 : BitVec 32) = 0 from rfl, hf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem g3_u64At_pack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD j 0 = BitVec.ofNat 32 a ∧ us.getD (j + 1) 0 = BitVec.ofNat 32 b := by
  have hn := congrArg BitVec.toNat h
  rw [ConLecheX86.Prove.Store.pack_toNat ha hb] at hn
  unfold u64At at hn
  rw [BitVec.toNat_append_eq_mul_add] at hn
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  constructor
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega

/-- A constant node takes at least four units (its name and levels at units `h+2`, `h+3`). -/
theorem g3_const_units (nm us : Handle) : 4 ≤ (Node.e (.const nm us)).units := by
  have := words_e_ge (.const nm us)
  have hs : (Node.e (.const nm us)).small = false := rfl
  simp only [Node.units, hs, Bool.false_eq_true, ite_false]
  omega

/-- At a give-up of the stack guard: the walk's exhausted end. -/
theorem go_exh152 {V : Tables2} {dm : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64}
    {t s : MachineData} {m : DataMem} (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s) (hm : m ⊨ anyHeap ∗ R) :
    (goC V dm).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- At a give-up: any heap, the caller's frame `R` kept. -/
private theorem any_of152 {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) :
    m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

theorem keeps_of {V : Tables2} {dm n : Nat} {x : GoArgs V} {t s s' : MachineData}
    (h : Keeps V dm n x t s) (hsp : s'.regs.rsp = s.regs.rsp) (hdi : s'.regs.rdi = s.regs.rdi)
    (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12)
    (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = s.df) (hk1 : X86WP.Mech.keptC 0 = 0) (hk2 : X86WP.Mech.keptC 1 = 0)
    (hk3 : X86WP.Mech.keptC 2 = 0) (hk4 : X86WP.Mech.keptC 3 = 0) : Keeps V dm n x t s' := by
  obtain ⟨a1, a2, ⟨b1, b2, b3, b4, b5, b6⟩, a4, ⟨k1, k2, k3, k4⟩, a6, a7, a8, a9, a10⟩ := h
  refine ⟨hsp.trans a1, hdi.trans a2, ⟨hbx.trans b1, hbp.trans b2, h12.trans b3, h13.trans b4,
    h14.trans b5, h15.trans b6⟩, hdf.trans a4,
    ⟨hk1.trans k1, hk2.trans k2, hk3.trans k3, hk4.trans k4⟩, ?_, a7, a8, ?_, a10⟩
  · rw [hsp]; exact a6
  · rw [hsp]; exact a9

theorem r_entry152 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hE := hpre
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hn⟩ := hpre
  obtain ⟨h13, hio, hvok, h32, hdec, hmsn, hk32, hl32, hhl, hhd, hml, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrc, hrm, hrh, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  rw [← hrdi] at h32 hdec hn
  have har := hio.arena
  have hwf := hio.wf
  have hwf2 := hio.wf2
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hspan := viewE_span hwf2 har hv
  have hw3 := g3_units_ge v
  have htag := viewE_tag har hv
  have hsa0 := hsa
  rw [← h14, ← h15] at hsa
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hRS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hsa.1
  have hB : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hRB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hsa.2.1
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.img.us.length := hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hr13 : s.regs.r13.toBitVec = x.ctx := by rw [h13']; exact h13
  have hX := g3_tag32 htag
  have hcl : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].length = 5 :=
    rfl
  simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
  rw [← h14, ← h15, ← hr13]
  rw [← hr13] at hrc
  xrun hk
  ·
    xend
    exact go_exh152 (dm := dm) h14 h15 hdf hkept (any_of152 (by xent) hm)
  ·
    rename_i hT
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) hT
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, v, hrdi ▸ hv,
        comp_of_tag' (by omega), ?_⟩
      · xnormt
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
        exact this
      · xnormt
        rw [view_get hv hrdi]
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        simp only [BitVec.toNat_setWidth]
        omega
      · xnormt
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        rw [g3_setWidth8_eq, htag]
        exact widen_tag (tagOf_lt v)
    · rw [cuts_mem_memo]
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      xnormt
      rw [← h14, ← h15, ← hr13]
      exact hm
    · show (3 : Nat) < 2 * x.p.k + 8
      omega
  ·
    rename_i hT
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) hT
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, v, hrdi ▸ hv,
        comp_of_tag' (by omega), ?_⟩
      · xnormt
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
        exact this
      · xnormt
        rw [view_get hv hrdi]
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        simp only [BitVec.toNat_setWidth]
        omega
      · xnormt
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        rw [g3_setWidth8_eq, htag]
        exact widen_tag (tagOf_lt v)
    · rw [cuts_mem_memo]
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      xnormt
      rw [← h14, ← h15, ← hr13]
      exact hm
    · show (3 : Nat) < 2 * x.p.k + 8
      omega
  ·
    rename_i hT
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) hT
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, v, hrdi ▸ hv,
        comp_of_tag' (by omega), ?_⟩
      · xnormt
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
        exact this
      · xnormt
        rw [view_get hv hrdi]
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        simp only [BitVec.toNat_setWidth]
        omega
      · xnormt
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        rw [g3_setWidth8_eq, htag]
        exact widen_tag (tagOf_lt v)
    · rw [cuts_mem_memo]
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      xnormt
      rw [← h14, ← h15, ← hr13]
      exact hm
    · show (3 : Nat) < 2 * x.p.k + 8
      omega
  ·
    rename_i hT
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) hT
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, v, hrdi ▸ hv,
        comp_of_tag' (by omega), ?_⟩
      · xnormt
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
        exact this
      · xnormt
        rw [view_get hv hrdi]
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        simp only [BitVec.toNat_setWidth]
        omega
      · xnormt
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        rw [g3_setWidth8_eq, htag]
        exact widen_tag (tagOf_lt v)
    · rw [cuts_mem_memo]
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      xnormt
      rw [← h14, ← h15, ← hr13]
      exact hm
    · show (3 : Nat) < 2 * x.p.k + 8
      omega
  ·
    rename_i hT
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) hT
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, v, hrdi ▸ hv,
        comp_of_tag' (by omega), ?_⟩
      · xnormt
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
        exact this
      · xnormt
        rw [view_get hv hrdi]
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        simp only [BitVec.toNat_setWidth]
        omega
      · xnormt
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        rw [g3_setWidth8_eq, htag]
        exact widen_tag (tagOf_lt v)
    · rw [cuts_mem_memo]
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      xnormt
      rw [← h14, ← h15, ← hr13]
      exact hm
    · show (3 : Nat) < 2 * x.p.k + 8
      omega
  ·
    rename_i hg h5 h4 h6 h7 h8 h11
    have n5 := tag_ne_of hX (tagOf_lt v) (by decide) h5
    have n4 := tag_ne_of hX (tagOf_lt v) (by decide) h4
    have n6 := tag_ne_of hX (tagOf_lt v) (by decide) h6
    have n7 := tag_ne_of hX (tagOf_lt v) (by decide) h7
    have n8 := tag_ne_of hX (tagOf_lt v) (by decide) h8
    have n11 := tag_ne_of hX (tagOf_lt v) (by decide) h11
    have hrun := taw_leaf (names := x.names) (lvls := x.lvls) (holes := x.holes) hv n4 n5 n6 n7 n8 n11
    xend
    refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
      ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
    · xnormt; rw [hsp]
    · xn hdf
    · exact ⟨hbx, hbp, h12, h13', h14, h15⟩
    · exact hkept
    · xnormt
      rw [zext32 h32, ← hrdi]
      exact hrun
    · xnormt; rw [zext32 h32]; exact h32
    · simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13]
      rw [hsp] at hm
      exact hm
  ·
    rename_i hg h5 h4
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) h4
    obtain ⟨nm, us, rfl⟩ := const_of_tag hc
    have hf : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = pack nm us := viewE_fields har hv
    obtain ⟨hnl, hul⟩ := const_kids_lt hwf hv
    have hnl' : @LT.lt Nat instLTNat nm s.regs.rdi.toBitVec.toNat := hnl
    have hul' : @LT.lt Nat instLTNat us s.regs.rdi.toBitVec.toNat := hul
    have hnm32 : @LT.lt Nat instLTNat nm (2 ^ 32) := by omega
    have hus32 : @LT.lt Nat instLTNat us (2 ^ 32) := by omega
    obtain ⟨hf2, hf3⟩ := g3_u64At_pack hf hnm32 hus32
    have hf3' : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0 = BitVec.ofNat 32 us := hf3
    have hU := g3_unit64 hf3' hus32
    have hL2 : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].getD 2 0#64 =
      BitVec.ofNat 64 x.lvls := rfl
    have hu6 := g3_const_units nm us
    have hix2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
    have hix3 : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by omega
    xrun hk
    ·
      rename_i hus _
      rw [hU, hL2] at hus
      have hl32' : @LT.lt Nat instLTNat x.lvls (2 ^ 32) := hl32
      have hul : us = x.lvls := ofNat64_inj (by omega) (by omega) hus
      subst hul
      xcutm (Cut.name 0)
      · rw [cuts_pre_name]
        refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_,
          ⟨nm, hrdi ▸ hv, ?_, hnm32, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, ?_, ?_,
          Nat.zero_le _⟩
        · xnormt
          have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
          exact this
        · xnormt
          exact g3_unit64 hf2 hnm32
        · xnormt
          rfl
        · first | rfl | (xnormt; rfl)
      · rw [cuts_mem_name]
        simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
        xnormt
        rw [← h14, ← h15, ← hr13]
        exact hm
      · show (2 : Nat) * (x.p.k - 0) + 4 < 2 * x.p.k + 8
        omega
    ·
      rename_i hus
      rw [hU, hL2] at hus
      have hne : us ≠ x.lvls := fun e => by subst e; simp at hus
      have hrun : taw x.names x.lvls x.holes s.regs.rdi.toBitVec.toNat x.st = some (s.regs.rdi.toBitVec.toNat, x.st) := by
        rw [taw_const hv, constVal_ne hne]
      xend
      refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
        ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
      · xnormt; rw [hsp]
      · xn hdf
      · exact ⟨hbx, hbp, h12, h13', h14, h15⟩
      · exact hkept
      · xnormt
        rw [zext32 h32, ← hrdi]
        exact hrun
      · xnormt; rw [zext32 h32]; exact h32
      · simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
        rw [← h14, ← h15, ← hr13]
        rw [hsp] at hm
        exact hm

/-- The MS entry `j` (word `5 j` of the member array) as one read-only cell at `q = ms + 40 j`. -/
private theorem ms_cell (a q : BitVec 64) (ws : List (BitVec 64)) (j : Nat)
    (hq : q = a + BitVec.ofNat 64 (40 * j)) (hi : 5 * j < ws.length) :
    (a ↦₆₄ᵣ* ws) = (a ↦₆₄ᵣ* ws.take (5 * j)) ∗ (q ↦₆₄ᵣ ws.getD (5 * j) 0#64) ∗
      ((q + 8#64) ↦₆₄ᵣ* ws.drop (5 * j + 1)) := by
  have e : a + BitVec.ofNat 64 (5 * j) * 8#64 = q := by
    rw [hq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [ConLecheX86.WordArrays.wordsRO_split a ws (5 * j) hi, e]

private theorem names_length (p : Ind.BlockShape) : p.memberNames.length = p.k := by
  simp [Ind.BlockShape.memberNames, Ind.BlockShape.k]

private theorem holes_getD (hv : List (BitVec 32)) {j : Nat} (hj : j < hv.length) :
    (IbList.hs hv).getD j 0 = (hv.getD j 0#32).toNat := by
  simp only [IbList.hs, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

private theorem holes_length (hv : List (BitVec 32)) : (IbList.hs hv).length = hv.length := by
  simp [IbList.hs]

theorem r_name152 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) (.name j) := by
  xenter hk
  obtain ⟨hE, hlim, ⟨nm, hv, hrdx, hnm32N, hne⟩, hrcx, hr8, hjk⟩ := hpre
  have hnm32 : @LT.lt Nat instLTNat nm (2 ^ 32) := by
    first | exact hnm32N | simp only [Handle] at hnm32N ⊢; omega
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hn⟩ := id hE
  obtain ⟨h13, hio, hvok, h32, hdec, hmsn, hk32, hl32, hhl, hhd, hml, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrc, hrm, hrh, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  rw [← hrdi] at h32 hdec hn hv
  have hr13 : s.regs.r13.toBitVec = x.ctx := by rw [h13']; exact h13
  have hcl : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].length = 5 :=
    rfl
  have hmsl : x.msw.length = 5 * x.p.k := hmsn.1
  have hj32 : j < 2 ^ 32 := by omega
  simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
  rw [← h14, ← h15, ← hr13]
  rw [← hr13] at hrc
  have hrun := taw_const (names := x.names) (lvls := x.lvls) (holes := x.holes) hv
  have hL1 : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].getD 1 0#64 =
    BitVec.ofNat 64 x.p.k := rfl
  xrun hk
  ·
    rename_i hk8
    rw [hL1, hr8] at hk8
    have hjk' : j < x.p.k := by
      have : j ≠ x.p.k := fun e => by rw [e] at hk8; simp at hk8
      omega
    have hr8n : s.regs.r8.toBitVec.toNat = j := by rw [hr8, BitVec.toNat_ofNat]; omega
    have hrdx32 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat = nm := by
      rw [hrdx, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hname : (BitVec.setWidth 32 (x.msw.getD (5 * j) 0#64)).toNat = x.names.getD j 0 := hmsn.2 j hjk'
    rw [ms_cell x.ms s.regs.rcx.toBitVec x.msw j hrcx (by omega)]
    have hrdc : RdOK s.regs.rcx.toBitVec 8 := by rw [hrcx]; exact hrm.sub (40 * j) 8 (by omega)
    have hL3 : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].getD 3 0#64 =
      x.hl := rfl
    have hL4 : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].getD 4 0#64 =
      BitVec.ofNat 64 x.hv.length := rfl
    xrun hk
    ·
      rename_i hT
      have hnj : x.names.getD j 0 ≠ nm := by
        intro e; apply beq_eq_false_iff_ne.1 hT
        apply BitVec.eq_of_toNat_eq; rw [hrdx32, hname, e]
      xcutm (Cut.name (j + 1))
      · rw [cuts_pre_name]
        refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_,
          ⟨nm, hrdi ▸ hv, ?_, hnm32N, ?_⟩, ?_, ?_, by omega⟩
        · xnormt; exact hlim
        · xnormt; exact hrdx
        · intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
          · exact hne i h
          · subst h; exact hnj
        · xnormt; rw [hrcx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
        · xnormt; rw [hr8, BitVec.ofNat_add_ofNat]
      · rw [cuts_mem_name]
        simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
        xnormt
        rw [← h14, ← h15, ← hr13, ms_cell x.ms s.regs.rcx.toBitVec x.msw j hrcx (by omega)]
        exact hm
      · show (2 : Nat) * (x.p.k - (j + 1)) + 4 < 2 * (x.p.k - j) + 4
        omega
    ·
      rename_i heq hlt
      rw [hL4] at hlt
      have hjh : j < x.hv.length := by
        simp only [BitVec.ult, decide_eq_true_eq, hr8n, BitVec.toNat_ofNat] at hlt; omega
      have hnj : x.names.getD j 0 = nm := by rw [← hname, ← hrdx32, heq]
      rw [hL3, words32RO_splitB x.hl s.regs.r8.toBitVec x.hv (by rw [hr8n]; exact hjh)]
      have hrdh : RdOK (x.hl + s.regs.r8.toBitVec * 4#64) 4 := by
        have e : s.regs.r8.toBitVec * 4#64 = BitVec.ofNat 64 (4 * j) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, hr8n]; simp only [BitVec.toNat_ofNat]; omega
        rw [e]; exact hrh.sub (4 * j) 4 (by omega)
      xrun hk
      xend
      have hval := constVal_found (names := x.names) (lvls := x.lvls) (holes := x.holes)
        (e := s.regs.rdi.toBitVec.toNat) (by rw [names_length]; exact hjk') hnj
        (fun i hi => hne i hi) (by rw [holes_length]; exact hjh)
      refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
        ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
      · xnormt; rw [hsp]
      · xn hdf
      · exact ⟨hbx, hbp, h12, h13', h14, h15⟩
      · exact hkept
      · xnormt
        rw [← hrdi, hrun, hval, holes_getD x.hv hjh, hr8n, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by have := (x.hv.getD j 0#32).isLt; omega)]
      · xnormt; rw [hr8n, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.hv.getD j 0#32).isLt; omega)]
        exact (x.hv.getD j 0#32).isLt
      · simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
        rw [← h14, ← h15, ← hr13, ms_cell x.ms s.regs.rcx.toBitVec x.msw j hrcx (by omega),
          words32RO_splitB x.hl s.regs.r8.toBitVec x.hv (by rw [hr8n]; exact hjh)]
        rw [hsp] at hm
        exact hm
    ·
      rename_i heq hge
      rw [hL4] at hge
      have hjh : x.hv.length ≤ j := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hr8n, BitVec.toNat_ofNat] at hge; omega
      have hnj : x.names.getD j 0 = nm := by rw [← hname, ← hrdx32, heq]
      have hval := constVal_found_out (names := x.names) (lvls := x.lvls) (holes := x.holes)
        (e := s.regs.rdi.toBitVec.toNat) (by rw [names_length]; exact hjk') hnj
        (fun i hi => hne i hi) (by rw [holes_length]; exact hjh)
      xend
      refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
        ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
      · xnormt; rw [hsp]
      · xn hdf
      · exact ⟨hbx, hbp, h12, h13', h14, h15⟩
      · exact hkept
      · xnormt
        rw [zext32 h32, ← hrdi, hrun, hval]
      · xnormt; rw [zext32 h32]; exact h32
      · simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
        rw [← h14, ← h15, ← hr13, ms_cell x.ms s.regs.rcx.toBitVec x.msw j hrcx (by omega)]
        rw [hsp] at hm
        exact hm
  ·
    rename_i hk8
    rw [hL1, hr8] at hk8
    have hjk' : j = x.p.k := ofNat64_inj (by omega) (by omega) hk8
    have hval := constVal_none (names := x.names) (lvls := x.lvls) (holes := x.holes)
      (e := s.regs.rdi.toBitVec.toNat) (n := nm) (fun i hi => hne i (by rw [names_length] at hi; omega))
    xend
    refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
      ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
    · xnormt; rw [hsp]
    · xn hdf
    · exact ⟨hbx, hbp, h12, h13', h14, h15⟩
    · exact hkept
    · xnormt
      rw [zext32 h32, ← hrdi, hrun, hval]
    · xnormt; rw [zext32 h32]; exact h32
    · simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13]
      rw [hsp] at hm
      exact hm

/-! ## The theorem -/

/-- **`ib_target_abs_go` meets `goCn V dm n`** for every bound `n`: by induction on `n`, the five regions of
`cuts` close every path of the code, and the recursive calls of a miss use the contract at the smaller bound. -/
theorem goCn_meets {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))

    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (hentry : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .entry)
    (hname : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) (.name j))
    (hmemo : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .memo)
    (hmiss : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .miss)
    : ∀ n, (goCn V dm n).Meets 0 (Kraken.Labels.label! "ib_target_abs_go") := by
  intro n
  induction n with
  | zero =>
    intro x R ra t _ hargs _ _
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | succ n ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V dm (n + 1) x R ra t).runs_label (fun
      | .entry => hentry (n + 1) x R ra t
      | .name j => hname (n + 1) x R ra t j
      | .memo => hmemo (n + 1) x R ra t
      | .miss => hmiss (n + 1) x R ra t
      | .armProj => r_proj hk V dm n hkeep hdecl hproj ih x R ra t
      | .armApp => r_app hk V dm n hkeep happ ih x R ra t
      | .armLam => r_lam hk V dm n hkeep hlam ih x R ra t
      | .armPi => r_pi hk V dm n hkeep hpi ih x R ra t
      | .armLet => r_let hk V dm n hkeep hdecl hlet ih x R ra t
      | .out st1 img1 vi1 mws1 => r_out hk V dm (n + 1) x R ra t st1 img1 vi1 mws1)
      .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1,
        hacc, hstk.ret (by decide), hargs.2⟩ hmem

/-- **`ib_target_abs_go` meets `goC V dm`**:
the code the reader reads from the pinned text of `ib_target_abs`, placed
anywhere in any host program, meets the walk's contract with reservation 0, given the five makers' contracts. -/
theorem ib_target_abs_go_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))

    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (hentry : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .entry)
    (hname : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) (.name j))
    (hmemo : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .memo)
    (hmiss : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .miss)
    : (goC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact goCn_meets (code_eq_text ▸ hk) V dm hkeep hdecl happ hlam hpi hlet hproj hentry hname hmemo
    hmiss (t.regs.rdi.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

/-- **`ib_target_abs_go` meets `goC V dm`** with the entry region and the names loop taken from this file
(`r_entry152`, `r_name152`): only the memo probe and the miss are left as hypotheses. -/
theorem ib_target_abs_go_meets_em {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))

    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (hmemo : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .memo)
    (hmiss : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .miss) :
    (goC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_go") :=
  ib_target_abs_go_meets hk V dm hkeep hdecl happ hlam hpi hlet hproj
    (fun n x R ra t => r_entry152 (code_eq_text ▸ hk) V dm n x R ra t)
    (fun n x R ra t j => r_name152 (code_eq_text ▸ hk) V dm n x R ra t j) hmemo hmiss

end Go152

end ConLecheX86.F2.Prove.F11.TargetAbs
