import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.DabsArms
import ConLecheX86.Prove.F11.DabsSlot
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbsB
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F11.DabsBSpec
import ConLecheX86.F2.Prove.F11.DabsBModel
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
import ConLecheX86.F2.Prove.F11.DabsGo152Cuts
import ConLecheX86.F2.Prove.F11.DabsModel
import ConLecheX86.F2.Prove.F11.DabsSpec

open Kraken.X64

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
namespace ConLecheX86.F2.Prove.F11.TargetAbsB

open ConLecheX86.F2.Prove.F11.TargetAbs (HolesLive taw)
open ConLecheX86.F2.Prove.F11.TargetAbs.Go152 (IsComp area_top6)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs
namespace Go152

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbsB (code)
variable {names : List Handle} {lvls : Handle} {holes : List Handle}

/-- The slot offset of kind 13 as one offset from the area's base. -/
theorem slot13 (wbase key : BitVec 64) :
    wbase + BitVec.ofNat 64 (16 * slotOf key) + 13631488#64 =
      wbase + BitVec.ofNat 64 (16 * slotOf key + 13631488) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem off_eq (wbase : BitVec 64) {J : Nat} (hJ : J < 2 ^ 64) :
    (wbase + BitVec.ofNat 64 J - wbase).toNat = J := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ]

variable [XHost]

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
    rw [hl]; simp only [kslot, kSlots, aWords, kWords, absKind] at *; lia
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
  have e1 : r + 8#64 = t.regs.rsp.toBitVec - 32#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 16#64 = t.regs.rsp.toBitVec - 24#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 = t.regs.rsp.toBitVec - 16#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 32#64 = t.regs.rsp.toBitVec - 8#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 40#64 = t.regs.rsp.toBitVec := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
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
    | .entry => "ib_target_abs_go_b"
    | .name _ => "ib_target_abs_go_b__name"
    | .memo => "ib_target_abs_go_b__memo"
    | .miss => "ib_target_abs_go_b__miss"
    | .armProj => "ib_target_abs_go_b__proj"
    | .armApp => "ib_target_abs_go_b__app"
    | .armLam => "ib_target_abs_go_b__lam"
    | .armPi => "ib_target_abs_go_b__pi"
    | .armLet => "ib_target_abs_go_b__let"
    | .out .. => "ib_target_abs_go_b__out"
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

/-- The memo area a finished visit left is still right at a larger store (`AbsP.mono`). -/
theorem AfterW.ext {V : Tables2} {x : GoArgs V} {st' st'' : Store} {m : List (BitVec 64)}
    (h : AfterW x st' m) (hwf : st'.WF) (hl : HolesLive x.holes st') (hx : Ext st' st'')
    (hwf2 : st''.WF) : AfterW x st'' m :=
  ⟨h.1, fun i hi hg => (h.2.1 i hi hg).mono hwf hl hx hwf2, h.2.2.1, h.2.2.2⟩

end Go152

end ConLecheX86.F2.Prove.F11.TargetAbsB
