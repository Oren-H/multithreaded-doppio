import ConLecheX86.F2.Prove.Walk.LiftGoEnds
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Walk.LiftLooseCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftLoose
open_if_ns ConLecheX86.Prove.Walk.LiftLoose
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftLoose

open ConLecheX86.F2.Prove.Walk.LiftCode
open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost]

def liftLooseC' (V : Tables2) (m dd : Nat) : Contract (LooseArgs V) :=
  { liftLooseC V m dd with
    args := fun x t => (liftLooseC V m dd).args x t ∧ 16 ≤ t.regs.rsp.toBitVec.toNat }

/-- **The stronger contract of `lift_loose`**: `liftLooseC'` whose post says of every other kind that all its stamped
slots are kept (`LiveKept`), and that the generation is the entry's or at least 1. -/
def liftLooseKC (V : Tables2) (m dd : Nat) : Contract (LooseArgs V) :=
  { liftLooseC' V m dd with
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
      ∃∗ ws' : List (BitVec 64),
      ⌜liftLBWF2 memoAlways x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat =
          some (s.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
        ws'.length = aWords ∧ StampsLe gen' ws' ∧
        (∀ k, k < 16 → k ≠ liftKind → LiveKept k x.gen x.ws gen' ws') ∧ (gen' = x.gen ∨ 1 ≤ gen'.toNat)⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        LiftCells t.regs.r14.toBitVec x.lim gen' x.wbase ws') }

/-- The facts of the entry `t` (register-free in `s`). -/
def LooseEntry (V : Tables2) (m dd : Nat) (x : LooseArgs V) (t : MachineData) : Prop :=
  (liftLooseKC V m dd).args x t ∧ (liftLooseKC V m dd).acc x t ∧ StackOK (dd + 16) t ∧ dd + 16 < 2 ^ 64 ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The memory at a cut: the return cell, the whole reservation, the walk's cells at the generation `g` and the
area `ws`, the caller's frame. -/
def LooseMem (V : Tables2) (dd : Nat) (x : LooseArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : BitVec 32) (ws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
      LiftCells t.regs.r14.toBitVec x.lim g x.wbase ws) ∗ R)

def looseCuts (V : Tables2) (m dd : Nat) (x : LooseArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ConLecheX86.Prove.Walk.LiftLoose.LooseCut where
  lab
    | .entry => "lift_loose" | .go => "lift_loose__go" | .run .. => "lift_loose__run"
  pre
    | .entry => fun s => ConLecheX86.Prove.Walk.LiftLoose.LooseRegs t s ∧ LooseEntry V m dd x t
    | .go => fun s => ConLecheX86.Prove.Walk.LiftLoose.LooseRegs t s ∧ LooseEntry V m dd x t ∧ t.regs.rsi.toBitVec.toNat ≠ 0 ∧
        lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = false
    | .run g ws => fun s => ConLecheX86.Prove.Walk.LiftLoose.LooseRegs t s ∧ LooseEntry V m dd x t ∧ t.regs.rsi.toBitVec.toNat ≠ 0 ∧
        lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = false ∧
        t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rdx.toBitVec.toNat < satLbr ∧ ws.length = aWords ∧
        MemoOK (LiftP t.regs.rsi.toBitVec.toNat x.st) liftKind g ws ∧ StampsLe g ws ∧
        (∀ k, k < 16 → k ≠ liftKind → LiveKept k x.gen x.ws g ws) ∧ 1 ≤ g.toNat
  mem
    | .entry | .go => fun _ => SepProp.Satisfies (LooseMem V dd x R ra t x.gen x.ws)
    | .run g ws => fun _ => SepProp.Satisfies (LooseMem V dd x R ra t g ws)
  meas
    | .entry => fun _ => 3 | .go => fun _ => 2 | .run .. => fun _ => 1

/-! ## The stack -/

/-! ## The two ways out -/

/-- **A give-up of `lift_loose`**: the contract's end. -/
theorem rLoose_end {V : Tables2} {m dd : Nat} {x : LooseArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (liftLooseKC V m dd).Outcome (dd + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

/-- **The post of `lift_loose`** from the five ghost values, the facts and the cells. -/
theorem rLoose_post_of {V : Tables2} {m dd : Nat} {x : LooseArgs V} {t st : MachineData} (st' : Store)
    (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (hp : liftLBWF2 memoAlways x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧
      (∀ k, k < 16 → k ≠ liftKind → LiveKept k x.gen x.ws gen' ws') ∧ (gen' = x.gen ∨ 1 ≤ gen'.toNat)) :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim gen' x.wbase ws') ⊢ (liftLooseKC V m dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (SepProp.pure_intro hp)))))

/-- **A return of `lift_loose`**: the return cell and the reservation back, the post beside `R`. -/
theorem rLoose_ret {V : Tables2} {m dd : Nat} {x : LooseArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd + 16 ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
        ((liftLooseKC V m dd).post x t.noMem st.noMem ∗ R))) :
    (liftLooseKC V m dd).Outcome (dd + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-! ## The model at the three tops -/

omit [XHost] in
/-- `amount = 0`: the model returns `e` and the store. -/
theorem rLoose_zero {st : Store} {e c : Nat} :
    liftLBWF2 memoAlways st 0 e c = some (e, st) := by
  unfold liftLBWF2; rfl

omit [XHost] in
/-- The cutoff holds: the model returns `e` and the store. -/
theorem rLoose_cut {st : Store} {amount e c : Nat} (hcut : lbrCut st e c = true) :
    liftLBWF2 memoAlways st amount e c = some (e, st) := by
  unfold liftLBWF2
  by_cases h0 : amount = 0
  · rw [if_pos h0]
  · rw [if_neg h0, if_pos hcut]

omit [XHost] in
/-- Past the two tests, below the saturation: the model is the memo-free walk. -/
theorem rLoose_walk {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome) {amount c : Nat}
    (h0 : amount ≠ 0) (hcut : lbrCut st e c = false) (hc : c < satLbr) :
    liftLBWF2 memoAlways st amount e c = lw amount e c st := by
  rw [liftLBW_eq_lw memoAlways hwf hd, if_neg h0, if_neg (by rw [hcut]; decide), if_pos hc]

/-! ## Opening a callee's post inside `wpS` -/

end ConLecheX86.F2.Prove.Walk.LiftLoose
