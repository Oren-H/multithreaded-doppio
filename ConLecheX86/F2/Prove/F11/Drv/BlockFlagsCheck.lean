import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Prove.Env.Base
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLeche (IndFlags Level)

variable {σ : Type} [IndCtx σ]

/-! ## The model's side -/

theorem bfc_none {p : BlockShape} {isRec : Bool} {Ms : List TargetMajor} {fe : EnvV} (hf : p.flags = none)
    (s : σ) : (blockFlagsCheck p isRec Ms fe).run s = .ok ((), s) := by
  obtain ⟨members, recs, nP, elim, resSort, large, isProp, flags⟩ := p
  cases hf
  rfl

theorem bfc_ok {p : BlockShape} {isRec : Bool} {Ms : List TargetMajor} {fe : EnvV} {fl : List IndFlags}
    {s : σ} (hf : p.flags = some fl) (hlen : fl.length = p.k)
    (hall : (fl.all fun f => f.isImpredicative == (fl.headD default).isImpredicative &&
      f.hasLargeElim == (fl.headD default).hasLargeElim) = true)
    (hip : ((fl.headD default).isImpredicative && !p.isProp) = false)
    (hlg : (fl.headD default).hasLargeElim = p.large)
    (hle : largeElimFlagOk p (fl.headD default) s = .ok (true, s))
    (hmf : membersFlagsCheck p isRec 0 p.members fl s = .ok ((), s))
    (hmj : majorsFlagsCheck p (fl.headD default) fe Ms s = .ok ((), s)) :
    (blockFlagsCheck p isRec Ms fe).run s = .ok ((), s) := by
  obtain ⟨members, recs, nP, elim, resSort, large, isProp, flags⟩ := p
  cases hf
  dsimp only [StateT.run]
  delta blockFlagsCheck
  dsimp only
  dsimp only at hlen hip hlg hmf
  rw [ite_eq_right (fun h => by rw [hlen] at h; exact absurd h (by simp)),
    ite_eq_right (fun h => by rw [hall] at h; exact absurd h (by decide)),
    ite_eq_right (fun h => by rw [hip] at h; exact absurd h (by decide)),
    ite_eq_right (fun h => by rw [hlg] at h; exact absurd h (by simp))]
  show StateT.bind _ _ s = _
  dsimp only [StateT.bind]
  rw [hle]
  dsimp only [Except.bind, bind]
  rw [ite_eq_right (fun h => absurd h (by decide))]
  show StateT.bind _ _ s = _
  dsimp only [StateT.bind]
  rw [hmf]
  exact hmj

/-- `readLevelM` at a level handle of the store. -/
theorem readLevelM_ok {h : Handle} {s : σ} {l : Level} (hd : (IndCtx.store s).decodeL h = some l) :
    readLevelM h s = .ok (l, s) := by
  delta readLevelM
  dsimp only [bind, StateT.bind, getStore, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
    Pure.pure, StateT.pure, Except.pure]
  rw [hd]
  rfl

/-- The answer of `largeElimFlagOk` that the text lets through. -/
theorem le_ok {p : BlockShape} {f0 : IndFlags} {s : σ} {l : Level}
    (hd : (IndCtx.store s).decodeL p.resSort = some l)
    (h : f0.hasLargeElim = true → f0.isImpredicative = false ∧ (Level.isNeverZero l = true ∨
      (p.k = 1 ∧ (p.numCtors = 0 ∨ (p.numCtors = 1 ∧ (f0.hasEta = true ∨ f0.isK = true)))))) :
    largeElimFlagOk p f0 s = .ok (true, s) := by
  obtain ⟨isImpredicative, isK, hasProjections, hasEta, hasLargeElim⟩ := f0
  cases hasLargeElim
  · rfl
  · obtain ⟨hi, hc⟩ := h rfl
    dsimp only at hi hc
    subst hi
    delta largeElimFlagOk
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_right (fun h => absurd h (by decide))]
    show StateT.bind _ _ s = _
    dsimp only [StateT.bind]
    rw [readLevelM_ok hd]
    show (if l.isNeverZero = true then (Pure.pure true : AM σ Bool) else Pure.pure _) s = _
    rcases hc with hc | ⟨hk, hc⟩
    · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]; rfl
    · cases hn : l.isNeverZero
      · rw [ite_eq_right (fun h => absurd h (by decide))]
        show Except.ok _ = _
        congr
        rcases hc with hc | ⟨hc, he⟩ <;> simp [hk, hc] <;> exact he
      · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]; rfl

/-- `isNeverZero` is the zero-ness datum's `isNever` (the form `lvl_zeroness` answers in); the proof of
`ConLecheX86.Prove.F11.LargeElim.isNeverZero_eq`, repeated here to keep this file's imports small. -/
theorem isNeverZero_eq' (l : Level) : Level.isNeverZero l = (Level.zeronessOf l).isNever := by
  induction l with
  | zero => rfl
  | succ _ _ => rfl
  | max a b iha ihb =>
    simp only [Level.isNeverZero, Level.zeronessOf, iha, ihb]
    rcases Level.zeronessOf a with _ | _ <;> rcases Level.zeronessOf b with _ | _ <;> rfl
  | imax _ b _ ihb => simp only [Level.isNeverZero, Level.zeronessOf, ihb]
  | param _ => rfl

/-- `findTable?` at the view: the table lookup on the store of the state. -/
theorem findTable_run {fe : EnvV} {n : Handle} {s : σ} :
    fe.findTable? n s = .ok (EnvV.findTableV (IndCtx.store s) fe n, s) := by
  delta EnvV.findTable?
  dsimp only [bind, StateT.bind, getStore, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
    Pure.pure, StateT.pure, Except.pure]

/-- One outside class passes `majorsFlagsCheck`'s tests (at the store `st`). -/
def MajOK (p : BlockShape) (f0 : IndFlags) (fe : EnvV) (st : Store) (M : TargetMajor) : Prop :=
  M.member.isSome = true ∨ (¬ (p.isProp = true ∧ ∃ c, M.ctors = [c] ∧ c.2 = 0) ∧
    (f0.isImpredicative = true → EnvV.findTableV st fe M.ind = none))

theorem maj_nil {p : BlockShape} {f0 : IndFlags} {fe : EnvV} (s : σ) :
    majorsFlagsCheck p f0 fe [] s = .ok ((), s) := rfl

theorem maj_cons {p : BlockShape} {f0 : IndFlags} {fe : EnvV} {M : TargetMajor} {Ms : List TargetMajor} {s : σ}
    (h : MajOK p f0 fe (IndCtx.store s) M) (ih : majorsFlagsCheck p f0 fe Ms s = .ok ((), s)) :
    majorsFlagsCheck p f0 fe (M :: Ms) s = .ok ((), s) := by
  obtain ⟨ind, lvls, ds, nPc, nIdx, ctors, member, nfs, pfvs⟩ := M
  cases member with
  | some i => exact ih
  | none =>
    show (if (p.isProp && (match (generalizing := false) ctors with | [c] => c.2 == 0 | _ => false)) = true then (fail _ : AM σ Unit)
      else if f0.isImpredicative = true then _ else _) s = _
    rcases h with h | ⟨hk, hi⟩
    · simp at h
    dsimp only at hk hi
    have h1 : ¬ (p.isProp && (match (generalizing := false) ctors with | [c] => c.2 == 0 | _ => false)) = true := by
      rcases ctors with _ | ⟨c, _ | ⟨d, r⟩⟩ <;> simp_all
    rw [ite_eq_right h1]
    by_cases hc : f0.isImpredicative = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
      show StateT.bind _ _ s = _
      dsimp only [StateT.bind]
      rw [findTable_run, hi hc]
      exact ih
    · rw [ite_eq_right hc]
      exact ih

theorem maj_all {p : BlockShape} {f0 : IndFlags} {fe : EnvV} {Ms : List TargetMajor} {s : σ}
    (h : ∀ i (hi : i < Ms.length), MajOK p f0 fe (IndCtx.store s) Ms[i]) :
    majorsFlagsCheck p f0 fe Ms s = .ok ((), s) := by
  induction Ms with
  | nil => exact maj_nil s
  | cons M Ms ih =>
    exact maj_cons (h 0 (by simp)) (ih fun i hi => by
      have h' := h (i + 1) (by simp only [List.length_cons]; lia)
      rwa [List.getElem_cons_succ] at h')

/-- The members' flags before `j` agree with `f0` on `isImpredicative` and `hasLargeElim`. -/
def Agree (fl : List IndFlags) (f0 : IndFlags) (j : Nat) : Prop :=
  ∀ i (hi : i < fl.length), i < j →
    fl[i].isImpredicative = f0.isImpredicative ∧ fl[i].hasLargeElim = f0.hasLargeElim

theorem agree_all {fl : List IndFlags} {f0 : IndFlags} (h : Agree fl f0 fl.length) :
    (fl.all fun f => f.isImpredicative == f0.isImpredicative && f.hasLargeElim == f0.hasLargeElim) = true := by
  rw [List.all_eq_true]
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨h1, h2⟩ := h i hi hi
  simp [h1, h2]

/-! ## The machine's side: the facts the cuts carry -/

/-- The flags of the block (when present). -/
abbrev flOf (x : BFArgs σ) : List IndFlags := x.p.flags.getD []

/-- `f0`: member 0's flags, or none at `k = 0`. -/
abbrev f0Of (x : BFArgs σ) : IndFlags := (flOf x).headD default

/-- The word the text keeps in `r13d` (`f0`'s `MS_FLAGS`; 0 at `k = 0`). -/
def f0w (x : BFArgs σ) : BitVec 32 := if x.p.k = 0 then 0#32 else msFlags x.mw 0

/-- The RD's words `rdw` (`RdMsIn` at a chosen `rdw`). -/
def RdW (R : RO) (rd : BitVec 64) (Ms : List TargetMajor) (rdw : List (BitVec 64)) : Prop :=
  InRO R rd rdw ∧ rdw.length = 4 ∧ (hi32 rdw 0).toNat = Ms.length ∧
    ∀ j (hj : j < Ms.length), ∃ tw cw : List (BitVec 64),
      InRO R (rdw.getD 3 0#64 + BitVec.ofNat 64 (64 * j)) tw ∧ tw.length = 8 ∧ TmInd Ms[j] tw ∧
        TmMemberS Ms[j] tw ∧ TmNCtorsS Ms[j] tw ∧ InRO R (tmCtorsS tw) cw ∧ CsAt Ms[j].ctors cw

/-- The TMAJ record `j` and its CS entries, as `RdW` gives them. -/
def RecJ (x : BFArgs σ) (rdw : List (BitVec 64)) (j : Nat) (tw cw : List (BitVec 64)) : Prop :=
  ∃ hj : j < x.Ms.length, InRO x.R (rdw.getD 3 0#64 + BitVec.ofNat 64 (64 * j)) tw ∧ tw.length = 8 ∧
    TmInd x.Ms[j] tw ∧ TmMemberS x.Ms[j] tw ∧ TmNCtorsS x.Ms[j] tw ∧ InRO x.R (tmCtorsS tw) cw ∧
    CsAt x.Ms[j].ctors cw

/-- The read-only copies the text reads from the entry to the return: the SHAPE header, the member array, the RD. -/
def Copies (x : BFArgs σ) (rdw : List (BitVec 64)) : SepProp :=
  (x.a ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mw) ∗ (x.rd ↦₆₄ᵣ* rdw)

/-- The saved registers and the pad below the return cell (`t` the entry). -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8

/-- The rest of the memory at a cut inside the frame (`T` the entry's `rsp`): the call's cells, the copies, the
callees' return cell and the stack area below it. -/
def Body (x : BFArgs σ) (rdw : List (BitVec 64)) (T : BitVec 64) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ROCells x.R ∗ Copies x rdw ∗
    memRegion (T - 48#64) 8 ∗ memRegion x.lo ((T - 48#64).toNat - x.lo.toNat)

variable [XHost]

/-- The facts of the call at every cut inside the frame (no register of the cut's state). -/
def Fix (x : BFArgs σ) (rdw : List (BitVec 64)) (t : MachineData) : Prop :=
  bfC.args x t ∧ bfC.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdW x.R x.rd x.Ms rdw

/-- The registers at every cut inside the frame. -/
def Regs (x : BFArgs σ) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbx.toBitVec = x.a ∧
    s.regs.r13.toBitVec = BitVec.setWidth 64 (f0w x)

/-- The model's tests up to the members' flags passed. -/
def PreM (x : BFArgs σ) : Prop :=
  Agree (flOf x) (f0Of x) x.p.k ∧ ((f0Of x).isImpredicative && !x.p.isProp) = false ∧
    (f0Of x).hasLargeElim = x.p.large ∧ largeElimFlagOk x.p (f0Of x) x.s = .ok (true, x.s)

/-- The classes before `j` passed. -/
def MajDone (x : BFArgs σ) (j : Nat) : Prop :=
  ∀ i (hi : i < x.Ms.length), i < j → MajOK x.p (f0Of x) x.fe x.st x.Ms[i]

abbrev jA (x : BFArgs σ) (s : MachineData) : Nat := x.p.k - s.regs.rcx.toBitVec.toNat

abbrev jM (x : BFArgs σ) (s : MachineData) : Nat := x.Ms.length - s.regs.rbp.toBitVec.toNat

inductive Cut
  | entry | agree | agreed | members | maj
  | tab (j : Nat) (tw cw : List (BitVec 64))
  | next (j : Nat) (tw cw : List (BitVec 64))
  | ret

def cuts2 (x : BFArgs σ) (rdw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_block_flags_check" | .agree => "ib_block_flags_check__agree"
    | .agreed => "ib_block_flags_check__agreed" | .members => "ib_block_flags_check__members"
    | .maj => "ib_block_flags_check__maj" | .tab .. => "ib_block_flags_check__tab"
    | .next .. => "ib_block_flags_check__next" | .ret => "ib_block_flags_check__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        StackAt 0 s.regs.rsp.toBitVec ∧ Fix x rdw t ∧ bfC.args x s
    | .agree => fun s => Fix x rdw t ∧ x.p.flags = some (flOf x) ∧ Regs x t s ∧ s.regs.rbp.toBitVec = BitVec.ofNat 64 x.isRec.toNat ∧
        s.regs.r12.toBitVec = x.rd ∧ 0 < s.regs.rcx.toBitVec.toNat ∧ s.regs.rcx.toBitVec.toNat ≤ x.p.k ∧
        s.regs.r8.toBitVec = shMembers x.hdr + BitVec.ofNat 64 (40 * jA x s) ∧ Agree (flOf x) (f0Of x) (jA x s)
    | .agreed => fun s => Fix x rdw t ∧ x.p.flags = some (flOf x) ∧ Regs x t s ∧ s.regs.rbp.toBitVec = BitVec.ofNat 64 x.isRec.toNat ∧
        s.regs.r12.toBitVec = x.rd ∧ Agree (flOf x) (f0Of x) x.p.k
    | .members => fun s => Fix x rdw t ∧ x.p.flags = some (flOf x) ∧ Regs x t s ∧ s.regs.rbp.toBitVec = BitVec.ofNat 64 x.isRec.toNat ∧
        s.regs.r12.toBitVec = x.rd ∧ PreM x
    | .maj => fun s => Fix x rdw t ∧ x.p.flags = some (flOf x) ∧ Regs x t s ∧ PreM x ∧ MemberFlagsCheck.MFOK x.p x.isRec (flOf x) ∧
        0 < s.regs.rbp.toBitVec.toNat ∧ s.regs.rbp.toBitVec.toNat ≤ x.Ms.length ∧
        s.regs.r12.toBitVec = rdw.getD 3 0#64 + BitVec.ofNat 64 (64 * jM x s) ∧ MajDone x (jM x s)
    | .tab j tw cw => fun s => Fix x rdw t ∧ x.p.flags = some (flOf x) ∧ Regs x t s ∧ PreM x ∧ MemberFlagsCheck.MFOK x.p x.isRec (flOf x) ∧
        s.regs.rbp.toBitVec.toNat = x.Ms.length - j ∧
        s.regs.r12.toBitVec = rdw.getD 3 0#64 + BitVec.ofNat 64 (64 * j) ∧ MajDone x j ∧ RecJ x rdw j tw cw ∧
        (x.Ms.getD j default).member = none ∧
        ¬ (x.p.isProp = true ∧ ∃ c, (x.Ms.getD j default).ctors = [c] ∧ c.2 = 0)
    | .next j tw cw => fun s => Fix x rdw t ∧ x.p.flags = some (flOf x) ∧ Regs x t s ∧ PreM x ∧ MemberFlagsCheck.MFOK x.p x.isRec (flOf x) ∧
        s.regs.rbp.toBitVec.toNat = x.Ms.length - j ∧
        s.regs.r12.toBitVec = rdw.getD 3 0#64 + BitVec.ofNat 64 (64 * j) ∧ MajDone x (j + 1) ∧ RecJ x rdw j tw cw
    | .ret => fun s => Fix x rdw t ∧ x.p.flags = some (flOf x) ∧ Regs x t s ∧ (blockFlagsCheck x.p x.isRec x.Ms x.fe).run x.s = .ok ((), x.s)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (bfC.pre x t.noMem ∗ R))
    | .tab j tw cw | .next j tw cw => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((Body x rdw t.regs.rsp.toBitVec ∗ ((rdw.getD 3 0#64 + BitVec.ofNat 64 (64 * j)) ↦₆₄ᵣ* tw) ∗
          (tmCtorsS tw ↦₆₄ᵣ* cw)) ∗ R))
    | _ => fun _ => SepProp.Satisfies (FrameCells ra t ∗ (Body x rdw t.regs.rsp.toBitVec ∗ R))
  meas
    | .entry => fun _ => 2 ^ 70
    | .agree => fun s => 2 ^ 67 + s.regs.rcx.toBitVec.toNat
    | .agreed => fun _ => 2 ^ 66 + 1
    | .members => fun _ => 2 ^ 66
    | .maj => fun s => 4 * s.regs.rbp.toBitVec.toNat + 3
    | .tab j _ _ => fun _ => 4 * (x.Ms.length - j) + 2
    | .next j _ _ => fun _ => 4 * (x.Ms.length - j) + 1
    | .ret => fun _ => 0

/-! ## Helpers -/

omit [XHost] in
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
/-- The stack area of the entry split: five frame words, the callees' return cell, the rest. -/
theorem split48 {lo T : BitVec 64} (h : lo.toNat + 48 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗ memRegion (T - 48#64) 8 ∗
      memRegion lo ((T - 48#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e24 : (T - 24#64).toNat = T.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [ConLecheX86.Prove.Lvl.Zeroness.split24 (by lia),
    ConLecheX86.Prove.Lvl.Zeroness.split24 (T := T - 24#64) (by lia),
    show T - 24#64 - 8#64 = T - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show T - 24#64 - 16#64 = T - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show T - 24#64 - 24#64 = T - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
/-- Three read-only copies taken out of the chunks. -/
theorem ro_take3 {R : RO} {a b c : BitVec 64} {A B C : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B)
    (hc : InRO R c C) : ROCells R ⊢ ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) ∗ (c ↦₆₄ᵣ* C) := by
  refine SepProp.entails_trans (ro_take ha) ?_
  refine SepProp.entails_trans (sepConj_mono_left (ro_take hb)) ?_
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take hc))) ?_
  xent

omit [XHost] in
theorem ro_give3 {R : RO} {a b c : BitVec 64} {A B C : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B)
    (hc : InRO R c C) : ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) ∗ (c ↦₆₄ᵣ* C) ⊢ ROCells R := by
  refine SepProp.entails_trans ?_ (ro_give ha)
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give hb))
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give hc)))
  xent

omit [XHost] in
theorem ro_take2 {R : RO} {a b : BitVec 64} {A B : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B) :
    ROCells R ⊢ ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) := by
  refine SepProp.entails_trans (ro_take ha) ?_
  refine SepProp.entails_trans (sepConj_mono_left (ro_take hb)) ?_
  xent

omit [XHost] in
theorem ro_give2 {R : RO} {a b : BitVec 64} {A B : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B) :
    ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) ⊢ ROCells R := by
  refine SepProp.entails_trans ?_ (ro_give ha)
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give hb))
  xent

/-- A record of the chunks is readable. -/
theorem InRO.rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hR.1.sub _ _ (by lia)
    · exact ih hR.2 ⟨c', hc', o, rfl, hl, hr⟩

omit [XHost] in
theorem ro_eqC {x : BFArgs σ} {rdw : List (BitVec 64)} (ha : InRO x.R x.a x.hdr)
    (hb : InRO x.R (shMembers x.hdr) x.mw) (hc : InRO x.R x.rd rdw) : ROCells x.R = ROCells x.R ∗ Copies x rdw :=
  SepProp.Entails.antisymm (by unfold Copies; exact ro_take3 ha hb hc) (by unfold Copies; exact ro_give3 ha hb hc)

omit [XHost] in
theorem ro_eq2 {R : RO} {a b : BitVec 64} {A B : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B) :
    ROCells R = ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) :=
  SepProp.Entails.antisymm (ro_take2 ha hb) (ro_give2 ha hb)

theorem pre_eq (x : BFArgs σ) (t : MachineData) : bfC.pre x t.noMem = (StoreCells2 x.B x.S x.img ∗
    EnvCells x.S x.e ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ROCells x.R ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) := rfl

omit [XHost] in
theorem andBit (w : BitVec 32) (c n : Nat) (hc : c = 2 ^ n) (hn : n < 32) :
    (w &&& BitVec.ofNat 32 c = 0#32) ↔ w.getLsbD n = false := by
  subst hc
  have e : BitVec.ofNat 32 (2 ^ n) = BitVec.twoPow 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]
  rw [e, BitVec.and_twoPow]
  constructor
  · intro h
    cases hb : w.getLsbD n
    · rfl
    · rw [hb] at h
      simp only [ite_true] at h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_twoPow] at this
      have : 0 < 2 ^ n % 2 ^ 32 := by
        rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hn)]; exact Nat.pow_pos (by decide)
      lia
  · intro h; rw [h]; rfl

omit [XHost] in
theorem andBit' (w : BitVec 32) (c n : Nat) (hc : c = 2 ^ n) (hn : n < 32) :
    ((w &&& BitVec.ofNat 32 c == 0#32) = false) ↔ w.getLsbD n = true := by
  rw [beq_eq_false_iff_ne, ne_eq, andBit w c n hc hn]; simp

omit [XHost] in
theorem flags_some {x : BFArgs σ} (h : x.p.flags.isSome = true) : x.p.flags = some (flOf x) := by
  obtain ⟨fl, hfl⟩ := Option.isSome_iff_exists.mp h
  simp [flOf, hfl]

omit [XHost] in
theorem flags_none {x : BFArgs σ} (h : x.p.flags.isSome = false) : x.p.flags = none := by
  cases hf : x.p.flags with
  | none => rfl
  | some _ => rw [hf] at h; cases h

omit [XHost] in
/-- A 32-bit field, zero-extended. -/
theorem zext_toNat (v : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = (BitVec.setWidth 32 v).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (BitVec.setWidth 32 v).isLt; lia)]

omit [XHost] in
theorem rbp_isRec {v : BitVec 64} {b : Bool} (h : (BitVec.setWidth 32 v).toNat = b.toNat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 v) = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [zext_toNat, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases b <;> decide)]

omit [XHost] in
/-- The member array split at member `j`. -/
theorem mw_split (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 5 * j ≤ ws.length) :
    (b ↦₆₄ᵣ* ws) = (b ↦₆₄ᵣ* ws.take (5 * j)) ∗ ((b + BitVec.ofNat 64 (40 * j)) ↦₆₄ᵣ* ws.drop (5 * j)) := by
  rw [wordsRO_split b ws (5 * j), List.length_take, Nat.min_eq_left h, show 8 * (5 * j) = 40 * j by lia]

omit [XHost] in
theorem sw32_64 (v : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 v) = v := by
  apply BitVec.eq_of_toNat_eq; simp

omit [XHost] in
theorem xorBit (a b : BitVec 32) (c n : Nat) (hc : c = 2 ^ n) (hn : n < 32) :
    ((a ^^^ b) &&& BitVec.ofNat 32 c = 0#32) ↔ a.getLsbD n = b.getLsbD n := by
  rw [andBit _ c n hc hn, BitVec.getLsbD_xor]
  cases a.getLsbD n <;> cases b.getLsbD n <;> decide

omit [XHost] in
/-- `MS_FLAGS` of member `j`, as the loop's load reads it. -/
theorem msFlags_read (mw : List (BitVec 64)) (j : Nat) :
    BitVec.setWidth 32 ((mw.drop (5 * j)).getD 4 0#64 >>> 0) = msFlags mw j := by
  rw [BitVec.ushiftRight_zero, getD_drop']

omit [XHost] in
theorem headD_of_pos {α : Type} [Inhabited α] (l : List α) (h : 0 < l.length) : l.headD default = l[0] := by
  cases l with
  | nil => simp at h
  | cons a l => rfl

omit [XHost] in
/-- `f0`'s word: member 0's `MS_FLAGS` carries `f0`'s bits. -/
theorem f0_bits {x : BFArgs σ} (hsh : ShapeIn x.R x.a x.p x.hdr x.mw x.cw) (hfl : x.p.flags = some (flOf x)) :
    FlagsBits (f0Of x) (f0w x) := by
  obtain ⟨hlen, hb⟩ := hsh.fl (flOf x) hfl
  unfold f0w
  by_cases hk : x.p.k = 0
  · simp only [hk, ite_true]
    have h0 : flOf x = [] := List.eq_nil_of_length_eq_zero (hlen.trans hk)
    unfold f0Of; rw [h0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  · simp only [hk, ite_false]
    have h0 : 0 < (flOf x).length := by lia
    have e : f0Of x = (flOf x)[0] := headD_of_pos _ h0
    rw [e]; exact hb 0 h0

omit [XHost] in
/-- One more member agrees. -/
theorem agree_step {x : BFArgs σ} (hsh : ShapeIn x.R x.a x.p x.hdr x.mw x.cw) (hfl : x.p.flags = some (flOf x))
    {j : Nat} (hj : j < x.p.k)
    (h1 : (msFlags x.mw j ^^^ f0w x) &&& 512#32 = 0#32) (h2 : (msFlags x.mw j ^^^ f0w x) &&& 8192#32 = 0#32)
    (hag : Agree (flOf x) (f0Of x) j) : Agree (flOf x) (f0Of x) (j + 1) := by
  obtain ⟨hlen, hb⟩ := hsh.fl (flOf x) hfl
  have f0b := f0_bits hsh hfl
  intro i hi hij
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | rfl
  · exact hag i hi h
  · obtain ⟨b9, -, -, -, b13⟩ := hb i hi
    rw [xorBit _ _ 512 9 rfl (by decide)] at h1
    rw [xorBit _ _ 8192 13 rfl (by decide)] at h2
    exact ⟨b9.symm.trans (h1.trans f0b.1), b13.symm.trans (h2.trans f0b.2.2.2.2)⟩

omit [XHost] in
theorem bit0_of {w : BitVec 32} {c n : Nat} (hc : c = 2 ^ n) (hn : n < 32) (h : w &&& BitVec.ofNat 32 c = 0#32) :
    w.getLsbD n = false := (andBit w c n hc hn).mp h

omit [XHost] in
theorem bit1_of {w : BitVec 32} {c n : Nat} (hc : c = 2 ^ n) (hn : n < 32)
    (h : (w &&& BitVec.ofNat 32 c == 0#32) = false) : w.getLsbD n = true := (andBit' w c n hc hn).mp h

omit [XHost] in
theorem notand_eq (w : BitVec 32) (c n : Nat) (hc : c = 2 ^ n) (hn : n < 32) :
    (!(w &&& BitVec.ofNat 32 c == 0#32)) = w.getLsbD n := by
  cases h : w.getLsbD n
  · rw [(andBit w c n hc hn).mpr h]; rfl
  · rw [(andBit' w c n hc hn).mpr h]; rfl

omit [XHost] in
theorem setb_eq {b1 b2 : Bool} (h : BitVec.ofNat 8 b1.toNat = BitVec.ofNat 8 b2.toNat) : b1 = b2 := by
  cases b1 <;> cases b2 <;> first | rfl | exact absurd h (by decide)

/-- A return of `ib_block_flags_check`: what the contract's outcome asks. -/
theorem bf_ret {x : BFArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (blockFlagsCheck x.p x.isRec x.Ms x.fe).run x.s = .ok ((), x.s))
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ (Cells x t.regs.rsp.toBitVec ∗ R)) :
    bfC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  simp only [bfC, MachineData.noMem, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact hm

/-- The stack facts at a cut inside the frame (`rsp = T - 40`): the callees' return cell is `T - 48`. -/
theorem in_facts {x : BFArgs σ} {rdw : List (BitVec 64)} {t s : MachineData} (hfix : Fix x rdw t)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) :
    t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
      StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
  obtain ⟨⟨-, -, -, -, -, -, hlo⟩, ⟨-, -, -, -, harea⟩, hal, -⟩ := hfix
  have e48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hT := t.regs.rsp.toBitVec.isLt
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  refine ⟨e48, by lia, harea8, ?_⟩
  exact harea8.guard (slack := 0) (by
    have := harea8.1; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢; lia)

/-- The model's run once every test passed. -/
theorem ret_model {x : BFArgs σ} {rdw : List (BitVec 64)} {t : MachineData} (hfix : Fix x rdw t)
    (hfl : x.p.flags = some (flOf x)) (hpm : PreM x) (hmf : MemberFlagsCheck.MFOK x.p x.isRec (flOf x))
    (hmd : MajDone x x.Ms.length) : (blockFlagsCheck x.p x.isRec x.Ms x.fe).run x.s = .ok ((), x.s) := by
  obtain ⟨⟨-, -, -, -, -, ⟨hstore, -, -, hsh, -⟩, -⟩, -, -, -⟩ := hfix
  obtain ⟨hag, hip, hlg, hle⟩ := hpm
  have hlen := (hsh.fl _ hfl).1
  refine bfc_ok hfl hlen (agree_all (hlen ▸ hag)) hip hlg hle (hmf x.s) (maj_all fun i hi => ?_)
  rw [hstore]; exact hmd i hi hi

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode.code k) (x : BFArgs σ)
    (rdw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 x rdw R ra t).Region (bfC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hstk, hfix, hargs⟩ := hpre
  have hfix' := hfix
  obtain ⟨-, ⟨hsA, heA, hlimA, hroA, harea⟩, hal, hrdIn, hrdl, hrdn, hrdj⟩ := hfix'
  have hargs' := hargs
  obtain ⟨h14, h15, hdi, hsi, hdx, hst, hlo⟩ := hargs'
  have hst' := hst
  obtain ⟨hstore, himg, henv, hsh, hrdms, hnodes, hdl, hlim⟩ := hst'
  have hlo' : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact harea
  obtain ⟨hr48, hw48⟩ := harea'.guard (slack := 48) (by lia)
  have hret8 : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by decide)
  rw [pre_eq, ro_eqC hsh.hdrIn hsh.mwIn hrdIn, ← hsp, split48 hlo']
  simp only [Copies, shMembers]
  rw [← hdi]
  have hhl : x.hdr.length = 9 := hsh.hlen
  have hrh := InRO.rd hroA hsh.hdrIn
  have hrm := InRO.rd hroA hsh.mwIn
  rw [← hdi] at hrh
  simp only [shMembers] at hrm
  have hK : (BitVec.setWidth 32 (x.hdr.getD 0 0#64)).toNat = x.p.k := hsh.k
  have hmw : x.mw.length = 5 * x.p.k := hsh.mlen
  have hflB : (BitVec.setWidth 32 (x.hdr.getD 3 0#64)).getLsbD 2 = x.p.flags.isSome := hsh.flags
  xrun hk
  ·
    have hk0 : x.p.k = 0 := by
      have h := congrArg BitVec.toNat ‹BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) = 0#64›
      rw [BitVec.ushiftRight_zero, zext_toNat, hK] at h; exact h
    have hfl : x.p.flags = some (flOf x) := by
      have h := (andBit' _ 4 2 rfl (by decide)).mp
        ‹(BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 4#32 == 0#32) = false›
      rw [BitVec.ushiftRight_zero, hflB] at h; exact flags_some h
    xcut .agreed
    · refine ⟨hfix, hfl, ?_, rbp_isRec hsi, hdx, fun i _ h => absurd h (by lia)⟩
      refine ⟨by rw [hsp], hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, ?_⟩
      simp [f0w, hk0]
    · simp only [FrameCells, Body, Copies, shMembers]
      rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← hdi]
      xsep hm
  ·
    have hk0 : x.p.k ≠ 0 := by
      have h := ‹(BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) == 0#64) = false›
      intro he; apply (beq_eq_false_iff_ne.mp h); apply BitVec.eq_of_toNat_eq
      rw [BitVec.ushiftRight_zero, zext_toNat, hK, he]; rfl
    have hfl : x.p.flags = some (flOf x) := by
      have h := (andBit' _ 4 2 rfl (by decide)).mp
        ‹(BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 4#32 == 0#32) = false›
      rw [BitVec.ushiftRight_zero, hflB] at h; exact flags_some h
    have h5 : 4 < x.mw.length := by lia
    have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0))).toNat = x.p.k := by
      rw [BitVec.ushiftRight_zero, zext_toNat, hK]
    have hk32 : x.p.k < 2 ^ 32 := by rw [← hK]; exact BitVec.isLt _
    xrun hk
    xcut .agree
    · refine ⟨hfix, hfl, ?_, rbp_isRec hsi, hdx, by rw [hcx]; lia, Nat.le_of_eq hcx, ?_, ?_⟩
      · refine ⟨by rw [hsp], hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, ?_⟩
        simp [f0w, hk0, msFlags, lo32]
      · simp only [jA, hcx, Nat.sub_self]; simp
      · intro i _ h; simp only [jA, hcx, Nat.sub_self] at h; exact absurd h (Nat.not_lt_zero _)
    · simp only [FrameCells, Body, Copies, shMembers]
      rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← hdi]
      xsep hm
    · rw [hcx]; lia
  ·
    have hfl : x.p.flags = none := by
      have h := (andBit _ 4 2 rfl (by decide)).mp ‹BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 4#32 = 0#32›
      rw [BitVec.ushiftRight_zero, hflB] at h; exact flags_none h
    xend
    refine bf_ret (by rw [hsp]) hdf hsaved hkept (bfc_none hfl x.s) ?_
    simp only [Cells]
    rw [ro_eqC hsh.hdrIn hsh.mwIn hrdIn, ← hsp, split48 hlo']
    simp only [Copies, shMembers]
    rw [← hdi]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_agree {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode.code k) (x : BFArgs σ)
    (rdw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 x rdw R ra t).Region (bfC.Outcome 0 x R ra t) .agree := by
  xenter hk
  obtain ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, hcx0, hcxk, hr8, hag⟩ := hpre
  have hfix' := hfix
  obtain ⟨⟨h14, h15, hdi, hsi, hdx, hst, hlo⟩, ⟨hsA, heA, hlimA, hroA, harea⟩, hal, hrdIn, hrdl, hrdn, hrdj⟩ := hfix'
  have hsh := hst.2.2.2.1
  have hmw : x.mw.length = 5 * x.p.k := hsh.mlen
  have hj : jA x s < x.p.k := by simp only [jA]; lia
  have hrm := InRO.rd hroA hsh.mwIn
  have hr8' : RdOK s.regs.r8.toBitVec (8 * (x.mw.drop (5 * jA x s)).length) := by
    rw [hr8, List.length_drop]; exact hrm.sub _ _ (by lia)
  have hl5 : 4 < (x.mw.drop (5 * jA x s)).length := by simp only [List.length_drop]; lia
  simp only [Body, Copies]
  rw [mw_split _ x.mw (jA x s) (by lia), ← hr8]
  have hcx1 : (s.regs.rcx.toBitVec - 1#64).toNat = s.regs.rcx.toBitVec.toNat - 1 := by
    have := s.regs.rcx.toBitVec.isLt
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hr13 : BitVec.setWidth 32 s.regs.r13.toBitVec = f0w x := by rw [h13, sw32_64]
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, hdf, hkept⟩, end_any hm (by xent)⟩
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, hdf, hkept⟩, end_any hm (by xent)⟩
  all_goals
    have hag' : Agree (flOf x) (f0Of x) (jA x s + 1) := by
      refine agree_step hsh hfl hj ?_ ?_ hag
      · have h := ‹(BitVec.setWidth 32 ((List.drop (5 * jA x s) x.mw).getD 4 0#64 >>> 0) ^^^
          BitVec.setWidth 32 s.regs.r13.toBitVec) &&& 512#32 = 0#32›
        rwa [msFlags_read, hr13] at h
      · have h := ‹(BitVec.setWidth 32 ((List.drop (5 * jA x s) x.mw).getD 4 0#64 >>> 0) ^^^
          BitVec.setWidth 32 s.regs.r13.toBitVec) &&& 8192#32 = 0#32›
        rwa [msFlags_read, hr13] at h
  ·
    have hne := beq_eq_false_iff_ne.mp ‹(s.regs.rcx.toBitVec - 1#64 == 0#64) = false›
    have hpos : 0 < s.regs.rcx.toBitVec.toNat - 1 := by
      rw [← hcx1]; rcases Nat.eq_zero_or_pos (s.regs.rcx.toBitVec - 1#64).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hne
      · exact h
    have hjs : x.p.k - (s.regs.rcx.toBitVec.toNat - 1) = jA x s + 1 := by simp only [jA]; lia
    xcut .agree
    · refine ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, by rw [hcx1]; exact hpos,
        by rw [hcx1]; lia, ?_, ?_⟩
      · simp only [jA, hcx1, hjs]; rw [hr8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · simp only [jA, hcx1, hjs]; exact hag'
    · rw [hr8, ← mw_split _ _ _ (by lia)] at hm
      simp only [Body, Copies]; xsep hm
    · rw [hcx1]; lia
  ·
    have hz : (s.regs.rcx.toBitVec - 1#64).toNat = 0 := by
      rw [‹s.regs.rcx.toBitVec - 1#64 = 0#64›]; rfl
    have hjk : jA x s + 1 = x.p.k := by simp only [jA]; lia
    xcut .agreed
    · refine ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, ?_⟩
      rw [← hjk]; exact hag'
    · rw [hr8, ← mw_split _ _ _ (by lia)] at hm
      simp only [Body, Copies]; xsep hm
    · lia

open ConLecheX86.Prove.Lvl.Zeroness (zclass zclass_le zclass_eq_zero_iff) in
open ConLecheX86.F2.Prove.Lvl.Zeroness (zC) in
set_option maxHeartbeats 4000000 in
theorem r_agreed {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode.code k)
    (hz : zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) (x : BFArgs σ)
    (rdw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 x rdw R ra t).Region (bfC.Outcome 0 x R ra t) .agreed := by
  xenter hk
  obtain ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, hag⟩ := hpre
  have hfix' := hfix
  obtain ⟨⟨h14, h15, hdi, hsi, hdx, hst, hlo⟩, ⟨hsA, heA, hlimA, hroA, harea⟩, hal, hrdIn, hrdl, hrdn, hrdj⟩ := hfix'
  have hst' := hst
  obtain ⟨hstore, himg, henv, hsh, hrdms, hnodes, hdl, hlim⟩ := hst'
  have hhl : x.hdr.length = 9 := hsh.hlen
  have hrh := InRO.rd hroA hsh.hdrIn
  rw [← hbx] at hrh
  have e48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hT := t.regs.rsp.toBitVec.isLt
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
    have h := harea8.guard (slack := 0) (by
      have := harea8.1; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢; lia)
    exact h
  have hr13 : BitVec.setWidth 32 s.regs.r13.toBitVec = f0w x := by rw [h13, sw32_64]
  have hf0 := f0_bits hsh hfl
  have hd : (IndCtx.store x.s).decodeL x.p.resSort = some x.l := hstore ▸ hdl
  have hIP : (BitVec.setWidth 32 (x.hdr.getD 3 0#64)).getLsbD 1 = x.p.isProp := hsh.isProp
  have hLG : (BitVec.setWidth 32 (x.hdr.getD 3 0#64)).getLsbD 0 = x.p.large := hsh.large
  have hK : (BitVec.setWidth 32 (x.hdr.getD 0 0#64)).toNat = x.p.k := hsh.k
  have hNC : (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 32)).toNat = x.p.numCtors := hsh.nc
  have hRS : (BitVec.setWidth 32 (x.hdr.getD 2 0#64 >>> 32)).toNat = x.p.resSort := hsh.resSort
  simp only [Body, Copies]
  rw [e48, ← hbx]
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, hdf, hkept⟩, end_any hm (by xent)⟩
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, hdf, hkept⟩, end_any hm (by xent)⟩
  ·
    have hi : (f0Of x).isImpredicative = false := hf0.1 ▸ hr13 ▸ bit0_of (c := 512) (n := 9) rfl (by decide)
      (by assumption)
    have hl0 : (f0Of x).hasLargeElim = false := hf0.2.2.2.2 ▸ hr13 ▸ bit0_of (c := 8192) (n := 13) rfl (by decide)
      (by assumption)
    have hlg : (f0Of x).hasLargeElim = x.p.large := by
      have h := setb_eq ‹BitVec.ofNat 8 (!BitVec.setWidth 32 s.regs.r13.toBitVec &&& 8192#32 == 0#32).toNat =
        BitVec.ofNat 8 (!BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 1#32 == 0#32).toNat›
      rw [notand_eq _ 8192 13 rfl (by decide), notand_eq _ 1 0 rfl (by decide), hr13, BitVec.ushiftRight_zero, hLG,
        hf0.2.2.2.2] at h
      exact h
    xcut .members
    · refine ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, hag, by rw [hi]; rfl, hlg, ?_⟩
      exact le_ok hd (fun h => absurd (hl0.symm.trans h) (by decide))
    · simp only [Body, Copies]; rw [e48, ← hbx]; xsep hm
  ·
    have hi : (f0Of x).isImpredicative = false := hf0.1 ▸ hr13 ▸ bit0_of (c := 512) (n := 9) rfl (by decide)
      (by assumption)
    have hl1 : (f0Of x).hasLargeElim = true := hf0.2.2.2.2 ▸ hr13 ▸ bit1_of (c := 8192) (n := 13) rfl (by decide)
      (by assumption)
    have hlg : (f0Of x).hasLargeElim = x.p.large := by
      have h := setb_eq ‹BitVec.ofNat 8 (!BitVec.setWidth 32 s.regs.r13.toBitVec &&& 8192#32 == 0#32).toNat =
        BitVec.ofNat 8 (!BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 1#32 == 0#32).toNat›
      rw [notand_eq _ 8192 13 rfl (by decide), notand_eq _ 1 0 rfl (by decide), hr13, BitVec.ushiftRight_zero, hLG,
        hf0.2.2.2.2] at h
      exact h
    have hrs : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 2 0#64 >>> 32))).toNat % 2 ^ 32 = x.p.resSort := by
      rw [zext_toNat, Nat.mod_eq_of_lt (BitVec.isLt _), hRS]
    xcallHe hz with (⟨x.S, x.B, x.st, x.img.us, x.lo, x.lim, x.p.resSort, x.l⟩ :
      F2.Prove.Lvl.Zeroness.Args) (frame := Fz)
    case hd => decide
    case hmem =>
      simp only [zC, F2.Prove.Lvl.Zeroness.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        StoreCells2]
      rw [memRegion_zero]
      xent
    case hal => exact hal0
    case hdf => exact hdf
    case hargs =>
      simp only [zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨by rw [h14s, h14], by rw [h15s, h15], hrs, himg.wf2, himg.arena, hdl, hlim⟩
    case hacc =>
      simp only [zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsA.2.1, hlimA, harea8⟩
    case hstk => exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14s h15s hkept,
        ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [zC, afterCall, MachineData.noMem] at hres
      simp only [zC, F2.Prove.Lvl.Zeroness.Cells]
      have e2 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = zclass x.l := by
        rw [hres]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; have := zclass_le x.l; lia
      have hnz : zclass x.l = 0 ↔ Level.isNeverZero x.l = true := by
        rw [zclass_eq_zero_iff, isNeverZero_eq']
      xrun hk
      ·
        have h0 : zclass x.l = 0 := by
          have := congrArg BitVec.toNat ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
          rw [e2] at this; exact this
        xcut .members
        · refine ⟨hfix, hfl, ⟨hsp, rfl, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, hag, by rw [hi]; rfl, hlg, ?_⟩
          exact le_ok hd (fun _ => ⟨hi, Or.inl (hnz.mp h0)⟩)
        · simp only [Body, Copies, StoreCells2]; rw [e48, ← hbx]; xsep hm
      ·
        xend
        exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, rfl, hkept⟩, end_any hm (by xent)⟩
      ·
        have hk1 : x.p.k = 1 := by
          have := congrArg BitVec.toNat ‹BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) = 1#32›
          rw [BitVec.ushiftRight_zero, hK] at this; exact this
        have hn0 : x.p.numCtors = 0 := by
          have := congrArg BitVec.toNat ‹BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 32) = 0#32›
          rw [hNC] at this; exact this
        xcut .members
        · refine ⟨hfix, hfl, ⟨hsp, rfl, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, hag, by rw [hi]; rfl, hlg, ?_⟩
          exact le_ok hd (fun _ => ⟨hi, Or.inr ⟨hk1, Or.inl hn0⟩⟩)
        · simp only [Body, Copies, StoreCells2]; rw [e48, ← hbx]; xsep hm
      ·
        xend
        exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, rfl, hkept⟩, end_any hm (by xent)⟩
      ·
        have hk1 : x.p.k = 1 := by
          have := congrArg BitVec.toNat ‹BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) = 1#32›
          rw [BitVec.ushiftRight_zero, hK] at this; exact this
        have hn1 : x.p.numCtors = 1 := by
          have := congrArg BitVec.toNat ‹BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 32) = 1#32›
          rw [hNC] at this; exact this
        have he : (f0Of x).hasEta = true := hf0.2.2.2.1 ▸ hr13 ▸ bit1_of (c := 4096) (n := 12) rfl (by decide)
          (by assumption)
        xcut .members
        · refine ⟨hfix, hfl, ⟨hsp, rfl, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, hag, by rw [hi]; rfl, hlg, ?_⟩
          exact le_ok hd (fun _ => ⟨hi, Or.inr ⟨hk1, Or.inr ⟨hn1, Or.inl he⟩⟩⟩)
        · simp only [Body, Copies, StoreCells2]; rw [e48, ← hbx]; xsep hm
      ·
        xend
        exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, rfl, hkept⟩, end_any hm (by xent)⟩
      ·
        have hk1 : x.p.k = 1 := by
          have := congrArg BitVec.toNat ‹BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) = 1#32›
          rw [BitVec.ushiftRight_zero, hK] at this; exact this
        have hn1 : x.p.numCtors = 1 := by
          have := congrArg BitVec.toNat ‹BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 32) = 1#32›
          rw [hNC] at this; exact this
        have hKf : (f0Of x).isK = true := hf0.2.1 ▸ hr13 ▸ bit1_of (c := 1024) (n := 10) rfl (by decide)
          (by assumption)
        xcut .members
        · refine ⟨hfix, hfl, ⟨hsp, rfl, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, hag, by rw [hi]; rfl, hlg, ?_⟩
          exact le_ok hd (fun _ => ⟨hi, Or.inr ⟨hk1, Or.inr ⟨hn1, Or.inr hKf⟩⟩⟩)
        · simp only [Body, Copies, StoreCells2]; rw [e48, ← hbx]; xsep hm
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, hdf, hkept⟩, end_any hm (by xent)⟩
  ·
    have hi : (f0Of x).isImpredicative = true := hf0.1 ▸ hr13 ▸ bit1_of (c := 512) (n := 9) rfl (by decide)
      (by assumption)
    have hp : x.p.isProp = true := by
      have h := bit1_of (c := 2) (n := 1) rfl (by decide)
        ‹(BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 2#32 == 0#32) = false›
      rw [BitVec.ushiftRight_zero, hIP] at h; exact h
    have hl0 : (f0Of x).hasLargeElim = false := hf0.2.2.2.2 ▸ hr13 ▸ bit0_of (c := 8192) (n := 13) rfl (by decide)
      (by assumption)
    have hlg : (f0Of x).hasLargeElim = x.p.large := by
      have h := setb_eq ‹BitVec.ofNat 8 (!BitVec.setWidth 32 s.regs.r13.toBitVec &&& 8192#32 == 0#32).toNat =
        BitVec.ofNat 8 (!BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 1#32 == 0#32).toNat›
      rw [notand_eq _ 8192 13 rfl (by decide), notand_eq _ 1 0 rfl (by decide), hr13, BitVec.ushiftRight_zero, hLG,
        hf0.2.2.2.2] at h
      exact h
    xcut .members
    · refine ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, hag, by rw [hi, hp]; rfl, hlg, ?_⟩
      exact le_ok hd (fun h => absurd (hl0.symm.trans h) (by decide))
    · simp only [Body, Copies]; rw [e48, ← hbx]; xsep hm
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, hdf, hkept⟩, end_any hm (by xent)⟩

open ConLecheX86.Prove.F11.Drv.MemberFlagsCheck (mfC MFOK) in
set_option maxHeartbeats 4000000 in
theorem r_members {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode.code k)
    (hmc : mfC.Meets 0 (Kraken.Labels.label! "ib_member_flags_check")) (x : BFArgs σ)
    (rdw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 x rdw R ra t).Region (bfC.Outcome 0 x R ra t) .members := by
  xenter hk
  obtain ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hbp, h12, hpm⟩ := hpre
  have hfix' := hfix
  obtain ⟨⟨h14, h15, hdi, hsi, hdx, hst, hlo⟩, ⟨hsA, heA, hlimA, hroA, harea⟩, hal, hrdIn, hrdl, hrdn, hrdj⟩ := hfix'
  have hst' := hst
  obtain ⟨hstore, himg, henv, hsh, hrdms, hnodes, hdl, hlim⟩ := hst'
  obtain ⟨e48, hal0, harea8, hstk8⟩ := in_facts hfix hsp
  have hrr := InRO.rd hroA hrdIn
  rw [← h12] at hrr
  simp only [Body, Copies]
  rw [e48, ← hbx, ← h12]
  xrun hk
  xcallHe hmc with (⟨x.R, x.p, x.a, x.hdr, x.mw, x.cw, flOf x, x.isRec⟩ :
    ConLecheX86.Prove.F11.Drv.MemberFlagsCheck.MFArgs) (frame := Fm)
  case hd => decide
  case hmem =>
    simp only [mfC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs =>
    simp only [mfC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hbx, ?_, hsh, hfl⟩
    rw [sw32_64, hbp, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := Bool.toNat_le x.isRec
    lia
  case hacc => exact hroA
  case hstk => exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14s h15s hkept,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    simp only [mfC, afterCall, MachineData.noMem] at hres
    simp only [mfC]
    have hbpN : (BitVec.setWidth 64 (BitVec.setWidth 32 (rdw.getD 0 0#64 >>> 32))).toNat = x.Ms.length := by
      rw [zext_toNat]; exact hrdn
    have hlen32 : x.Ms.length < 2 ^ 32 := hrdn ▸ (hi32 rdw 0).isLt
    xrun hk
    ·
      have hn0 : x.Ms.length = 0 := by
        have h := congrArg BitVec.toNat ‹BitVec.setWidth 64 (BitVec.setWidth 32 (rdw.getD 0 0#64 >>> 32)) = 0#64›
        rw [hbpN] at h; exact h
      xcut .ret
      · exact ⟨hfix, hfl, ⟨hsp, rfl, hkept, h14s, h15s, hbx, h13⟩,
          ret_model hfix hfl hpm hres (fun i hi _ => absurd hi (by lia))⟩
      · simp only [Body, Copies]; rw [e48, ← hbx, ← h12]; xsep hm
    ·
      have hne : x.Ms.length ≠ 0 := by
        intro h0
        have h := ‹(BitVec.setWidth 64 (BitVec.setWidth 32 (rdw.getD 0 0#64 >>> 32)) == 0#64) = false›
        simp only [beq_eq_false_iff_ne, ne_eq] at h
        exact h (BitVec.eq_of_toNat_eq (by rw [hbpN, h0]; rfl))
      xcut .maj
      · refine ⟨hfix, hfl, ⟨hsp, rfl, hkept, h14s, h15s, hbx, h13⟩, hpm, hres, by rw [hbpN]; lia,
          by rw [hbpN]; exact Nat.le_refl _, ?_, ?_⟩
        · simp only [jM, hbpN, Nat.sub_self, Nat.mul_zero]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · intro i _ h
          simp only [jM, hbpN, Nat.sub_self] at h
          lia
      · simp only [Body, Copies]; rw [e48, ← hbx, ← h12]; xsep hm
      · rw [hbpN]; lia

set_option maxHeartbeats 4000000 in
theorem r_maj {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode.code k) (x : BFArgs σ)
    (rdw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 x rdw R ra t).Region (bfC.Outcome 0 x R ra t) .maj := by
  xenter hk
  obtain ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hpm, hmf, hpos, hle, h12, hmd⟩ := hpre
  have hfix' := hfix
  obtain ⟨⟨h14, h15, hdi, hsi, hdx, hst, hlo⟩, ⟨hsA, heA, hlimA, hroA, harea⟩, hal, hrdIn, hrdl, hrdn, hrdj⟩ := hfix'
  have hst' := hst
  obtain ⟨hstore, himg, henv, hsh, hrdms, hnodes, hdl, hlim⟩ := hst'
  obtain ⟨j, hjd⟩ : ∃ j, jM x s = j := ⟨_, rfl⟩
  rw [hjd] at h12 hmd
  have hjd' : x.Ms.length - s.regs.rbp.toBitVec.toNat = j := hjd
  have hj : j < x.Ms.length := by lia
  have hbpj : s.regs.rbp.toBitVec.toNat = x.Ms.length - j := by lia
  have hgd : x.Ms.getD j default = x.Ms[j] := (List.getElem_eq_getD _).symm
  obtain ⟨tw, cw, hA, htl, hTI, hTM, hTN, hB, hCs⟩ := hrdj j hj
  have hrh := InRO.rd hroA hsh.hdrIn
  rw [← hbx] at hrh
  have hrt := InRO.rd hroA hA
  rw [← h12] at hrt
  have hrc := InRO.rd hroA hB
  have hhl : x.hdr.length = 9 := hsh.hlen
  have hIP : (BitVec.setWidth 32 (x.hdr.getD 3 0#64)).getLsbD 1 = x.p.isProp := hsh.isProp
  simp only [Body, Copies]
  rw [ro_eq2 hA hB, ← hbx, ← h12]
  have hrec : RecJ x rdw j tw cw := ⟨hj, hA, htl, hTI, hTM, hTN, hB, hCs⟩
  xrun hk
  ·
    have hms : x.Ms[j].member.isSome = true := by
      have h := ‹(BitVec.setWidth 32 (tw.getD 2 0#64 >>> 0) == 4294967295#32) = false›
      rw [BitVec.ushiftRight_zero] at h
      cases hmb : x.Ms[j].member with
      | none =>
        exfalso; simp only [TmMemberS, hmb, lo32] at hTM; rw [hTM] at h; exact absurd h (by decide)
      | some _ => rfl
    xcut .next j tw cw
    · refine ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hpm, hmf, hbpj, h12, ?_, hrec⟩
      intro i hi hij
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
      · exact hmd i hi h
      · exact Or.inl hms
    · simp only [Body, Copies]; rw [← hbx, ← h12]; xsep hm
    · lia
  all_goals
    have hmn : x.Ms[j].member = none := by
      have h := ‹BitVec.setWidth 32 (tw.getD 2 0#64 >>> 0) = 4294967295#32›
      rw [BitVec.ushiftRight_zero] at h
      cases hmb : x.Ms[j].member with
      | none => rfl
      | some i =>
        exfalso; simp only [TmMemberS, hmb, lo32] at hTM; rw [h] at hTM
        obtain ⟨h1, h2⟩ := hTM; simp at h1; lia
  ·
    have hp : x.p.isProp = false := by
      have h := bit0_of (c := 2) (n := 1) rfl (by decide)
        ‹BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 2#32 = 0#32›
      rw [BitVec.ushiftRight_zero, hIP] at h; exact h
    xcut .tab j tw cw
    · refine ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hpm, hmf, hbpj, h12, hmd, hrec, hgd ▸ hmn, ?_⟩
      rintro ⟨h, -⟩; rw [hp] at h; exact absurd h (by decide)
    · simp only [Body, Copies]; rw [← hbx, ← h12]; xsep hm
    · lia
  ·
    have hn1 : x.Ms[j].ctors.length ≠ 1 := by
      have h := ‹(BitVec.setWidth 32 (tw.getD 7 0#64 >>> 0) == 1#32) = false›
      rw [BitVec.ushiftRight_zero] at h
      intro h1
      simp only [TmNCtorsS, lo32, h1] at hTN
      have : BitVec.setWidth 32 (tw.getD 7 0#64) = 1#32 := BitVec.eq_of_toNat_eq hTN
      rw [this] at h; exact absurd h (by decide)
    xcut .tab j tw cw
    · refine ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hpm, hmf, hbpj, h12, hmd, hrec, hgd ▸ hmn, ?_⟩
      rintro ⟨-, c, hc, -⟩; rw [hgd] at hc; rw [hc] at hn1; exact hn1 rfl
    · simp only [Body, Copies]; rw [← hbx, ← h12]; xsep hm
    · lia
  ·
    have hn1 : x.Ms[j].ctors.length = 1 := by
      have h := ‹BitVec.setWidth 32 (tw.getD 7 0#64 >>> 0) = 1#32›
      rw [BitVec.ushiftRight_zero] at h
      simp only [TmNCtorsS, lo32, h] at hTN; exact hTN.symm
    have hc3 : cw.length = 3 := by rw [hCs.1, hn1]
    rw [show tmCtorsS tw = tw.getD 4 0#64 from rfl] at hrc
    rw [show tmCtorsS tw = tw.getD 4 0#64 from rfl]
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, hdf, hkept⟩, end_any hm (by xent)⟩
    ·
      have hf : ∀ c, x.Ms[j].ctors = [c] → c.2 ≠ 0 := by
        intro c hc h0
        have h := ‹(BitVec.setWidth 32 (cw.getD 1 0#64 >>> 0) == 0#32) = false›
        rw [BitVec.ushiftRight_zero] at h
        have h2 := (hCs.2 0 (by rw [hn1]; lia)).2
        simp only [hc, lo32, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, h0] at h2
        have : BitVec.setWidth 32 (cw.getD 1 0#64) = 0#32 := BitVec.eq_of_toNat_eq h2
        rw [this] at h; exact absurd h (by decide)
      xcut .tab j tw cw
      · refine ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hpm, hmf, hbpj, h12, hmd, hrec, hgd ▸ hmn, ?_⟩
        rintro ⟨-, c, hc, h0⟩; rw [hgd] at hc; exact hf c hc h0
      · simp only [Body, Copies]; rw [← hbx, ← h12]; xsep hm
      · lia

set_option maxHeartbeats 4000000 in
theorem r_tab {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode.code k)
    (he : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table")) (x : BFArgs σ)
    (rdw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (tw cw : List (BitVec 64)) :
    (cuts2 x rdw R ra t).Region (bfC.Outcome 0 x R ra t) (.tab j tw cw) := by
  xenter hk
  obtain ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hpm, hmf, hbpj, h12, hmd, hrec, hmn, hnp⟩ := hpre
  have hfix' := hfix
  obtain ⟨⟨h14, h15, hdi, hsi, hdx, hst, hlo⟩, ⟨hsA, heA, hlimA, hroA, harea⟩, hal, hrdIn, hrdl, hrdn, hrdj⟩ := hfix'
  have hst' := hst
  obtain ⟨hstore, himg, henv, hsh, hrdms, hnodes, hdl, hlim⟩ := hst'
  obtain ⟨e48, hal0, harea8, hstk8⟩ := in_facts hfix hsp
  have hrec' := hrec
  obtain ⟨hj, hA, htl, hTI, hTM, hTN, hB, hCs⟩ := hrec'
  have hgd : x.Ms.getD j default = x.Ms[j] := (List.getElem_eq_getD _).symm
  rw [hgd] at hmn hnp
  have hrt := InRO.rd hroA hA
  rw [← h12] at hrt
  have hr13 : BitVec.setWidth 32 s.regs.r13.toBitVec = f0w x := by rw [h13, sw32_64]
  have hf0 := f0_bits hsh hfl
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [h15s, h15]
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [h14s, h14]
  simp only [Body, Copies]
  rw [e48, ← hbx, ← h12]
  xrun hk
  ·
    have hi : (f0Of x).isImpredicative = false := hf0.1 ▸ hr13 ▸ bit0_of (c := 512) (n := 9) rfl (by decide)
      (by assumption)
    xcut .next j tw cw
    · refine ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hpm, hmf, hbpj, h12, ?_, hrec⟩
      intro i hi' hij
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
      · exact hmd i hi' h
      · exact Or.inr ⟨hnp, fun h => absurd (hi.symm.trans h) (by decide)⟩
    · simp only [Body, Copies]; rw [e48, ← hbx, ← h12]; xsep hm
    · lia
  ·
    have hi : (f0Of x).isImpredicative = true := hf0.1 ▸ hr13 ▸ bit1_of (c := 512) (n := 9) rfl (by decide)
      (by assumption)
    xcallHe he with ({ st := x.st, V := x.fe, img := x.img, e := x.e, n := x.Ms[j].ind } :
      ConLecheX86.F2.Prove.Env.FindArgs) (frame := Fe)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Env.envFindTableC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, hB15, hS14]
      xent
    case hal => exact hal0
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Env.envFindTableC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨himg, henv, hnodes _ (List.getElem_mem _), ?_⟩
      rw [zext_toNat, BitVec.ushiftRight_zero]; exact hTI
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Env.envFindTableC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hB15, hS14]; exact ⟨hsA, heA⟩
    case hstk => exact hstk8
    case hend =>
      intro ra' a' s' hends
      exact hends.elim
    case hret =>
      intro s' hres
      simp only [ConLecheX86.F2.Prove.Env.envFindTableC, afterCall, MachineData.noMem] at hres
      simp only [ConLecheX86.F2.Prove.Env.envFindTableC]
      xrun hk
      ·
        xend
        exact Or.inr ⟨⟨GiveUp.reject, h14s, h15s, rfl, hkept⟩, end_any hm (by xent)⟩
      ·
        have hnone : EnvV.findTableV x.st x.fe x.Ms[j].ind = none := by
          cases h : EnvV.findTableV x.st x.fe x.Ms[j].ind with
          | none => rfl
          | some tb =>
            simp only [h] at hres
            exact absurd ‹s'.regs.rax.toBitVec = 0#64› (ConLecheX86.F2.Prove.Env.TableAt.rax_ne_zero henv hres.1)
        xcut .next j tw cw
        · refine ⟨hfix, hfl, ⟨hsp, rfl, hkept, h14s, h15s, hbx, h13⟩, hpm, hmf, hbpj, h12, ?_, hrec⟩
          intro i hi' hij
          rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
          · exact hmd i hi' h
          · exact Or.inr ⟨hnp, fun _ => hnone⟩
        · rw [hB15, hS14] at hm; simp only [Body, Copies]; rw [e48, ← hbx, ← h12]; xsep hm
        · lia

set_option maxHeartbeats 4000000 in
theorem r_next {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode.code k) (x : BFArgs σ)
    (rdw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (tw cw : List (BitVec 64)) :
    (cuts2 x rdw R ra t).Region (bfC.Outcome 0 x R ra t) (.next j tw cw) := by
  xenter hk
  obtain ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hpm, hmf, hbpj, h12, hmd, hrec⟩ := hpre
  have hrec' := hrec
  obtain ⟨hj, hA, htl, hTI, hTM, hTN, hB, hCs⟩ := hrec'
  have hroA : ROAcc x.R := hfix.2.1.2.2.2.1
  have hb1 : 1 ≤ s.regs.rbp.toBitVec.toNat := by lia
  have hbd : (s.regs.rbp.toBitVec - 1#64).toNat = x.Ms.length - j - 1 := by
    rw [BitVec.toNat_sub]; have := s.regs.rbp.toBitVec.isLt; simp only [BitVec.toNat_ofNat]; lia
  xrun hk
  ·
    have hne : x.Ms.length - j - 1 ≠ 0 := by
      intro h0
      have h := ‹(s.regs.rbp.toBitVec - 1#64 == 0#64) = false›
      simp only [beq_eq_false_iff_ne, ne_eq] at h
      exact h (BitVec.eq_of_toNat_eq (by rw [hbd, h0]; rfl))
    have hjm : x.Ms.length - (s.regs.rbp.toBitVec - 1#64).toNat = j + 1 := by rw [hbd]; lia
    xcut .maj
    · refine ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hpm, hmf, by rw [hbd]; lia,
        by rw [hbd]; lia, ?_, ?_⟩
      · simp only [jM, hjm]
        rw [h12]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · simp only [jM, hjm]; exact hmd
    · simp only [Body] at hm ⊢; rw [ro_eq2 hA hB]; xsep hm
    · rw [hbd]; lia
  ·
    have h0 : x.Ms.length - j - 1 = 0 := by
      have h := congrArg BitVec.toNat ‹s.regs.rbp.toBitVec - 1#64 = 0#64›
      rw [hbd] at h; exact h
    xcut .ret
    · exact ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩,
        ret_model hfix hfl hpm hmf (fun i hi _ => hmd i hi (by lia))⟩
    · simp only [Body] at hm ⊢; rw [ro_eq2 hA hB]; xsep hm
    · lia

set_option maxHeartbeats 4000000 in
theorem r_ret {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode.code k) (x : BFArgs σ)
    (rdw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 x rdw R ra t).Region (bfC.Outcome 0 x R ra t) .ret := by
  xenter hk
  obtain ⟨hfix, hfl, ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13⟩, hres⟩ := hpre
  have hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfix' := hfix
  obtain ⟨⟨-, -, -, -, -, hst, hlo⟩, ⟨-, -, -, -, harea⟩, -, hrdIn, -⟩ := hfix'
  obtain ⟨-, -, -, hsh, -⟩ := hst
  have h56 := (harea.guard (slack := 48) (by lia)).1
  have hrs : RdOK s.regs.rsp.toBitVec 48 := by
    refine RdOK.within h56 ?_
    rw [show s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 48) = 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    decide
  simp only [FrameCells, Body]
  rw [hT]
  xrun hk
  xend
  refine bf_ret (by show s.regs.rsp.toBitVec + 48#64 = _; rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
    ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept hres ?_
  simp only [Cells]
  rw [ro_eqC hsh.hdrIn hsh.mwIn hrdIn, split48 (by lia), hT,
    show s.regs.rsp.toBitVec + 40#64 - 8#64 = s.regs.rsp.toBitVec + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec + 40#64 - 16#64 = s.regs.rsp.toBitVec + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec + 40#64 - 24#64 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec + 40#64 - 32#64 = s.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec + 40#64 - 40#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec + 40#64 - 48#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xsep hm

/-! ## The theorem -/

open ConLecheX86.F2.Prove.Lvl.Zeroness (zC) in
open ConLecheX86.Prove.F11.Drv.MemberFlagsCheck (mfC) in
/-- **`ib_block_flags_check` meets `bfC`**, relative to the contracts of its three callees (`lvl_zeroness`'s `zC`,
`ib_member_flags_check`'s `mfC`, `env_find_table`'s `envFindTableC`), on every host that holds the code of
`BlockFlagsCheckCode`, at every placement `k`. -/
theorem bf_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Drv.BlockFlagsCheckCode.code k)
    (hz : zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hm : mfC.Meets 0 (Kraken.Labels.label! "ib_member_flags_check"))
    (he : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table")) :
    (bfC (σ := σ)).Meets 0 (Kraken.Labels.label! "ib_block_flags_check") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hargs' := hargs
  obtain ⟨-, -, -, -, -, ⟨-, -, -, -, ⟨rdw, hrdw⟩, -⟩, -⟩ := hargs'
  exact (cuts2 x rdw R ra t).runs_label (fun
    | .entry => r_entry hk x rdw R ra t
    | .agree => r_agree hk x rdw R ra t
    | .agreed => r_agreed hk hz x rdw R ra t
    | .members => r_members hk hm x rdw R ra t
    | .maj => r_maj hk x rdw R ra t
    | .tab j tw cw => r_tab hk he x rdw R ra t j tw cw
    | .next j tw cw => r_next hk x rdw R ra t j tw cw
    | .ret => r_ret hk x rdw R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hstk, ⟨hargs, hacc, hal, hrdw⟩, hargs⟩ hmem

end ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
