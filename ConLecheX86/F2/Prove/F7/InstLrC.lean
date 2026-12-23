import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Models.Head.Machine
import ConLecheX86.F2.Prove.Walk.LrSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.F7 (LiveE resH fuelTop)

namespace ConLecheX86.F2.Prove.F7.InstLr

/-- The arguments: the constant node, the term, the end of the values' cells, the values (memory order). -/
structure LrA where
  L : Handle
  t : Handle
  top : BitVec 64
  cs : List (BitVec 32)

/-- The values' handles. -/
def LrA.args (x : LrA) : Array Handle := (x.cs.map BitVec.toNat).toArray

def LrA.regs (σ : RState) (x : LrA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.t ∧ t.regs.rsi.toBitVec = x.top ∧ t.regs.rdx.toBitVec.toNat = x.cs.length ∧ t.regs.rcx.toBitVec.toNat = x.L ∧
    4 * x.cs.length ≤ x.top.toNat ∧ LiveE σ.store x.t ∧ ∀ v ∈ x.cs, LiveE σ.store v.toNat ∧ lbrCut σ.store v.toNat 0 = true

/-- The caller's cells: the values. -/
def LrA.xcells (x : LrA) : SepProp := ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs

def LrA.xacc [XHost] (x : LrA) : Prop := RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length)

/-- **What the call asks of the constant**: the table has it, with as many names as `L` has levels; and of the values: one at least for an open term. -/
def LrA.fits (fe : EnvV) (σ : RState) (x : LrA) : Prop :=
  ∃ n us usL c, σ.store.viewE? x.L = some (.const n us) ∧ σ.store.viewLs? us = some usL ∧ fe.base.findH σ.store n = some c ∧
    usL.length = c.cv.lps.length ∧ (lbrCut σ.store x.t 0 = false → 0 < x.cs.length)

/-- The table's constant of that name, by the names: what the name's link reaches (`EnvRep`), said without the store. -/
def named (fe : EnvV) (n : Handle) (c : CInfoH) : Prop := fe.base.consts.toList.find? (fun c => c.cv.name == n) = some c

open Classical in
/-- **The model of `inst_lr`.** The record found by the link is the one of that name (`named`; it always is where the reduction state stands for
an environment, and then the text asks nothing). -/
noncomputable def lrH (fe : EnvV) (L t : Handle) (args : Array Handle) : RM Handle := do
  match ← Red.view L with
  | .const n us =>
    match ← ConLecheX86.Link.Head.linkC fe n with
    | some c =>
      if named fe n c then do
        let vs ← Red.lsView us
        Red.runW (ConLecheX86.F2.Prove.Walk.Lr.topF (decide (fe.ovl.length ≠ 0)) c.cv.lps vs args t)
      else throw .exhausted
    | none => throw .exhausted
  | _ => throw .exhausted

/-- A run of the model from its parts. -/
theorem lrH_ok {fe : EnvV} {L t n us r : Handle} {args : Array Handle} {usL : List Handle} {c : CInfoH} {σ : RState} {st' : Store}
    (hv : σ.store.viewE? L = some (.const n us)) (hl : σ.store.viewLs? us = some usL) (hf : fe.base.findH σ.store n = some c) (hnm : named fe n c)
    (hrun : ConLecheX86.F2.Prove.Walk.Lr.topF (decide (fe.ovl.length ≠ 0)) c.cv.lps usL args t σ.store = some (r, st')) :
    lrH fe L t args σ = .ok (r, { σ with store := st' }) := by
  simp only [lrH, Red.view, ConLecheX86.Link.Head.linkC, Red.lsView, Red.readS, Red.runW, hv, hf, hl, hrun, ite_eq_left hnm, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.bind, Except.pure, set, StateT.set, MonadStateOf.set]

/-- What a run of the model comes from. -/
theorem lrH_inv {fe : EnvV} {L t r : Handle} {args : Array Handle} {σ σ' : RState} (h : lrH fe L t args σ = .ok (r, σ')) :
    ∃ n us usL c st', σ.store.viewE? L = some (.const n us) ∧ σ.store.viewLs? us = some usL ∧ fe.base.findH σ.store n = some c ∧ named fe n c ∧
      ConLecheX86.F2.Prove.Walk.Lr.topF (decide (fe.ovl.length ≠ 0)) c.cv.lps usL args t σ.store = some (r, st') ∧ σ' = { σ with store := st' } := by
  cases hv : σ.store.viewE? L with
  | none => simp [lrH, Red.view, ConLecheX86.Link.Head.linkC, Red.lsView, Red.readS, Red.runW, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.bind, Except.pure, set, StateT.set, MonadStateOf.set, throw, throwThe, MonadExceptOf.throw, StateT.lift, hv] at h
  | some v =>
    cases v with
    | const n us =>
      cases hf : fe.base.findH σ.store n with
      | none => simp [lrH, Red.view, ConLecheX86.Link.Head.linkC, Red.lsView, Red.readS, Red.runW, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.bind, Except.pure, set, StateT.set, MonadStateOf.set, throw, throwThe, MonadExceptOf.throw, StateT.lift, hv, hf] at h
      | some c =>
        by_cases hnm : named fe n c
        case neg => simp [lrH, Red.view, ConLecheX86.Link.Head.linkC, Red.readS, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
          Pure.pure, StateT.pure, Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, hv, hf, ite_eq_right hnm] at h
        cases hl : σ.store.viewLs? us with
        | none => simp [lrH, Red.view, ConLecheX86.Link.Head.linkC, Red.lsView, Red.readS, Red.runW, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.bind, Except.pure, set, StateT.set, MonadStateOf.set, throw, throwThe, MonadExceptOf.throw, StateT.lift, hv, hf, hl, ite_eq_left hnm] at h
        | some usL =>
          cases hr : ConLecheX86.F2.Prove.Walk.Lr.topF (decide (fe.ovl.length ≠ 0)) c.cv.lps usL args t σ.store with
          | none =>
            generalize hph : decide (fe.ovl.length ≠ 0) = ph at hr
            unfold lrH at h
            rw [hph] at h
            simp [ Red.view, ConLecheX86.Link.Head.linkC, Red.lsView, Red.readS, Red.runW, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.bind, Except.pure, set, StateT.set, MonadStateOf.set, throw, throwThe, MonadExceptOf.throw, StateT.lift, hv, hf, hl, hr, ite_eq_left hnm] at h
          | some p =>
            obtain ⟨r', st'⟩ := p
            rw [lrH_ok hv hl hf hnm hr] at h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨n, us, usL, c, st', rfl, hl, hf, hnm, hr, rfl⟩
    | _ => simp [lrH, Red.view, ConLecheX86.Link.Head.linkC, Red.lsView, Red.readS, Red.runW, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.bind, Except.pure, set, StateT.set, MonadStateOf.set, throw, throwThe, MonadExceptOf.throw, StateT.lift, hv] at h

variable (V : ConLecheX86.F2.Prove.F7.KView) [XHost]

/-- The registers, the cells, the result; the need: the bytes below `rsp` that are used before a guard is read. -/
def lrSig : ConLecheX86.Prove.F7.KSig LrA Handle := { regs := LrA.regs, res := resH, xcells := LrA.xcells, xacc := LrA.xacc, need := 232 }

/-- **The contract of `inst_lr`** in the knot form. -/
noncomputable def instLrK : Contract (ConLecheX86.F2.Prove.F7.KArgs V LrA) :=
  { ConLecheX86.F2.Prove.F7.rmC V lrSig (fun x fe _ => lrH fe x.L x.t x.args) fuelTop with
    args := fun a t => (ConLecheX86.F2.Prove.F7.rmC V lrSig (fun x fe _ => lrH fe x.L x.t x.args) fuelTop).args a t ∧ a.a.fits a.fe a.σ }

end ConLecheX86.F2.Prove.F7.InstLr
