import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.ContainerModel
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F11.Nest.EnvFindI
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.Ctn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Ctn

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer (code)

/-! ## The two areas of the environment's image -/

/-- An area of the image: ENV (`true`: the prefix CRECs) or the overlay's record area (`false`). -/
def aB (e : ConLecheX86.Prove.Env.EnvImg) : Bool → BitVec 64 | true => e.eb | false => e.rb
def aW (e : ConLecheX86.Prove.Env.EnvImg) : Bool → List (BitVec 64) | true => e.ews | false => e.rws
def aL (e : ConLecheX86.Prove.Env.EnvImg) : Bool → Nat | true => e.et | false => e.rt

/-- **`env_find`'s CREC, with its area**: `rax` = the CREC at word `o` of the area, `rdx` = the area's base. -/
def CRecIn (e : ConLecheX86.Prove.Env.EnvImg) (c : CInfoH) (rax rdx : BitVec 64) (pre : Bool) (o : Nat) : Prop :=
  rax = aB e pre + BitVec.ofNat 64 (8 * o) ∧ rdx = aB e pre ∧ ConLecheX86.Prove.Env.CRecOK (aW e pre) (aL e pre) o c

/-! ## The ghost of the loop head -/

/-- The IND found at the entry: its area, its word offset, its record. -/
structure Ind where
  pre : Bool
  o : Nat
  cv : CValH
  caps : IndCapsH

/-- The ghost of the loop head after `i` names: the fuel word, the entries made (in order: `(cv, nPc, nF)`), the CTS
words after the count (`3n` of them; the first `3m` the entries'), the count word's old bytes, the two scratch
locals. -/
structure G where
  i : Nat
  φ : Nat
  ents : List (CValH × Nat × Nat)
  w0 : BitVec 64
  cw : List (BitVec 64)
  w8 : BitVec 64
  w16 : BitVec 64

inductive Cut | entry | loop (d : Ind) (g : G)

/-- **NAMES at the tier**: wherever the image stands for the state, the view's records hold name nodes where they name
constants. -/
def TierNames (T : TierI) : Prop := ∀ fe x σ, KRep T.V fe x σ → NamesOK σ.store fe

theorem tierNames_of [XHost] {T : TierI} {W : ConLecheX86.F2.Prove.F7.KView} (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W) : TierNames T := by
  cases T
  dsimp only at hT
  subst hT
  exact fun _ _ _ h => h.2.2.1.2

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- The environment image of the call. -/
abbrev eI (a : IArgs T NC) : ConLecheX86.Prove.Env.EnvImg := L.img a.x.env

/-- The constructor list's address. -/
def lcA (a : IArgs T NC) (d : Ind) : BitVec 64 :=
  aB (eI T L a) d.pre + BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld ((aW (eI T L a) d.pre).getD (d.o + 4) 0) 32 32)

/-- The nPc word: the IND's `nparams` until the first entry, then the first entry's `nPc`. -/
def nPcOf (d : Ind) (ents : List (CValH × Nat × Nat)) : Nat :=
  match ents with
  | [] => d.caps.nparams
  | c :: _ => c.2.1

/-- The room's top after the function's own allocation. -/
abbrev topC (a : IArgs T NC) (d : Ind) : BitVec 64 := a.rt + BitVec.ofNat 64 (8 + 24 * d.caps.ctors.length)

/-- The entries' CS form (`CsRep` of the answer's entries) and their `CS_LPS` places. -/
def EntsOK (a : IArgs T NC) (ents : List (CValH × Nat × Nat)) (cw : List (BitVec 64)) : Prop :=
  CsRep (ents.map fun c => (c.1, c.2.2)) (cw.take (3 * ents.length)) ∧
    (∀ j (hj : j < ents.length), LpsEnv a.a.E (cw.getD (3 * j + 2) 0#64) (ents[j]).1.lps) ∧
    ∀ c ∈ ents, LiveE a.σ.store c.1.type

/-- The facts of the loop head after `g.i` names. -/
def LoopRegs (nd : Nat) (a : IArgs T NC) (t s : MachineData) (d : Ind) (g : G) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
    s.regs.rbx.toBitVec = lcA T L a d ∧ s.regs.rbp.toBitVec.toNat = d.caps.ctors.length ∧
    s.regs.r12.toBitVec.toNat = g.i ∧ s.regs.r13.toBitVec.toNat = g.ents.length ∧
    g.i ≤ d.caps.ctors.length ∧ g.ents.length ≤ g.i ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (nestContainerC T L nd).args a s0 ∧
      (nestContainerC T L nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    a.fe.findV a.σ.store a.a.C = some (.indInfo d.cv d.caps) ∧
    ConLecheX86.Prove.Env.CRecOK (aW (eI T L a) d.pre) (aL (eI T L a) d.pre) d.o (.indInfo d.cv d.caps) ∧
    List.filterMapM.loop (CModel.ctorF T a.fe a.a.C) d.caps.ctors [] a.σ =
      List.filterMapM.loop (CModel.ctorF T a.fe a.a.C) (d.caps.ctors.drop g.i) g.ents.reverse a.σ ∧
    g.cw.length = 3 * d.caps.ctors.length ∧ EntsOK T a g.ents g.cw ∧ g.φ ≤ a.φ ∧
    (topC T a d).toNat ≤ a.rl.toNat ∧ a.rt.toNat + 8 + 24 * d.caps.ctors.length ≤ a.rl.toNat ∧
    IbRoomOK a.rb (topC T a d) a.rl

/-- The memory of the loop head. -/
def loopMem (a : IArgs T NC) (R : SepProp) (ra : Int64) (t s : MachineData) (d : Ind) (g : G) : SepProp :=
  ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (nPcOf d g.ents)) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ a.rt) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ g.w16) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.w8) ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 a.a.C) ∗
    KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (topC T a d) a.rl ∗
    (a.rt ↦₆₄* (g.w0 :: g.cw)) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (nd : Nat) (a : IArgs T NC) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_nest_container" | .loop _ _ => "ib_nest_container__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (nestContainerC T L nd).args a s ∧ (nestContainerC T L nd).acc a s
    | .loop d g => fun s => LoopRegs T L nd a t s d g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((nestContainerC T L nd).pre a t.noMem ∗ R))
    | .loop d g => fun s => SepProp.Satisfies (loopMem T a R ra t s d g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop d g => fun _ => d.caps.ctors.length - g.i

end ConLecheX86.F2.Prove.F11.Nest.Ctn
