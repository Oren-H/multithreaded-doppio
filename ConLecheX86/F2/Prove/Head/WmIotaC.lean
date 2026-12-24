import ConLecheX86.F2.Prove.Head.WmIotaModel
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-- The arguments; ghosts: the recursor's name `c`, its levels `us` and its record. -/
structure WIA where
  R : BitVec 64
  base : BitVec 64
  r : Handle
  us : Handle
  m : Handle
  d : Nat
  c : Handle
  cv : CValH
  mI : Nat
  rP : Nat
  isK : Bool
  rules : List RecRuleH

def WIA.regs (σ : RState) (x : WIA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.R ∧ t.regs.rsi.toBitVec = x.base ∧ t.regs.rdx.toBitVec.toNat = x.r ∧ t.regs.rcx.toBitVec.toNat = x.m ∧
    t.regs.r8.toBitVec.toNat = x.d ∧ LiveE σ.store x.m ∧ σ.store.viewE? x.r = some (.const x.c x.us) ∧ x.c = x.cv.name ∧
    (σ.store.decodeE x.cv.type).isSome ∧ (∀ rl ∈ x.rules, IsName σ.store rl.ctor) ∧ IsName σ.store x.cv.name

/-- The answer in registers. -/
def WIA.res (v : WmI) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | .no => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64
  | .ask => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 1#64
  | .fire b major nf => s.regs.rax.toBitVec.toNat = b ∧ LiveE σ'.store b ∧ s.regs.rdx.toBitVec.toNat = major ∧ LiveE σ'.store major ∧
      s.regs.rcx.toBitVec.toNat = nf ∧ ∃ L, Red.appArgsAccS σ'.store major [] = some L ∧ nf ≤ L.length

section Contract

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The recursor's record as its name's link gives it: in the environment's own table, whose base word `base` is. (The text reads a constructor's record from the same base.) -/
def WIA.xi (x : WIA) (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  CRecAt xi.env (.recInfo x.cv x.mI x.rP x.isK x.rules) x.R x.base ∧ x.base = xi.env.eb

/-- **`wm_iota` at rank `n`.** -/
noncomputable def wmIotaC (n : Nat) : X86WP.Mech.Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) WIA) :=
  rmCX (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := WIA.regs, res := WIA.res } (WIA.xi W)
    (fun x fe e => wmIotaHF2 fe e (K fe n e) x.d x.c x.r x.cv x.mI x.isK x.rules x.m) n

end Contract

end ConLecheX86.F2.Prove.F7.WmIota
