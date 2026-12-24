import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.M4b.Positivity

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest

open ConLecheX86.Prove.F11

/-! ## The environment's constant types -/

variable (T : TierI)

/-! ## `ib_nest_container` -/

/-- `ib_nest_container(rdi C)`: a name handle; the ghost `E`, the environment's image at the call, which the answer's `CS_LPS` words point into. -/
structure NC where
  C : Handle
  E : ConLecheX86.Prove.Env.EnvImg

def LpsEnv (E : ConLecheX86.Prove.Env.EnvImg) (L : BitVec 64) (lps : List Handle) : Prop :=
  ∃ p : Nat, (L = E.eb + BitVec.ofNat 64 (8 * p) ∧ ConLecheX86.Prove.Env.ListAt E.ews E.et p lps) ∨
    (L = E.rb + BitVec.ofNat 64 (8 * p) ∧ ConLecheX86.Prove.Env.ListAt E.rws E.rt p lps)

def CtsOut (Loc : BitVec 64 → List Handle → Prop) (rt rt' c : BitVec 64) (cs : List (CValH × Nat)) : SepProp :=
  ∃∗ cw : List (BitVec 64),
    ⌜CsRep cs cw ∧ (∀ j (hj : j < cs.length), Loc (cw.getD (3 * j + 2) 0#64) (cs[j]).1.lps) ∧
      rt.toNat ≤ c.toNat ∧ c.toNat + 8 + 8 * cw.length ≤ rt'.toNat⌝ ∗
      (memRegion rt (c.toNat - rt.toNat) ∗ (c ↦₆₄* (BitVec.ofNat 64 cs.length :: cw)) ∗
        memRegion (c + BitVec.ofNat 64 (8 + 8 * cw.length)) (rt'.toNat - (c.toNat + 8 + 8 * cw.length)))

/-- The answer registers of `ib_nest_container`: `-1` for none, else the parameter count (below `2^32`); then
the entries' types are live; last, every entry's field count has room for its telescope (`3 * nF < 2 ^ 32`, from
the strip `nestCtorEntry` ran). -/
def NC.res (v : Option (Nat × List (CValH × Nat))) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec = BitVec.allOnes 64
  | some (n, cs) => s.regs.rax.toBitVec.toNat = n ∧ n < 2 ^ 32 ∧ cs.length < 2 ^ 32 ∧
      (∀ c ∈ cs, LiveE σ'.store c.1.type) ∧
      ∀ c ∈ cs, 3 * c.2 < 2 ^ 32

/-- The room's bytes at the return: the CTS at `rdx` for an answer, any bytes for none. -/
def NC.out (x : NC) (v : Option (Nat × List (CValH × Nat))) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  match v with
  | none => memRegion rt (rt'.toNat - rt.toNat)
  | some (_, cs) => CtsOut (LpsEnv x.E) rt rt' s.regs.rdx.toBitVec cs

section Contracts

variable [XHost]

end Contracts

/-! ## `ib_nest_frame_mates` -/

/-- A W_IB u32 list made in the room `[rt, rt')`: at `L` the handles `hs`, the bytes before and after any. -/
def ListOut (rt rt' L : BitVec 64) (hs : List Handle) : SepProp :=
  ⌜rt.toNat ≤ L.toNat ∧ L.toNat + 4 * hs.length ≤ rt'.toNat ∧ (∀ h ∈ hs, h < 2 ^ 32)⌝ ∗
    (memRegion rt (L.toNat - rt.toNat) ∗ IbList L (hs.map (BitVec.ofNat 32)) ∗
      memRegion (L + BitVec.ofNat 64 (4 * hs.length)) (rt'.toNat - (L.toNat + 4 * hs.length)))

section Contracts

variable [XHost]

end Contracts

end ConLecheX86.Prove.F11.Nest
