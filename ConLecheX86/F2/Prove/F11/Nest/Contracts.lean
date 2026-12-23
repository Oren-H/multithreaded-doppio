import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.M4b.Positivity
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.InternC2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The environment's constant types -/

/-- **TYPES**: every constant the view `fe` finds has a live type. -/
def TypesOK (st : Store) (fe : EnvV) : Prop := ∀ n c, fe.findV st n = some c → LiveE st c.cv.type

/-- The hypothesis on the tier: wherever the image stands for the state at a view, the view's types are live. -/
def TierTypes (T : TierI) : Prop := ∀ fe x σ, KRep T.V fe x σ → TypesOK σ.store fe

theorem tierTypes_of [X86WP.XHost] {T : TierI} {W : ConLecheX86.F2.Prove.F7.KView} (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W) : TierTypes T := by
  cases T
  dsimp only at hT
  subst hT
  exact fun _ _ _ h n c hf => FoundTypes.live (ConLecheX86.F2.Prove.F7.EnvOKW.types h.2.2.1) hf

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

/-- The signature of `ib_nest_container`. -/
def ctnSig (nd : Nat) : ISig NC (Option (Nat × List (CValH × Nat))) where
  regs σ x t := t.regs.rdi.toBitVec.toNat = x.C ∧ IsNameN σ.store x.C
  res := NC.res
  out := NC.out
  need := nd

/-- **`ib_nest_container`**: M4b's `nestContainer fe C` at `T.I`, in the `ibEC` form: `ibC` with the ghost `E` the
environment's image at the call (`L.img`) and the image's environment unchanged at the return. -/
def nestContainerC (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T NC) :=
  ibEC T (ctnSig nd) (fun x fe => @nestContainer RState T.I fe x.C) (fun a => L.img a.x.env = a.a.E)
    (fun a _ _ x' => x'.env = a.x.env)

end Contracts

/-! ## `ib_nest_frame_mates` -/

/-- A W_IB u32 list made in the room `[rt, rt')`: at `L` the handles `hs`, the bytes before and after any. -/
def ListOut (rt rt' L : BitVec 64) (hs : List Handle) : SepProp :=
  ⌜rt.toNat ≤ L.toNat ∧ L.toNat + 4 * hs.length ≤ rt'.toNat ∧ (∀ h ∈ hs, h < 2 ^ 32)⌝ ∗
    (memRegion rt (L.toNat - rt.toNat) ∗ IbList L (hs.map (BitVec.ofNat 32)) ∗
      memRegion (L + BitVec.ofNat 64 (4 * hs.length)) (rt'.toNat - (L.toNat + 4 * hs.length)))

/-- The answer registers of `ib_nest_frame_mates`: `rdx` the number of mates; the mates' count below `2^32` (the
block's u32 count word) and every mate a name node of the store. -/
def FM.res (v : List Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rdx.toBitVec.toNat = v.length ∧ v.length < 2 ^ 32 ∧ ∀ c ∈ v, IsNameN σ'.store c

/-- The room's bytes at the return: the mates' list at `rax`. -/
def FM.out (_ : NC) (v : List Handle) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ListOut rt rt' s.regs.rax.toBitVec v

section Contracts

variable [XHost]

/-- The signature of `ib_nest_frame_mates` (`rdi` = C, a name handle). -/
def fmSig (nd : Nat) : ISig NC (List Handle) where
  regs σ x t := t.regs.rdi.toBitVec.toNat = x.C ∧ IsNameN σ.store x.C
  res := FM.res
  out := FM.out
  need := nd

/-- **`ib_nest_frame_mates`**: M4b's `nestFrameMates fe C` at `T.I`, in the `ibC` form. -/
def frameMatesC (nd : Nat) : Contract (IArgs T NC) :=
  ibC T (fmSig nd) (fun x fe => @nestFrameMates RState T.I fe x.C)

end Contracts

end ConLecheX86.F2.Prove.F11.Nest
