import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.NestState.RoomOut
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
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
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.NestC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace

variable [XHost]

variable (T : TierI)

def nestW {α : Type} (ns : α → NestState) (a : IArgs T α) : Prop := 0 < a.rb.toNat ∧ NsRoomOK (ns a.a) a.rt

/-! ## `ib_nest_pos(rdi ctx, rsi fuel, rdx prog, rcx dep, r8 kb, r9 e) -> rax kind, rdx nd` -/

/-- **`ib_nest_pos`**: M4b's `nestPos mode fe ctx fuel prog dep kb e ns`. -/
def npC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NPA) :=
  ibKWC T (ConLecheX86.Prove.F11.Nest.npSig nd) (fun x => NsCells x.C x.ns)
    (fun x fe => @nestPosF2 RState T.I x.mode fe x.ctx x.fuel x.prog x.dep x.kb x.e x.ns) (nestW T (·.ns))

/-! ## `ib_nest_cont(rdi ctx, rsi fuel, rdx prog, rcx kb, r8 hd, r9 D) -> rax kind` -/

/-- **`ib_nest_cont`**: M4b's `nestCont mode fe ctx fuel prog kb n us args ns` (`hd` the const node `n.{us}`). -/
def ncC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NCA) :=
  ibKWC T (ConLecheX86.Prove.F11.Nest.ncSig nd) (fun x => NsCells x.C x.ns)
    (fun x fe => @nestContF2 RState T.I x.mode fe x.ctx x.fuel x.prog x.kb x.n x.us x.args x.ns) (nestW T (·.ns))

/-- **`ib_nest_cont_key`**: M4b's `nestContKey mode fe ctx fuel prog kb n us ds nPc cty ns` at the KEY's
`(n, us, ds)`. -/
def nckC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NKA) :=
  ibKWC T (ConLecheX86.Prove.F11.Nest.nkSig nd) (fun x => NsCells x.C x.ns)
    (fun x fe => @nestContKeyF2 RState T.I x.mode fe x.ctx x.fuel x.prog x.kb x.key.cname x.key.lvls x.key.ds x.nPc
      x.cty x.ns) (nestW T (·.ns))

/-- **`ib_nest_cont_new`**: M4b's `nestContNew mode fe ctx fuel prog kb n us ds nPc cty ns`. -/
def ncnC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NKA) :=
  ibKWC T (ConLecheX86.Prove.F11.Nest.nkSig nd) (fun x => NsCells x.C x.ns)
    (fun x fe => @nestContNewF2 RState T.I x.mode fe x.ctx x.fuel x.prog x.kb x.key.cname x.key.lvls x.key.ds x.nPc
      x.cty x.ns) (nestW T (·.ns))

/-! ## `ib_nest_frame(rdi ctx, rsi fuel, rdx prog, rcx hi, r8 KEY, r9 GRP)` -/

/-- **`ib_nest_frame`**: M4b's `nestFrame mode fe ctx fuel prog hi us ds nPc grp ns` at the KEY's `(us, ds)`. -/
def nfC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NFA) :=
  ibKWC T (ConLecheX86.Prove.F11.Nest.nfSig nd) (fun x => NsCells x.C x.ns)
    (fun x fe => @nestFrameF2 RState T.I x.mode fe x.ctx x.fuel x.prog x.hi x.key.lvls x.key.ds x.nPc x.grp x.ns)
    (nestW T (·.ns))

/-! ## `ib_nest_ctors(rdi FRAME, rsi CS, rdx n, rcx OUTS)` -/

/-- The tie of `.env E` to the knot image's environment at the call. -/
def NLk.tie (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (lk : ConLecheX86.Prove.F11.Nest.NLk) (x : KImg T.V) : Prop :=
  match lk with
  | .blk _ => True
  | .env E => EL.img x.env = E

/-- **`ib_nest_ctors`**: M4b's `nestCtors mode fe ctx root fuel prog hi us ds names holes cs ns []` with the FRAME's
`(hi, us, ds, names, holes, fuel, root)`; OUTS (16 bytes per constructor, the caller's) written. -/
def ncsC (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NCsA) :=
  ibKWC T (ConLecheX86.Prove.F11.Nest.ncsSig nd) (fun x => NsCells x.C x.ns ∗ memRegion x.O (16 * x.cs.length))
    (fun x fe => @nestCtorsF2 RState T.I x.mode fe x.ctx x.fr.root x.fr.fuel x.prog x.fr.hi x.fr.us x.fr.ds
      x.fr.names x.fr.holes x.cs x.ns []) (fun a => nestW T (·.ns) a ∧ NLk.tie T EL a.a.lk a.x)

/-! ## `ib_nest_fields(rdi FRAME, rsi fuel, rdx nF, rcx cur, r8 kinds, r9 nds) -> rax cur'` -/

/-- **`ib_nest_fields`**: M4b's `nestFields mode fe ctx fuel prog hi nF 0 cur ns [] []` (`hi` the FRAME's); the
kinds and nds lists (`nF` u32 cells each, the caller's) written. -/
def nfdC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NFdA) :=
  ibKWC T (ConLecheX86.Prove.F11.Nest.nfdSig nd) (fun x => NsCells x.C x.ns ∗ memRegion x.Kp (4 * x.nF) ∗ memRegion x.Np (4 * x.nF))
    (fun x fe => @nestFieldsF2 RState T.I x.mode fe x.ctx x.fuel x.prog x.fr.hi x.nF 0 x.cur x.ns [] [])
    (nestW T (·.ns))

/-- **`ib_nest_canon_crest`**: M4b's `nestCanonCrest names us n cty`. -/
def nccC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.CCA) :=
  ibC T (ConLecheX86.Prove.F11.Nest.ccSig nd) (fun x _ => @nestCanonCrestF2 RState T.I x.names x.us x.n x.cty)

/-- **`ib_nest_crest`**: M4b's `nestCrest names us ds holes cty` (the map record `fm` = `keyMap ds holes`, owned:
the FRAME's inline FVMAP). -/
def ncrC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.CrA) :=
  ibC T (ConLecheX86.Prove.F11.Nest.crSig nd) (fun x _ => @nestCrestF2 RState T.I x.names x.us x.ds x.holes x.cty)

def nccKC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.CCA) :=
  ibEC T (ConLecheX86.Prove.F11.Nest.ccSig nd) (fun x _ => @nestCanonCrestF2 RState T.I x.names x.us x.n x.cty) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

def ncrKC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.CrA) :=
  ibEC T (ConLecheX86.Prove.F11.Nest.crSig nd) (fun x _ => @nestCrestF2 RState T.I x.names x.us x.ds x.holes x.cty) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

def npCf (nd f : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NPA) := ConLecheX86.Prove.F11.Nest.restrictC (npC T nd) (fun a => a.a.fuel ≤ f)
def ncCf (nd f : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NCA) := ConLecheX86.Prove.F11.Nest.restrictC (ncC T nd) (fun a => a.a.fuel ≤ f)
def nckCf (nd f : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NKA) := ConLecheX86.Prove.F11.Nest.restrictC (nckC T nd) (fun a => a.a.fuel ≤ f)
def ncnCf (nd f : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NKA) := ConLecheX86.Prove.F11.Nest.restrictC (ncnC T nd) (fun a => a.a.fuel ≤ f)
def nfCf (nd f : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NFA) := ConLecheX86.Prove.F11.Nest.restrictC (nfC T nd) (fun a => a.a.fuel ≤ f)
def nfdCf (nd f : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NFdA) := ConLecheX86.Prove.F11.Nest.restrictC (nfdC T nd) (fun a => a.a.fuel ≤ f)
/-- `ib_nest_ctors` inside a frame (`FR_ROOT = 0`) at fuel at most `f`. -/
def ncsCf (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd f : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NCsA) :=
  ConLecheX86.Prove.F11.Nest.restrictC (ncsC T EL nd) (fun a => a.a.fr.root = false ∧ a.a.fr.fuel ≤ f)
/-- `ib_nest_ctors` at the root frame (`FR_ROOT = 1`): it runs `ib_nest_fields` at any fuel. -/
def ncsCroot (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Nest.NCsA) := ConLecheX86.Prove.F11.Nest.restrictC (ncsC T EL nd) (fun a => a.a.fr.root = true)

theorem npC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (npCf T nd f).Meets d e) : (npC T nd).Meets d e :=
  ConLecheX86.Prove.F11.Nest.meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem ncC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (ncCf T nd f).Meets d e) : (ncC T nd).Meets d e :=
  ConLecheX86.Prove.F11.Nest.meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem nckC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (nckCf T nd f).Meets d e) : (nckC T nd).Meets d e :=
  ConLecheX86.Prove.F11.Nest.meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem ncnC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (ncnCf T nd f).Meets d e) : (ncnC T nd).Meets d e :=
  ConLecheX86.Prove.F11.Nest.meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem nfC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (nfCf T nd f).Meets d e) : (nfC T nd).Meets d e :=
  ConLecheX86.Prove.F11.Nest.meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem nfdC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (nfdCf T nd f).Meets d e) : (nfdC T nd).Meets d e :=
  ConLecheX86.Prove.F11.Nest.meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem ncsC_of_fuel {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {nd d : Nat} {e : Int64} (hr : (ncsCroot T EL nd).Meets d e)
    (h : ∀ f, (ncsCf T EL nd f).Meets d e) : (ncsC T EL nd).Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  cases hroot : x.a.fr.root
  · exact h x.a.fr.fuel x R ra t hcall ⟨hargs, hroot, Nat.le_refl _⟩ hacc hstk
  · exact hr x R ra t hcall ⟨hargs, hroot⟩ hacc hstk

end ConLecheX86.F2.Prove.F11.Nest
