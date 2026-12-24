import ConLecheX86.F2.Prove.F7.CtxF2
import ConLecheX86.F2.Prove.F7.KCallF
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- The view says nothing of what stands open; the flag is down. -/
structure CtxFree (V : KView) : Prop where
  rep : ∀ {fe : EnvV} {x : KImg V} {σ : RState} (G : List Handle), KRep V fe x σ → KRep V fe x (putCtx σ G)
  strict : ∀ {fe : EnvV} {x : KImg V} {σ : RState}, KRep V fe x σ → σ.strict = false

/-- `KPadsKept` composes over stores that grew while other variables stood open. -/
theorem KPadsKept.transC {a b c : Store} {i0 i1 i2 : StoreImg2} (hab : ExtC a b) (hbc : ExtC b c) (h1 : KPadsKept a b i0 i1) (h2 : KPadsKept b c i1 i2) :
    KPadsKept a c i0 i2 := fun u hu hp => by
  have hp' : b.PadAt u := ⟨hp.1, fun g e he hc => hp.2 g e (hbc.nodes g e he) hc⟩
  rw [h2 u (Nat.lt_of_lt_of_le hu hab.top) hp, h1 u hu hp']

theorem LiveE.extC {a b : Store} {h : Handle} (hl : LiveE a h) (hx : ExtC a b) : LiveE b h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  show (b.viewE? h).isSome = true
  rw [hx.viewE? hv]; rfl

/-- The arguments of `ctx_open`. -/
structure OA where
  d : Nat
  T : Handle
  first : Bool

def OA.regs (σ : RState) (x : OA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.d ∧ t.regs.rsi.toBitVec.toNat = x.T ∧ (x.first = true ↔ t.regs.rdx.toBitVec = 0#64) ∧ LiveE σ.store x.T

/-- The arguments of `ctx_close`. -/
structure CA where
  e : Handle
  d : Nat
  vs : List Handle

def CA.regs (σ : RState) (x : CA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ t.regs.rdx.toBitVec.toNat = x.vs.length ∧ LiveE σ.store x.e

section Contracts
variable [XHost] (V : KView)

/-- **`ctx_open`**, `op` the opening at the store's second form, `nd` the stack it may use. -/
abbrev ctxOpenK (op : Nat → Handle → Bool → RM Handle) (nd : Nat) : Contract (KArgs V OA) :=
  rmCF V { regs := OA.regs, res := resH, need := nd } (fun _ _ => True) (fun x _ σ => AfterOne σ x.d x.first) (fun x _ _ => openC op x.d x.T x.first) fuelTop

/-- **`ctx_close`**, `cl` the closing at the store's second form, `nd` the stack it may use. -/
abbrev ctxCloseK (cl : Nat → List Handle → Handle → RM Handle) (nd : Nat) : Contract (KArgs V CA) :=
  rmCF V { regs := CA.regs, res := resH, need := nd } (fun _ _ => True) (fun x _ σ => NestAt σ x.d x.vs) (fun x _ _ => cl x.d x.vs x.e) fuelTop

/-- `ctx_open` over the store's second form. -/
noncomputable abbrev ctxOpenC (nd : Nat) : Contract (KArgs V OA) := ctxOpenK V opF2 nd

/-- `ctx_close` over the store's second form. -/
noncomputable abbrev ctxCloseC (nd : Nat) : Contract (KArgs V CA) := ctxCloseK V clF2 nd

end Contracts

end ConLecheX86.F2.Prove.F7
