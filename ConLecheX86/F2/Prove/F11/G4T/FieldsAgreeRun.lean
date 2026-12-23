import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeLoop
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgreeRun

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
open ConLecheX86.F2.Prove.F11.G4T.ACallees

/-- The low unit of a packed field (`movl 8(%r15,%rcx,4)` on a const's name: unit `h + 2`). -/
theorem lo_unitU {us : List (BitVec 32)} {j a b : Nat} (hf : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (us.getD j 0#32).toNat = a := by
  have h1 := ConLecheX86.Prove.Store.toNat_u64AtU us j
  rw [hf, ConLecheX86.Prove.Store.pack_toNat ha hb] at h1
  have := (us.getD j 0).isLt
  have := (us.getD (j + 1) 0).isLt
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  omega

/-- The high unit of a packed field (`movl 12(%r15,%rsi,4)` on an fvar's type: unit `h + 3`). -/
theorem hi_unitU {us : List (BitVec 32)} {j a b : Nat} (hf : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (us.getD (j + 1) 0#32).toNat = b := by
  have h1 := ConLecheX86.Prove.Store.toNat_u64AtU us j
  rw [hf, ConLecheX86.Prove.Store.pack_toNat ha hb] at h1
  have := (us.getD j 0).isLt
  have := (us.getD (j + 1) 0).isLt
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  omega

variable (T : TierI)

/-- The ghost of the field loop's head after `i` fields: the model state, the image, the fuel word, the room's
top. -/
structure FG where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

/-- The ghost of a recursive field at the spine walk: the field `fv`, its type `fty`, its kind's class `t` and
telescope `n`, the strip's domains `tys` and leaf, the class `M` with its TMAJ words `tm`, the image, fuel word and
room top after `ib_tmaj_at`. -/
structure FS where
  fv : Handle
  fty : Handle
  t : Nat
  n : Nat
  tys : List Handle
  leaf : Handle
  M : TargetMajor
  tm : List (BitVec 64)
  x1 : KImg T.V
  φ1 : Nat
  rt1 : BitVec 64

/-- The cuts: the entry, the loop head, the strip, the spine walk at `cur`; `vs` the fvs cells' words (opened at
the entry). -/
inductive FCut (T : TierI) where
  | entry
  | loop (vs : List (BitVec 32)) (g : FG T)
  | strip (vs : List (BitVec 32)) (g : FG T) (fv fty t n : Nat)
  | spine (vs : List (BitVec 32)) (g : FG T) (f : FS T) (cur : Handle)

variable [XHost]

/-- What the loop keeps of the entry's facts. -/
structure FFix (nd : Nat) (a : IArgs T Cx) (t : MachineData) (vs : List (BitVec 32)) : Prop where
  S : t.regs.r14.toBitVec = a.S
  B : t.regs.r15.toBitVec = a.B
  ok : CxOK a.a
  live : CxLive a.σ.store a.a
  top : a.φ ≤ fuelTop
  slack : a.lo.toNat + cStackSlack ≤ a.lim.toNat
  need : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  room : IbRoomOK a.rb a.rt a.rl
  acc : KAcc T.V a.S a.B a.x
  racc : IbRoomAcc a.S a.rt a.rl
  area : StackArea a.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  vsv : vs.map BitVec.toNat = a.a.fvs
  rdf : RdOK (cxFvs a.a.cw) (4 * vs.length)
  rdcx : RdOK a.a.cx 64
  rdk : RdOK (cxKinds a.a.cw) (8 * a.a.kinds.length)

/-- The registers of the frame (four saved, 24 bytes), the CX in `rbx`, the field in `r12`. -/
def FRegs (a : IArgs T Cx) (t s : MachineData) (i : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rbx.toBitVec = a.a.cx ∧
    s.regs.r12.toBitVec.toNat = i ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The model's facts at the loop head after `g.i` fields. -/
def FOk (a : IArgs T Cx) (g : FG T) : Prop :=
  FDone T.I a.a.mode a.fe a.a.p a.a.formerTys a.a.ms a.a.fvs a.a.es a.a.kinds a.σ g.i g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧ g.i ≤ a.a.fvs.length

/-- The facts at the strip: field `g.i` is recursive (class `t`, telescope `n`), its fvar `fv` has the type `fty`
(live). -/
def StOk (a : IArgs T Cx) (g : FG T) (fv fty t n : Nat) : Prop :=
  FOk T a g ∧ g.i < a.a.fvs.length ∧ a.a.kinds[g.i]? = some (.recursive t n) ∧ a.a.fvs[g.i]? = some fv ∧
    @fvarTypeD RState T.I fv g.σ = .ok (fty, g.σ) ∧ LiveE g.σ.store fty

/-- The facts at the spine walk at `cur`. -/
structure SOk (a : IArgs T Cx) (g : FG T) (f : FS T) (cur : Handle) : Prop where
  fok : FOk T a g
  hi : g.i < a.a.fvs.length
  kind : a.a.kinds[g.i]? = some (.recursive f.t f.n)
  fv : a.a.fvs[g.i]? = some f.fv
  fty : @fvarTypeD RState T.I f.fv g.σ = .ok (f.fty, g.σ)
  strip : @stripPis RState T.I f.n f.fty g.σ = .ok (some (f.tys, f.leaf), g.σ)
  ms : a.a.ms[f.t]? = some f.M
  rep1 : KRep T.V a.fe f.x1 g.σ
  geo1 : IGeom T a.x f.x1
  acc1 : KAcc T.V a.S a.B f.x1
  φ1 : f.φ1 ≤ a.φ
  φ1_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img f.x1.img
  rt1 : f.rt1.toNat = g.rt.toNat + round8 (4 * f.tys.length)
  rt1e : f.rt1 = g.rt + BitVec.ofNat 64 (round8 (4 * f.tys.length))
  room1 : IbRoomOK a.rb f.rt1 a.rl
  tyl : f.tys.length = f.n
  tysl : ∀ h ∈ f.tys, LiveE g.σ.store h
  leafl : LiveE g.σ.store f.leaf
  leaf32 : f.leaf < 2 ^ 32
  tmok : TmOK f.M f.tm
  rdtm : RdOK (cxMS a.a.cw + BitVec.ofNat 64 (64 * f.t)) 64
  fn : Red.appFnS g.σ.store f.leaf = Red.appFnS g.σ.store cur
  curl : LiveE g.σ.store cur
  cur_le : cur ≤ f.leaf

/-! ## The open regions (one Prop per segment between cuts) and the assembly -/

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
