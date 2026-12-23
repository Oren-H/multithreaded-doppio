import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Pins.EC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Pins

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

def pinsEC (nd : Nat) : Contract (ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.Pins.PinsA) :=
  ConLecheX86.F2.Prove.F11.ibEC T (ConLecheX86.Prove.F11.Pins.pinsSig nd)
    (fun a _ => @targetRecPinsMkF2 RState T.I a.p a.block) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

/-- The environment fact of a cut: the ghost image's environment words are the entry's (the cuts without a
ghost, whose image is the entry's, ask nothing). -/
def envK (a : ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.Pins.PinsA) :
    ConLecheX86.F2.Prove.F11.Pins.Cut T → Prop
  | .entry => True
  | .lps .. => True
  | .res .. => True
  | .want _ g .. => g.x.env = a.x.env
  | .ownn _ g .. => g.x.env = a.x.env
  | .wantall _ g .. => g.x.env = a.x.env
  | .wantscan _ g .. => g.x.env = a.x.env
  | .gotall _ g .. => g.x.env = a.x.env
  | .gotscan _ g .. => g.x.env = a.x.env
  | .mk _ g .. => g.x.env = a.x.env
  | .dig _ g .. => g.x.env = a.x.env
  | .auxall _ g .. => g.x.env = a.x.env
  | .auxscan _ g .. => g.x.env = a.x.env
  | .gaall _ g .. => g.x.env = a.x.env
  | .gascan _ g .. => g.x.env = a.x.env
  | .nd _ g .. => g.x.env = a.x.env
  | .ctor _ g .. => g.x.env = a.x.env

def preE (nd : Nat) (a : ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.Pins.PinsA) (t : MachineData)
    (c : ConLecheX86.F2.Prove.F11.Pins.Cut T) (s : MachineData) : Prop :=
  ConLecheX86.F2.Prove.F11.Pins.pre T nd a t c s ∧ envK T a c

/-- **The cut table of `ib_target_pins` for `pinsEC`**: `cuts` with `preE` (the same labels, memory, measure). -/
def cutsE (nd : Nat) (a : ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.Pins.PinsA) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts (ConLecheX86.F2.Prove.F11.Pins.Cut T) where
  lab := ConLecheX86.F2.Prove.F11.Pins.lab T
  pre := preE T nd a t
  mem := ConLecheX86.F2.Prove.F11.Pins.mem T nd a R ra t
  meas i _ := ConLecheX86.F2.Prove.F11.Pins.meas T a i

omit [XHost] in
/-- A knot call keeps the environment words (`KGeom`'s third fact). -/
theorem kgeom_env {V : ConLecheX86.F2.Prove.F7.KView} {x x' : ConLecheX86.F2.Prove.F7.KImg V}
    (h : ConLecheX86.F2.Prove.F7.KGeom V x x') : x'.env = x.env := h.2.2.1

theorem outE_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β}
    {xargs : ConLecheX86.F2.Prove.F11.IArgs T α → Prop}
    {xpost : ConLecheX86.F2.Prove.F11.IArgs T α → β → MachineData → ConLecheX86.F2.Prove.F7.KImg T.V → Prop}
    {a : ConLecheX86.F2.Prove.F11.IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ConLecheX86.F2.Prove.F11.ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

end ConLecheX86.F2.Prove.F11.Pins.EC
