import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.PinCrecSpec

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinCrec
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## `pin_crec_ok` over a pin record of any kind -/

namespace ConLecheX86.Prove.F9.PinsB.CrecV

def cvG (H : Nat → Option BV) (b : Nat) : Option ConstantVal := do
  let nm ← gN H (b + 1)
  let ty ← gE H (b + 2)
  let p ← gR H (b + 3)
  let lps ← if p ≤ 2 then (List.range p).mapM (fun j => gN H (b + 4 + j)) else none
  pure ⟨nm, lps, ty⟩

/-- A record that `recG` reads gives its value to `cvG`. -/
theorem cvG_of_recG {H : Nat → Option BV} {b : Nat} {ci : ConstantInfo} (h : recG H b = some ci) :
    cvG H b = some ci.toConstantVal := by
  obtain ⟨nm, lps, ty, p, hnm, hty, hp, hp2, hlps, hcv⟩ := recG_some h
  simp only [cvG, hnm, hty, hp, hp2, ↓reduceIte, hlps, hcv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- **Under the pin view, a record that `cvG` reads is in the H area** (as `PinsOK.recAt`). -/
theorem PinsOK.cvAt {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) {b : Nat} {cv : ConstantVal}
    (hr : cvG gH b = some cv) (hx : st.ctx = [] ∨ cv.type.hasFvar = false := by exact Or.inr rfl) : PinRecAt st hs b cv := by
  simp only [cvG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
  obtain ⟨nm, hnm, ty, hty, p, hp, hr⟩ := hr
  by_cases hp2 : p ≤ 2
  case neg => simp [hp2] at hr
  simp only [hp2, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at hr
  obtain ⟨lps, hlps, rfl⟩ := hr
  have hlen : lps.length = p := by simpa using mapM_some_length hlps
  refine ⟨h.name hnm, hx.elim (fun hc => h.exprC hc hty) (fun hx => h.expr hty hx), by rw [h.raw hp]; exact hlen.symm, fun j x hx => h.name ?_⟩
  have hj : j < p := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    simp only at this; omega
  have hg := ConLecheX86.Prove.F9.PinsB.mapM_getElem? hlps j
  simp only at hx
  rw [List.getElem?_range hj, hx] at hg
  simpa using hg

/-- The ghost values of one call: as `CrecA`, with the pinned constant's VALUE `pin` in place of the constant. -/
structure CrecVA where
  n : Handle
  N : Name
  b : Nat
  pin : ConstantVal
  k : CK
  nP : Nat
  nF : Nat

/-- What `pin_crec_ok` answers, in the model (`crecModel` with the value `pin`). -/
def crecModelV (st : Store) (V : EnvV) (a : CrecVA) : Bool :=
  match a.k with
  | .ax => axPinH st (findN st V a.N) a.pin
  | .ind => indPinH st (findN st V a.N) a.pin
  | .ctor => ctorPinH st a.nP a.nF (findN st V a.N) a.pin
  | .recr => recPinH st a.nP a.nF (findN st V a.N) a.pin

variable [XHost]

end ConLecheX86.Prove.F9.PinsB.CrecV

namespace ConLecheX86.Prove.F9.PinsB.LitShape

variable [XHost]

end ConLecheX86.Prove.F9.PinsB.LitShape

namespace ConLecheX86.Prove.F9.PinsB.StdAxiom

variable [XHost]

/-- **The contract of `std_axiom_ok`**: `rax` = `stdAxiomOkH st V cv` (1 or 0). `need` = 64: three pushes and a
call's return cell (32), and `pin_crec_ok`'s own 32 below its entry (`env_find` needs none; `pin_cv_ok` is a tail
jump at the entry's `rsp`). -/
def stdAxiomC : Contract (CArgs CvA) := pC (cvSig 64) (fun x a => some (stdAxiomOkH x.st x.V a.cv))

end ConLecheX86.Prove.F9.PinsB.StdAxiom

namespace ConLecheX86.Prove.F9.PinsB.TrustCompiler

variable [XHost]

end ConLecheX86.Prove.F9.PinsB.TrustCompiler

namespace ConLecheX86.Prove.F9.PinsB.OfReduceAx

variable [XHost]

end ConLecheX86.Prove.F9.PinsB.OfReduceAx

namespace ConLecheX86.Prove.F9.PinsB.QuotPin

structure QK where
  L : LList
  cv : CValH
  k : QuotKind

variable [XHost]

end ConLecheX86.Prove.F9.PinsB.QuotPin
