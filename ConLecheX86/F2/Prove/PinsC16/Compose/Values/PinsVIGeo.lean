import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.Compose.Values.PinsCIGeo
import ConLecheX86.Prove.PinsC16.Compose.Outer
import ConLecheX86.Compose.OuterF11
import ConLecheX86.Prove.PinsC16.MkWhole

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St CW)
open ConLecheX86.F2.Compose.OuterAll.C16 (theOuter)
open ConLecheX86.Compose.OuterPins.C16 (DumpCellsR)

namespace ConLecheX86.F2.Compose.Values.PinsVIGeo.C16

variable [XHost]

section View

variable {L2 : Lim2} (F11 Front : Outer L2)

def pvx (σ : St L2) (g : DG (theOuter F11 Front)) (k : Nat) : ConLecheX86.F2.Prove.PinsC16.VarArgs where
  st := σ.rs.store
  w := ⟨g.w.img, g.w.tv.gen, g.w.tv.bv⟩
  anonH := σ.inl.1
  lzH := σ.inl.2
  k := k
  ps := σ.pst
  p := g.o.1.p
  W := g.o.1.W
  recs := g.o.1.recs
  pb := g.o.1.pb
  g := { g.o.1.g with lr := g.w.kept.lr }

end View

theorem dumpR_lr (S W : BitVec 64) (d : ConLecheX86.Prove.PinsC16.DumpG) (l : BitVec 64) :
    DumpCellsR S W { d with lr := l } = DumpCellsR S W d := rfl

/-! ## `pv`'s closure: the view after a return of `pn_variant` -/

section Step

variable {L2 : Lim2}

/-- **A step of `pn_variant` at the declaration level**: the store grows; the pin buffer, the pin view, the inline
handles, the environment and the well-known names stay. -/
def PinStepR (σ σ' : St L2) : Prop :=
  σ.rs.store.Ext σ'.rs.store ∧ σ'.pst.buf = σ.pst.buf ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl ∧ σ'.env = σ.env ∧
    σ'.wk = σ.wk

noncomputable def withPinW (σ : St L2) (st : Store) (ps : ConLecheX86.Model.Pins.PinSt) : St L2 :=
  { σ with core := (CW L2).withStore σ.core st, pst := ps }

end Step

omit [XHost] in
/-- **`pn_variant` keeps the pin invariant**: a parse by `pnVariant_specF2`; no parse leaves the store and
the pin state as they are. -/
theorem pnVariant_pinInv {anonH lzH k : Nat} {st st' : Store} {ps ps' : ConLecheX86.Model.Pins.PinSt}
    {r : Option ConLecheX86.Model.Pins.PinSetH} (hwf : st.WF) (hin : ConLecheX86.Link.InlineOK st anonH lzH)
    (hI : ConLecheX86.Link.PinInv st ps)
    (h : ConLecheX86.Model.Pins.pnVariantF2 anonH lzH k st ps = .ok (r, st', ps')) :
    ConLecheX86.Link.PinInv st' ps' := by
  cases r with
  | some p => exact (ConLecheX86.Link.pnVariant_specF2 hwf hin hI h).2.2.1
  | none =>
    have he : st' = st ∧ ps' = ps := by
      unfold ConLecheX86.Model.Pins.pnVariantF2 at h
      repeat' (first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩) | split at h)
    obtain ⟨rfl, rfl⟩ := he
    exact hI

/-- A pure fact gives every pure fact that holds. -/
theorem pv_pure {φ ψ : Prop} (h : ψ) : (⌜φ⌝ : SepProp) ⊢ ⌜ψ⌝ := by
  have h1 := pure_elim (φ := φ) (P := SepProp.emp) (Q := ⌜ψ⌝ ∗ SepProp.emp) (fun _ => pure_intro h)
  rwa [sepConj_emp, sepConj_emp] at h1

end ConLecheX86.F2.Compose.Values.PinsVIGeo.C16
