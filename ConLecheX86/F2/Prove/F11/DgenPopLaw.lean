import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DgenPopLaw

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-- **The tier law of the overlay pop**: if the view `fe1` is the view `fe0` with a prefix
`new` of overlay entries in front, and the state `s1` (where `fe1` holds) extends the state `s0` (where `fe0`
holds), then `s1`'s store holds the lookup facts of `fe0`. Both images are quantified: the pop's state has the
image the body left, not the entry image. -/
def PopLookup (T : TierI) : Prop :=
  ∀ (fe0 fe1 : EnvV) (x0 x1 : KImg T.V) (s0 s1 : RState) (new : List CInfoH),
    KRep T.V fe0 x0 s0 → KRep T.V fe1 x1 s1 → s0.store.Ext s1.store →
    fe1.base = fe0.base → fe1.ovl = new ++ fe0.ovl → G2.LookupOK s1.store fe0

/-- **The `wargs` entry fact of `G2.ovlPopToICN`, discharged.** `σ6` is the state the pop is made in, `feV` the
view before the pop, `a.fe` the view after it; the seam's equation `feV.popOvlTo a.fe.ovl.length = a.fe` is
`heq`. The conclusion is literally `LookupOK s1.store (fe1.popOvlTo fe0.ovl.length)`, the `wargs` of
`ovlPopToICN` at `v = fe0.ovl.length`. -/
theorem lookupOK_popOvlTo {T : TierI} (hPL : PopLookup T) {fe0 fe1 : EnvV} {x0 x1 : KImg T.V}
    {s0 s1 : RState} (h0 : KRep T.V fe0 x0 s0) (h1 : KRep T.V fe1 x1 s1)
    (hext : s0.store.Ext s1.store) (heq : fe1.popOvlTo fe0.ovl.length = fe0) :
    G2.LookupOK s1.store (fe1.popOvlTo fe0.ovl.length) := by
  obtain ⟨hb, _, ho⟩ := ConLecheX86.Prove.F11.append_of_popOvlTo heq
  rw [heq]
  exact hPL fe0 fe1 x0 x1 s0 s1 _ h0 h1 hext hb ho

end ConLecheX86.F2.Prove.F11
