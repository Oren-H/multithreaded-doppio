import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.LitMajorFinal2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Model.M3c (mkNatLitHF2 mkAppHF2)
open ConLeche (natZeroName natSuccName)

namespace ConLecheX86.F2.Prove.F7.LitMajor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

set_option maxRecDepth 20000 in
/-- The blocks above are the pinned text of `lit_major_to_ctor.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.lit_major_to_ctor := by rfl

section Final

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`lit_major_to_ctor` meets its contract.** The code the reader reads from the pinned text of `lit_major_to_ctor`,
placed anywhere in any host program, meets `litMajorC V K n` (the knot form `rmC` at rank `n`, over any view `V`)
whenever the code at `lit_ok`, `st_mk_natlit`, `st_mk_app` and `st_mk_bignat` meets their knot forms at `fuelTop`, and the
view's `H` slots 70 and 71 are `Nat.zero` and `Nat.succ` (`NatSlotRuns V`): for every model state the bytes stand for
(`KRep`) and every live expression handle `e` in `rdi` and depth `d` in `rsi`, the call returns `rax` = the value of
`litToCtorIfNatHF2 fe e` with the new state's image in memory, or ends at a give-up. -/
theorem lit_major_to_ctor_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.lit_major_to_ctor k) (n : Nat)
    {nl nn na nb np : Nat} (L : Lim2) (hnl : nl + 32 ≤ cStackSlack) (hnn : nn + 32 ≤ cStackSlack)
    (hna : na + 32 ≤ cStackSlack) (hnb : nb + 32 ≤ cStackSlack) (hnp : np + 32 ≤ cStackSlack)
    (hlit : (litOkK V nl).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hnat : (mkNatLitK V nn).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (happ : (mkAppK V na).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbn : (ConLecheX86.F2.Prove.F7.mkBigNatK V nb).Meets 0 (Kraken.Labels.label! "st_mk_bignat"))
    (hbp : (ConLecheX86.F2.Prove.F7.mkBigNatPlacedK V nb).Meets 0 (Kraken.Labels.label! "st_mk_bignat"))
    (hput : (ConLecheX86.F2.Prove.F7.Whnf.putC V (fun fe e => putUMF2 L fe e .whnf) np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hMax : ∀ {fe : EnvV} {x : KImg V} {σ : RState}, KRep V fe x σ → σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault)
    (hT : TFree V) (hS : NatSlotRuns V) :
    (ConLecheX86.F2.Prove.F7.litMajorC V K n).Meets 0 (Kraken.Labels.label! "lit_major_to_ctor") :=
  lit_major_to_ctor_meets_code V K (ConLecheX86.F2.Prove.F7.LitMajor.code_eq_text ▸ hk) n L hnl hnn hna hnb hnp hlit
    hnat happ hbn hbp hput hMax hT hS

end Final

end ConLecheX86.F2.Prove.F7.LitMajor
