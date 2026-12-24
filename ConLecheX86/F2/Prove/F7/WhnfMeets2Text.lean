import ConLecheX86.F2.Prove.F7.WhnfMeets2
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.Whnf

open_if_ns ConLecheX86.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

omit [XHost] in
/-- The blocks are the reader's reading of the pinned text's `whnf.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.whnf := by rfl

/-- **`whnf` meets its contract.** The code the reader reads from the pinned text's `whnf.s`,
placed anywhere in any host program, meets the layer's `whnfC V K n` (the knot form `rmC` at rank `n`,
over any view `V` and any knot `K` whose whnf slot is the memo slot around M3c's loop) whenever the family below `n`
holds and the code at `reduce_nat`, `whnf_core_ua`, `kr_x_get`, `kr_x_put` meets theirs: for every model state the
bytes stand for (`KRep`), every live handle `i` in `rdi` and depth `d` in `rsi`, the call returns `rax` = the value
of `(K fe n eager).whnf d i` with the new state's image in memory, or ends at a give-up. -/
theorem whnf_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.whnf k) (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView V)
    (probeW : EnvV → Bool → Handle → RM (Option Handle)) (putW : EnvV → Bool → Handle → Handle → RM Unit)
    (run : EnvV → Bool → KnotH → Nat → Handle → RM (Option (Handle × Bool)))
    (hK : ∀ fe f e d i, (K fe (f + 1) e).whnf d i =
      slotH (probeW fe e) (putW fe e) (bodyR (run fe e (K fe f e) d) (K fe f e) fe d) i)
    {ng nw np nr nua : Nat} (hng : ng + 48 ≤ cStackSlack) (hnw : nw + 48 ≤ cStackSlack) (hnp : np + 48 ≤ cStackSlack)
    (hnr : nr + 48 ≤ cStackSlack) (hnua : nua + 48 ≤ cStackSlack)
    (hget : (getC V probeW ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hrun : ∀ f, KnotBelow V K (f + 1) → (runC V (fun fe e => run fe e (K fe f e)) nw f).Meets 0 (Kraken.Labels.label! "wm_run"))
    (hput : (putC V putW np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hrn : ∀ f, KnotBelow V K (f + 1) → (rnC V K nr f).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (hua : ∀ f, KnotBelow V K (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC V K nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua"))
    (n : Nat) (hbelow : KnotBelow V K n) :
    (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf") :=
  whnf_meets_code V K (code_eq_text ▸ hk) hRn probeW putW run hK hng hnw hnp hnr hnua hget hrun hput hrn hua n hbelow

end ConLecheX86.F2.Prove.F7.Whnf
