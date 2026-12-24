import ConLecheX86.F2.Prove.F7.UnfoldDef
import ConLecheX86.F2.Prove.View.StkWhole
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.F2.Prove.F7.UnfoldDefText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView)

namespace ConLecheX86.F2.Compose.Supply.UnfoldDefSupply

variable [XHost]

/-- **`unfold_def` at the whole view**, `nu` bytes below `rsp` (128 at least). -/
theorem ud_whole (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.unfold_def k) {nu : Nat} (h : 128 ≤ nu)
    (hfind : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hcval : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv (wholeKView M L))).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (Whnf.udC (KView.withEnv (wholeKView M L)) nu).Meets 0 (Kraken.Labels.label! "unfold_def") :=
  ConLecheX86.F2.Prove.F7.UnfoldDef.meets_code (wholeKView M L) hk 0 nu (Nat.zero_le _) h hfind hcval
    ConLecheX86.Prove.Store.storeT2_keep happ (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M L)

/-- **As the head machine's regions ask for it.** -/
theorem ud_callee (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.unfold_def k)
    (hfind : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hcval : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv (wholeKView M L))).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    ∃ nu, nu + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
      (Whnf.udC (KView.withEnv (wholeKView M L)) nu).Meets 0 (Kraken.Labels.label! "unfold_def") :=
  ⟨128, by decide, ud_whole M L hk (Nat.le_refl _) hfind hcval happ⟩

end ConLecheX86.F2.Compose.Supply.UnfoldDefSupply
