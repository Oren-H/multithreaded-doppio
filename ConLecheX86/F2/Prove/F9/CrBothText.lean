import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.F9.CrBoth
import ConLecheX86.F2.Prove.F9.CrBMeets
import ConLecheX86.F2.Prove.Walk.TwoWaysAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.Walk.Wn (clearC Key.KLookRuns)

namespace ConLecheX86.F2.Prove.F9.Cr

variable [XHost]

theorem consts_resolve_ways {k k' kb : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.consts_resolve k) (hke : XInfixAt ConLecheX86.Text.F2.fn.env_find k')
    (hkb : XInfixAt ConLecheX86.F2.Prove.F9.CrBCode.code kb)
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (look : Key.KLookRuns) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (hleaf : ∃ kl, XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl) :
    XInfixAt (ConLecheX86.F2.Prove.Walk.testP "consts_resolve" "consts_resolve_b" "consts_resolve__door") k ∧
      ConLecheX86.F2.Prove.Walk.Whole.MeetsW Top.crTopD Top.BackD 0 (Kraken.Labels.label! "consts_resolve__door") ∧
      B.crTopX.Meets 0 (Kraken.Labels.label! "consts_resolve_b") := by
  have hk' : XInfixAt ConLecheX86.F2.Prove.F9.CrCode.code k := by rw [ConLecheX86.F2.Prove.F9.CrCode.code_eq_text]; exact hk
  exact ⟨ConLecheX86.F2.Prove.Walk.test_infix (by rfl) hk', consts_resolve_door_text hk hke hl look hcl hleaf,
    B.consts_resolve_meetsX_code hkb hk' (ConLecheX86.F2.Prove.Env.EnvFindX.env_find_meetsX hke) hl hw⟩

theorem consts_resolve_both {k k' kb : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.consts_resolve k) (hke : XInfixAt ConLecheX86.Text.F2.fn.env_find k')
    (hkb : XInfixAt ConLecheX86.F2.Prove.F9.CrBCode.code kb)
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (look : Key.KLookRuns) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (hleaf : ∃ kl, XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl) :
    crTopBoth.Meets 0 (Kraken.Labels.label! "consts_resolve") := by
  obtain ⟨h1, h2, h3⟩ := consts_resolve_ways hk hke hkb hl hw look hcl hleaf
  exact both_two h1 h2 h3

end ConLecheX86.F2.Prove.F9.Cr
