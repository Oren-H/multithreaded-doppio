import ConLecheX86.F2.Prove.Lvl.LeqFn
import ConLecheX86.F2.Prove.Lvl.LeqTextText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Prove.Lvl.Leq (msplit toNat_sub_k toNat_add_k split56 frame56)
variable [XHost]

theorem code_at {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.lvl_leq k) : XInfixAt code k :=
  code_eq_text ▸ hk

/-- **`lvl_leq_core` meets `leqCoreC`**, for the code read from the pinned text of `lvl_leq.s`, given the
regions of its cut table. -/
theorem lvl_leq_core_meets_of {k : Nat} (_hk : XInfixAt ConLecheX86.Text.Version30.fn.lvl_leq k) {V : Tables2}
    (hreg : Regions V) : (leqCoreC V).Meets 0 (Kraken.Labels.label! "lvl_leq_core") :=
  core_meets hreg

/-- **`lvl_leq` meets `leqC`**, for the code read from the pinned text, given `lvl_simplify`'s and `lvl_leq_split`'s
contracts. -/
theorem lvl_leq_meets_of {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.lvl_leq k) {V : Tables2}
    (hsimp : (SimpRoom.simpRC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hform : FormC.LvlFormC)
    (hsplit : (splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split")) :
    (leqC V).Meets 0 (Kraken.Labels.label! "lvl_leq") :=
  leq_meets_code (code_at hk) hsimp hform hsplit

end ConLecheX86.F2.Prove.Lvl.Leq
