import ConLecheX86.F2.Prove.F11.G4.P1TmajAtEMeets
import ConLecheX86.F2.Prove.F11.G4.PiecesCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P1

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code code_eq_text)
variable [XHost] (T : TierI)

/-- **`ib_tmaj_at` meets `tmajAtEC T nm` (THE RESULT, the env-keeping form).** `ib_tmaj_at_meets`'s statement with
the exit fact that the return's image has the entry image's environment (`x'.env = a.x.env`): in range the image
is the entry's (`x' = a.x`); out of range it is the image after `st_mk_nanon` and `st_mk_llist`, two knot calls,
whose `KGeom` keeps the environment's image. The same callees' contracts as `ib_tmaj_at_meets`. -/
theorem ib_tmaj_at_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k) (nm : Nat)
    (hna : (G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (hll : (G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (tmajAtEC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at") :=
  tmajAtE_meets_code T (code_eq_text ▸ hk) nm hna hll hal0

end ConLecheX86.F2.Prove.F11.G4.P1

example [X86WP.XHost] : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      X86WP.XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k → ∀ (nm : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon") →
      (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtEC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at") :=
  fun T _ hk nm hna hll hal0 => ConLecheX86.F2.Prove.F11.G4.P1.ib_tmaj_at_meetsE T hk nm hna hll hal0
