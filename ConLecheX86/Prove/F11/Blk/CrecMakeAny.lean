import ConLecheX86.Prove.F11.Blk.CrecREntry
import ConLecheX86.Prove.F11.Blk.CrecRLps
import ConLecheX86.Prove.F11.Blk.CrecRInd
import ConLecheX86.Prove.F11.Blk.CrecRRules
import ConLecheX86.Prove.F11.Blk.CrecRPins
import ConLecheX86.Prove.F11.Blk.CrecSrcDesc
import ConLecheX86.Prove.F11.Blk.CrecMakeCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open X86WP.Loop
open ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.CrecMakeCode

namespace ConLecheX86.Prove.F11.Blk.CrecAny

variable [XHost]

/-- **`ib_crec_make` meets `crecMakeAC ar`** on every host that holds its code, at every placement. -/
theorem meets_code {k : Nat} (hk : XInfixAt code k) (ar : Bool) :
    (crecMakeAC ar).Meets 0 (Kraken.Labels.label! "ib_crec_make") := by
  intro x Rf ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨g, hsrc, hgok⟩ := src_of_desc' x ar hargs.2.2.2.1 hargs.2.2.2.2.2
    ⟨hacc.2.2.1, hacc.2.2.2.1, hacc.2.2.2.2.1, hacc.2.2.2.2.2⟩
  exact (cuts x ar g Rf ra t).runs_label
    (fun
      | .entry => r_entry hk x ar g Rf ra t | .test => r_test hk x ar g Rf ra t
      | .lps => r_lps hk x ar g Rf ra t | .all => r_all hk x ar g Rf ra t
      | .ctors => r_ctors hk x ar g Rf ra t | .pt => r_pt hk x ar g Rf ra t
      | .rules => r_rules hk x ar g Rf ra t | .rulese => r_rulese hk x ar g Rf ra t
      | .lv => r_lv hk x ar g Rf ra t | .lve => r_lve hk x ar g Rf ra t
      | .pins => r_pins hk x ar g Rf ra t)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hstk, rfl, hstk.ret (by decide)⟩,
      ⟨hargs, hacc, hsrc, hgok⟩, rfl, rfl⟩
    hmem

/-- **`ib_crec_make`, the pinned text, at either area.** -/
theorem ib_crec_make_meetsA {k : Nat} (hk : XInfixAt ConLecheX86.Text.F11Crec1.fn.ib_crec_make k) (ar : Bool) :
    (crecMakeAC ar).Meets 0 (Kraken.Labels.label! "ib_crec_make") :=
  meets_code (code_eq_text ▸ hk) ar

/-- **`ib_crec_make` at area 1**. -/
theorem ib_crec_make_meets1 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F11Crec1.fn.ib_crec_make k) :
    crecMakeEnvC.Meets 0 (Kraken.Labels.label! "ib_crec_make") :=
  crecMakeAC_true ▸ ib_crec_make_meetsA hk true

end ConLecheX86.Prove.F11.Blk.CrecAny
