import ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
import ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KView KImg KCells KRep KGeom KAcc KArgs KAt rmC wpS_callK Geom
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleCode (code)

namespace ConLecheX86.F2.Prove.F11.Leaf.WhnfTele

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Leaf

/-- **`ib_whnf_tele` meets `whnfTeleK T nd`** (M4b's `whnfTelescope` at the tier's context, entered at the plain
tower) on every host that holds its code, at every placement `k`, when the code at its four callees meets their
contracts (`ib_alloc`; the knot's `whnf`; `st_mk_fvar`, `inst1` with need `c`; `48 + c ≤ nd`). The statement is
`Stated.ib_whnf_tele_meets`'s. -/
theorem ib_whnf_tele_meets [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.ib_whnf_tele k)
    (c nd : Nat) (hnd : 48 + c ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hwh : (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hfv : (mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (whnfTeleK T nd).Meets 0 (Kraken.Labels.label! "ib_whnf_tele") := by
  rw [← WhnfTeleCode.code_eq_text] at hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label (fun
    | .entry => r_entry T hk nd (by omega) hal x R ra t
    | .loop j σm xm φm em out => r_loop T hk nd c hnd hwh hfv hi1 x R ra t j σm xm φm em out) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
