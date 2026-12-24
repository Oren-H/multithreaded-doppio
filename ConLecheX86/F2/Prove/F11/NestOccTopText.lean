import ConLecheX86.F2.Prove.F11.NestOccTop
import ConLecheX86.F2.Prove.F11.NestOccCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9.LpsHas (lpsHasC)
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)

namespace ConLecheX86.F2.Prove.F11

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
open ConLecheX86.F2.Prove.F11.NestOccTop
variable [XHost]

theorem ib_nest_occ_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_occ k)
    (hgo : (ConLecheX86.F2.Prove.F11.NestOccGo.noccGoC (2 ^ 32)).Meets 0 (Kraken.Labels.label! "ib_nest_occ_go"))
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ") := by
  have hk' : XInfixAt ConLecheX86.F2.Prove.F11.NestOccCode.code k :=
    ConLecheX86.F2.Prove.F11.NestOccCode.code_eq_text ▸ hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (NestOccTop.cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk' hwrap x R ra t
      | .run g m => r_run hk' hgo x R ra t g m)
    .entry rfl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hal,
      hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.F11
