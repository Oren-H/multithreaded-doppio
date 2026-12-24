import ConLecheX86.F2.Prove.PinsC16.Blob.First
import ConLecheX86.F2.Prove.PinsC16.Blob.Second
import ConLecheX86.F2.Prove.PinsC16.Blob.Make
import ConLecheX86.F2.Prove.PinsC16.Blob.Lines
import ConLecheX86.F2.Prove.PinsC16.Blob.CutsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Blob
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding DeclLive EntArgs Env EnvCells StoreEnvOK StoreOK TabDec WGeo
open_if_ns ConLecheX86.F2.Prove.Pins
open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16

open ConLecheX86.Prove.F1.PsNat (psNatC NatRes)

variable [XHost]

/-- **`pn_blob` meets its contract** on every host that holds its code, at every placement `k`, given the contracts of its six callees with any reservations: the reservation
`48 + max dL (max dN (max dE dM))` (four pushes and the 8 bytes of the root slot, a call's return cell, the largest callee's reservation). -/
theorem pn_blob_meets_code {k dL dN dE dM : Nat} (hk : XInfixAt code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hent : pnEntryC.Meets dE (Kraken.Labels.label! "pn_entry"))
    (happ : MkApp.mkAppC2.Meets dM (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets dM (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets dM (Kraken.Labels.label! "st_mk_pi")) :
    pnBlobC.Meets (48 + max dL (max dN (max dE dM))) (Kraken.Labels.label! "pn_blob") := by
  obtain ⟨G, hG⟩ : ∃ G, G = 8 + max dL (max dN (max dE dM)) := ⟨_, rfl⟩
  have e48 : 48 + max dL (max dN (max dE dM)) = G + 40 := by omega
  rw [e48]
  intro x R ra t hcall hargs hacc hstk
  have hD := Ref.call_bound hcall
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hdL : 8 + dL ≤ G := by omega
  have hdN : 8 + dN ≤ G := by omega
  have hdE : 8 + dE ≤ G := by omega
  have hdM : 8 + dM ≤ G := by omega
  have hnw : x.p.toNat + x.m + 16 ≤ 2 ^ 64 := hargs.2.2.2.2.2.2
  clear hG e48
  exact (cuts2 G x R ra t).runs_label
    (fun
      | .entry => r_entry hk _ hD hdL hdN hlit hnat x R ra t
      | .loop Rt c st w e tab pre => r_loop hk _ x R ra t Rt c st w e tab pre
      | .pair K g => r_pair hk _ x R ra t K g
      | .v1 K g k y => r_v1 hk _ x R ra t K g k y
      | .v2 .a g k1 u1 h1 k y => r_v2_a hk _ hD hdM happ x R ra t g k1 u1 h1 k y
      | .v2 .lam g k1 u1 h1 k y => r_v2_lam hk _ hD hdM hlam x R ra t g k1 u1 h1 k y
      | .v2 .fa g k1 u1 h1 k y => r_v2_fa hk _ hD hdM hpi x R ra t g k1 u1 h1 k y
      | .any g => r_any hk _ hD hdE hent x R ra t g
      | .made g n en h st' w' e' => r_made hk _ x R ra t g n en h st' w' e'
      | .next g n en hv st' w' e' => r_next hk _ x hnw R ra t g n en hv st' w' e'
      | .close Rt c0 n st0 st w e tab0 hv en pre => r_close hk _ hD hdL hlit x R ra t Rt c0 n st0 st w e tab0 hv en pre)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem pn_blob_meets {k dL dN dE dM : Nat}
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hnat : F1.PsNat.psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hent : pnEntryC.Meets dE (Kraken.Labels.label! "pn_entry"))
    (happ : MkApp.mkAppC2.Meets dM (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets dM (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets dM (Kraken.Labels.label! "st_mk_pi"))
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.pn_blob k) :
    pnBlobC.Meets (48 + max dL (max dN (max dE dM))) (Kraken.Labels.label! "pn_blob") :=
  pn_blob_meets_code (code_eq_text2 ▸ hk) hlit hnat hent happ hlam hpi

end ConLecheX86.F2.Prove.PinsC16.Blob
