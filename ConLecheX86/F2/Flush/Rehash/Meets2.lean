import ConLecheX86Text.Version26
import ConLecheX86.F2.Flush.Rehash.Hash2
import ConLecheX86.F2.Flush.Rehash.Long2
import ConLecheX86.F2.Flush.Rehash.Entry2
import ConLecheX86.F2.Flush.Rehash.PadBin
import ConLecheX86.F2.Flush.Rehash.Bin2
import ConLecheX86.F2.Flush.Rehash.Let2
import ConLecheX86.F2.Flush.Rehash.Hot2
import ConLecheX86.F2.Flush.Rehash.Probe2
import ConLecheX86.F2.Flush.Rehash.ProbeApp2
import ConLecheX86.F2.Flush.Rehash.Test2
import ConLecheX86.F2.Flush.Rehash.Node2
import ConLecheX86.F2.Flush.Rehash.Edisp2
import ConLecheX86.F2.Flush.Rehash.L3C4
import ConLecheX86.F2.Flush.Rehash.NotExpr2
import ConLecheX86.F2.Flush.Rehash.NotLevel2
import ConLecheX86.F2.Flush.Rehash.Const2
import ConLecheX86.F2.Flush.Rehash.Gen2
import ConLecheX86.F2.Flush.Rehash.GenProbe2
import ConLecheX86.F2.Flush.Rehash.GenFar2
import ConLecheX86.F2.Flush.Rehash.GenFold2
import ConLecheX86.F2.Flush.Rehash.GenPlace2
import ConLecheX86.F2.Flush.Rehash.Fix2
import ConLecheX86.F2.Flush.Rehash.Var2
import ConLecheX86.F2.Flush.ZeroSeenPin
import ConLecheX86.F2.Flush.Placed
import ConLecheX86.F2.Flush.Rehash.Code2Text

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

variable [XHost]

theorem capRehash2_regions_of {k : Nat} (hk : XInfixAt code2 k)
    (hzw : ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen"))
    (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (hnat : ∀ img g h v, (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.natlit img g h v))
    (hll : ∀ img g h v, (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.llist img g h v))
    (hts : ∀ img g h v, (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.tstr img g h v)) :
    ∀ i, (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) i := by
  intro i
  cases i with
  | entry => exact r_entry hk hzw x R ra t
  | test img g h => exact r_test hk x R ra t img g h
  | node img g h => exact r_node hk x R ra t img g h
  | pad img g h => exact r_pad hk x R ra t img g h
  | bin img g h v => exact r_bin hk x R ra t img g h v
  | edisp img g h v => exact r_edisp hk x R ra t img g h v
  | notexpr img g h v => exact r_notexpr hk x R ra t img g h v
  | l3 img g h v => exact r_l3 hk x R ra t img g h v
  | notlevel img g h v => exact r_notlevel hk x R ra t img g h v
  | c4 img g h v => exact r_c4 hk x R ra t img g h v
  | app img g h v => exact r_app hk x R ra t img g h v
  | lam img g h v => exact r_lam hk x R ra t img g h v
  | pi img g h v => exact r_pi hk x R ra t img g h v
  | natlit img g h v => exact hnat img g h v
  | const img g h v => exact r_const hk x R ra t img g h v
  | w3key img g h v => exact r_w3key hk x R ra t img g h v
  | letk img g h v => exact r_let hk x R ra t img g h v
  | llist img g h v => exact hll img g h v
  | tstr img g h v => exact hts img g h v
  | next img g h sz => exact r_next hk x R ra t img g h sz
  | vlen img g h sz q e v => exact r_vlen hk x R ra t img g h sz q e v
  | vhash4 img g h sz q e j v => exact r_vhash4 hk x R ra t img g h sz q e j v
  | vhash img g h sz q e j v => exact r_vhash hk x R ra t img g h sz q e j v
  | vhashed img g h sz q e v => exact r_vhashed hk x R ra t img g h sz q e v
  | aprobe img g h sz d v => exact r_aprobe hk x R ra t img g h sz d v
  | lprobe img g h sz d v => exact r_lprobe hk x R ra t img g h sz d v
  | pprobe img g h sz d v => exact r_pprobe hk x R ra t img g h sz d v
  | gprobe img g h sz d v => exact r_gprobe hk x R ra t img g h sz d v
  | gfar img g h sz d v => exact r_gfar hk x R ra t img g h sz d v
  | gtwo img g h sz n i v => exact r_gtwo hk x R ra t img g h sz n i v
  | gfix img g h sz n v => exact r_gfix hk x R ra t img g h sz n v
  | gfw1 img g h sz n v => exact r_gfw1 hk x R ra t img g h sz n v
  | gplace img g h sz n v => exact r_gplace hk x R ra t img g h sz n v
  | fix img g h sz v => exact r_fix hk x R ra t img g h sz v
  | var img g h sz q e v => exact r_var hk x R ra t img g h sz q e v
  | gen img g h sz v => exact r_gen hk x R ra t img g h sz v

theorem capRehash2_meets_of {k : Nat} (hk : XInfixAt code2 k)
    (hzw : ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen"))
    (hnat : ∀ x R ra t img g h v,
      (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.natlit img g h v))
    (hll : ∀ x R ra t img g h v,
      (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.llist img g h v))
    (hts : ∀ x R ra t img g h v,
      (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.tstr img g h v)) :
    CapRehashMeets2 := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (cuts2 x R ra t).runs_label
    (capRehash2_regions_of hk hzw x R ra t (hnat x R ra t) (hll x R ra t) (hts x R ra t)) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal, hstk⟩ hmem

theorem capRehash2_meets_f2_of {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
    (hnat : ∀ {k : Nat}, XInfixAt code2 k → ∀ x R ra t img g h v,
      (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.natlit img g h v))
    (hll : ∀ {k : Nat}, XInfixAt code2 k → ∀ x R ra t img g h v,
      (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.llist img g h v))
    (hts : ∀ {k : Nat}, XInfixAt code2 k → ∀ x R ra t img g h v,
      (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.tstr img g h v)) :
    CapRehashMeets2 := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    (code2_eq_text ▸ ConLecheX86.F2.Flush.Placed.inf_cap_rehash)
  exact capRehash2_meets_of hk (ConLecheX86.F2.Flush.ZeroSeenPin.zs_meets_f2 (ro := ro))
    (hnat hk) (hll hk) (hts hk)

end ConLecheX86.F2.Flush.Rehash
