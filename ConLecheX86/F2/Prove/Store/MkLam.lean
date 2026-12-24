import ConLecheX86.F2.Prove.Store.MkLamBehind
import ConLecheX86.F2.Prove.Store.MkLamTags
import ConLecheX86.F2.Prove.Store.MkLamNew
import ConLecheX86.F2.Prove.Store.MkLamTable

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLam

open ConLecheX86.F2.Prove.Store (binC binRC.weaken mkLamC mkLamRC)
open ConLecheX86.F2.Prove.Store.MkApp (Args NotApp kid_facts2 slot_ne_of_beq zext_toNat sw32_ofNat put_base put_lg put_count put_limit put_slots)

variable [XHost]

/-- **`st_mk_lam` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the eight regions; T_APP's room is kept. -/
theorem mkLam_meets_room {k : Nat} (hk : XInfixAt code k) :
    mkLamRC.Meets 0 (Kraken.Labels.label! "st_mk_lam") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hfd, had, hdi, hsi⟩ := hargs
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .tab => r_tab hk x R ra t hok
         | .beh => r_beh hk x R ra t hok hfd had
         | .new => r_new hk x R ra t hok hfd had
         | .probe d => r_probe hk x R ra t d hok hfd had
         | .pn d => r_pn hk x R ra t d hok
         | .look d => r_look hk x R ra t d hok hfd had
         | .miss d => r_miss hk x R ra t d hok hfd had)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hfd, had, hdi, hsi⟩, hacc,
      hstk.ret (by decide)⟩ hmem

theorem mkLam_meets_code {k : Nat} (hk : XInfixAt code k) : mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") :=
  binRC.weaken (mkLam_meets_room hk)

end ConLecheX86.F2.Prove.Store.MkLam
