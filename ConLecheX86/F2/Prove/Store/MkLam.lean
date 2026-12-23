import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Store.MkLamBehind
import ConLecheX86.F2.Prove.Store.MkLamTags
import ConLecheX86.F2.Prove.Store.MkLamNew
import ConLecheX86.F2.Prove.Store.MkLamTable

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLam

open ConLecheX86.F2.Prove.Store (binC binRC.weaken mkLamC mkLamRC)
open ConLecheX86.F2.Prove.Store.MkApp (Args NotApp kid_facts2 slot_ne_of_beq zext_toNat
  sw32_of_toNat sw32_ofNat put_base put_lg put_count put_limit put_slots wrap1_toNat)

variable [XHost]

/-- **`st_mk_lam` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the seven regions; T_APP's room is kept. -/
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
         | .pn d => r_pn hk x R ra t d hok hfd had
         | .miss d => r_miss hk x R ra t d hok hfd had)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hfd, had, hdi, hsi⟩, hacc,
      hstk.ret (by decide)⟩ hmem

theorem mkLam_meets_code {k : Nat} (hk : XInfixAt code k) : mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") :=
  binRC.weaken (mkLam_meets_room hk)

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.st_mk_lam := by rfl

/-- **`st_mk_lam` meets its contract at the text.** The code the reader reads from the text's `st_mk_lam`, placed
anywhere in any host program, meets `mkLamC`: for every store image that stands for an M1 store (`StoreImgOK2`)
and every two decodable children `t`, `b`, the call returns with the System V registers kept and `rax` = the
handle `h` with `Store.mkLam2 t b = some (h, st')`, the image of `st'` in memory (`StoreImgOK2 st' img'`, old units
kept: `Grow2`), nothing outside the arena, T_LAM and the state words changed; or it ends at `cl_exhausted` (T_LAM
at its load limit, or no room in the arena) with the caller's frame unchanged. -/
theorem st_mk_lam_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam k) :
    mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") :=
  mkLam_meets_code (code_eq_text ▸ hk)

/-- **The same with T_APP's room kept** (`mkLamRC`'s post: `AppKeep`), at the text. -/
theorem st_mk_lam_meets_room {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam k) :
    mkLamRC.Meets 0 (Kraken.Labels.label! "st_mk_lam") :=
  mkLam_meets_room (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Store.MkLam
