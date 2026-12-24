import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Store.MkPiBehind
import ConLecheX86.F2.Prove.Store.MkPiTags
import ConLecheX86.F2.Prove.Store.MkPiNew
import ConLecheX86.F2.Prove.Store.MkPiTable

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkPi

open ConLecheX86.F2.Prove.Store (binC binRC.weaken mkPiC mkPiRC)
open ConLecheX86.F2.Prove.Store.MkApp (Args NotApp kid_facts2 slot_ne_of_beq zext_toNat sw32_ofNat put_base put_lg put_count put_limit put_slots)

variable [XHost]

/-- **`st_mk_pi` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the eight regions; T_APP's room is kept. -/
theorem mkForallE_meets_room {k : Nat} (hk : XInfixAt code k) :
    mkPiRC.Meets 0 (Kraken.Labels.label! "st_mk_pi") := by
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

theorem mkForallE_meets_code {k : Nat} (hk : XInfixAt code k) : mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi") :=
  binRC.weaken (mkForallE_meets_room hk)

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.st_mk_pi := by rfl

/-- **`st_mk_pi` meets its contract at the text.** The code the reader reads from the text's `st_mk_pi`, placed
anywhere in any host program, meets `mkPiC`: for every store image that stands for an M1 store (`StoreImgOK2`)
and every two decodable children `t`, `b`, the call returns with the System V registers kept and `rax` = the
handle `h` with `Store.mkForallE2 t b = some (h, st')`, the image of `st'` in memory (`StoreImgOK2 st' img'`, old units
kept: `Grow2`), nothing outside the arena, T_PI and the state words changed; or it ends at `cl_exhausted` (T_PI
at its load limit, or no room in the arena) with the caller's frame unchanged. -/
theorem st_mk_pi_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_pi k) :
    mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi") :=
  mkForallE_meets_code (code_eq_text ▸ hk)

/-- **The same with T_APP's room kept** (`mkPiRC`'s post: `AppKeep`), at the text. -/
theorem st_mk_pi_meets_room {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_pi k) :
    mkPiRC.Meets 0 (Kraken.Labels.label! "st_mk_pi") :=
  mkForallE_meets_room (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Store.MkPi
