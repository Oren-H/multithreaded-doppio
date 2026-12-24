import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86Text.Version26

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLam

open ConLecheX86.F2.Prove.Store (binC binRC.weaken mkLamC mkLamRC)
open ConLecheX86.F2.Prove.Store.MkApp (Args NotApp kid_facts2 slot_ne_of_beq zext_toNat sw32_ofNat put_base put_lg put_count put_limit put_slots)
variable [XHost]

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.st_mk_lam := by rfl

/-- **`st_mk_lam` meets its contract at the text.** The code the reader reads from the text's `st_mk_lam`, placed
anywhere in any host program, meets `mkLamC`: for every store image that stands for an M1 store (`StoreImgOK2`)
and every two decodable children `t`, `b`, the call returns with the System V registers kept and `rax` = the
handle `h` with `Store.mkLam2 t b = some (h, st')`, the image of `st'` in memory (`StoreImgOK2 st' img'`, old units
kept: `Grow2`), nothing outside the arena, T_LAM and the state words changed; or it ends at `cl_exhausted` (T_LAM
at its load limit, or no room in the arena) with the caller's frame unchanged. -/
theorem st_mk_lam_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lam k) :
    mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") :=
  mkLam_meets_code (code_eq_text ▸ hk)

/-- **The same with T_APP's room kept** (`mkLamRC`'s post: `AppKeep`), at the text. -/
theorem st_mk_lam_meets_room {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lam k) :
    mkLamRC.Meets 0 (Kraken.Labels.label! "st_mk_lam") :=
  mkLam_meets_room (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Store.MkLam
