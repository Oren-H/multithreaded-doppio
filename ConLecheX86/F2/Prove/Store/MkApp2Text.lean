import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.New

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Hand.Prove.Store.HotSeq

namespace ConLecheX86.F2.Prove.Store.MkApp

variable [XHost]

set_option maxRecDepth 8192 in
omit [XHost] in
theorem code_eq_text : ConLecheX86.Text.Version30.fn.st_mk_app = code ++ code_swk ++ code_new := by rfl

omit [XHost] in
/-- The same for the search behind the first place, a file of its own. -/
theorem code_far_eq_text : ConLecheX86.Text.Version30.fn.st_app_far = code_far := by rfl

omit [XHost] in
theorem code_low_eq_text : ConLecheX86.Text.Version30.fn.inst_low = ConLecheX86.F2.Prove.Kept.LowCode.code_inst_low := by rfl

theorem farOK_of_place {k kl : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.st_app_far k) (hl : XInfixAt ConLecheX86.Text.Version30.fn.inst_low kl) : FarOK :=
  ⟨⟨k, code_far_eq_text ▸ hk⟩, ⟨kl, code_low_eq_text ▸ hl⟩⟩

theorem farOK_of (ro : Program) [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ro] : FarOK :=
  let ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_app_far
  let ⟨_, hl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_low
  farOK_of_place h hl

/-- What is stated on a host of the whole text with the text's own constants takes it from there; at another block of constants `farOK_of` gives it. -/
instance [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata] : FarOK := farOK_of ConLecheX86.Text.Version30.rodata

/-- **`st_mk_app` meets its contract at the text.** The code of the text's `st_mk_app`, placed anywhere in any host
program, meets `mkAppC2`: for every store image that stands for an M1 store (`StoreImgOK2`) and every two decodable
children `f` (`rdi`), `a` (`rsi`), the call returns with the System V registers kept and `rax` = the handle `h` with
`Store.mkApp2 f a = some (h, st')`, the image of `st'` in memory (`StoreImgOK2 st' img'`, `Grow2 img img'`); or it
ends at `cl_exhausted` (T_APP at its load limit, or no room in the arena) with the caller's frame unchanged. -/
theorem st_mk_app_meets_f2 [FarOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_app k) :
    mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") :=
  let ⟨_, hkf⟩ := FarOK.out
  mkApp_meets_code (XInfixAt.append_left (XInfixAt.append_left (code_eq_text ▸ hk))) (XInfixAt.append_right (XInfixAt.append_left (code_eq_text ▸ hk))) (XInfixAt.append_right (code_eq_text ▸ hk)) hkf

/-- `st_mk_app` at the text, with T_APP's room. -/
theorem st_mk_app_meets_room [FarOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_app k) :
    mkAppRC.Meets 0 (Kraken.Labels.label! "st_mk_app") :=
  let ⟨_, hkf⟩ := FarOK.out
  mkApp_meets_room (XInfixAt.append_left (XInfixAt.append_left (code_eq_text ▸ hk))) (XInfixAt.append_right (XInfixAt.append_left (code_eq_text ▸ hk))) (XInfixAt.append_right (code_eq_text ▸ hk)) hkf

/-- **`st_mk_app_swk` meets its contract at the text.** The second entry of the text's `st_mk_app`, entered with a probe
in progress (`r9` = the key, whose halves are f and a, `r8` = T_APP's base, `rdx` = the probe's slot `d`, `rax` = its
handle, every earlier slot occupied by another node), meets `mkAppSwkC2`: the same outcomes as `st_mk_app`. -/
theorem st_mk_app_swk_meets_f2 [FarOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_app k) :
    mkAppSwkC2.Meets 0 (Kraken.Labels.label! "st_mk_app_swk") :=
  let ⟨_, hkf⟩ := FarOK.out
  swk_meets_code (XInfixAt.append_right (XInfixAt.append_left (code_eq_text ▸ hk))) hkf

/-- **`st_mk_app_new` meets its contract at the text.** The third entry of the text's `st_mk_app`, entered when the arena ends right
behind the younger child (`r9` = the key), meets `mkAppNewC2`: the same outcomes as `st_mk_app`; the node is made there and not
entered in the table. -/
theorem st_mk_app_new_meets_f2 [FarOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_app k) :
    mkAppNewC2.Meets 0 (Kraken.Labels.label! "st_mk_app_new") :=
  let ⟨_, hkf⟩ := FarOK.out
  new_meets_code (XInfixAt.append_left (XInfixAt.append_left (code_eq_text ▸ hk))) (XInfixAt.append_right (XInfixAt.append_left (code_eq_text ▸ hk))) (XInfixAt.append_right (code_eq_text ▸ hk)) hkf

end ConLecheX86.F2.Prove.Store.MkApp
