import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.StrOfList
import ConLecheX86.F2.Compose.Bridge.TestsKnotM
import ConLecheX86.F2.Compose.Bridge.PinLaws
import ConLecheX86.F2.Prove.F7.StrOfListText
import ConLecheX86.F2.Prove.Env.TestTextText

open Kraken.X64

open X86WP
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Compose.Bridge.TestsKnotM (KV)

namespace ConLecheX86.F2.Prove.F7.StrOfList

/-- **`str_of_list_expand` at `KV M L`**, at every stack use of at least 64 bytes that covers `str_lit_to_ctor`'s. -/
theorem str_of_list_expand_meetsK [XHost] (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {ko kb kp ks : Nat}
    (ho : XInfixAt ConLecheX86.Text.Version37.fn.str_of_list ko)
    (hb : XInfixAt ConLecheX86.Text.Version37.fn.byte_env kb)
    (hp : XInfixAt ConLecheX86.Text.Version37.fn.env_find_proj kp)
    (hs : XInfixAt ConLecheX86.Text.Version37.fn.nat_shape ks)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) {ns nd : Nat}
    (hnd : 64 ≤ nd) (hns : ns ≤ nd)
    (hstr : (ConLecheX86.F2.Prove.F7.strLitK (KV M L) ns).Meets 0 (Kraken.Labels.label! "str_lit_to_ctor")) :
    (ConLecheX86.F2.Prove.F7.strExpK (KV M L) nd).Meets 0 (Kraken.Labels.label! "str_of_list_expand") :=
  str_of_list_expand_meets (KV M L) ho (no := 48) hnd hns
    (ConLecheX86.F2.Compose.Bridge.TestsKnotM.ofListOnK_of_eC M L (Nat.le_refl _)
      (ConLecheX86.F2.Prove.Env.Tests.of_list_on_meets ho hb hp hs hef))
    hstr (fun _ _ _ h => ConLecheX86.F2.Compose.Bridge.PinLaws.hwk_of_hOKW h)

end ConLecheX86.F2.Prove.F7.StrOfList
