import ConLecheX86.F2.Prove.PinsC16.Entry.Dispatch
import ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin
import ConLecheX86.F2.Prove.PinsC16.Entry.ArmLvl
import ConLecheX86.F2.Prove.PinsC16.Entry.ArmStr
import ConLecheX86.F2.Prove.PinsC16.Entry.ArmC
import ConLecheX86.F2.Prove.PinsC16.Entry.ArmNat
import ConLecheX86.Prove.Pins.NatLemmas
import ConLecheX86.Prove.Pins.ReadSpec
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Pins.Fresh
import ConLecheX86.Prove.Pins.RefSpec
import ConLecheX86.Prove.Pins.MkWhole
import ConLecheX86.Prove.Store.MakerC
import X86WP.Mech.CallRoom
import ConLecheX86.Prove.Pins.Entry.ArmStr
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLListC2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins ConLecheX86.Prove.Pins.Entry
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16

variable [XHost]

/-- **`pn_entry` meets `pnEntryC`** on every host that holds its code, at every placement `k`, when its callees
meet their contracts with the reservation `d`. -/
theorem pn_entry_meets_code {k d : Nat} (hk : XInfixAt code k) (hd : d + 72 < 2 ^ 64)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets d (Kraken.Labels.label! "pn_ref"))
    (hstr : ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets d (Kraken.Labels.label! "pn_str"))
    (hnat : ConLecheX86.Prove.F1.PsNat.psNatC.Meets d (Kraken.Labels.label! "ps_nat"))
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets d (Kraken.Labels.label! "st_intern_str"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets d (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets d (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets d (Kraken.Labels.label! "st_mk_pi"))
    (hbv : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets d (Kraken.Labels.label! "st_mk_bvar"))
    (hlsucc : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets d (Kraken.Labels.label! "st_mk_lsucc"))
    (hlmax : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets d (Kraken.Labels.label! "st_mk_lmax"))
    (hlimax : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets d (Kraken.Labels.label! "st_mk_limax"))
    (hlparam : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets d (Kraken.Labels.label! "st_mk_lparam"))
    (hnstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets d (Kraken.Labels.label! "st_mk_nstr"))
    (hnnum : ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC.Meets d (Kraken.Labels.label! "st_mk_nnum"))
    (hllist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets d (Kraken.Labels.label! "st_mk_llist"))
    (hlet : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets d (Kraken.Labels.label! "st_mk_let"))
    (hproj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets d (Kraken.Labels.label! "st_mk_proj"))
    (hsort : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets d (Kraken.Labels.label! "st_mk_sort"))
    (hconst : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets d (Kraken.Labels.label! "st_mk_const"))
    (hfvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets d (Kraken.Labels.label! "st_mk_fvar"))
    (hnatlit : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets d (Kraken.Labels.label! "st_mk_natlit"))
    (hstrlit : ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets d (Kraken.Labels.label! "st_mk_strlit")) :
    pnEntryC.Meets (8 + d + 56) (Kraken.Labels.label! "pn_entry") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hG : 8 + d + 56 < 2 ^ 64 := by omega
  have hG8 : 8 + d + 64 < 2 ^ 64 := by omega
  have hle : 8 + d ≤ 8 + d := Nat.le_refl _
  have hm := fun (l l' : List UInt8) (v : Nat) (h : ConLeche.Json.parseNumber l = some ((v : Int), l')) =>
    rdNat_of_parse h
  exact (cuts (8 + d) x R ra t).runs_label
    (fun
      | .entry => r_entry hk (8 + d) hG8 x R ra t hargs hacc
      | .a => r_a hk hG hle hle href happ x R ra t hargs hacc
      | .lam => r_lam hk hG hle hle href hlam x R ra t hargs hacc
      | .fa => r_fa hk hG hle hle href hpi x R ra t hargs hacc
      | .ls => r_ls hk hG hle hle href hlsucc x R ra t hargs hacc
      | .lp => r_lp hk hG hle hle href hlparam x R ra t hargs hacc
      | .s => r_s hk hG hle hle href hsort x R ra t hargs hacc
      | .lmax => r_lmax hk hG hle hle href hlmax x R ra t hargs hacc
      | .limax => r_limax hk hG hle hle href hlimax x R ra t hargs hacc
      | .lstr => r_lstr hk hstr hint hstrlit hle hle hle hG x R ra t hargs hacc
      | .ns => r_ns hk href hstr hint hnstr hle hle hle hle hG x R ra t hargs hacc
      | .c => r_c hk href hllist hconst hle hle hle hG x R ra t hargs hacc
      | .clist w' e' us => r_clist hk href hllist hconst hle hle hle hG x R ra t hargs hacc w' e' us
      | .b => ArmNat.r_b hk hG hle hle hnat hbv hm x R ra t hargs hacc
      | .ln => ArmNat.r_ln hk hG hle hle hnat hnatlit hm x R ra t hargs hacc
      | .nn => ArmNat.r_nn hk hG hle hle hle href hnat hnnum hm x R ra t hargs hacc
      | .f => ArmNat.r_f hk hG hle hle hle hnat href hfvar hm x R ra t hargs hacc
      | .p => ArmNat.r_p hk hG hle hle hle href hnat hproj hm x R ra t hargs hacc
      | .le => ArmNat.r_le hk hG hle hle href hlet x R ra t hargs hacc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hargs.2.1, hstk⟩
    hmem

/-- **`pn_entry`, the pinned text.** The code the reader reads from the pinned text of `pn_entry`, placed anywhere in any host program whose callees meet their contracts with the reservation `d`,
meets `pnEntryC` with the reservation `8 + d + 56`: every call either returns with M6's entry read (`rdEntry`)
and its handle step (`entH`) on the same store, the result's slot word in `rax` and the cursor after the entry in
`rdx`, or ends at a give-up (`F1.GiveUpAt`). -/
theorem pn_entry_meets {k d : Nat} (hd : d + 72 < 2 ^ 64)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets d (Kraken.Labels.label! "pn_ref"))
    (hstr : ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets d (Kraken.Labels.label! "pn_str"))
    (hnat : ConLecheX86.Prove.F1.PsNat.psNatC.Meets d (Kraken.Labels.label! "ps_nat"))
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets d (Kraken.Labels.label! "st_intern_str"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets d (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets d (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets d (Kraken.Labels.label! "st_mk_pi"))
    (hbv : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets d (Kraken.Labels.label! "st_mk_bvar"))
    (hlsucc : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets d (Kraken.Labels.label! "st_mk_lsucc"))
    (hlmax : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets d (Kraken.Labels.label! "st_mk_lmax"))
    (hlimax : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets d (Kraken.Labels.label! "st_mk_limax"))
    (hlparam : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets d (Kraken.Labels.label! "st_mk_lparam"))
    (hnstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets d (Kraken.Labels.label! "st_mk_nstr"))
    (hnnum : ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC.Meets d (Kraken.Labels.label! "st_mk_nnum"))
    (hllist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets d (Kraken.Labels.label! "st_mk_llist"))
    (hlet : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets d (Kraken.Labels.label! "st_mk_let"))
    (hproj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets d (Kraken.Labels.label! "st_mk_proj"))
    (hsort : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets d (Kraken.Labels.label! "st_mk_sort"))
    (hconst : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets d (Kraken.Labels.label! "st_mk_const"))
    (hfvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets d (Kraken.Labels.label! "st_mk_fvar"))
    (hnatlit : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets d (Kraken.Labels.label! "st_mk_natlit"))
    (hstrlit : ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets d (Kraken.Labels.label! "st_mk_strlit"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_entry k) :
    pnEntryC.Meets (8 + d + 56) (Kraken.Labels.label! "pn_entry") :=
  pn_entry_meets_code (code_eq_text2 ▸ hk) hd href hstr hnat hint happ hlam hpi hbv hlsucc hlmax hlimax hlparam
    hnstr hnnum hllist hlet hproj hsort hconst hfvar hnatlit hstrlit

end ConLecheX86.F2.Prove.PinsC16.Entry
