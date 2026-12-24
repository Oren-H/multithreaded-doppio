import ConLecheX86.F2.Prove.Lvl.SubstGo
import ConLecheX86.F2.Prove.Lvl.SubstGoBin
import ConLecheX86.F2.Prove.Lvl.SubstWrap
import ConLecheX86.F2.Prove.Lvl.SubstFactsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC)
open ConLecheX86.Prove.Store.MakerTail (call0_of_sat bit9_setWidth)

namespace ConLecheX86.F2.Prove.Lvl.Subst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

variable [XHost]

/-! ## The walk, by induction on the handle -/

/-- Every call of the walk whose handle is below `n` meets the contract: the recursive calls (on the children of
a `succ`, `max` or `imax` node, smaller handles) are the induction hypothesis. -/
theorem meets_below {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    ∀ n, (goBelow V n).Meets 0 (Kraken.Labels.label! "lvl_subst_go")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hk V hmks hmkm hmki n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V (n + 1) x R ra t).runs_label
      (fun | .entry => r_entry hk V (n + 1) x R ra t
           | .param => r_param hk V (n + 1) x R ra t
           | .look => r_look hk V (n + 1) x R ra t
           | .succ => r_succ hk V n hrec hmks x R ra t
           | .bin => r_bin hk V n hrec hmkm hmki x R ra t)
      .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk⟩ hmem

/-- **`lvl_subst_go` meets `goC`** at every rank: every handle is below some bound. -/
theorem goC_meets_code {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (goC V).Meets 0 (Kraken.Labels.label! "lvl_subst_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact meets_below hk V hmks hmkm hmki (x.h + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc
    hstk

/-! ## The wrapper -/

theorem lvlSubst_meets_code {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (lvlSubstC V).Meets 0 (Kraken.Labels.label! "lvl_subst") :=
  wmeets_of_region (fun y R ra t i => match i with
    | .entry => r_wentry hk V y R ra t
    | .look => r_wlook hk V y R ra t
    | .full => r_wrap hk V (goC_meets_code hk V hmks hmkm hmki) y R ra t)

theorem lvl_subst_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (ConLecheX86.F2.Prove.F5c.lvlSubstC V).Meets 0 (Kraken.Labels.label! "lvl_subst") :=
  lvlSubst_meets_code (code_eq_text ▸ hk) V hmks hmkm hmki

end ConLecheX86.F2.Prove.Lvl.Subst
