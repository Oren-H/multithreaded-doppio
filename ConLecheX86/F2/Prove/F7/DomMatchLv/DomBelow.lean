import ConLecheX86.F2.Prove.F7.DomMatchLv.DomConst
import ConLecheX86.F2.Prove.F7.DomMatchLv.DomBin
import ConLecheX86.F2.Prove.F7.DomMatchLv.DomTop
import ConLecheX86.F2.Prove.F7.DomMatchLv.DomDeep
import ConLecheX86.F2.Prove.F7.DomMatchLv.DomApp
import ConLecheX86.F2.Prove.F7.DomMatchLv.DomLook

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goNeed goModel)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

/-- **Below every bound.** -/
theorem dm_below {k : Nat} (hk : XInfixAt codeM k) (hlv : lvlC.Meets 0 (Kraken.Labels.label! "lvl_match")) (hgo : goC.Meets 0 (Kraken.Labels.label! "dom_match_go")) :
    ∀ n, (dmBelow n).Meets 0 (Kraken.Labels.label! "dom_match_lv")
  | 0 => fun _ _ _ _ _ hargs _ _ => absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    have ih := dm_below hk hlv hgo n
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨⟨⟨hok, hlim, hneed⟩, hLs, hft⟩, hn⟩ := hargs
    refine (dcuts (n + 1) x R ra t).runs_label (fun c => ?_) .go rfl
      ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, Kept.intro, hal, hok, hlim, hLs, hacc, hstk, rfl, rfl⟩, hneed, hn, rfl, hft⟩ hmem
    match c with
    | .go => exact rd_go hk (n + 1) x R ra t
    | .top => exact rd_top hk hgo (n + 1) x R ra t
    | .sort u v => exact rd_sort hk hlv (n + 1) x R ra t u v
    | .const c l c' l' => exact rd_const hk (n + 1) x R ra t c l c' l'
    | .app f a f' a' => exact rd_app hk (n + 1) x R ra t f a f' a'
    | .cut f a f' a' => exact rd_cut hk (n + 1) x R ra t f a f' a'
    | .f f a f' a' => exact rd_f hk (n + 1) x R ra t f a f' a'
    | .call f a f' a' => exact rd_call hk n ih x R ra t f a f' a'
    | .bin ty b ty' b' => exact rd_bin hk n ih x R ra t ty b ty' b'
    | .lvl u v A B => exact rd_lvl hk (n + 1) x R ra t u v A B
    | .look u v nm i A B => exact rd_look hk (n + 1) x R ra t u v nm i A B
    | .next u v A B => exact rd_next hk (n + 1) x R ra t u v A B
    | .deep u v A B => exact rd_deep hk hlv (n + 1) x R ra t u v A B

/-- **`dom_match_lv` meets its contract**, from its listing and `dom_match_go`. -/
theorem dm_meets_code {k : Nat} (hk : XInfixAt (codeL ++ codeM) k) (hgo : goC.Meets 0 (Kraken.Labels.label! "dom_match_go")) :
    dmLvC.Meets 0 (Kraken.Labels.label! "dom_match_lv") := by
  intro x R ra t hcall hargs hacc hstk
  exact dm_below hk.append_right (lvl_meets hk.append_left) hgo (t.regs.rdi.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.F7.DomMatchLv
