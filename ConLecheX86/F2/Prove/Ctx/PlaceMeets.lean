import ConLecheX86.F2.Prove.Ctx.PlaceMiss
import ConLecheX86.F2.Prove.Ctx.PlaceLet
import ConLecheX86.F2.Prove.Ctx.PlacePut
import ConLecheX86.F2.Prove.Ctx.PlaceOver

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB)

namespace ConLecheX86.F2.Prove.Ctx.Place

variable [XHost]

theorem below_meets {k kK : Nat} (hk : XInfixAt PlaceCode.code k) (hkK : XInfixAt PlaceCode.codeK kK) (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) (n : Nat) : (placeBelow n).Meets (Kraken.Labels.label! "ctx_place") := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x lo R ra t hdf har hneed hhi hargs hm
    obtain ⟨⟨h14, h15, hdi, hok, hlive, hfv, hct, hcp, htab, hwS, hrB, hrE, hacc, hwacc, hnum, hpos, hsays, h24, hroom⟩, hlt⟩ := hargs
    have hrec := ih x.e hlt
    have E : Env x lo t := ⟨hok, hlive, hfv, hct, hcp, hwS, hrB, hrE, hacc, hwacc, hnum, hpos, hsays, h24, h14, h15, hdi, har, hneed, hhi, hroom⟩
    refine (cuts x lo R ra t).runs_label (fun c => ?_) .entry rfl ⟨E, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hdf, htab⟩, rfl, rfl⟩ hm
    cases c with
    | entry => exact r_entry hk x lo R ra t
    | num => exact r_num hk hkK x lo R ra t
    | over => exact r_over hk hkK look x lo R ra t
    | miss z y => exact r_miss hk hkK x hrec lo R ra t z y
    | low y => exact r_low hk hkK x lo R ra t y
    | deep y => exact r_deep hk hkK x lo R ra t y
    | letV z q y => exact r_letV hk x hrec lo R ra t z q y
    | letB z q y => exact r_letB hk x lo R ra t z q y
    | last z c q y => exact r_last hk x hrec lo R ra t z c q y
    | put z q y => exact r_put hk hkK x lo R ra t z q y

end Place

variable [XHost]

/-- **`ctx_place` meets its contract.** -/
theorem ctx_place_meets {k kK : Nat} (hk : XInfixAt PlaceCode.code k) (hkK : XInfixAt PlaceCode.codeK kK) (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) : ctxPlaceP.Meets (Kraken.Labels.label! "ctx_place") :=
  fun x lo R ra t hdf har hneed hhi hargs hm => Place.below_meets hk hkK look (x.e + 1) x lo R ra t hdf har hneed hhi ⟨hargs, Nat.lt_succ_self _⟩ hm

end ConLecheX86.F2.Prove.Ctx
