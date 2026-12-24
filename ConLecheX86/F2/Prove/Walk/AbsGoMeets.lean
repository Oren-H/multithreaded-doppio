import ConLecheX86.Prove.Walk.AbsGoMeets
import ConLecheX86.F2.Prove.Walk.AbsGoREntry
import ConLecheX86.F2.Prove.Walk.AbsGoRMiss
import ConLecheX86.F2.Prove.Walk.AbsGoRNotapp
import ConLecheX86.F2.Prove.Walk.AbsGoRApp
import ConLecheX86.F2.Prove.Walk.AbsGoRBin
import ConLecheX86.F2.Prove.Walk.AbsGoRLet
import ConLecheX86.F2.Prove.Walk.AbsGoROut
import ConLecheX86.F2.Prove.Walk.AbsGoHMeets
import ConLecheX86.F2.Prove.Walk.AbsGnMeets
import ConLecheX86.F2.Prove.Walk.AbsGnHMeets
import ConLecheX86.F2.Prove.Walk.AbsRange
import ConLecheX86.F2.Prove.Walk.Abs1
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.AbsGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsCode

variable [XHost]

/-- **`abs_go` meets `absGoC V mk dd` at the reservation `dd`**, given its callees (`abs_go` at `dd - 48`). -/
theorem absGo_meets_at {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd) :
    (absGoC V mk dd).Meets dd (Kraken.Labels.label! "abs_go") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨hok, hvok, -, -, -, -, -, -, -, hlen, -, hmemo, hst, -, -⟩ := id hargs
    obtain ⟨-, hvacc, -⟩ := id hacc
    have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok hvacc hlen hmemo hst
    exact (cuts V mk dd x R ra t).runs_label (fun
      | .entry => r_entry hk V mk dd hdd x R ra t
      | .fvar => r_fvar hk V mk dd hdd hc x R ra t
      | .miss => r_miss hk V mk dd hdd hc x R ra t
      | .notapp => r_notapp hk V mk dd x R ra t hE
      | .appF f a ls => r_appF hk V mk dd hc x R ra t f a ls
      | .appA f a f' st1 ls => r_appA hk V mk dd hc x R ra t f a f' st1 ls
      | .bin ty b => r_bin hk V mk dd hc x R ra t ty b hE
      | .binT ty b ls => r_binT hk V mk dd hc x R ra t ty b ls
      | .binB ty b ty' st1 ls => r_binB hk V mk dd hc x R ra t ty b ty' st1 ls
      | .lett ty v b => r_lett hk V mk dd hc x R ra t ty v b hE
      | .letT ty v b ls => r_letT hk V mk dd hc x R ra t ty v b ls
      | .letV ty v b ty' st1 ls => r_letV hk V mk dd hc x R ra t ty v b ty' st1 ls
      | .letB ty v b ty' v' st1 st2 ls => r_letB hk V mk dd hc x R ra t ty v b ty' v' st1 st2 ls
      | .proj => r_proj hk V mk dd hc x R ra t hE
      | .out r ls => r_out hk V mk dd x R ra t r ls
      | .outA r ls => r_outA hk V mk dd x R ra t r ls
      | .out2 r ls => r_out2 hk V mk dd x R ra t r ls) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal, hargs, hacc, hstk⟩
      hmem
  · exact Contract.Meets.of_large hdd _

/-- **`abs_go` meets `absGoC V mk dd` at every reservation `dd`** (strong induction on `dd`). -/
theorem absGo_meets {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk : Nat)
    (keep : TablesKeep2 V) (decl : VDecl V)
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj")) :
    ∀ dd, (absGoC V mk dd).Meets dd (Kraken.Labels.label! "abs_go") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih =>
    exact absGo_meets_at hk V mk dd ⟨keep, decl, fun h48 => ih (dd - 48) (by lia), fun h32 => ih (dd - 32) (by lia),
      absMeets_of_zero app mk, absMeets_of_zero lam mk, absMeets_of_zero pi mk, bvar, lett, proj⟩

theorem absRange_meets {k kn kh : Nat} (hk : XInfixAt code k) (hkn : XInfixAt AbsGnCode.code_gn kn) (hkh : XInfixAt AbsGnHCode.code_gnh kh) (V : Tables2) (mk dd : Nat) (hmk : 32 ≤ mk)
    (keep : TablesKeep2 V) (decl : VDecl V)
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (wrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (look : Wn.Key.KLookRuns) (clear : Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) :
    (walkAbsRangeC V mk dd).Meets (dd + 16) (Kraken.Labels.label! "abs_range") :=
  AbsRange.absRange_meets_code hk hmk look.2
    (AbsGn.absGn_meets hkn V mk keep decl app lam pi bvar lett proj (absGo_meets hk V mk keep decl app lam pi bvar lett proj) look)
    (AbsGnH.absGn_meets hkh V mk keep decl app lam pi bvar lett proj (AbsGoH.absGo_meets hk V mk keep decl app lam pi bvar lett proj) look)
    (absGo_meets hk V mk keep decl app lam pi bvar lett proj dd) (AbsGoH.absGo_meets hk V mk keep decl app lam pi bvar lett proj dd) wrap clear

theorem abs1_meets {k kn kh : Nat} (hk : XInfixAt code k) (hkn : XInfixAt AbsGnCode.code_gn kn) (hkh : XInfixAt AbsGnHCode.code_gnh kh) (V : Tables2) (mk dd : Nat) (hmk : 32 ≤ mk)
    (keep : TablesKeep2 V) (decl : VDecl V)
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (wrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (look : Wn.Key.KLookRuns) (clear : Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) :
    (walkAbs1C V mk dd).Meets (dd + 32) (Kraken.Labels.label! "abs1") :=
  Abs1.abs1_meets_code hk (absRange_meets hk hkn hkh V mk dd hmk keep decl app lam pi bvar lett proj wrap look clear)

end ConLecheX86.F2.Prove.Walk.AbsGo
