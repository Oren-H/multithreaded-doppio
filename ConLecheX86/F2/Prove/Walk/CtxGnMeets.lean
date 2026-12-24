import ConLecheX86.F2.Prove.Walk.CtxGnCuts
import ConLecheX86.Prove.Walk.AbsGoMeets
import ConLecheX86.F2.Prove.Walk.CtxGnEnt
import ConLecheX86.F2.Prove.Walk.CtxGnRVar
import ConLecheX86.F2.Prove.Walk.CtxGnRMiss
import ConLecheX86.F2.Prove.Walk.CtxGnRNotapp
import ConLecheX86.F2.Prove.Walk.CtxGnRApp
import ConLecheX86.F2.Prove.Walk.CtxGnRBin
import ConLecheX86.F2.Prove.Walk.CtxGnRLet
import ConLecheX86.F2.Prove.Walk.CtxGnEdge
import ConLecheX86.F2.Prove.Walk.CtxGnROut
import ConLecheX86.F2.Prove.Walk.CtxGnRAsk
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxGnCode

variable [XHost]

theorem ctxGn_walk {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hdd : dd < 2 ^ 64) (hc : Callees V mk dd) (x : GnArgs V) {pl : BitVec 64} (hpl : PlOK pl)
    (R : SepProp) (ra : Int64) (t s : MachineData) (m : DataMem) (hpre : ((cuts V mk dd x pl R ra t).pre .miss) s) (hm : (((cuts V mk dd x pl R ra t).mem .miss) s) m) :
    Runs (Kraken.Labels.label! "ctx_gn__walk") { s with dmem := m } (GnOut V mk dd x R ra t) := by
  obtain ⟨-, hsaved, -, -, -, -, -, hargs, hacc, -⟩ := id hpre
  obtain ⟨hok, hvok, -, -, hk32, -, -, -, -, hlen, -, hmemo, hst, -, -⟩ := id hargs
  obtain ⟨-, hvacc, -⟩ := id hacc
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok (by rw [← hsaved.2.2.2.2.1]; exact hvacc) hlen hmemo hst hk32.2.plc
  exact (cuts V mk dd x pl R ra t).runs_label (fun
      | .miss => r_miss hk V mk dd hdd hc x pl R ra t
      | .notapp => r_notapp hk V mk dd x pl R ra t hE
      | .appF f a ls => r_appF hk V mk dd hc x pl R ra t f a ls
      | .appA f a f' st1 ls => r_appA hk V mk dd hc x pl R ra t f a f' st1 ls
      | .bin ty b => r_bin hk V mk dd hc x pl R ra t ty b hE
      | .binT ty b ls => r_binT hk V mk dd hc x pl R ra t ty b ls
      | .binB ty b ty' st1 ls => r_binB hk V mk dd hc x pl R ra t ty b ty' st1 ls
      | .binE ty b ls => r_binE hk V mk dd hc x pl R ra t ty b ls
      | .lett ty v b => r_lett hk V mk dd hc x pl R ra t ty v b hE
      | .letT ty v b ls => r_letT hk V mk dd hc x pl R ra t ty v b ls
      | .letV ty v b ty' st1 ls => r_letV hk V mk dd hc x pl R ra t ty v b ty' st1 ls
      | .letB ty v b ty' v' st1 st2 ls => r_letB hk V mk dd hc x pl R ra t ty v b ty' v' st1 st2 ls
      | .letE ty v b ty' v' st1 ls => r_letE hk V mk dd hc x pl R ra t ty v b ty' v' st1 ls
      | .proj => r_proj hk V mk dd hc x pl R ra t hE
      | .out r ls => r_out hk V mk dd x pl R ra t r ls
      | .outA r ls => r_outA hk V mk dd x pl R ra t r ls
      | .out2 r ls => r_out2 hk V mk dd x pl R ra t hpl r ls) .miss rfl (s := { s with dmem := m }) hpre hm

theorem ctxGn_miss {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hdd : dd < 2 ^ 64) (hc : Callees V mk dd) (x : GnArgs V) {pl : BitVec 64} (hpl : PlOK pl)
    (R : SepProp) (ra : Int64) (t s : MachineData) (m : DataMem) (hpre : ((mcuts V mk dd x pl R ra t).pre .miss) s) (hm : (((mcuts V mk dd x pl R ra t).mem .miss) s) m) :
    Runs (Kraken.Labels.label! "ctx_gn__miss") { s with dmem := m } (GnOut V mk dd x R ra t) :=
  (mcuts V mk dd x pl R ra t).runs_label (fun
      | .miss => r_ask hk V mk dd hdd hc.res hc.place x pl R ra t fun pw s m => ctxGn_walk hk V mk dd hdd hc (GnArgs.withPw x pw) hpl R ra t s m) .miss rfl
    (s := { s with dmem := m }) hpre hm

theorem ctxGn_meets_at {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd) :
    Whole.MeetsW (ctxGnC V mk dd) (GnBack dd) dd (Kraken.Labels.label! "ctx_gn") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have h32 : 32 ≤ dd := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hlim, -⟩ := id hargs; exact hlim.2.2
    exact (fcuts V mk dd x R ra t).runs_label (fun
      | .entry => r_entry hk V mk dd hdd x R ra t fun pw pl s m _ hpl => ctxGn_miss hk V mk dd hdd hc { x with pw := pw } hpl R ra t s m
      | .fvar => r_fvar hk V mk dd x R ra t
      | .num => r_num hk V mk dd hdd x R ra t
      | .fvb j => r_fvb hk V mk dd hdd hc x R ra t j
      | .over => r_over hk V mk dd hdd h32 hc.look x R ra t fun pw pl s m _ hpl => ctxGn_miss hk V mk dd hdd hc { x with pw := pw } hpl R ra t s m) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal, hargs, hacc, hstk⟩
      hmem
  · exact Whole.MeetsW.of_large hdd _

theorem ctxGn_meets {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk : Nat) (hmk : 16 ≤ mk)
    (keep : TablesKeep2 V) (decl : VDecl V)
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (place : ConLecheX86.F2.Prove.Ctx.ctxPlaceP.Meets (Kraken.Labels.label! "ctx_place"))
    (look : Wn.Key.KLookRuns)
    (old : ∀ dd, (ctxGnOldC V mk dd).Meets dd (Kraken.Labels.label! "ctx_gn_old")) :
    ∀ dd, Whole.MeetsW (ctxGnC V mk dd) (GnBack dd) dd (Kraken.Labels.label! "ctx_gn") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih =>
    exact ctxGn_meets_at hk V mk dd
      { keep := keep, decl := decl, go := fun h48 => ih (dd - 48) (by lia), go32 := fun h32 => ih (dd - 32) (by lia), old := old (dd - 48), app := absMeets_of_zero app mk,
        lam := absMeets_of_zero lam mk, pi := absMeets_of_zero pi mk, bvar := bvar, lett := lett, proj := proj, place := place, look := look, res := hmk }

end ConLecheX86.F2.Prove.Walk.CtxGn
