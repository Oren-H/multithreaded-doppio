import ConLecheX86.F2.Prove.Walk.CtxGoCuts
import ConLecheX86.F2.Prove.Walk.CtxGoC
import ConLecheX86.Prove.Walk.AbsGoMeets
import ConLecheX86.F2.Prove.Walk.CtxGoREntry
import ConLecheX86.F2.Prove.Walk.CtxGoRMiss
import ConLecheX86.F2.Prove.Walk.CtxGoRNotapp
import ConLecheX86.F2.Prove.Walk.CtxGoRApp
import ConLecheX86.F2.Prove.Walk.CtxGoRBin
import ConLecheX86.F2.Prove.Walk.CtxGoRLet
import ConLecheX86.F2.Prove.Walk.CtxGoROut
import ConLecheX86.F2.Prove.Walk.CtxGoRAsk
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode

variable [XHost]

/-- **The walk**, from `ctx_go__walk` on. -/
theorem ctxGo_walk {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hdd : dd < 2 ^ 64) (hc : Callees V mk dd) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t s : MachineData)
    (m : DataMem) (hpre : ((cuts V mk dd x R ra t).pre .miss) s) (hm : (((cuts V mk dd x R ra t).mem .miss) s) m) :
    Runs (Kraken.Labels.label! "ctx_go__walk") { s with dmem := m } ((ctxGoC V mk dd).Outcome dd x R ra t) := by
  obtain ⟨-, hsaved, -, -, -, -, -, hargs, hacc, -⟩ := id hpre
  obtain ⟨hok, hvok, -, -, hk32, -, -, -, -, hlen, -, hmemo, hst, -, -⟩ := id hargs
  obtain ⟨-, hvacc, -⟩ := id hacc
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok (by rw [← hsaved.2.2.2.2.1]; exact hvacc) hlen hmemo hst hk32.2.plc
  exact (cuts V mk dd x R ra t).runs_label (fun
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
      | .out2 r ls => r_out2 hk V mk dd x R ra t r ls) .miss rfl (s := { s with dmem := m }) hpre hm

/-- **`ctx_go` meets `ctxGoC V mk dd` at the reservation `dd`**, given its callees (`ctx_go` at `dd - 48` and `dd - 32`). -/
theorem ctxGo_meets_at {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd) :
    (ctxGoC V mk dd).Meets dd (Kraken.Labels.label! "ctx_go") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (fcuts V mk dd x R ra t).runs_label (fun
      | .entry => r_entry hk V mk dd hdd x R ra t
      | .fvar => r_fvar hk V mk dd x R ra t
      | .num => r_num hk V mk dd hdd x R ra t
      | .fvb j => r_fvb hk V mk dd hdd hc x R ra t j
      | .miss => r_ask hk V mk dd hdd hc.res hc.place x R ra t fun pw s m => ctxGo_walk hk V mk dd hdd hc (CtxArgs.withPw x pw) R ra t s m) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal, hargs, hacc, hstk⟩
      hmem
  · exact Contract.Meets.of_large hdd _

/-- **`ctx_go` meets `ctxGoC V mk dd` at every reservation `dd`** (strong induction on `dd`). -/
theorem ctxGo_meets {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk : Nat)
    (keep : TablesKeep2 V) (decl : VDecl V)
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (place : ConLecheX86.F2.Prove.Ctx.ctxPlaceP.Meets (Kraken.Labels.label! "ctx_place")) (res : 16 ≤ mk) :
    ∀ dd, (ctxGoC V mk dd).Meets dd (Kraken.Labels.label! "ctx_go") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih =>
    exact ctxGo_meets_at hk V mk dd ⟨keep, decl, fun h48 => ih (dd - 48) (by lia), fun h32 => ih (dd - 32) (by lia),
      absMeets_of_zero app mk, absMeets_of_zero lam mk, absMeets_of_zero pi mk, bvar, lett, proj, place, res⟩

end ConLecheX86.F2.Prove.Walk.CtxGo
