import ConLecheX86.F2.Prove.F5.InstLiftGoE
import ConLecheX86Text.Version14
import ConLecheX86.Prove.F5.InstLiftGoRMiss
import ConLecheX86.Prove.F5.InstLiftGoRNotapp
import ConLecheX86.Prove.F5.InstLiftGoROut
import ConLecheX86.Prove.F5.InstLiftC
import ConLecheX86.Prove.F5.InstLiftModel
import ConLecheX86.Prove.Walk.LiftLooseCuts
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.Walk.LiftGoFacts
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F5.InstLiftGoRApp
import ConLecheX86.Prove.F5.InstLiftGoRBin
import ConLecheX86.Prove.F5.InstLiftGoRLet
import ConLecheX86.Prove.F5.InstLiftGoRProj
import ConLecheX86.F2.Prove.F5.InstLiftGoRMiss
import ConLecheX86.F2.Prove.F5.InstLiftGoRNotapp
import ConLecheX86.F2.Prove.F5.InstLiftGoROut
import ConLecheX86.F2.Prove.F5.InstLiftTop
import ConLecheX86.F2.Prove.F5.InstLiftGoRApp
import ConLecheX86.F2.Prove.F5.InstLiftGoRBin
import ConLecheX86.F2.Prove.F5.InstLiftGoRLet
import ConLecheX86.F2.Prove.F5.InstLiftGoRProj

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-- The cuts of the compound arms. -/
def ArmCut {V : Tables2} : Cut V → Prop
  | .appF .. | .appA .. | .bin .. | .binT .. | .binB .. | .lett .. | .letT .. | .letV .. | .letB .. | .proj => True
  | _ => False

variable [XHost]

/-- **The compound arms' regions** at the reservation `dd`, given the callees. -/
def ArmRegions (V : Tables2) (mk dd : Nat) : Prop :=
  ∀ {k : Nat}, XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k → Callees V mk dd →
    ∀ (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (c : Cut V), ArmCut c →
      (cuts V mk dd x R ra t).Region ((instLiftGoC V mk dd).Outcome dd x R ra t) c

/-- **`inst_lift_go` meets its contract at `dd`**, from its regions, given its callees at `dd`. -/
theorem instLiftGo_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) {V : Tables2} {mk dd : Nat}
    (cal : Callees V mk dd) (harm : ArmRegions V mk dd) :
    (instLiftGoC V mk dd).Meets dd (Kraken.Labels.label! "inst_lift_go") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V mk dd x R ra t).runs_label (fun
      | .entry => r_entry hk V mk dd x R ra t
      | .bvar => r_bvar hk V mk dd x R ra t cal
      | .miss => r_miss hk V mk dd x R ra t cal
      | .notapp => r_notapp hk V mk dd x R ra t
      | .out r ls => r_out hk V mk dd x R ra t r ls
      | .appF f a ls => harm hk cal x R ra t (.appF f a ls) trivial
      | .appA f a f' st1 ls => harm hk cal x R ra t (.appA f a f' st1 ls) trivial
      | .bin ty b => harm hk cal x R ra t (.bin ty b) trivial
      | .binT ty b ls => harm hk cal x R ra t (.binT ty b ls) trivial
      | .binB ty b ty' st1 ls => harm hk cal x R ra t (.binB ty b ty' st1 ls) trivial
      | .lett ty v b => harm hk cal x R ra t (.lett ty v b) trivial
      | .letT ty v b ls => harm hk cal x R ra t (.letT ty v b ls) trivial
      | .letV ty v b ty' st1 ls => harm hk cal x R ra t (.letV ty v b ty' st1 ls) trivial
      | .letB ty v b ty' v' st1 st2 ls => harm hk cal x R ra t (.letB ty v b ty' v' st1 st2 ls) trivial
      | .proj => harm hk cal x R ra t .proj trivial) .entry rfl
      ⟨rfl, hdf, hal, hargs, hacc, hstk, hdd⟩ hmem
  · exact Contract.Meets.of_large hdd _

/-- **`inst_lift_go` and `inst_lift_go_e` meet their contracts at every reservation `dd`** (strong induction on `dd`: both
walks call at `dd - 48`; at the same `dd` the edge walk leaves its variables to `inst_lift_go`), relative to the other tables'
keep lemmas and declaration words, `lift_loose` at every reservation, the makers at `mk`, and the compound arms' regions. -/
theorem instLiftGo_meets_all_of {k ke : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k)
    (hke : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e ke) {V : Tables2} {mk : Nat}
    (keep : TablesKeep2 V) (decl : ConLecheX86.F2.Prove.Walk.VDecl V)
    (loose : ∀ dd', (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC V mk dd').Meets (dd' + 16) (Kraken.Labels.label! "lift_loose"))
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (harm : ∀ dd, ArmRegions V mk dd) :
    ∀ dd, (instLiftGoC V mk dd).Meets dd (Kraken.Labels.label! "inst_lift_go") ∧
      (instLiftGoEC V mk dd).Meets dd (Kraken.Labels.label! "inst_lift_go_e") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih =>
    have cal : Callees V mk dd :=
      ⟨keep, decl, fun h48 => (ih (dd - 48) (by omega)).1, fun h48 => (ih (dd - 48) (by omega)).2, loose, app, lam, pi, bvar,
        lett, proj⟩
    have go := instLiftGo_meets_code hk cal (harm dd)
    exact ⟨go, E.instLiftGoE_meets_code hke cal go⟩

/-- **`inst_lift` meets `instLiftC V mk dd` at the reservation `dd + 16`, for every `dd`,** at every placement
`k` of the pinned text `inst_lift.s`, relative to the
other tables' keep lemmas and declaration words, `lift_loose` at every reservation, the makers at `mk`,
`walk_wrap`, and the compound arms' regions of `inst_lift_go`. -/
theorem inst_lift_meets_of {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_lift k) {V : Tables2} {mk : Nat}
    (keep : TablesKeep2 V) (decl : ConLecheX86.F2.Prove.Walk.VDecl V)
    (loose : ∀ dd', (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC V mk dd').Meets (dd' + 16) (Kraken.Labels.label! "lift_loose"))
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (hwrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (harm : ∀ dd, ArmRegions V mk dd) :
    ∀ dd, (instLiftC V mk dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift") := fun dd =>
  instLift_meets hk
    (instLiftGo_meets_all_of (ConLecheX86.F2.Prove.F5.InstLiftCode.go_infix hk)
      (ConLecheX86.F2.Prove.F5.InstLiftCode.go_e_infix hk) keep decl loose app lam pi bvar lett proj harm dd).1 hwrap

/-- **The compound arms' regions hold at every reservation**. -/
theorem arm_regions (V : Tables2) (mk dd : Nat) : ArmRegions V mk dd := by
  intro k hk cal x R ra t c hc
  match c, hc with
  | .appF f a ls, _ => exact r_appF hk V mk dd x R ra t cal f a ls
  | .appA f a f' st1 ls, _ => exact r_appA hk V mk dd x R ra t cal f a f' st1 ls
  | .bin ty b, _ => exact r_bin hk V mk dd x R ra t cal ty b
  | .binT ty b ls, _ => exact r_binT hk V mk dd x R ra t cal ty b ls
  | .binB ty b ty' st1 ls, _ => exact r_binB hk V mk dd x R ra t cal ty b ty' st1 ls
  | .lett ty v b, _ => exact r_lett hk V mk dd x R ra t cal ty v b
  | .letT ty v b ls, _ => exact r_letT hk V mk dd x R ra t cal ty v b ls
  | .letV ty v b ty' st1 ls, _ => exact r_letV hk V mk dd x R ra t cal ty v b ty' st1 ls
  | .letB ty v b ty' v' st1 st2 ls, _ => exact r_letB hk V mk dd x R ra t cal ty v b ty' v' st1 st2 ls
  | .proj, _ => exact r_proj hk V mk dd x R ra t cal
  | .entry, h => exact (h : False).elim
  | .bvar, h => exact (h : False).elim
  | .miss, h => exact (h : False).elim
  | .notapp, h => exact (h : False).elim
  | .out _ _, h => exact (h : False).elim

/-- **`inst_lift` meets `instLiftC V mk dd` at the reservation `dd + 16`, for every `dd`,** at every placement
`k` of the pinned text `inst_lift.s`, relative to the
other tables' keep lemmas and declaration words, `lift_loose` at every reservation, the makers at `mk` and
`walk_wrap`. -/
theorem inst_lift_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_lift k) {V : Tables2} {mk : Nat}
    (keep : TablesKeep2 V) (decl : ConLecheX86.F2.Prove.Walk.VDecl V)
    (loose : ∀ dd', (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC V mk dd').Meets (dd' + 16) (Kraken.Labels.label! "lift_loose"))
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (hwrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    ∀ dd, (instLiftC V mk dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift") :=
  inst_lift_meets_of hk keep decl loose app lam pi bvar lett proj hwrap (arm_regions V mk)

end ConLecheX86.F2.Prove.F5.InstLift.Go
