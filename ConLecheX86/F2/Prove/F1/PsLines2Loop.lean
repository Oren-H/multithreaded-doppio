import ConLecheX86.F2.Prove.F1.PsLines2Next
import ConLecheX86.F2.Prove.F1.PsLines2Gen
import ConLecheX86.F2.Prove.F1.PsLines2GenN
import ConLecheX86.F2.Prove.F1.PsLines2Step
import ConLecheX86.F2.Prove.F1.PsLines2Made
import ConLecheX86.F2.Prove.F1.PsLines2Wipe0
import ConLecheX86.F2.Prove.F1.PsLines2Wipe1
import ConLecheX86.F2.Prove.F1.PsLines2Wipe2
import ConLecheX86.F2.Prove.F1.PsLines2LamAll
import ConLecheX86.F2.Prove.F1.PsLines2PiAll
import ConLecheX86.F2.Prove.F1.PsLines2Nm
import ConLecheX86.F2.Prove.F1.PsLines2CstAll
import ConLecheX86.F2.Prove.F1.PsLines2App

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join win_sub adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

section
variable {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64}
  {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)}

/-- The general reader as a target from inside line `j`. -/
theorem gen_at (hj : j < x.ls.length) (post : MachineState → Prop) :
    GenH LG room dc x R ra t j p q ((cuts LG room dc x R ra t).Tgt post (10 * (x.ls.length - j) + 1008)) := fun g s hL hm =>
  Runs.done (Or.inr ⟨.gen j p q g, rfl, ⟨⟨hL.norm, hj⟩, hm⟩, by
    show 10 * (x.ls.length - j) + 1006 < 10 * (x.ls.length - j) + 1008; omega⟩)

/-- A give-up as an outcome of the call. -/
theorem give_at (C : Cuts (Cut V W)) (d n : Nat) :
    GiveH R t (C.Tgt ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome d x R ra t) n) := fun _ _ hg hm =>
  Runs.done (Or.inl (ps_end2 (s := t) rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hg hm))

/-- `ps_lines__made` as a target from inside line `j`. -/
theorem made_at (post : MachineState → Prop) :
    MadeH LG room dc x R ra t j p q ((cuts LG room dc x R ra t).Tgt post (10 * (x.ls.length - j) + 1008)) :=
  fun g e h p' q' s hC hM hb ha hP hcnt hm =>
  Runs.done (Or.inr ⟨.made j p q g e h p' q', rfl, ⟨⟨hC, hM, hb, ha, hP, hcnt⟩, hm⟩, by
    show 10 * (x.ls.length - j) + 1005 < 10 * (x.ls.length - j) + 1008; omega⟩)

end

/-- **The region of the cut `lam`.** -/
theorem r_lam {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.lam j p q g) := by
  intro s hpre m hm
  obtain ⟨hL, hj, hh, hcn⟩ := hpre
  exact lam_runs hk LG hLG room dc hV hmk x R ra t j p q g (gen_at hj _) (give_at _ _ _) (made_at _)
    (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hj hh hcn hm

/-- **The region of the cut `pi`.** -/
theorem r_pi {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.pi j p q g) := by
  intro s hpre m hm
  obtain ⟨hL, hj, hh, hcn⟩ := hpre
  exact pi_runs hk LG hLG room dc hV hmk x R ra t j p q g (gen_at hj _) (give_at _ _ _) (made_at _)
    (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hj hh hcn hm

/-- **The region of the cut `cst`**, at the table of level lists. -/
theorem r_cst {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dc (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVRC V).Meets dc (Kraken.Labels.label! "st_mk_const"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    (cuts lgList room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.cst j p q g) := by
  intro s hpre m hm
  obtain ⟨hL, hj, hh, hcn⟩ := hpre
  exact cst_runs hk room dc hD hll hmc x R ra t j p q (gen_at hj _) (give_at _ _ _) (made_at _)
    (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hj hh hcn hm

end ConLecheX86.F2.Prove.F1.PsLines2
