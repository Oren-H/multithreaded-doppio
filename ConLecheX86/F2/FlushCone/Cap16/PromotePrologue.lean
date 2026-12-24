import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.MovedCall
import ConLecheX86.F2.Flush.PromoteWalkFrame
import ConLecheX86.FlushCone.Cap16.PromoteTopEntry
import X86WP.Loop.Tactic

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (StackCells StackFit)
open ConLecheX86.Prove.F7 (LimitCell)

namespace ConLecheX86.F2.Prove.Cap16.Top.Prologue

open ConLecheX86.Prove.Cap16 (PromoTopCell ZoneCells ScanCell)
open ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16
open ConLecheX86.F2.Flush.Promote

variable [XHost]

def withScr {V : Tables2} (x : PromoArgs2 V) : PromoArgs2 (movT V x.st x.sb (scrW x)) where
  st := x.st
  stc := x.stc
  img0 := x.img0
  img := x.img
  g0 := x.g0
  g := x.g
  P := x.P
  pl := x.pl
  sb := x.sb
  fe := x.fe
  e := x.e
  ss := x.ss
  lim := x.lim
  lo := x.lo
  vi := (x.vi, scrW x)
  lr := x.lr

theorem withScr_args {V : Tables2} {x : PromoArgs2 V} {t : MachineData} (h : (capPromoteC2 V).args x t) :
    (capPromoteC2 (movT V x.st x.sb (scrW x))).args (withScr x) t := by
  obtain ⟨ha, hb, hz, he, hc, h6, h7, h8, h9⟩ := h
  exact ⟨⟨ha.tables, ha.arena, ha.arena_ok, ha.payload, ha.top, ha.limit⟩,
    ⟨hb.imgs, hb.cut, hb.tiled, hb.tier, hb.top, hb.sb_lt, hb.sb_pos⟩,
    ⟨hz.zone, hz.below_scratch, hz.zone_cap, hz.zone_empty, hz.wf, hz.scan, hz.app⟩,
    ⟨he.rep, he.ovl_empty, he.live, he.tables_live, he.low_split, he.low_split_tab, he.thm_word, he.name_low,
      he.env_fits, he.env_word0, he.scan_at, he.tails_in, he.fire_at, he.fire, he.below_scan, he.below_scan_tab⟩,
    ⟨hc.imgok, hc.lit, hc.packed, ⟨hc.vok, Moved.Marks.start ..⟩, hc.rep⟩, h6, h7, h8, h9⟩

theorem outcome_of_scr {V : Tables2} {x : PromoArgs2 V} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : (capPromoteC2 (movT V x.st x.sb (scrW x))).Outcome 0 (withScr x) R ra t st) :
    (capPromoteC2 V).Outcome 0 x R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hm⟩, hk, hr⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, ?_⟩, hk, trivial⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono (sepConj_mono_left ?_) h) h) hm
    simp only [capPromoteC2, withScr]
    refine sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun e' => sepExists_elim fun st2 =>
      sepExists_elim fun rho => sepExists_elim fun sus => ?_
    obtain ⟨vi', su'⟩ := vi'
    refine pure_elim fun hφ => ?_
    obtain ⟨g0, g1, g2, g3, g4, g5, ⟨gv, -⟩, gac, grest⟩ := hφ
    refine entails_trans ?_ (sepExists_intro img')
    refine entails_trans ?_ (sepExists_intro vi')
    refine entails_trans ?_ (sepExists_intro e')
    refine entails_trans ?_ (sepExists_intro st2)
    refine entails_trans ?_ (sepExists_intro rho)
    refine entails_trans ?_ (sepExists_intro sus)
    exact pure_intro ⟨g0, g1, g2, g3, g4, g5, gv, gac, grest⟩
  · exact Or.inr ⟨he, hm⟩

/-! ## The routine -/

theorem capPromote_meets2 {V : Tables2} (hg : (goC V).Meets 0 (Kraken.Labels.label! "cap_promote_go"))
    (hk : (kidC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (hin : ∀ src sb old, FromGen (movT V src sb old)) : CapPromoteMeets2 V := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (d := 0) (by lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  refine (hin x.st x.sb (scrW x) (withScr x) ⟨_, SrcIs.movT hg hk x.st x.sb (scrW x), rfl, rfl⟩ R ra t t
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, withScr_args hargs, hacc, hal⟩ ?_).mono fun _ h => outcome_of_scr h
  rw [memRegion_zero, SepProp.emp_sepConj] at hmem
  exact hmem

theorem capPromote_meetsW {V : Tables2} (hg : (goC V).Meets 0 (Kraken.Labels.label! "cap_promote_go"))
    (hk : (kidC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (hin : ∀ src sb old, FromGen (movT V src sb old)) : CapPromoteMeetsW V :=
  (capPromote_meets2 hg hk hin).withWalk

end ConLecheX86.F2.Prove.Cap16.Top.Prologue
