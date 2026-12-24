import ConLecheX86.F2.Prove.F11.RfvText
import ConLecheX86.F2.Prove.F11.RfvTop
import ConLecheX86.F2.Prove.F11.RfvGo
import ConLecheX86.F2.Prove.F11.FvAtM
import ConLecheX86.F2.Prove.F11.HoleM
import ConLecheX86.F2.Prove.F11.RfvBRow
import ConLecheX86.F2.Prove.Walk.TwoWaysAt
import ConLecheX86.Compose.Bridge.RefineRes

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Rfv.Row

open ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv
open ConLecheX86.F2.Prove.Walk (TwoSt TwoOK TwoWalk TwoCells TwoAcc OldCells twoCells_mark testP test_infix two_ways)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW meets_again)
open ConLecheX86.F2.Prove.Walk.Wn (NumCells)
open ConLecheX86.F2.Prove.F11.Rfv.TopM (Later DoorB)

variable [XHost]

/-- **The cycle of `ib_replace_fvars`** (`ib_replace_fvars_go`, `ib_fv_map_at`, `ib_nest_hole_img`) at every
reservation `dd`. -/
theorem ib_nest_hole_img_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_fvars k)
    (V : Tables2) (dm : Nat) (hc : RfvCallees V dm) (dd : Nat) :
    MeetsW (goC V dm dd) (RBack goRun dd) dd (Kraken.Labels.label! "ib_replace_fvars_go") ∧
      MeetsW (fvAtC V dm dd) (RBack fvRun dd) dd (Kraken.Labels.label! "ib_fv_map_at") ∧
      MeetsW (holeC V dm dd) (RBack fvRun dd) dd (Kraken.Labels.label! "ib_nest_hole_img") := by
  rw [← ConLecheX86.F2.Prove.F11.RfvCode.code_eq_text] at hk
  exact ConLecheX86.F2.Prove.F11.Rfv.TopM.rfv_induct (fun dd hb =>
    have hh := ConLecheX86.F2.Prove.F11.Rfv.HoleM.hole_meets_code hk V dm dd hc hb V.noro
    ⟨ConLecheX86.F2.Prove.F11.Rfv.GoM.go_meets_code hk V dm dd hc hb, ConLecheX86.F2.Prove.F11.Rfv.FvAtM.fv_map_at_meets_code hk V dm dd hc hh, hh⟩) dd

theorem old_meets {V : Tables2} {dm dd : Nat} {e : Int64} (h : (ConLecheX86.F2.Prove.F11.RfvB.rfvTopC V dm dd).Meets (dd + 32) e) : (rfvTopC V dm dd).Meets (dd + 32) e := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h ?_
  intro x t _ _ hargs hacc _
  obtain ⟨hok, hvok, hfok, hsi, hdec, hno, hlim, hfam, h64, h80⟩ := hargs
  obtain ⟨hsa, hva, -, h532, h928, hwb⟩ := hacc
  refine ⟨⟨x.st, x.img, x.vi, x.F, x.nst.ws, x.nst.wb, x.nst.gen, x.lim⟩, NumCells t.noMem.regs.r14.toBitVec x.nst.n ∗ memRegion (t.noMem.regs.r14.toBitVec + 3920#64) 8, ?_,
    ⟨hok, hvok, hfok, hsi, hdec, hno.len, hno.fit, hno.stamps, hlim, hfam, by lia⟩, ⟨hsa, hva, RdOK.of_wr (hsa.state.sub 56 8 (by decide)), h532, h928, hwb⟩, fun s _ => ?_, fun _ h => h, fun _ _ h => h⟩
  · refine Entails.of_eq ?_
    simp only [rfvTopC, ConLecheX86.F2.Prove.F11.RfvB.rfvTopC, ConLecheX86.Prove.F11.WalkCells, TwoWalk, TwoCells, OldCells]
    ac_rfl
  · simp only [rfvTopC, ConLecheX86.F2.Prove.F11.RfvB.rfvTopC, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hP
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right ⟨x.nst.n, gen', x.nst.wb, ws'⟩
      (Entails.pure_right ⟨h1, h2, h3, h4, h5, ⟨hno.num, h6, hno.fit, h7⟩, rfl⟩ (Entails.of_eq ?_)))))
    simp only [ConLecheX86.Prove.F11.WalkCells, TwoWalk, TwoCells, OldCells]
    ac_rfl

theorem door_meets {V : Tables2} {dm dd : Nat} {e : Int64} (hA : MeetsW (rfvTopC V dm dd) (DoorB V dm dd) (dd + 32) e)
    (hB : (rfvTopC V dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars_b")) : (rfvTopC V dm dd).Meets (dd + 32) e := by
  refine meets_again hA hB (fun x y t t' s hup hsp hsv _ _ => ?_) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun x y t t' a s _ hsv he => ?_)
  · obtain ⟨hF, hlim, hwb, hgr, hrun, hdi, hsi⟩ := hup
    obtain ⟨-, -, -, -, h14, h15⟩ := hsv
    simp only [rfvTopC, MachineData.noMem]
    rw [hdi, hsi, h14, h15, hF, hlim]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun c' => pure_elim fun hP => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP
    exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right c'
      (Entails.pure_right ⟨hrun.symm.trans h1, h2, h3, h4, hgr.trans h5, h6, h7.trans hwb⟩ (entails_refl _)))))
  · exact ConLecheX86.Prove.Exit.GiveUpAt.trans he hsv.2.2.2.2.1 hsv.2.2.2.2.2 Kept.intro

theorem ib_replace_fvars_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_fvars k)
    (V : Tables2) (dm : Nat) (hc : RfvCallees V dm) (dd : Nat) (hB : (ConLecheX86.F2.Prove.F11.RfvB.rfvTopC V dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars_b")) :
    (rfvTopC V dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars") := by
  have hgo := (ib_nest_hole_img_meets hk V dm hc (dd - 32)).1
  rw [← ConLecheX86.F2.Prove.F11.RfvCode.code_eq_text] at hk
  refine two_ways (test_infix rfl hk) ⟨fun _ _ _ => rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ (fun x t _ => ?_) (fun x t _ h => ?_)
    (door_meets (ConLecheX86.F2.Prove.F11.Rfv.TopM.rfv_top_meets_code hk V dm dd hc hgo) (old_meets hB)) (old_meets hB)
  · obtain ⟨F, hF⟩ := twoCells_mark t.regs.r14.toBitVec x.nst
    refine ⟨x.nst.n.wk.mark, StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ F ∗
      ConLecheX86.Prove.F11.Rfv.FvRO t.regs.rdi.toBitVec x.F, Entails.of_eq ?_⟩
    simp only [rfvTopC, TwoWalk]
    rw [hF]
    ac_rfl
  · exact RdOK.of_wr (h.1.state.sub 96 8 (by decide))

end ConLecheX86.F2.Prove.F11.Rfv.Row
