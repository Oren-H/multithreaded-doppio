import ConLecheX86.F2.Prove.F9.ArenaUnitsC
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.PureWRetopAt
import ConLecheX86.F2.Prove.F9.ClCheckCapLiveRetopAt
import ConLecheX86.F2.Compose.Supply.PartOuterRetopAt
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.VOutSmAt
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR topW RecLiveW fvW)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (cellsAt nb)
open ConLecheX86.F2.Flush.Tiers (Args reads inWords outWords scrBase scrMark)
open ConLecheX86.Compose.OuterCap (CapG capCells smallBit_small)
open ConLecheX86.F2.Compose.OuterCap (CapPureM CapTie capOuterM theOuterCM theOuterCM_cells)
open ConLecheX86.F2.Compose.Supply.PartOuterRetopAt (OuterRetopAt)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

section
variable [XHost] {L2 : Lim2} {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
  {preB : ByteArray} {ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState}

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

theorem v_outSmAt (F11 Front : Outer L2) (M : LMap) (Ln : Nat)
    (hLn : Ln < ConLecheX86.Model.Layout.W_END) (hAW : M.arenaWords ≤ ConLecheX86.Model.Layout.C_ARENA_WORDS)
    (hle : M.arenaLimit ≤ M.arenaWords) (hend : M.arena + 4 * M.arenaWords ≤ M.endB) (hcap : cap = M.arenaLimit)
    (hinis : ∀ n st, (ini n st).store = st)
    (hPR : PureRetopAt M L2 rd room cap preB ini) (hOR : OuterRetopAt M rd room cap preB ini F11 Front)
    (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front M Ln))
    (hfr : ∃ b pb rs, (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB ini).front b pb = .ok (σ, rs))
    (hpads : ConLecheX86.Model.Store.FrontPads2 σ.rs.store g.w.img.us)
    (hres : (twCM F11 Front M Ln σ g).small = 0 ∨
      scrBase (twCM F11 Front M Ln σ g).P ≤ (twCM F11 Front M Ln σ g).A) :
    ((reads S (twCM F11 Front M Ln σ g) ∗ cellsAt S (outWords (twCM F11 Front M Ln σ g))) ∗
        VTCM F11 Front M Ln M S B σ g) ∗ topRoomZ M B g.w.img.us g.w.img.top g.o.2.small ⊢
      ∃∗ g', ⌜GtRSmAt M L2 rd room cap preB ini F11 Front Ln S B σ g g'⌝ ∗
        F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front M Ln) M S B (retopSt M.arenaWords σ) g' := by
  rw [vt_split]
  simp only [topRoomZ]
  rw [sepConj_sepExists]
  refine sepExists_elim (fun wt => ?_)
  refine entails_trans (Entails.of_eq
    (Q := ⌜F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Ln) M S B σ g⌝ ∗
      (⌜CapPureM M Ln σ g.o.2⌝ ∗ (⌜wt.length = M.arenaWords - M.arenaLimit ∧ (g.o.2.small ≠ 0#64 → (g.w.img.us ++ wt).getD g.w.img.top 0 = 0 ∧ (g.w.img.us ++ wt).getD (g.w.img.top + 1) 0 = 0)⌝ ∗
        ((reads S (twCM F11 Front M Ln σ g) ∗ cellsAt S (outWords (twCM F11 Front M Ln σ g))) ∗
          (((X86WP.Heap.pointsToWords32 B g.w.img.us) ∗ (X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * M.arenaLimit)) wt)) ∗
            ((F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B σ g.o.1 ∗
              restT F11 Front M Ln S B g))))))
    (by ac_rfl)) ?_
  refine pure_elim (fun hW => pure_elim (fun hC => pure_elim (fun hwz => ?_)))
  obtain ⟨hwt, hz0⟩ := hwz
  obtain ⟨b0, pb0, rs0, hf0⟩ := hfr
  have hsm : g.o.2.small = 1#64 := hC.2.1.trans (smallBit_small hLn)
  have hA : g.o.2.arenaEnd.toNat = M.arenaWords := F2.Compose.OuterCap.CapTie.arenaEnd_toNat hC.2 hAW
  have hso := hW.1.1
  have hcapσ : σ.core.store.cap = M.arenaLimit := (front_capAt hinis hf0).trans hcap
  have hlen : g.w.img.us.length = M.arenaLimit := hso.arena.len.trans hcapσ
  have hok : tierOkSm M.arenaWords σ := by
    have e0 : (twCM F11 Front M Ln σ g).small = g.o.2.small.toNat := rfl
    have e1 : (twCM F11 Front M Ln σ g).P = σ.core.store.top := hso.top
    have e2 : (twCM F11 Front M Ln σ g).A = M.arenaWords := hA
    rcases hres with h0 | h1
    · exfalso
      rw [e0, hsm] at h0
      exact absurd h0 (by decide)
    · rw [e1, e2] at h1
      exact h1
  have hR : RetopHypAt M L2 rd room cap preB ini σ g.w wt := ⟨⟨b0, pb0, rs0, hf0⟩, hW.1, hok, hcapσ, hwt, hAW, hle, hW.2.2.2.2.1, hpads,
    (hz0 (by rw [hsm]; decide)).1, (hz0 (by rw [hsm]; decide)).2⟩
  obtain ⟨ws', hws⟩ : ∃ l : List (BitVec 32), l = g.w.img.us ++ wt := ⟨_, rfl⟩
  obtain ⟨t', ht⟩ : ∃ n : Nat, n = scrBase g.w.img.top := ⟨_, rfl⟩
  obtain ⟨ptF2, hpt⟩ : ∃ v : BitVec 64, v = nb g.w.img.top := ⟨_, rfl⟩
  obtain ⟨pl, hpl⟩ : ∃ v : BitVec 64, v = nb (scrBase g.w.img.top) := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ v : BitVec 64, v = nb (scrBase g.w.img.top) := ⟨_, rfl⟩
  obtain ⟨sm, hsm'⟩ : ∃ v : BitVec 64, v = nb (scrMark g.w.img.top M.arenaWords) := ⟨_, rfl⟩
  have hW' := pureW_retopAt (ptF2 := ptF2) (pl := pl) (sb := sb) (sm := sm) hPR hR hW hend hws ht
  have hC' : CapPureM M Ln (retopSt M.arenaWords σ) (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm).o.2 := by
    refine ⟨⟨?_, ?_⟩, (movedGV_tie hsm).2 hC.2⟩
    · exact Nat.le_of_eq (by rw [retopSt_cap, movedGV_arenaEnd, hA])
    · rw [movedGV_arenaEnd]
      exact hC.1.2
  have hG : GtRSmAt M L2 rd room cap preB ini F11 Front Ln S B σ g (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm) :=
    ⟨wt, by subst hws ht hpt hpl hsb hsm'; rfl, hR, hC.2⟩
  refine entails_trans ?_ (sepExists_intro (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm))
  refine Entails.pure_right hG ?_
  rw [v_tierCM, vt_split]
  refine pure2_rightAt hW' hC' ?_
  have hsplit : (X86WP.Heap.pointsToWords32 B ws') =
      ((X86WP.Heap.pointsToWords32 B g.w.img.us) ∗ (X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * M.arenaLimit)) wt)) := by
    rw [hws, ← hlen]
    exact X86WP.Heap.WordList.words32_append B g.w.img.us wt
  rw [out_eq F11 Front M Ln σ (retopSt M.arenaWords σ) g ws' t' ptF2 pl sb sm hsm hA ht hpt hpl hsb hsm',
    reads_movedGV S (retopSt M.arenaWords σ) σ, movedGV_ws, hsplit, movedGV_o1, restT_movedGV]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (hOR S B σ g.o.1 rs0 ⟨b0, pb0, hf0⟩
    (by first | exact hso.wf2 | exact hso.wf))))

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
