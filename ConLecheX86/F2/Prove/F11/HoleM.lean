import ConLecheX86.F2.Prove.F11.HoleMEntry
import ConLecheX86.F2.Prove.F11.HoleMLoop
import ConLecheX86.F2.Prove.F11.HoleMRoot
import ConLecheX86.F2.Prove.F11.HoleMOut
import ConLecheX86.F2.Prove.F11.HoleMDone
import ConLecheX86.Prove.F11.HoleM

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.HoleM
open ConLecheX86.F2.Prove.Walk.Wn (NumSt Place IsPlace)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says)

open ConLecheX86.Prove.F11.Rfv (FvRO)
open ConLecheX86.Prove.F11.Rfv.HoleM (Recs Mine roplain_fvro fvro_open sat_open4)
open ConLecheX86.F2.Prove.F11.Replace

variable [XHost]

/-- The contract's cells with the records' copy held twice, the second copy opened. -/
theorem pre_open {V : Tables2} {x : RA V} {ctx : NestCtx} {prog : List NestHole} {N : Nat}
    (hF : x.F = .holeImg ctx prog N) (S B M : BitVec 64) (img : StoreImg2) (vi : V.Img) (ws : NumSt) :
    RCells S B M x img vi ws ⊢ ∃∗ mw : List (BitVec 64), ∃∗ cw : List (BitVec 64),
      ∃∗ nvs : List (BitVec 32), ∃∗ pvs : List (BitVec 32),
      ⌜Recs ctx N M mw cw nvs pvs⌝ ∗ (RCells S B M x img vi ws ∗ Mine M prog mw cw nvs pvs) := by
  have hro : ROPlain (FvRO M x.F) := by rw [hF]; exact roplain_fvro _ _ _ _
  have hd : FvRO M x.F ⊢ FvRO M x.F ∗ ∃∗ mw : List (BitVec 64), ∃∗ cw : List (BitVec 64),
      ∃∗ nvs : List (BitVec 32), ∃∗ pvs : List (BitVec 32),
      ⌜Recs ctx N M mw cw nvs pvs⌝ ∗ Mine M prog mw cw nvs pvs := by
    refine entails_trans (Lend.dup hro) (sepConj_mono_right ?_)
    rw [hF]; exact fvro_open M ctx prog N
  simp only [RCells]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hd))) ?_
  simp only [sepConj_sepExists]
  refine sepExists_elim fun mw => sepExists_elim fun cw => sepExists_elim fun nvs => sepExists_elim fun pvs => ?_
  simp only [sepConj_pure_left_comm]
  refine pure_elim fun hr => ?_
  exact Entails.sepExists_right mw (Entails.sepExists_right cw (Entails.sepExists_right nvs
    (Entails.sepExists_right pvs (Entails.pure_right hr (by xent)))))

/-! ## The theorem -/

/-- **`ib_nest_hole_img` meets `holeC`** on every host that holds the file's code, at every placement `k`, given
the cycle's callees (`hc`) and the cycle at every smaller reservation (`hb`); `hnoro`: the other tables' cells
hold no read-only cell. -/
theorem hole_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat)
    (hc : RfvCallees V dm) (hb : RBelow V dm dd) (hnoro : ∀ S vi, SepProp.NoRO (V.cells S vi)) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (holeC V dm dd) (RBack fvRun dd) dd (Kraken.Labels.label! "ib_nest_hole_img") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hd64 | hd64
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨ctx, prog, N, hF⟩ := hargs.2.2
    have he : EF V dm dd x t := ⟨hargs, hacc, hstk, hal, hd64⟩
    obtain ⟨mw, cw, nvs, pvs, hr, hm⟩ := sat_open4 (pre_open hF _ _ _ _ _ _) hmem
    exact (cuts V dd x R ra t ctx prog mw cw nvs pvs).runs_label (fun
      | .entry => r_entry hk V dm dd x R ra t ctx prog mw cw nvs pvs he
      | .loop lv => r_loop hk V dm dd x R ra t ctx prog N mw cw nvs pvs he hr lv
      | .root => r_root hk V dm dd hc x R ra t ctx prog N mw cw nvs pvs he hF hr
      | .frame m' => r_frame hk V dm dd hc x R ra t ctx prog N mw cw nvs pvs he hF hr m'
      | .ds m' hw dvs j ys ls => r_ds hk V dm dd hb x R ra t ctx prog N mw cw nvs pvs he hF m' hw dvs j ys ls
      | .dsdone m' hw dvs ys ls =>
          r_dsdone hk V dm dd hc hnoro x R ra t ctx prog N mw cw nvs pvs he hF m' hw dvs ys ls
      | .out o ls => r_out hk V dm dd x R ra t ctx prog N mw cw nvs pvs hF he o ls) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ hm
  · exact ConLecheX86.F2.Prove.Walk.Whole.MeetsW.of_large hd64 _

end ConLecheX86.F2.Prove.F11.Rfv.HoleM
