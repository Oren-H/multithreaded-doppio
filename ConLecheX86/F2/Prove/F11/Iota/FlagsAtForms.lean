import ConLecheX86.Prove.F11.Iota.LeavesC
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.FlagsAtForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLeche (IndFlags)

namespace ConLecheX86.F2.Prove.F11.Iota.FlagsAt.Forms
open_if_ns ConLecheX86.Prove.F11.Iota.FlagsAt.Forms
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.FlagsAt

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Drv.BlockFlagsCheck (ro_take3 ro_give3 InRO.rd)

/-! ## Two general rules of the rule layer's shape -/

section Conseq

variable {α : Type} {d : Nat} {entry : Int64}

end Conseq

/-! ## The answer's bits -/

variable [XHost]

/-! ## 1. `flagsAtC`: the plain form with the whole answer -/

theorem flags_at_g_meets_of_core (T : TierI) (nd : Nat)
    (hcore : flagsAtCoreC.Meets 0 (Kraken.Labels.label! "ib_flags_at")) :
    (ConLecheX86.F2.Prove.F11.G2.flagsAtG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0 (Kraken.Labels.label! "ib_flags_at") := by
  refine Contract.Meets.refine hcore ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨_h14, _h15, ⟨hdi, hsi, ⟨hdr, mw, cw, hih, him, hic, hview⟩, hlt⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨_hka, hroacc, _harea⟩ := hacc
  refine ⟨⟨y.a.p, y.a.pa, y.a.i, hdr, mw, cw⟩,
    KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ ROCells y.a.R ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat),
    ?_, ⟨hdi, ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.setWidth32_toNat hsi hlt, hview⟩,
    ⟨InRO.rd hroacc hih, InRO.rd hroacc him, InRO.rd hroacc hic⟩, ?_,
    fun _ _ => trivial, fun _ _ h => h.elim⟩
  ·
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.fl_take hih him hic)))) ?_
    show _ ⊢ flCells y.a.pa hdr mw cw ∗ _
    xent
  ·
    intro s
    refine ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.pure_left2 fun hres => ?_
    refine Entails.sepExists_right ((y.a.p.flagsAt y.a.i).hasEta, y.a.p.boundedProp)
      (Entails.sepExists_right y.σ (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨rfl, ⟨?_, ?_⟩, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    · show s.regs.rax.toBitVec.getLsbD 12 = _
      rw [hres.1]; exact ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.cifBits_bit12 _
    · show s.regs.rdx.toBitVec.getLsbD 1 = _
      rw [hres.2]; exact ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.nrBits_bit1 _
    · refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.fl_give hih him hic))))
      xent

theorem flags_proj_g_meets_of_core (T : TierI) (nd : Nat)
    (hcore : flagsAtCoreC.Meets 0 (Kraken.Labels.label! "ib_flags_at")) :
    (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0 (Kraken.Labels.label! "ib_flags_at") := by
  refine Contract.Meets.refine hcore ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨_h14, _h15, ⟨hdi, hsi, ⟨hdr, mw, cw, hih, him, hic, hview⟩, hlt⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨_hka, hroacc, _harea⟩ := hacc
  refine ⟨⟨y.a.p, y.a.pa, y.a.i, hdr, mw, cw⟩,
    KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ ROCells y.a.R ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat),
    ?_, ⟨hdi, ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.setWidth32_toNat hsi hlt, hview⟩,
    ⟨InRO.rd hroacc hih, InRO.rd hroacc him, InRO.rd hroacc hic⟩, ?_,
    fun _ _ => trivial, fun _ _ h => h.elim⟩
  · refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.fl_take hih him hic)))) ?_
    show _ ⊢ flCells y.a.pa hdr mw cw ∗ _
    xent
  · intro s
    refine ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.pure_left2 fun hres => ?_
    refine Entails.sepExists_right (y.a.p.flagsAt y.a.i).hasProjections
      (Entails.sepExists_right y.σ (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨rfl, ?_, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    · show s.regs.rax.toBitVec.getLsbD 11 = _
      rw [hres.1]; exact ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.cifBits_bit11 _
    · refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.fl_give hih him hic))))
      xent

end ConLecheX86.F2.Prove.F11.Iota.FlagsAt.Forms
