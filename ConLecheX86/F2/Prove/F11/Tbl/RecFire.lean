import ConLecheX86.F2.Prove.F11.Tbl.RecFireEntry
import ConLecheX86.F2.Prove.F11.Tbl.RecFireDone
import ConLecheX86.F2.Prove.F11.Tbl.RecFireLev
import ConLecheX86.F2.Prove.F11.Tbl.RecFirePin
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Tbl.CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl ConLecheX86.Prove.F11.Tbl.RecFire

open ConLecheX86.F2.Prove.F11.Tbl.RecFireCode (code)

variable [XHost] (T : TierI)

/-- **`ib_rec_fire` meets its contract** at every placement `k` of the file's code, whenever its five callees meet
theirs. -/
theorem rf_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hstrip : (stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : (spineFillG T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hdv : (dropVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars")) :
    (recFireC T nd).Meets 0 (Kraken.Labels.label! "ib_rec_fire") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk nd hstrip hsl halloc x R ra t
      | .plain g => r_plain T hk nd x R ra t g
      | .lev g => r_lev T hk nd x R ra t g
      | .levpad g => r_levpad T hk nd halloc hsf x R ra t g
      | .pin g => r_pin T hk nd hdv x R ra t g
      | .pinpad g => r_pinpad T hk nd x R ra t g
      | .done g => r_done T hk nd x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩
    (by
      rw [memRegion_zero, emp_sepConj] at hmem
      have hmem' : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells T.V x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗ ROCells x.a.R ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := hmem
      show t.dmem ⊨ ROCells x.a.R ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ KCells T.V x.S x.B x.x ∗
        KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R
      xsep hmem')

/-- **`ib_rec_fire` meets its contract.** The code the reader reads from the
pinned text of `ib_rec_fire`, placed anywhere in any host program, meets
`recFireC T nd` (M4b's `recFire p rc`) whenever `ib_strip_pis_body`, `spine_len`, `ib_alloc`, `spine_fill` and
`ib_drop_vars` meet theirs. -/
theorem ib_rec_fire_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_rec_fire k) (nd : Nat)
    (hstrip : (stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : (spineFillG T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hdv : (dropVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars")) :
    (recFireC T nd).Meets 0 (Kraken.Labels.label! "ib_rec_fire") :=
  rf_meets_code T (F2.Prove.F11.Tbl.RecFireCode.code_eq_text ▸ hk) nd hstrip hsl halloc hsf hdv

end ConLecheX86.F2.Prove.F11.Tbl.RecFire
