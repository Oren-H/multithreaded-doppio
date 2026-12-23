import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.F2.Prove.F10.FrMainC
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Model.Layout
import ConLecheX86.Hand.Own.PinConst

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs bytesOf textImage)
open ConLecheX86.Prove.F10.FrMain (preA preLenA)
open ConLecheX86.F2.Prove.F10.FrMain (Args)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.F2.Prove.F1.PgView (lineF)
open ConLecheX86.Prove.F1.PgView (LRo_plain)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Model.Layout (S_TAIL_BASE S_IN S_IN_LEN W_TAIL C_PBUF)
open ConLecheX86.Prove.F9.ClCheck (Wof RO3 zb_region zbytes)
open ConLecheX86.Prove.F9.ClCheck.Fix (bytesOf_length dup_keep ro_chunk_keep ro3_chunk_keep roPlain_descImg)

namespace ConLecheX86.F2.Prove.F9.ClCheck.Fix

variable [XHost]

/-! ## The two halves of `Fixed` -/

/-- The read-only chunks of the uncapped `Fixed` that are images of `.rodata` runs. -/
def RoFix0 (preB : List (BitVec 8)) : SepProp :=
  (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ lineF.ro ∗
    (preA ↦ᵣ preB) ∗ (preLenA ↦₆₄ᵣ BitVec.ofNat 64 preB.length)

/-- The read-only chunks of the capped `Fixed`: those of `RoFix0` and the pin data's length word at
`pn_data__len`. -/
def RoFix (preB : List (BitVec 8)) : SepProp :=
  (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ lineF.ro ∗
    (preA ↦ᵣ preB) ∗ (preLenA ↦₆₄ᵣ BitVec.ofNat 64 preB.length) ∗
    (ConLecheX86.Hand.Own.PinConst.pnLenA ↦₆₄ᵣ BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen)

/-- **`RoFix` out of an image that gives `RoFix0` and the length word, each kept.** -/
theorem roFix_of_keep {code ro : Program} {k0 k1 : Nat} (preB : List (BitVec 8))
    (h0 : textImage code ro k0 k1 ⊢ RoFix0 preB ∗ textImage code ro k0 k1)
    (hl : textImage code ro k0 k1 ⊢
      (ConLecheX86.Hand.Own.PinConst.pnLenA ↦₆₄ᵣ BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen) ∗
        textImage code ro k0 k1) :
    textImage code ro k0 k1 ⊢ RoFix preB ∗ textImage code ro k0 k1 := by
  refine entails_trans h0 (entails_trans (sepConj_mono_right hl) ?_)
  simp only [RoFix0, RoFix]
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

/-- **`RoFix0` from ONE image equality per `.rodata` run, with the image kept**. -/
theorem roFix_keep {code ro : Program} {k0 k1 : Nat} (preB : List (BitVec 8))
    (Xn Xt Xc Xd Xp Xw : SepProp)
    (hn : textImage code ro k0 k1 =
      (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ Xn)
    (ht : textImage code ro k0 k1 = ConLecheX86.Prove.F1.PgTables.TabImg ∗ Xt)
    (hc : textImage code ro k0 k1 =
      (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ Xc)
    (hd : textImage code ro k0 k1 = ConLecheX86.Prove.F1.Desc.DescImg ∗ Xd)
    (hp : textImage code ro k0 k1 = (preA ↦ᵣ preB) ∗ Xp)
    (hw : textImage code ro k0 k1 = (preLenA ↦₆₄ᵣ BitVec.ofNat 64 preB.length) ∗ Xw) :
    textImage code ro k0 k1 ⊢ RoFix0 preB ∗ textImage code ro k0 k1 := by
  have h1 := ro_chunk_keep _ Xn (ROPlain.pointsToBytesRO _ _) hn
  have h2 := ro_chunk_keep _ Xt ConLecheX86.Prove.F1.PgTables.TabImg_plain ht
  have h3 := ro_chunk_keep _ Xc (ROPlain.pointsToBytesRO _ _) hc
  have h4 := ro_chunk_keep _ Xd roPlain_descImg hd
  have h5 := ro_chunk_keep _ Xp (ROPlain.pointsToBytesRO _ _) hp
  have h6 := ro_chunk_keep _ Xw (ROPlain.pointsTo64RO _ _) hw
  refine entails_trans h1 (entails_trans (sepConj_mono_right h2) ?_)
  refine entails_trans (sepConj_mono_right (sepConj_mono_right h3)) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right h4))) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right h5)))) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right h6))))) ?_
  simp only [RoFix0, ConLecheX86.F2.Prove.F1.PgView.lineF_ro, ConLecheX86.Prove.F1.PgView.LRo_def]
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

/-! ## The conjunct -/

end ConLecheX86.F2.Prove.F9.ClCheck.Fix
