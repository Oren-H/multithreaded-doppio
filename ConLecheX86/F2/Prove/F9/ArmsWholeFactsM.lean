import ConLecheX86.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F9.ArmsWholeFacts
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc LpsAt u32At lpsWords)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG Outer)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.F9.Arms.Whole (LpsLW lps_word_lt u32At_lt)

namespace ConLecheX86.F2.Prove.F9.Arms.WholeM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

variable [XHost] {L2 : Lim2} (O : Outer L2)

/-- **`lps_rd`** at `LpsLW`, over the map (the access fact is `IfaceWholeM.AccW M`; the proof does not use it). -/
theorem lps_rd_W (M : LMap) (S B : BitVec 64) (d : DeclImg) (L : BitVec 64) (lps : List Handle)
    (h : LpsLW S B d L lps) (_ : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) (hD : DeclAcc S d) : RdOK L 4 := by
  obtain ⟨l, rfl, hA, hT⟩ := h
  have hl := lps_word_lt hA hT
  exact (RdOK.of_wr hD.2.2).sub (8 * l) 4 (by omega)

/-- **`lps_cnt`** at `LpsLW`, over the map: the count word is BLOCK word `l`'s low half. -/
theorem lps_cnt_W (M : LMap) (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (L : BitVec 64)
    (lps : List Handle) (R : SepProp) (h : LpsLW S B d L lps) :
    MemRd (Satisfies ((DeclCells S d ∗ F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ R)) L .W32
      (BitVec.ofNat 32 lps.length) := by
  obtain ⟨l, rfl, hA, hT⟩ := h
  have hl := lps_word_lt hA hT
  have hlen : lps.length < 2 ^ 32 := by rw [← hA.2.1]; exact u32At_lt _ _ _
  have hent : ((DeclCells S d ∗ F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ R) ⊢ (d.bb ↦₆₄* d.bw) ∗
      ((((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
        ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
        ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
        (d.db ↦₆₄* d.dw)) ∗ F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ R) := by
    have e : ((DeclCells S d ∗ F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ R) = ((d.bb ↦₆₄* d.bw) ∗
        ((((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
          ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
          ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
          (d.db ↦₆₄* d.dw)) ∗ F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ R)) := by
      simp only [DeclCells]; ac_rfl
    rw [e]; exact entails_refl _
  have hr := MemRd.of_words64_word (w := .W32) (j := l) (o := 0) hent (by decide) hl
  have ha : d.bb + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 0 = d.bb + BitVec.ofNat 64 (8 * l) := by
    simp
  have hv : ((d.bw.getD l 0#64 >>> (8 * 0)).setWidth Width.W32.bits) = BitVec.ofNat 32 lps.length := by
    apply BitVec.eq_of_toNat_eq
    have h2 := hA.2.1
    unfold u32At at h2
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h2
    rw [lo32_toNat, BitVec.toNat_ofNat, h2, Nat.mod_eq_of_lt hlen]
  rw [ha, hv] at hr
  exact hr

end ConLecheX86.F2.Prove.F9.Arms.WholeM
