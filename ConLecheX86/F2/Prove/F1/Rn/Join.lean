import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F1.Rn.RnText
import ConLecheX86.F2.Prove.F1.RdLend
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.Rn
open ConLecheX86.F2.Prove.Twin (frParseCT)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (lineFcB)

namespace ConLecheX86.F2.Prove.F1.Rn

variable [XHost]

/-- The contract reads the entry state through registers that `rn_front` keeps. -/
theorem rnFrontCT_readsSame (V : Tables2) (W : RestView) (room : Room) : RnFront.ReadsSame (rnFrontCT V W room) := by
  constructor
  all_goals intro x t u
  · intro h
    obtain ⟨-, -, -, ⟨-, -, -, -, h14, h15⟩, -⟩ := h
    simp only [rnFrontCT, frParseCT, h14, h15]
  · intro h ha
    obtain ⟨-, hdi, hsi, -, -⟩ := h
    simp only [rnFrontCT, frParseCT, hdi, hsi] at ha ⊢
    exact ha
  · intro h ha
    obtain ⟨-, -, -, ⟨-, -, -, -, h14, h15⟩, -⟩ := h
    simp only [rnFrontCT, frParseCT, h14, h15] at ha ⊢
    exact ha
  · intro s h
    obtain ⟨-, -, -, ⟨-, -, -, -, h14, h15⟩, -⟩ := h
    simp only [rnFrontCT, h14, h15]
  · intro s _ _; trivial
  · intro a s h he
    obtain ⟨-, -, -, ⟨-, -, -, -, h14, h15⟩, -⟩ := h
    exact ⟨he.1, he.2.1.trans h14, he.2.2.1.trans h15, he.2.2.2.1, Kept.intro⟩

/-- The contract lends the input's bytes. -/
theorem rnFrontCT_lends (V : Tables2) (W : RestView) (room : Room) : RnFront.LendsInput (rnFrontCT V W room) := by
  rintro x t ⟨⟨hdi, hsi, hlt, -⟩, -⟩ ⟨⟨hrd, -⟩, -⟩
  refine ⟨x.B, ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗ ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗
    memRegion x.tb x.pb ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q ∗ TabCells t.regs.r14.toBitVec zeroTabs, ?_, ?_, ?_⟩
  · rw [hdi]; simp only [rnFrontCT, frParseCT, sepConj_assoc]
  · rw [hsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  · rw [hdi]; exact hrd

/-- The same with the line reader's own memory lent. -/
theorem withRd_readsSame {α : Type} {c : Contract α} (h : RnFront.ReadsSame c) : RnFront.ReadsSame (PsLines2.withRd c) := by
  constructor
  all_goals intro x t u
  · intro hs
    obtain ⟨-, -, -, ⟨-, -, -, -, h14, -⟩, -⟩ := id hs
    simp only [PsLines2.withRd, h.pre hs, h14]
  · intro hs ha; exact h.args hs ha
  · intro hs ha
    obtain ⟨-, -, -, ⟨-, -, -, -, h14, -⟩, -⟩ := id hs
    exact ⟨h.acc hs ha.1, by rw [h14]; exact ha.2⟩
  · intro s hs
    obtain ⟨-, -, -, ⟨-, -, -, -, h14, -⟩, -⟩ := id hs
    simp only [PsLines2.withRd, h.post hs, h14]
  · intro s hs hr; exact h.res hs hr
  · intro a s hs he; exact h.ends hs he

/-- The same with the line reader's own memory lent. -/
theorem withRd_lends {α : Type} {c : Contract α} (h : RnFront.LendsInput c) : RnFront.LendsInput (PsLines2.withRd c) := by
  intro x t ha hac
  obtain ⟨B, F, h1, h2, h3⟩ := h x t ha hac.1
  exact ⟨B, F ∗ PsLines2.RdMem t.regs.r14.toBitVec, by simp only [PsLines2.withRd, h1, sepConj_assoc], h2, h3⟩

/-- **The parse of the input, over the pinned text**: `rn_front` meets the contract of the renumbering parse. `dc` is the
room of the three functions that `rn_parse` calls; the line reader's own memory is lent (`fr_parse` alone uses it). -/
theorem rn_front_join (V : Tables2) (cap : Nat) (pre : Array DeclH) (room : Room) {dc : Nat} (hdc : dc + 40 < 2 ^ 64)
    (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hfr : (PsLines2.withRd (frParseCT V ((lineFcB cap).view pre) room)).Meets (dc + 32) (Kraken.Labels.label! "fr_parse"))
    (hpg : (pgReadCT V cap pre).Meets dc (Kraken.Labels.label! "pg_line"))
    (hrl : lineC.Meets dc (Kraken.Labels.label! "rn_line"))
    (hap : (pgApplyCT V cap pre room).Meets dc (Kraken.Labels.label! "pg_apply"))
    {kf kp : Nat} (hkf : XInfixAt ConLecheX86.Text.Version14.fn.rn_front kf)
    (hkp : XInfixAt ConLecheX86.Text.Version14.fn.rn_parse kp) :
    (PsLines2.withRd (rnFrontCT V ((lineFcB cap).view pre) room)).Meets (dc + 32) (Kraken.Labels.label! "rn_front") := by
  refine rn_front_meets (by omega) (withRd_readsSame (rnFrontCT_readsSame V _ room)) (withRd_lends (rnFrontCT_lends V _ room))
    (args' := (rnParseCT V ((lineFcB cap).view pre) room).args) ?_ (PsLines2.frParse_withRd_rnFront hfr)
    (PsLines2.meets_withRd (rn_parse_meets V cap pre hkp room hdc hV hpg hrl hap)) hkf
  intro x t ha h0 h16
  have hsi : t.regs.rsi.toBitVec = BitVec.ofNat 64 x.B.length := ha.1.2.1
  have hlt : x.B.length < 2 ^ 64 := ha.1.2.2.1
  rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h0 h16
  exact ⟨ha, h0, h16⟩

end ConLecheX86.F2.Prove.F1.Rn
