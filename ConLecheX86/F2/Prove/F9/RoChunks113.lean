import ConLecheX86.Isa.RoImage
import ConLecheX86.Isa.DirImageLit169
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.Prove.F1.PfNat
import ConLecheX86.Prove.F1.PsView
import ConLecheX86.Prove.F1.PgTables
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.Desc
import ConLecheX86.Prove.F9.RoChunks113

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open ConLecheX86.Prove.F9.RoChunks (litOf litDir litBytes dirImage_lit runBytes_lits peel shuffle_2
  shuffle_3 shuffle_4)

namespace ConLecheX86.F2.Prove.F9.RoChunks

/-! ## The real `.rodata`: where its groups stand -/

theorem shuffle_groupsT (c p n k d b h r t1 t2 t3 t4 t5 m cl tl : SepProp) :
    c ∗ p ∗ n ∗ k ∗ d ∗ b ∗ h ∗ r ∗ t1 ∗ t2 ∗ t3 ∗ t4 ∗ t5 ∗ m ∗ cl ∗ tl =
      n ∗ ((k ∗ d ∗ b ∗ h ∗ r) ∗ ((t1 ∗ t2 ∗ t3 ∗ t4 ∗ t5) ∗ (cl ∗ (c ∗ (p ∗ (m ∗ tl)))))) := by
  ac_rfl

/-! ## What the runs hold: one literal list per run, its bytes compared with the chunk's -/

section
variable [XHost] {code : Program} {k0 k1 : Nat}

open ConLecheX86.Prove.F1

theorem descAddr_1 : ConLecheX86.Prove.F1.Desc.descAddr 1 = (Kraken.Labels.label! "pi_desc__tab_type").toBitVec := rfl
theorem descAddr_2 : ConLecheX86.Prove.F1.Desc.descAddr 2 = (Kraken.Labels.label! "pi_desc__tab_ctor").toBitVec := rfl
theorem descAddr_3 : ConLecheX86.Prove.F1.Desc.descAddr 3 = (Kraken.Labels.label! "pi_desc__tab_rec").toBitVec := rfl
theorem descAddr_4 : ConLecheX86.Prove.F1.Desc.descAddr 4 = (Kraken.Labels.label! "pi_desc__tab_rule").toBitVec := rfl
theorem descAddr_5 : ConLecheX86.Prove.F1.Desc.descAddr 5 = (Kraken.Labels.label! "pi_desc__tab_ind").toBitVec := rfl

end

end ConLecheX86.F2.Prove.F9.RoChunks
