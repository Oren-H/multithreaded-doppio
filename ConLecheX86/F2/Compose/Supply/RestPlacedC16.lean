import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3C16.Part1
import ConLecheX86.F2.Compose.Placed3C16.Part3
import ConLecheX86.F2.Compose.Placed3C16.Part4

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.RestPlacedC16

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]

include ro

theorem rest_IMc_placed {Q : Prop}
    (rest : ∀ {k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k →
      XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
      XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS →
      XInfixAt ConLecheX86.Text.Version37.fn.subst_const0 kS0 →
      XInfixAt ConLecheX86.Text.F2.fn.subst_const_all kSA →
      XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDCG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check kDCC → Q) : Q := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_div_mod_pin
  obtain ⟨_, hkG⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_nat_op_guard
  obtain ⟨_, hkS⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_nat_shape
  obtain ⟨_, hkS0⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_subst_const0
  obtain ⟨_, hkSA⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_subst_const_all
  obtain ⟨_, hkTG⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_pin_term_guard
  obtain ⟨_, hkDTG⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_dm_tp_guard
  obtain ⟨_, hkDCG⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_dm_cert_guard
  obtain ⟨_, hkDTC⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_dm_tp_check
  obtain ⟨_, hkDCC⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_dm_cert_check
  exact rest hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC

theorem rest_IMc_placed0 {Q : Prop}
    (rest : ∀ {k_zero k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_zero →
      XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k →
      XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
      XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS →
      XInfixAt ConLecheX86.Text.Version37.fn.subst_const0 kS0 →
      XInfixAt ConLecheX86.Text.F2.fn.subst_const_all kSA →
      XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDCG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check kDCC → Q) : Q := by
  obtain ⟨_, h_zero⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_st_mk_lzero
  exact rest_IMc_placed (ro := ro) (rest h_zero)

end ConLecheX86.F2.Compose.Supply.RestPlacedC16
