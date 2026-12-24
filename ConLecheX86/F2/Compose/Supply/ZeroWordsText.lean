import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Prove.Walk.WkText
import ConLecheX86.F2.Prove.Walk.WkDeepText
import ConLecheX86.F2.Prove.Walk.WasText
import ConLecheX86.F2.Prove.Walk.WkBackText
import ConLecheX86.F2.Prove.Walk.SpineText
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Walk.BlockText
import ConLecheX86.F2.Prove.Walk.WalksBText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.ZeroWords

/-- The file begins with the routine. -/
theorem text_split : ConLecheX86.Text.Version37.fn.cap_zero_side = ConLecheX86.Prove.Cap16.ZeroSide.code ++
    ConLecheX86.Text.Version37.fn.cap_zero_side.drop ConLecheX86.Prove.Cap16.ZeroSide.code.length := by rfl

variable [XHost]

/-- **`cap_zero_words` meets its contract**, from the placement of its file. -/
theorem zero_words_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.cap_zero_side k) :
    ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words") := by
  rw [text_split] at hk
  exact ConLecheX86.Prove.Cap16.ZeroSide.zw_meets_code hk.append_left

/-- **The same on every host of the whole text.** -/
theorem zero_words {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] :
    ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words") :=
  let ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_cap_zero_side
  zero_words_meets h

theorem walk_keep_placed {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_walk_keep k :=
  let ⟨k, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_keep
  ⟨k, ConLecheX86.F2.Prove.Walk.wk_text ▸ h⟩

theorem walk_deep_placed {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WkDeepCode.code_walk_deep k :=
  let ⟨k, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_deep
  ⟨k, ConLecheX86.F2.Prove.Walk.wk_deep_text ▸ h⟩

theorem inst_rev_q_placed {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.SpineCode.code_inst_rev_q k :=
  let ⟨k, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_q
  ⟨k, ConLecheX86.F2.Prove.Walk.spine_text ▸ h⟩

theorem walk_was_placed {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WasCode.code_walk_was k :=
  let ⟨k, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_was
  ⟨k, ConLecheX86.F2.Prove.Walk.was_text ▸ h⟩

theorem walk_back_placed {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WkBackCode.code_wk_back k :=
  let ⟨k, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_back
  ⟨k, ConLecheX86.F2.Prove.Walk.walk_back_text ▸ h⟩

theorem n_clear_placed {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WnCode.code_inst_rev_n_clear k :=
  let ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  let ⟨_, _, k, _, _, hz⟩ := ConLecheX86.F2.Prove.Walk.wn_infix h
  ⟨k, hz⟩

theorem bw_clear_placed {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.Wn.Key.code_bw_clear k :=
  HostOf.placed (ro := ro) (ConLecheX86.F2.Prove.Walk.bw_infix.trans ConLecheX86.F2.Compose.Placed3.inf3_block_keep)

theorem abs_gn_placed {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.AbsGnCode.code_gn k :=
  HostOf.placed (ro := ro) (ConLecheX86.F2.Prove.Walk.gn_infix.trans ConLecheX86.F2.Compose.Placed3.inf3_block_keep)

theorem abs_gnh_placed {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.AbsGnHCode.code_gnh k :=
  HostOf.placed (ro := ro) (ConLecheX86.F2.Prove.Walk.gnh_infix.trans ConLecheX86.F2.Compose.Placed3.inf3_block_keep)

theorem walks_b_placed {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WalksBCode.code_walks_b k :=
  let ⟨k, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walks_b
  ⟨k, ConLecheX86.F2.Prove.Walk.walks_b_text ▸ h⟩

theorem walk_wrap_at {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro] : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") :=
  let ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn h

theorem zeroOK_of (ro : Program) [HostOf ConLecheX86.Text.Version37.code ro] : ZeroOK := ⟨zero_words (ro := ro), walk_keep_placed (ro := ro), walk_deep_placed (ro := ro), inst_rev_q_placed (ro := ro), walk_was_placed (ro := ro), walk_back_placed (ro := ro), n_clear_placed (ro := ro), bw_clear_placed (ro := ro), abs_gn_placed (ro := ro), abs_gnh_placed (ro := ro), walks_b_placed (ro := ro), walk_wrap_at (ro := ro)⟩

instance [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] : ZeroOK := zeroOK_of ConLecheX86.Text.Version37.rodata

end ConLecheX86.F2.Compose.Supply.ZeroWords
