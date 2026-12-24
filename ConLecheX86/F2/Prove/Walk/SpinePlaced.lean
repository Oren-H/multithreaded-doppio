import ConLecheX86.F2.Prove.Walk.SpineCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.SpineCode

structure Placed [X86WP.XHost] (kq kr kt ks : Nat) : Prop where
  q : X86WP.XInfixAt code_inst_rev_go_q kq
  r : X86WP.XInfixAt code_inst_rev_go_r kr
  t : X86WP.XInfixAt code_inst_lr_go_t kt
  s : X86WP.XInfixAt code_inst_lr_go_s ks

theorem placed [X86WP.XHost] {k : Nat} (hk : X86WP.XInfixAt code_inst_rev_q k) : ∃ kq kr kt ks, Placed kq kr kt ks := by
  have h3 := hk.append_left
  have h2 := h3.append_left
  exact ⟨_, _, _, _, h2.append_left, h2.append_right, h3.append_right, hk.append_right⟩

end ConLecheX86.F2.Prove.Walk.SpineCode
