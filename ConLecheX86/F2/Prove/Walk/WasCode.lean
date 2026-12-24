import ConLecheX86.F2.Prove.Walk.CtxRunCode
import ConLecheX86.F2.Prove.Walk.ClFirstCode
import ConLecheX86.F2.Prove.Walk.WnWasCode
import ConLecheX86.F2.Prove.Walk.WnBWasCode
import ConLecheX86.F2.Prove.Walk.LrWasCode
import ConLecheX86.F2.Prove.Walk.LrBWasCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.WasCode

def code_walk_was : Program :=
  CtxRunCode.code_ctx_gn_run ++ (ClFirstCode.code_cl_first ++ (WnWasCode.code_inst_rev_was_n ++ (WnBWasCode.code_inst_rev_was_b ++ (LrWasCode.code_inst_lr_was ++ (LrBWasCode.code_inst_lr_was_b)))))

structure Placed [X86WP.XHost] (kctxRun kfirst kgoN kgoB klr klrB : Nat) : Prop where
  ctxRun : X86WP.XInfixAt CtxRunCode.code_ctx_gn_run kctxRun
  first : X86WP.XInfixAt ClFirstCode.code_cl_first kfirst
  goN : X86WP.XInfixAt WnWasCode.code_inst_rev_was_n kgoN
  goB : X86WP.XInfixAt WnBWasCode.code_inst_rev_was_b kgoB
  lr : X86WP.XInfixAt LrWasCode.code_inst_lr_was klr
  lrB : X86WP.XInfixAt LrBWasCode.code_inst_lr_was_b klrB

theorem placed [X86WP.XHost] {k : Nat} (hk : X86WP.XInfixAt code_walk_was k) : ∃ kctxRun kfirst kgoN kgoB klr klrB, Placed kctxRun kfirst kgoN kgoB klr klrB := by
  have h1 := hk.append_right
  have h2 := h1.append_right
  have h3 := h2.append_right
  have h4 := h3.append_right
  exact ⟨_, _, _, _, _, _, hk.append_left, h1.append_left, h2.append_left, h3.append_left, h4.append_left, h4.append_right⟩

end ConLecheX86.F2.Prove.Walk.WasCode
