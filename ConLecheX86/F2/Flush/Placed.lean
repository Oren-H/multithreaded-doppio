import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base

open Kraken.X64

namespace ConLecheX86.F2.Flush.Placed

open ConLecheX86.Compose.Placed3

theorem inf_cap_flush : ConLecheX86.Text.Version26.fn.cap_flush <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_cap_bvar_sweep : ConLecheX86.Text.F2.fn.cap_bvar_sweep <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.cap_bvar_sweep]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_cap_rehash : ConLecheX86.Text.Version26.fn.cap_rehash <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_cap_promote : ConLecheX86.Text.Version26.fn.cap_promote <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf_cap_zero_side : ConLecheX86.Text.Version26.fn.cap_zero_side <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_cap_tiers : ConLecheX86.Text.Version26.fn.cap_tiers <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.walk_wrap]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

end ConLecheX86.F2.Flush.Placed
