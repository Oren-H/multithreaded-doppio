module

public import X86WP.Rules.Int2
public meta import X86WP.Attr
public import X86WP.Attr

open Kraken.X64

@[expose] public section

namespace X86WP

namespace Flags

/-- The carry flag of `neg b` is set when `b` is not zero. -/
@[xnorm] theorem neg_cf {w : Width} (b : w.type) : (Flags.neg b).cf = (b != 0#_) := by
  simp only [Flags.neg, StatusFlags.from_result]; rfl

/-- The sign flag of `neg b`. -/
@[xnorm] theorem neg_sf {w : Width} (b : w.type) : (Flags.neg b).sf = (-b).msb := by
  simp only [Flags.neg, StatusFlags.from_result]

end Flags

namespace Cond

@[xnorm] theorem b_neg {w : Width} (b : w.type) : CondCode.interp .c (Flags.neg b) = (b != 0#_) := by
  simp only [CondCode.interp, Flags.neg_cf]

@[xnorm] theorem ae_neg {w : Width} (b : w.type) : CondCode.interp .nc (Flags.neg b) = !(b != 0#_) := by
  simp only [CondCode.interp, Flags.neg_cf]

end Cond

end X86WP
