import ConLecheX86.Prove.View.InitKeptOK
import ConLecheX86.M2.Flush

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.View

/-- The X-map's shape after the zero step, from its shape before it. -/
theorem XOK.zeroed {t0 t : XImg} (h0 : XOK t0) (hmb : t.mbase = t0.mbase) (hlg : t.lg = t0.lg)
    (hlim : t.limit = t0.limit) (hcount : t.count = 0) (hsl : t.slots.length = t0.slots.length)
    (hz : ∀ i, t.slots.getD i 0#64 = 0#64) (hrb : t.rbase = t0.rbase) (htop : t.top = 1)
    (hrl : t.recs.length = t0.recs.length) (hrlim : t.rlim = t0.rlim) (hsh : t.ord = t0.ord := by rfl) :
    XOK t where
  lg_pos := hlg ▸ h0.lg_pos
  lg_le := hlg ▸ h0.lg_le
  len := by rw [hsl, h0.len]; show 2 ^ t0.lg = 2 ^ t.lg; rw [hlg]
  count := by rw [hcount, occ_of_zero hz]
  limit := by omega
  limit_lt := by have := h0.limit_lt; rw [hlim]; show t0.limit < 2 ^ t.lg; rw [hlg]; exact this
  idx i _ hne := absurd (show t.slot i = 0#64 from hz i) hne
  top_pos := by omega
  top_le := by have := h0.top_pos; have := h0.top_le; omega
  rlim_le := by have := h0.rlim_le; omega
  rlen := by rw [hrl, hrlim]; exact h0.rlen
  mwrap := by rw [hmb, hsl]; exact h0.mwrap
  rwrap := by rw [hrb, hrl]; exact h0.rwrap
  ord := hsh.trans h0.ord
  key i _ hne := absurd (show t.slot i = 0#64 from hz i) hne

end ConLecheX86.Prove.View
