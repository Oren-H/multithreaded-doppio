import ConLecheX86.F2.Prove.F9.ClCheckCapRetopD
import ConLecheX86.F2.Model2.Flush2
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.M2.Flush
import ConLecheX86.Prove.View.RBits

open Kraken.X64

set_option maxRecDepth 8000

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Model (Store RState EnvV Handle)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.KeptMoreZeroed
open_if_ns ConLecheX86.Prove.KeptMoreZeroed

open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Prove.View.WholeM (KeptMore)

/-- **`KeptMore` reads five words of the kept image and its memo tables, and nothing else.** Of `KeptW` it reads
`wb` (`wfit`), `lsp`'s length (`limbLen`), `lr` (`lit`, `lrHi`), `bt`, `bf` (`bools`) and the memo tables `mem`
(their clause `KeptTblOK`, the premise `hmem`); the X-map, the PAIR, the two side tables, T15, the walk area and LBV
appear in `KeptOKW` only. So the zero step's image change - which rewrites those areas and the memo tables and
leaves the five words alone - carries `KeptMore` given the new tables' clause. -/
theorem keptMore_congr_kept {M : LMap} {fe : EnvV} {k0 k : KeptW} {σ : RState}
    (hwb : k.wb = k0.wb) (hlsp : k.lsp.length = k0.lsp.length) (hlr : k.lr = k0.lr) (hbt : k.bt = k0.bt)
    (hbf : k.bf = k0.bf) (hmem : ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK fe σ k.mem) (h : KeptMore M fe k0 σ) :
    KeptMore M fe k σ where
  live e sl key v hv := h.live e sl key v hv
  wfit := by rw [hwb]; exact h.wfit
  lsBack u v hv := h.lsBack u v hv
  liveT89 g v hv := h.liveT89 g v hv
  liveRB key v hv := h.liveRB key v hv
  maxNat := h.maxNat
  limbLen := by rw [hlsp]; exact h.limbLen
  bools := by rw [hbt, hbf]; exact h.bools
  lit := by rw [hlr]; exact h.lit
  res := h.res
  lrHi := by rw [hlr]; exact h.lrHi
  llive := h.llive
  mem := hmem

/-! ## The crossing of the promotion's flush -/

def flushZeroSt (K : Handle → Bool) (st' : Store) (σ : RState) : RState :=
  { σ.flushT2 K st' with loc := {} }

section Fields
variable (K : Handle → Bool) (st' : Store) (σ : RState)

end Fields

variable [XHost]

end ConLecheX86.F2.Prove.KeptMoreZeroed
