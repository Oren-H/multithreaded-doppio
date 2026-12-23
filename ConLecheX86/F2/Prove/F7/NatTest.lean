import ConLecheX86.F2.Prove.F7.ReduceNatM
import ConLecheX86.F2.Prove.F7.ReduceNatBase

open Kraken.X64

open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ReduceNat
noncomputable section

variable {k : KnotH} {fe : EnvV}

/-- The byte array arms under one argument at a name other than `ByteArray.size`. -/
theorem rb_s_none {d e f1 b c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.const c us)) (hl : σ.store.viewLs? us = some [])
    (hc : wkIs fe c .byteArraySizeName = false) : reduceByteHF2 k fe d e σ = .ok (none, σ) := by
  unfold reduceByteHF2
  refine view_bind hv ?_
  refine view_bind h1 ?_
  rm_simp [levelsNilQH, hl, hc]

/-- One argument, a name that is neither `Nat.succ` nor `ByteArray.size`. -/
theorem rn_s_other {d e f1 b c us : Nat} {σ : RState} (hv : σ.store.viewE? e = some (.app f1 b))
    (h1 : σ.store.viewE? f1 = some (.const c us)) (hl : σ.store.viewLs? us = some [])
    (hs : wkIs fe c .natSuccName = false) (hc : wkIs fe c .byteArraySizeName = false) :
    reduceNatHMkF2 k fe d e σ = .ok (none, σ) :=
  (rn_s_byte hv h1 hl hs).trans (rb_s_none hv h1 hl hc)

/-- Two arguments, a name whose flag number is at most 8. -/
theorem rn_b_flag {d e f1 b f2 a c us : Nat} {σ : RState} {ws hs : List (BitVec 32)} {v : NodeN} (hF : RnFacts fe σ.store ws hs)
    (hv : σ.store.viewE? e = some (.app f1 b)) (h1 : σ.store.viewE? f1 = some (.app f2 a)) (h2 : σ.store.viewE? f2 = some (.const c us))
    (hl : σ.store.viewLs? us = some []) (hc : σ.store.node? c = some (.n v)) (h8 : (u64At ws (c + 4) >>> 32).toNat % 32 ≤ 8) :
    reduceNatHMkF2 k fe d e σ = .ok (none, σ) :=
  rn_b_noop hv h1 h2 hl (no_op_of_flag hF hc (by omega)) (ne_get_of_flag hF hc (by omega))

/-- A name that is not the one at an H slot is not the well-known name of that slot. -/
theorem wk_false {c w : Nat} {n : WkN} (hw : w = fe.wk.get n) (h : c ≠ w) : wkIs fe c n = false := by
  cases hx : wkIs fe c n with
  | false => rfl
  | true => exact absurd ((ConLecheX86.Prove.F7.ReduceNat.wkIs_iff.mp hx).trans hw.symm) h

end
end ConLecheX86.F2.Prove.F7.ReduceNat
