import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.EntryMore

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.View

variable [XHost]

omit [XHost] in
/-- A zero area reads zero at every half (`EnvEntryW.w0`'s supply). -/
theorem u32At_replicate_zero (n p m : Nat) : u32At (List.replicate n (0 : BitVec 64)) p m = 0 := by
  unfold u32At ConLecheX86.Prove.Store.fld
  have h : (List.replicate n (0 : BitVec 64)).getD (p + m / 2) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  rw [h]; simp

structure EnvEntryW (e : EnvImg) : Prop where
  et1 : e.et = 1
  et_le : 1 ≤ e.ews.length
  ews_cap : e.ews.length < 2 ^ 32
  off0 : e.off = []
  n0 : e.n = 0
  mws0 : e.mws = List.replicate SLOTS 0#64
  rt0 : e.rt = 0
  ows_len : e.ows.length = 2 * COVL
  rws_len : e.rws.length = RECW
  eb_geom : 0 < e.eb.toNat ∧ e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64
  rb_geom : 0 < e.rb.toNat ∧ e.rb.toNat + 8 * e.rws.length < 2 ^ 64
  ob_geom : 0 < e.ob.toNat ∧ e.ob.toNat + 8 * e.ows.length < 2 ^ 64
  /-- The record area and ENV start a multiple of 8 apart. -/
  rb_eb : (e.rb - e.eb).toNat % 8 = 0
  /-- ENV's reserved word 0 reads 0 in its low half (`entry_layout` zeroes ENV; `EnvRep.w0`, route (C)). -/
  w0 : u32At e.ews 0 0 = 0

end ConLecheX86.Prove.View
