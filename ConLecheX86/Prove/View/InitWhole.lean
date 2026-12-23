import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.EntryMore

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.View

variable [XHost]

structure KeptEntryW (σ : RState) (k : KeptW) : Prop where
  xlg : k.x.lg = σ.xLog
  xcount : k.x.count = 0
  xtop : k.x.top = k.x.count + 1
  xlimit : k.x.limit = 2 ^ σ.xLog / 2
  xslots : ∀ i, k.x.slots.getD i 0 = 0
  xrecs : ∀ i, k.x.recs.getD i 0 = 0
  plg : k.p.lg = σ.pairLog
  pws : ∀ i, k.p.ws.getD i 0 = 0
  rlg : k.rule.lg = σ.sideLog
  rws : ∀ i, k.rule.ws.getD i 0 = 0
  qlg : k.leqv.lg = σ.sideLog
  qws : ∀ i, k.leqv.ws.getD i 0 = 0
  walkLen : k.walk.length = Walk.aWords
  walk0 : ∀ i, k.walk.getD i 0 = 0
  gen0 : k.gen = 0
  wfit : k.wb.toNat + 8 * Walk.aWords ≤ 2 ^ 64
  lr0 : k.lr.toNat % 2 ^ 8 = 0
  limbLen : k.lsp.length = ConLecheX86.Model.Layout.C_LIMB / 8
  xslotsLen : k.x.slots.length = k.x.n
  xrecsLen : k.x.recs.length = 4 * cXrec
  /-- cap16: `entry_layout` writes `S_XREC_LIMIT := C_XREC` (the full map) -/
  xrecLim : k.x.rlim = cXrec
  xmwrap : k.x.mbase.toNat + 8 * k.x.slots.length < 2 ^ 64
  xrwrap : k.x.rbase.toNat + 8 * k.x.recs.length < 2 ^ 64
  pLen : k.p.ws.length = 4 * k.p.n
  pwrap : k.p.base.toNat + 8 * k.p.ws.length < 2 ^ 64
  rLen : k.rule.ws.length = 2 * 2 ^ k.rule.lg
  qLen : k.leqv.ws.length = 2 * 2 ^ k.leqv.lg
  llg : k.l.lg = σ.localLog
  lle : k.l.lg ≤ 22
  lLen : k.l.ws.length = 4 * 2 ^ k.l.lg
  lwrap : k.l.base.toNat + 8 * k.l.ws.length < 2 ^ 64
  lgen1 : k.l.gen = 1
  lws : ∀ i, k.l.ws.getD i 0 = 0
  lbvLen : k.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords
  lbvFit : k.lbvB.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64
  lbv0 : ∀ i, k.lbv.getD i 0 = 0
  geom : KeptGeomOK k.x k.p k.rule k.leqv k.l k.lbvB k.wb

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
