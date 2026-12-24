import ConLecheX86.F2.Prove.View.InitKeptOK
import ConLecheX86.F2.Model2.Flush2
import ConLecheX86.Prove.View.KeptZeroed

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.View

open ConLecheX86.Prove.View (XOK.zeroed lbvOK_of_zero)

structure KeptZeroed (k0 k : KeptW) : Prop where
  xmbase : k.x.mbase = k0.x.mbase
  xlg : k.x.lg = k0.x.lg
  xlimit : k.x.limit = k0.x.limit
  xcount : k.x.count = 0
  xslotsLen : k.x.slots.length = k0.x.slots.length
  xslots : ∀ i, k.x.slots.getD i 0#64 = 0#64
  xrbase : k.x.rbase = k0.x.rbase
  xtop : k.x.top = 1
  xrecsLen : k.x.recs.length = k0.x.recs.length
  xrecs : ∀ i, k.x.recs.getD i 0#64 = 0#64
  xrlim : k.x.rlim = k0.x.rlim
  xhs : k.x.ord = k0.x.ord
  pbase : k.p.base = k0.p.base
  plg : k.p.lg = k0.p.lg
  pLen : k.p.ws.length = k0.p.ws.length
  pws : ∀ i, k.p.ws.getD i 0#64 = 0#64
  rlg : k.rule.lg = k0.rule.lg
  rLen : k.rule.ws.length = k0.rule.ws.length
  rws : ∀ i, k.rule.ws.getD i 0#64 = 0#64
  qlg : k.leqv.lg = k0.leqv.lg
  qLen : k.leqv.ws.length = k0.leqv.ws.length
  qws : ∀ i, k.leqv.ws.getD i 0#64 = 0#64
  lbase : k.l.base = k0.l.base
  llg : k.l.lg = k0.l.lg
  lgen : k.l.gen = k0.l.gen
  lLen : k.l.ws.length = k0.l.ws.length
  lws : ∀ i, k.l.ws.getD i 0#64 = 0#64
  walkLen : k.walk.length = k0.walk.length
  lbvB : k.lbvB = k0.lbvB
  lbvLen : k.lbv.length = k0.lbv.length
  lbv0 : ∀ i, k.lbv.getD i 0#64 = 0#64
  rbase : k.rule.base = k0.rule.base
  qbase : k.leqv.base = k0.leqv.base
  wbase : k.wb = k0.wb
  /-- T1M and T2M keep their base and `lg` (the part of the geometry `KeptGeomOK` reads) -/
  t1base : k.t1m.base = k0.t1m.base
  t1lg : k.t1m.lg = k0.t1m.lg
  t2base : k.t2m.base = k0.t2m.base
  t2lg : k.t2m.lg = k0.t2m.lg
  /-- the zero step does not touch the pairs' second home -/
  home : k.mem.fr.home = k0.mem.fr.home
  len : k.mem.fr.len = k0.mem.fr.len
  base2 : k.x.base2 = k0.x.base2
  m2 : k.x.m2 = ∅
  off2 : k.x.off2 = false
  rsLen : k.rule.spare.length = k0.rule.spare.length
  rs0 : ∀ i, k.rule.spare.getD i 0#64 = 0#64

theorem keptOKW_zeroed {L2 : Lim2} (fe : EnvV) {σ0 σ : RState} {img0 img : StoreImg2} {k0 k : KeptW}
    (hold : KeptOKW L2 fe img0 k0 σ0) (hz : KeptZeroed k0 k)
    (hxlog : σ.xLog = σ0.xLog) (hplog : σ.pairLog = σ0.pairLog) (hslog : σ.sideLog = σ0.sideLog)
    (hllog : σ.localLog = σ0.localLog) (hrecl : σ.xRecLim = σ0.xRecLim) (hlgen : σ.lgen = σ0.lgen)
    (hx : σ.xrec = {}) (hp : σ.pair = {}) (hrc : σ.ruleC = {}) (hqc : σ.leqvC = {}) (hloc : σ.loc = {})
    (hinst : ∀ key, σ.inst.get? key = none)
    (t12 : ConLecheX86.F2.Prove.Kept.T12Rel L2 σ img.us k.t1m k.t2m) (t89 : T89Rel σ img.us)
    (t11 : T11Rel σ img.us)
    (stamps : ConLecheX86.Prove.Walk.StampsLe k.gen k.walk)
    (hsec : σ0.second = ∅) (hpup : σ.pup = σ0.pup) (hp2 : σ.pair2 = ∅) (hpat : σ.pair2At = σ0.pair2At)
    (hx2 : σ.xrec2 = ∅) (hsc : σ.spareC = ∅) (hoff : σ.x2Off = false) :
    KeptOKW L2 fe img k σ := by
  have xr := hold.krel.x
  have pr := hold.krel.pair
  have sr := hold.side
  have lr := hold.lrel
  have hpn : σ.pnum = σ0.pnum := by unfold RState.pnum; rw [hlgen, hpup]
  refine keptOKW_of_empty fe t12 t89 t11 hx hp hrc hqc hloc hinst
    (XOK.zeroed xr.ok hz.xmbase hz.xlg hz.xlimit hz.xcount hz.xslotsLen hz.xslots hz.xrbase hz.xtop
      hz.xrecsLen hz.xrlim hz.xhs)
    hz.xslots (by rw [hz.xlg, xr.lg, hxlog]) (by rw [hz.xlimit, xr.limit, hxlog]) hz.xcount hz.xtop
    (by rw [hz.xrlim, xr.rlim, hrecl])
    ⟨hz.plg ▸ pr.ok.pair.lg_le, ?_, by rw [hz.pbase, hz.pLen]; exact pr.ok.pair.wrap⟩
    (by rw [hz.plg, pr.lg, hplog]) hz.pws
    (by rw [hz.home, ConLecheX86.Link.RState.second_of_empty hp2, ← hsec]; exact pr.ok.rel) (by rw [hz.home, hpn]; exact pr.num) (by rw [hpat, hpn]; exact pr.at2)
    (by rw [hz.home, hz.len]; exact hold.hbound)
    ⟨hz.rlg ▸ sr.rshape.lg_pos, hz.rlg ▸ sr.rshape.lg_le, by rw [hz.rLen, sr.rshape.len, hz.rlg]⟩
    (by rw [hz.rlg, sr.rlg, hslog]) hz.rws
    ⟨hz.qlg ▸ sr.qshape.lg_pos, hz.qlg ▸ sr.qshape.lg_le, by rw [hz.qLen, sr.qshape.len, hz.qlg]⟩
    (by rw [hz.qlg, sr.qlg, hslog]) hz.qws
    (by rw [hz.walkLen]; exact hold.walkLen) stamps
    ⟨hz.llg ▸ lr.ok.lg_le, by rw [hz.lLen, lr.ok.len, hz.llg], hz.lgen ▸ lr.ok.gen_lt,
      by rw [hz.lbase, hz.lLen]; exact lr.ok.wrap⟩
    (by rw [hz.llg, lr.lg, hllog]) (by rw [hz.lgen, lr.gen, hlgen]) (by rw [hlgen]; exact lr.gen_lt)
    (by rw [hlgen]; exact lr.gen_pos) hz.lws (by rw [hz.lgen]; exact hold.lbound)
    (by rw [hz.lbvLen]; exact hold.lbvLen) (by rw [hz.lbvB]; exact hold.lbvFit) (lbvOK_of_zero hz.lbv0 _)
    (hold.geom.of_parts ⟨hz.xmbase, hz.xrbase, hz.xlg, hz.xrlim⟩ ⟨hz.pbase, hz.plg⟩
      ⟨hz.rbase, hz.rlg, hz.rLen⟩ ⟨hz.qbase, hz.qlg, hz.qLen⟩ ⟨hz.lbase, hz.llg⟩ hz.lbvB hz.wbase
      ⟨hz.t1base, hz.t1lg⟩ ⟨hz.t2base, hz.t2lg⟩) hx2 hz.m2 (hz.off2.trans hoff.symm)
    (ConLecheX86.Prove.View.SpareRel.of_empty hsc (hz.rsLen.trans sr.spare.1) hz.rs0)
  rw [hz.pLen, pr.ok.pair.len]; show 4 * 2 ^ k0.p.lg = 4 * 2 ^ k.p.lg; rw [hz.plg]

theorem flushT_sizes (K : Handle → Bool) (st' : Store) (s : RState) :
    (s.flushT2 K st').xLog = s.xLog ∧ (s.flushT2 K st').pairLog = s.pairLog ∧
      (s.flushT2 K st').sideLog = s.sideLog ∧ (s.flushT2 K st').localLog = s.localLog ∧
      (s.flushT2 K st').xRecLim = s.xRecLim ∧ (s.flushT2 K st').lgen = s.lgen ∧
      (s.flushT2 K st').xrec = {} ∧ (s.flushT2 K st').pair = {} ∧ (s.flushT2 K st').ruleC = {} ∧
      (s.flushT2 K st').leqvC = {} ∧ (∀ key, (s.flushT2 K st').inst.get? key = none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Memo.get?_empty⟩

/-- It keeps the pairs' number and empties the second home's map. -/
theorem flushT_pairs (K : Handle → Bool) (st' : Store) (s : RState) :
    (s.flushT2 K st').pup = s.pup ∧ (s.flushT2 K st').pair2 = ∅ ∧ (s.flushT2 K st').pair2At = s.pair2At := ⟨rfl, rfl, rfl⟩

end ConLecheX86.F2.Prove.View
