import ConLecheX86.F2.Prove.View.InitWhole
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.Prove.F0.LayoutMapInit

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.ViewM

open ConLecheX86.F2.Prove.F0

structure KeptEntryW (M : LayoutMap.LMap) (L2 : Lim2) (σ : RState) (k : ConLecheX86.F2.Prove.View.KeptW) : Prop where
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
  walkLen : k.walk.length = ConLecheX86.Prove.Walk.aWords
  walk0 : ∀ i, k.walk.getD i 0 = 0
  gen0 : k.gen = 0
  wfit : k.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64
  lr0 : k.lr.toNat % 2 ^ 8 = 0
  limbLen : k.lsp.length = M.cLimb / 8
  xslotsLen : k.x.slots.length = k.x.n
  xrecsLen : k.x.recs.length = 4 * M.cXrec
  /-- `entry_layout` writes `S_XREC_LIMIT := C_XREC`, the MAP's record capacity -/
  xrecLim : k.x.rlim = M.cXrec
  xmwrap : k.x.mbase.toNat + 8 * k.x.slots.length < 2 ^ 64
  xrwrap : k.x.rbase.toNat + 8 * k.x.recs.length < 2 ^ 64
  xsh : k.x.ord = some ConLecheX86.Prove.Kept.Path.turnX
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
  t1count : k.t1m.count = 0
  t1slots : ∀ i, k.t1m.slots.getD i 0 = 0
  t1len : k.t1m.slots.length = k.t1m.n
  t1lg : 4 ≤ k.t1m.lg ∧ k.t1m.lg ≤ 31
  t1limLt : k.t1m.limit < k.t1m.n
  t1wrap : k.t1m.base.toNat + 8 * k.t1m.slots.length < 2 ^ 64
  t1lim : k.t1m.limit = L2.t1
  t2count : k.t2m.count = 0
  t2slots : ∀ i, k.t2m.slots.getD i 0 = 0
  t2len : k.t2m.slots.length = k.t2m.n
  t2lg : 4 ≤ k.t2m.lg ∧ k.t2m.lg ≤ 31
  t2limLt : k.t2m.limit < k.t2m.n
  t2wrap : k.t2m.base.toNat + 8 * k.t2m.slots.length < 2 ^ 64
  t2lim : k.t2m.limit = L2.t2
  t1sh : k.t1m.ord = some ConLecheX86.Prove.Kept.Path.turn1
  t1bits : k.t1m.bits.length = bitWords
  t2sh : k.t2m.ord = some ConLecheX86.Prove.Kept.Path.turn2
  geom : ConLecheX86.F2.Prove.View.KeptGeomOK k.x k.p k.rule k.leqv k.l k.lbvB k.wb k.t1m k.t2m
  /-- the pairs' second home holds nothing, at the number 1 -/
  homeRel : ConLecheX86.F2.Prove.Kept.PairHome.HRel k.mem.fr.home ∅
  homeNum : k.mem.fr.home.num = 1
  lenW : k.mem.fr.len = 0#32
  x2none : k.x.m2 = ∅
  x2wake : k.x.off2 = false
  rsLen : k.rule.spare.length = 65536
  rs0 : ∀ i, k.rule.spare.getD i 0 = 0

def KeptOKWEntryM (M : LayoutMap.LMap) : Prop :=
  ∀ (L2 : Lim2) (fe : EnvV) (st : Store) (inl : Nat) (img : StoreImg2) (k : ConLecheX86.F2.Prove.View.KeptW),
    fe.ovl = [] →
    StoreImgOK2 st img →
    (∀ h, ((∃ e, st.node? h = some (.e e)) ∨ (∃ l, st.node? h = some (.l l))) → st.smallAt h = false →
      img.us.getD (h + 4) 0 = 0 ∧ img.us.getD (h + 5) 0 = 0) →
    (∀ h, (∃ n ls, st.node? h = some (.e (.const n ls))) →
      img.us.getD (h + 6) 0 = 0 ∧ img.us.getD (h + 7) 0 = 0) →
    KeptEntryW M L2 (LayoutMap.initAt M st inl) k →
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe img k (LayoutMap.initAt M st inl)

end ConLecheX86.F2.Prove.ViewM
