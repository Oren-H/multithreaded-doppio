import ConLecheX86.F2.Prove.Kept.ModelInit
import ConLecheX86.F2.Prove.Kept.TypeBit
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.InitWhole
import ConLecheX86.F2.Flush.SideEmpty
import ConLecheX86.Prove.View.InitKeptOK

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.View

open ConLecheX86.Prove.View (sideLogOf_bounds occ_of_zero XInv.init DOK.init ruleCellOf_of_zero leqvCellOf_of_zero SideRel.of_empty LeqvVals.init stampsLe_init locRel_of_empty IsConstN IsLevelN lbvOK_of_zero)

/-! ## The shape records at the entry -/

theorem sideView_entry {st : Store} {t : SideImg} (hc : t.count = 0) (hz : ∀ i, t.slots.getD i 0 = 0)
    (hlen : t.slots.length = t.n) (hlg : 4 ≤ t.lg ∧ t.lg ≤ 31) (hlt : t.limit < t.n)
    (hwrap : t.base.toNat + 8 * t.slots.length < 2 ^ 64) : SideView st (fun _ => none) t := by
  have hs : t.slots = List.replicate t.slots.length 0 := by
    apply List.ext_getElem (by simp)
    intro i h1 _
    have := hz i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
    rw [this, List.getElem_replicate]
  have heq : t.zero = t := by
    cases t with
    | mk base lg count limit slots hs32 bbase bits =>
      simp only [SideImg.zero, SideImg.mk.injEq, true_and]
      exact ⟨hc.symm, hs.symm, trivial⟩
  have hok : SideOK t :=
    { lg_pos := hlg.1
      lg_le := hlg.2
      len := hlen
      count := by rw [hc, ← heq, SideImg.zero_occ]
      limit := by rw [hc]; exact Nat.zero_le _
      limit_lt := hlt
      key_pos := fun i _ hne => absurd (by rw [← heq]; exact SideImg.zero_slot t i) hne
      wrap := hwrap }
  rw [← heq]
  exact SideView.zero hok (fun _ _ _ _ => rfl)

/-! ## The other tables at the entry -/

/-! ## The kept tables at any state with empty tables -/

theorem keptOKW_of_empty {L2 : Lim2} (fe : EnvV) {σ : RState} {img : StoreImg2} {k : KeptW}
    (t12 : ConLecheX86.F2.Prove.Kept.T12Rel L2 σ img.us k.t1m k.t2m) (t89 : T89Rel σ img.us)
    (t11 : T11Rel σ img.us)
    (hx : σ.xrec = {}) (hp : σ.pair = {}) (hrc : σ.ruleC = {}) (hqc : σ.leqvC = {}) (hloc : σ.loc = {})
    (hinst : ∀ key, σ.inst.get? key = none)
    (xok : XOK k.x) (xslots : ∀ i, k.x.slots.getD i 0#64 = 0#64) (xlg : k.x.lg = σ.xLog)
    (xlimit : k.x.limit = 2 ^ σ.xLog / 2) (xcount : k.x.count = 0) (xtop : k.x.top = 1)
    (xrlim : k.x.rlim = σ.xRecLim)
    (pok : PairOK k.p) (plg : k.p.lg = σ.pairLog) (pws : ∀ i, k.p.ws.getD i 0#64 = 0#64)
    (hrel : ConLecheX86.F2.Prove.Kept.PairHome.HRel k.mem.fr.home σ.second) (hnum : k.mem.fr.home.num = σ.pnum) (hat : σ.pair2At ≤ σ.pnum)
    (hbound : k.mem.fr.home.num + fe.ovl.length ≤ ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT + C_OVL ∧ fe.ovl.length ≤ C_OVL ∧ k.mem.fr.len = BitVec.ofNat 32 fe.ovl.length)
    (rok : DOK k.rule) (rlg : k.rule.lg = σ.sideLog) (rws : ∀ i, k.rule.ws.getD i 0#64 = 0#64)
    (qok : DOK k.leqv) (qlg : k.leqv.lg = σ.sideLog) (qws : ∀ i, k.leqv.ws.getD i 0#64 = 0#64)
    (walkLen : k.walk.length = ConLecheX86.Prove.Walk.aWords)
    (stamps : ConLecheX86.Prove.Walk.StampsLe k.gen k.walk)
    (lok : LOK k.l) (llg : k.l.lg = σ.localLog) (lgen : k.l.gen = σ.lgen)
    (lgenlt : σ.lgen < 2 ^ LM_GEN_BITS) (lgenpos : 1 ≤ σ.lgen) (lws : ∀ i, k.l.ws.getD i 0#64 = 0#64)
    (lbound : k.l.gen + fe.ovl.length ≤ LM_GEN_LIMIT + C_OVL)
    (lbvLen : k.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (lbvFit : k.lbvB.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64)
    (lbvOK : k.lbvI.OK σ.store)
    (geom : KeptGeomOK k.x k.p k.rule k.leqv k.l k.lbvB k.wb k.t1m k.t2m)
    (hx2 : σ.xrec2 = {}) (hm2 : k.x.m2 = ∅) (hoff : k.x.off2 = σ.x2Off)
    (hsp : ConLecheX86.Prove.View.SpareRel σ k.rule) :
    KeptOKW L2 fe img k σ where
  krel := ConLecheX86.F2.Prove.Kept.KRel.of_empty t12 hx hx2 hm2 hoff xok (XInv.init xslots) (fun i _ => xslots i) xlg xlimit
    xcount xtop xrlim hp pok hrel hnum hat plg (fun j _ => pws j)
  t89 := t89
  t11 := t11
  side := SideRel.of_empty hrc hqc rlg qlg rok qok rws qws hsp
  leqvVals := LeqvVals.init qws
  inst := hinst
  walkLen := walkLen
  stamps := stamps
  lrel := locRel_of_empty hloc lok llg lgen lgenlt lgenpos lws
  lbound := lbound
  hbound := hbound
  lbvLen := lbvLen
  lbvFit := lbvFit
  lbvOK := lbvOK
  geom := geom

/-! ## The target -/

/-- A level node is not a 12-byte node. -/
theorem smallAt_of_level {st : Store} {h : Handle} (hl : IsLevelN st h) : st.smallAt h = false := by
  obtain ⟨l, hl⟩ := hl
  simp [Store.smallAt, hl, Node.small]

end ConLecheX86.F2.Prove.View
