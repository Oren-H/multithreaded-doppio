import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterView
import ConLecheX86.F2.Prove.View.KeptZeroed
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.ZeroAfter

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf zsOf zeroKeptOf)

/-- `KeptOKW` reads the view only through the overlay's length (`lbound`). -/
theorem keptOKW_ovl {L2 : Lim2} {fe fe' : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState} (h : ConLecheX86.F2.Prove.View.KeptOKW L2 fe img k σ) (ho : fe'.ovl.length = fe.ovl.length) :
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe' img k σ :=
  { h with lbound := by rw [ho]; exact h.lbound, hbound := by rw [ho]; exact h.hbound }

theorem getD_replicate0 (n i : Nat) : (List.replicate n (0#64)).getD i 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- **`zeroKeptOf` against the image it zeroes**, given the walk words' length. -/
theorem keptZeroed_zeroKeptOf (k : ConLecheX86.F2.Prove.View.KeptW) (gw : BitVec 32) (aw : List (BitVec 64))
    (hlen : aw.length = k.walk.length) :
    ConLecheX86.F2.Prove.View.KeptZeroed k (zeroKeptOf k gw aw) where
  xhs := rfl
  xmbase := rfl
  xlg := rfl
  xlimit := rfl
  xcount := rfl
  xslotsLen := List.length_replicate ..
  xslots i := getD_replicate0 _ i
  xrbase := rfl
  xtop := rfl
  xrecsLen := List.length_replicate ..
  xrecs i := getD_replicate0 _ i
  xrlim := rfl
  pbase := rfl
  plg := rfl
  pLen := List.length_replicate ..
  pws i := getD_replicate0 _ i
  rlg := rfl
  rLen := List.length_replicate ..
  rws i := getD_replicate0 _ i
  qlg := rfl
  qLen := List.length_replicate ..
  qws i := getD_replicate0 _ i
  lbase := rfl
  llg := rfl
  lgen := rfl
  lLen := List.length_replicate ..
  lws i := getD_replicate0 _ i
  walkLen := hlen
  lbvB := rfl
  lbvLen := List.length_replicate ..
  lbv0 i := getD_replicate0 _ i
  rbase := rfl
  qbase := rfl
  wbase := rfl
  t1base := rfl
  t1lg := rfl
  t2base := rfl
  t2lg := rfl
  home := rfl
  len := rfl
  base2 := rfl
  m2 := rfl
  off2 := rfl
  rsLen := List.length_replicate ..
  rs0 i := getD_replicate0 _ i

/-- **The walk words after the zero step**: the length is kept and the stamps are at most the new generation,
in both cases of `WalkCond`. -/
theorem walk_after {gen gw : BitVec 32} {walk aw : List (BitVec 64)}
    (hlen : walk.length = ConLecheX86.Prove.Walk.aWords) (hs : ConLecheX86.Prove.Walk.StampsLe gen walk)
    (hc : (gen + 1#32 ≠ 0#32 ∧ gw = gen + 1#32 ∧ aw = walk) ∨
      (gen + 1#32 = 0#32 ∧ gw = 1#32 ∧ aw = ConLecheX86.Prove.Walk.clearStamps walk)) :
    aw.length = walk.length ∧ ConLecheX86.Prove.Walk.StampsLe gw aw := by
  rcases hc with ⟨hne, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · refine ⟨rfl, (ConLecheX86.Prove.Walk.memo_bump hs ?_).2.1⟩
    rcases Nat.lt_or_ge (gen.toNat + 1) (2 ^ 32) with h | h
    · exact h
    · exfalso
      apply hne
      apply BitVec.eq_of_toNat_eq
      have := gen.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
  · exact ⟨ConLecheX86.Prove.Walk.length_clearStamps walk, (ConLecheX86.Prove.Walk.memo_wrap hlen).2.1⟩

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

/-- **(k1) The tables' EQUAL STATE after the step**. -/
def ZavKeptOK : Prop :=
  ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
    ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
    ConLecheX86.F2.Prove.View.KeptOKW L2 (fvW (szOf M F11 Front Lw L S B d s' g' w))
      (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept
      (szOf M F11 Front Lw L S B d s' g' w).rs

/-- **(k3) The kept tables' access facts after the step**. -/
def ZavKeptAcc : Prop :=
  ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
    ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
    ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
    ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept

/-- The before state's `PureW`, out of `M3Pure`'s last conjunct. -/
theorem pureW_before {S B : BitVec 64} {s' : St L2} {g' : DG (theOuterCM F11 Front M Lw)}
    {w : M3W (ICM M F11 Front Lw L)}
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B w.s w.g :=
  (show ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B w.s w.g ∧
      ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw w.s w.g.o.2 from hp.2.2.2.2.2.2).1

/-- The walk words' two cases at this instance: `WalkCond` of the zero side's ghost, whose `gen` and `warea`
are the before state's kept image's. -/
theorem walkCond_kept {S B : BitVec 64} {d : DeclImg} {s' : St L2} {g' : DG (theOuterCM F11 Front M Lw)}
    {w : M3W (ICM M F11 Front Lw L)} {gw : BitVec 32} {aw : List (BitVec 64)}
    (h : ConLecheX86.F2.Prove.Cap16.StepZero.WalkCond (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgs gw aw) :
    (w.g.w.kept.gen + 1#32 ≠ 0#32 ∧ gw = w.g.w.kept.gen + 1#32 ∧ aw = w.g.w.kept.walk) ∨
      (w.g.w.kept.gen + 1#32 = 0#32 ∧ gw = 1#32 ∧
        aw = ConLecheX86.Prove.Walk.clearStamps w.g.w.kept.walk) := h

/-- **(k3), proved.** `zeroKeptOf` keeps every base and length (the walk's by `WalkCond`), so the access facts
are the before state's; the kept memo field's for its zeroed image are `MemoTable.MemAcc.zero` of the before
state's. -/
theorem zavKeptAcc : ZavKeptAcc M F11 Front Lw L W DF (RV := RV) (promote := promote) scan := by
  intro S B d s' g' w gw aw hpre hA
  have hp := hpre.2.2.1
  have hW := pureW_before M F11 Front Lw L W DF scan hp
  have hk := hW.1.2.2.2.2.1
  have hacc := (hW.2.1 hA).2.2.2
  obtain ⟨hlen, -⟩ := walk_after hk.walkLen hk.stamps (walkCond_kept M F11 Front Lw L W hpre.2.2.2.1)
  have hg : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2) w.st2.top :=
    congrArg Prod.snd hp.2.1
  subst hg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hacc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, a8, a9, ?_, a11, a12, a13, ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc.zero a14⟩
  · show WrOK _ (8 * (List.replicate _ _).length); rw [List.length_replicate]; exact a1
  · refine ⟨?_, a2.2⟩
    show WrOK _ (8 * (List.replicate _ _).length); rw [List.length_replicate]; exact a2.1
  · show WrOK _ (8 * (List.replicate _ _).length); rw [List.length_replicate]; exact a3
  · refine ⟨?_, a4.2⟩
    show WrOK _ (8 * (List.replicate _ _).length); rw [List.length_replicate]; exact a4.1
  · show WrOK _ (8 * (List.replicate _ _).length); rw [List.length_replicate]; exact a5
  · show WrOK _ (8 * aw.length); rw [hlen]; exact a6
  · show _ + 8 * aw.length ≤ _; rw [hlen]; exact a7
  · show WrOK _ (8 * (List.replicate _ _).length); rw [List.length_replicate]; exact a10

theorem zavKeptOK : ZavKeptOK M F11 Front Lw L W DF (RV := RV) (promote := promote) scan := by
  intro S B d s' g' w gw aw hpre
  obtain ⟨t12, t89, t11⟩ := hpre.2.2.2.2.2.2
  have hp := hpre.2.2.1
  have hW := pureW_before M F11 Front Lw L W DF scan hp
  have hk := hW.1.2.2.2.2.1
  obtain ⟨hlen, hst⟩ := walk_after hk.walkLen hk.stamps (walkCond_kept M F11 Front Lw L W hpre.2.2.2.1)
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hp.2.1
  have hg : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2) w.st2.top :=
    congrArg Prod.snd hp.2.1
  subst hs hg
  have hfl := ConLecheX86.F2.Prove.View.flushT_sizes (fun h => decide (h < w.g.o.2.promoTop.toNat)) w.st2
    (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs w.s)
  have hpr := ConLecheX86.F2.Prove.View.flushT_pairs (fun h => decide (h < w.g.o.2.promoTop.toNat)) w.st2
    (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs w.s)
  have hsec : (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs w.s).second = ∅ :=
    (show ConLecheX86.F2.Prove.F9.FlushInst.TiledW (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Lw) w.s w.g from hp.2.2.1).second
  exact ConLecheX86.F2.Prove.View.keptOKW_zeroed _ (keptOKW_ovl hk rfl)
    (keptZeroed_zeroKeptOf w.g.w.kept gw aw hlen)
    hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2.1 hfl.2.2.2.2.1 hfl.2.2.2.2.2.1
    hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.2.1 rfl
    hfl.2.2.2.2.2.2.2.2.2.2 t12 t89 t11 hst hsec hpr.1 hpr.2.1 hpr.2.2 rfl rfl rfl

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfter
