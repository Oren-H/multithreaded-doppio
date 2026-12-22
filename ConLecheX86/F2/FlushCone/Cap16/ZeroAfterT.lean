import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterView
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

namespace ConLecheX86.F2.Prove.Cap16.ZeroAfterT

open X86WP X86WP.Heap SepProp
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
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf)
open ConLecheX86.F2.Prove.Cap16.ZeroAfter (ZavPre ZavT)

/-! ## The three facts read the store only through `node?` -/

/-- **The bvar table's fact carries to a store with the same nodes.** -/
theorem bvarOK_node {st st' : Store} {b : BvarImg} (hn : ∀ h, st'.node? h = st.node? h)
    (hb : BvarOK st b) : BvarOK st' b :=
  ⟨hb.len, fun i hi h0 => by rw [hn]; exact hb.sound i hi h0,
    fun h i hv => hb.complete h i (by rw [← hn]; exact hv)⟩

theorem genOK_node {st st' : Store} {g : GenImg} (hn : ∀ h, st'.node? h = st.node? h)
    (hg : GenOK st g) : GenOK st' g :=
  ⟨hg.lg_pos, hg.lg_le, hg.len, hg.count, hg.limit, hg.limit_lt,
    fun i hi h0 => by
      obtain ⟨v, hv, hin, hs⟩ := hg.sound i hi h0
      exact ⟨v, by rw [hn]; exact hv, hin, hs⟩,
    fun h v hv hin => hg.complete h v (by rw [← hn]; exact hv) hin, hg.lg_ge3, hg.al8, hg.nowrap⟩

/-- **The same for the payload units** (second form). -/
theorem payloadOK2_node {st st' : Store} {us : List (BitVec 32)} (hn : ∀ h, st'.node? h = st.node? h)
    (hp : PayloadOK2 st us) : PayloadOK2 st' us :=
  ⟨fun h v hv => hp.fixW2 h v (by rw [← hn]; exact hv), fun h v hv => hp.key2 h v (by rw [← hn]; exact hv),
    fun h n hv => hp.bigLink2 h n (by rw [← hn]; exact hv),
    fun h v hv => hp.natBit2 h v (by rw [← hn]; exact hv)⟩

/-! ## The quarter -/

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

/-- **(b) The T-tables quarter of the view after the zero step**. -/
theorem zavT : ZavT M F11 Front Lw L W DF (RV := RV) (promote := promote) scan := by
  intro S B d s' g' w gw aw hpre
  have hso : StoreImgOK2 w.st2 w.img2 := hpre.2.2.2.2.2.1
  have hafter := (hpre.2.2.1).2.1
  have hb : BvarOK w.st2 w.vi2.bv := ((hpre.2.2.1).2.2.2.2.2.1.2.2.2.2.2.1).1.1.1
  have hgo : GenOK w.st2 w.vi2.gen := ((hpre.2.2.1).2.2.2.2.2.1.2.2.2.2.2.1).1.1.2.1
  have hpay : PayloadOK2 w.st2 w.img2.us := ((hpre.2.2.1).2.2.2.2.2.1.2.2.2.2.2.1).1.1.2.2
  have hacc : BvarAcc w.vi2.bv ∧ GenAcc w.vi2.gen := (hpre.2.2.1).2.2.2.2.2.1.2.2.2.2.2.2.1
  have hstore : s'.rs.store = w.st2 := congrArg (fun σ : St L2 => σ.rs.store) (congrArg Prod.fst hafter)
  have htv : (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.tv = w.vi2 :=
    congrArg (fun g : DG (theOuterCM F11 Front M Lw) => g.w.tv) (congrArg Prod.snd hafter)
  have hwf : s'.rs.store.WF := by rw [hstore]; exact hso.wf
  have hn : ∀ h, (szOf M F11 Front Lw L S B d s' g' w).rs.store.node? h = w.st2.node? h := fun h => by
    rw [← hstore]
    exact ConLecheX86.Link.retop_node? hwf _ _ h
  have hlen : w.st2.top ≤ w.img2.us.length := by rw [hso.arena.len]; exact hso.wf2.top_le
  have hb2 : BvarOK w.st2 (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.tv.bv := by rw [htv]; exact hb
  have hgo2 : GenOK w.st2 (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.tv.gen := by rw [htv]; exact hgo
  have hacc2 : BvarAcc (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.tv.bv ∧
      GenAcc (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.tv.gen := by rw [htv]; exact hacc
  refine ⟨⟨bvarOK_node hn hb2, genOK_node hn hgo2,
    payloadOK2_node hn
      (ConLecheX86.F2.Prove.Store.GenChunkMk.PayloadOK2.of_agree hso.wf2 hpay (fun j hj => ?_))⟩,
    fun _ => hacc2⟩
  show (w.img2.us ++ w.img'.us.drop g'.o.2.promoLimit.toNat).getD j 0 = w.img2.us.getD j 0
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_lt_of_le hj hlen)]

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfterT
