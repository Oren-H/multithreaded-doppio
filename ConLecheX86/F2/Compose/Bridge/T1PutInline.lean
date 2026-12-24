import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.F2.Prove.F7.Infer.PutInlineDef

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7.Infer.Entry
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells FreshWords FreshW NameOK)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

variable {V : ConLecheX86.F2.Prove.F7.KView} [XHost] {L2 : ConLecheX86.Model.Lim2}

/-- The rest of the knot's memory at `infer`'s inline put: every cell of the knot's but the arena units, the tower
flag and T1M's cells. -/
def putFrameI (K : KeptKRel L2 V) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64)
    (φ : Nat) (M : SepProp) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      HotCellsApp2 S x.img.tapp ∗
      HotCellsLam2 S x.img.tlam ∗
      HotCellsPi2 S x.img.tpi) ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    XCells S (K.xi x.kept) ∗ PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept) ∗ LGCells S (K.li x.kept) ∗ T2MCells S (K.t2m x.kept) ∗
    K.rest S B x.kept ∗ LimitCell S lim ∗ FuelCell S φ ∗ M

/-- The knot's memory at `infer`'s inline put, reordered: the arm's cells in front. -/
theorem pre_putI (K : KeptKRel L2 V) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64)
    (φ : Nat) (M : SepProp) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ false ∗ M) =
      (ConLecheX86.F2.Prove.F7.Infer.Entry.PutCells S B x.img.us (K.t1m x.kept) ∗ putFrameI K S B x lim φ M) := by
  unfold ConLecheX86.F2.Prove.F7.KCells
  rw [K.cells]
  unfold ConLecheX86.F2.Prove.F7.Infer.Entry.PutCells putFrameI StoreCells2 KnotWords
  ac_rfl

omit [XHost] in
/-- The image after the plain arm keeps everything but the units. -/
theorem wImg_rest (xa : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ) (img : StoreImg2) :
    (ConLecheX86.F2.Prove.Kept.TypePut.wImg xa img).top = img.top ∧
      (ConLecheX86.F2.Prove.Kept.TypePut.wImg xa img).limit = img.limit ∧
      (ConLecheX86.F2.Prove.Kept.TypePut.wImg xa img).tapp = img.tapp ∧
      (ConLecheX86.F2.Prove.Kept.TypePut.wImg xa img).tlam = img.tlam ∧
      (ConLecheX86.F2.Prove.Kept.TypePut.wImg xa img).tpi = img.tpi ∧
      (ConLecheX86.F2.Prove.Kept.TypePut.wImg xa img).us =
        ConLecheX86.F2.Prove.F7.Infer.Entry.putUs img.us xa.h xa.v := by
  unfold ConLecheX86.F2.Prove.Kept.TypePut.wImg ConLecheX86.F2.Prove.F7.Infer.Entry.putUs
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The knot view's plain put of T1 for `infer`'s inline put**, at a view with a kept-table relation, a fresh-env
relation and the view's put laws (the pieces of `typePutK_of_meets`). -/
theorem t1PutInline_of (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) :
    ConLecheX86.F2.Prove.F7.Infer.Entry.T1PutInline V
      (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) := by
  intro S B lim φ fe x σ h v M hrep hla hlb hacc
  obtain ⟨hsok, htok, henv, hhok, hkept⟩ := id hrep
  obtain ⟨hfo, hname⟩ := F.ok hsok htok henv
  obtain ⟨hfl0, hfl1⟩ := F.litOK hsok hkept
  obtain ⟨hne0, hlen3, hcap, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hla
  obtain ⟨hbne0, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hlb
  have hsa := hacc.1
  obtain ⟨⟨-, hB, -, -, -⟩, -, -, -, hka⟩ := hacc
  obtain ⟨-, -, -, -, -, hsa1, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hE := live_isE hla
  have hsm := ConLecheX86.F2.Prove.Kept.smallU_eq hsok hE
  have hsacc : T1Wr B (K.t1m x.kept) := hsa1.wr hkr.t12.side1.ok
  refine ⟨x.img.us, K.t1m x.kept, putFrameI K S B x lim φ M, pre_putI K S B x lim φ M, by omega,
    fun hs => ConLecheX86.F2.Prove.Kept.len5_of_isE hsok hE (by rw [← hsm]; exact hs), hcap,
    hkr.t12.t1ok, hB, fun hs i hi => (ConLecheX86.F2.Prove.Kept.WcorePut.half_wr hsa hsok
      (ConLecheX86.Link.decodeE_isSome_of_view hsok.wf2.toWF (Option.get_mem hla)) hs hi).1, hsacc, ?_⟩
  intro hn
  let fx : FArgs := ⟨σ.store, x.img, fe, F.ovl x.tv x.env, F.lit x.kept, 16#64, 0#64, h⟩
  have hfok : ConLecheX86.F2.Prove.Kept.TypePut.FreshOK fx :=
    ⟨hsok, ConLecheX86.Link.decodeE_isSome_of_view hsok.wf2.toWF (Option.get_mem hla), hfo, hfl0, hfl1,
      fun h0 => (envV_ovl_nil h0) ▸ hname,
      show (0#64 : BitVec 64).toNat + 16 ≤ (16#64 : BitVec 64).toNat by decide⟩
  let xa : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ :=
    ⟨fx, K.xi x.kept, false, h, v, K.li x.kept, K.t1m x.kept⟩
  have hpost : ConLecheX86.F2.Prove.Kept.TypePut.PostJ xa σ.store
      (ConLecheX86.F2.Prove.Kept.TypePut.wImg xa x.img) := by
    show (if false = true then _ else
      if ConLecheX86.F2.Prove.Kept.nres x.img.us h = true then _ else
        σ.store = σ.store ∧ ConLecheX86.F2.Prove.Kept.TypePut.wImg xa x.img =
          ConLecheX86.F2.Prove.Kept.TypePut.wImg xa x.img)
    rw [if_neg Bool.false_ne_true, if_neg (by rw [hn]; decide)]
    exact ⟨rfl, rfl⟩
  generalize himg' : ConLecheX86.F2.Prove.Kept.TypePut.wImg xa x.img = img' at hpost
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := wImg_rest xa x.img
  rw [himg'] at g1 g2 g3 g4 g5 g6
  have hnr' : ConLecheX86.F2.Prove.Kept.nres img'.us h = false := by
    rw [g6]
    unfold ConLecheX86.F2.Prove.F7.Infer.Entry.putUs
    split
    · exact hn
    · rw [ConLecheX86.F2.Prove.Kept.nres_putT1_self]; exact hn
  have hsm' : ConLecheX86.F2.Prove.Kept.smallU img'.us h = ConLecheX86.F2.Prove.Kept.smallU x.img.us h := by
    rw [g6]
    unfold ConLecheX86.F2.Prove.F7.Infer.Entry.putUs
    split
    · rfl
    · exact ConLecheX86.F2.Prove.Kept.smallU_putT1_self _ _ _
  obtain ⟨hsp, hsok'⟩ := typePostJ_store (x := xa) hsok hE hpost
  obtain ⟨s1, hf1, hst', hkr', hput⟩ :=
    ConLecheX86.F2.Prove.Kept.link_type_put (x := xa) hkr rfl hfok rfl ha32 hbne0 hb32 hpost
  have hs1 := freshFor_shape hf1
  have hst1 : s1.store = σ.store := by rw [← hst', putU_store]
  have hsp' : StorePut σ.store (s1.putUF2 L2 fe false .infer h v).store x.img img' := by
    rw [hst']; exact hsp
  have hext : σ.store.Ext s1.store := by rw [hst1]; exact ext_of_res hsp.1
  have hlive' := memoLive_put (L := L2) (K.live hkept) hf1 hext hlb false .infer
  have hshape : PutShape σ (s1.putUF2 L2 fe false .infer h v) := by
    have := putU_shape L2 σ s1.store fe false .infer h v
    rwa [← hs1] at this
  obtain ⟨q1, q2, q3, q4⟩ := xAfterJ_geom xa img'
  obtain ⟨ql1, ql2, ql3⟩ := lAfterJ_geom xa img'
  obtain ⟨qm1, qm2⟩ := mAfterJ_geom xa img'
  have hlocS1 : LocRel s1 (K.li x.kept) :=
    LocRel.of_eq (K.lrel hkept) (by rw [hs1]) (by rw [hs1]) (by rw [hs1])
  have hllS1 : LocLive s1 := LocLive.of_loc (K.llive hkept) (by rw [hs1]) hext
  have hlrel' : LocRel (s1.putUF2 L2 fe false .infer h v)
      (ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ xa img') := by
    rw [hput, if_neg (show ¬ (ConLecheX86.F2.Prove.Kept.nres img'.us h = true) by rw [hnr']; decide), lAfterJ_clear (x := xa) (img' := img') rfl hnr']
    obtain ⟨e1, e2, e3⟩ := putURaw_loc L2 s1 false .infer h v
    exact LocRel.of_eq hlocS1 e1 e2 e3
  have hllive' : LocLive (s1.putUF2 L2 fe false .infer h v) := by
    rw [hput, if_neg (show ¬ (ConLecheX86.F2.Prove.Kept.nres img'.us h = true) by rw [hnr']; decide)]
    obtain ⟨e1, -, -⟩ := putURaw_loc L2 s1 false .infer h v
    exact LocLive.of_loc hllS1 e1
      (by rw [ConLecheX86.F2.Prove.Kept.M.putURaw2_store]; exact ext_refl _)
  obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1, ht2, hrest⟩ :=
    K.back hkept hsok ⟨hsp', hshape⟩ hkr' hlrel' hlive' hllive'
      (by
        rw [putU_store]
        exact ConLecheX86.Prove.View.RBase.freshFor hsok.wf2.toWF (K.rbase hkept) rfl rfl hfok.2.1 hf1)
      q1 q2 q3 q4 rfl rfl rfl rfl (K.hbound hkept).1 ql1 ql2 qm1 qm2 rfl rfl
  have hsok'' : StoreImgOK2 (s1.putUF2 L2 fe false .infer h v).store img' := by
    rw [hst']; exact hsok'
  have hext' : σ.store.Ext (s1.putUF2 L2 fe false .infer h v).store := by
    rw [putU_store]; exact hext
  refine ⟨s1.putUF2 L2 fe false .infer h v, ⟨img', x.tv, x.env, k', x.hs⟩, ?_,
    ⟨hsok'', L.t_put htok hsok hsok'' hsp', L.env_put henv hsok hsok'' hsp', V.h_step hhok hext', hk'ok⟩,
    ⟨geom_of_put hsp, V.tGeom_refl _, rfl, rfl, hgeom⟩, hext', storePut_pads hsp', ?_⟩
  · show ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe false .infer h v σ =
      .ok ((), s1.putUF2 L2 fe false .infer h v)
    rw [ConLecheX86.F2.Prove.F7.Infer.Entry.putKept_of_kept rfl, putUMF2_runK]
    have : σ.freshFor fe h = some s1 := hf1
    rw [this]
  · have hm' : K.t1m k' = ConLecheX86.F2.Prove.F7.Infer.Entry.putM x.img.us (K.t1m x.kept) h v := by
      rw [ht1]
      unfold ConLecheX86.F2.Prove.Kept.TypePut.mAfterJ ConLecheX86.F2.Prove.F7.Infer.Entry.putM
      rw [if_neg Bool.false_ne_true, if_neg (by rw [hnr']; decide), hsm']
    have hx' : K.xi k' = K.xi x.kept := by
      rw [hxi]
      unfold ConLecheX86.F2.Prove.Kept.TypePut.xAfterJ
      rw [if_neg Bool.false_ne_true]
    have hl' : K.li k' = K.li x.kept := by
      rw [hli, lAfterJ_clear (x := xa) (img' := img') rfl hnr']
    rw [pre_putI K S B ⟨img', x.tv, x.env, k', x.hs⟩ lim φ M]
    unfold putFrameI
    dsimp only
    rw [hm', hx', hpi, hhi, hl', ht2, hrest S B, g1, g2, g3, g4, g5, g6]

end ConLecheX86.F2.Compose.Bridge.Kept
