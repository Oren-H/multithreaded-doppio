import ConLecheX86.Hand.Compose.DefeqPairKept
import ConLecheX86.Hand.Prove.F7.DefeqPairPut
import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.Compose.Bridge.KeptPut
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open ConLecheX86.Hand.Prove.F7.DefeqPair

namespace ConLecheX86.Hand.Compose.DefeqPairKept

open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel storePut_refl)
open ConLecheX86.Compose.Bridge.Kept (PutShape MemoLive memoLive_iff liveU_putBRaw headLam_pairOnly)

/-- The lasting write changes the pairs' table alone. -/
theorem putBRaw_only (σ : RState) (e : Bool) (k : Handle × Handle) (r : Bool) : ConLecheX86.Link.PairOnly σ (σ.putBRaw e k r) := ConLecheX86.Link.RState.putWay_only σ e false k r

theorem putBRaw_shape (σ : RState) (e : Bool) (k : Handle × Handle) (r : Bool) : PutShape σ (σ.putBRaw e k r) := by
  have h := putBRaw_only σ e k r
  unfold ConLecheX86.Link.PairOnly at h
  unfold PutShape
  rw [h]

variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

/-- **The lasting write in a knot view with a kept-table relation.** -/
theorem pairPutI_of_kept (K : KeptKRel L2 V)
    (hgeo : ∀ {k k' : V.Kept}, V.keptGeom k k' → (K.pi k').base = (K.pi k).base ∧ (K.pi k').ws.length = (K.pi k).ws.length) :
    PairPutI V (pairOfKept K) where
  geom h := hgeo h
  put := by
    intro fe x σ e a b r hrep hla hlb y hy
    obtain ⟨hsok, htok, henv, hhok, hkept⟩ := id hrep
    obtain ⟨hane, ha3, hcap, -, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hla
    obtain ⟨-, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hlb
    have hkr := K.krel hkept
    obtain ⟨hpr, -⟩ := hkr.pair.put (Nat.pos_of_ne_zero hane) (by omega) hb32 e false r (t := e.toNat) rfl hy
    have ho := putBRaw_only σ e (a, b) r
    have hst : (σ.putBRaw e (a, b) r).store = σ.store := ho.store
    unfold ConLecheX86.Link.PairOnly at ho
    obtain ⟨hl1, hl2, hl3⟩ : (σ.putBRaw e (a, b) r).loc = σ.loc ∧ (σ.putBRaw e (a, b) r).lgen = σ.lgen ∧ (σ.putBRaw e (a, b) r).localLog = σ.localLog := by
      rw [ho]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨g1, g2, g3, g4⟩ := hy.geom hkr.pair.ok.rel
    obtain ⟨hb1, hb2⟩ := K.hbound hkept
    have hnum : y.h.num + fe.ovl.length ≤ ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT + C_OVL := by
      rcases hy.cap with h | h
      · rw [h]; exact hb1
      · exact Nat.add_le_add h hb2
    have hkr' : ConLecheX86.F2.Prove.Kept.KRel L2 (σ.putBRaw e (a, b) r) x.img.us (K.t1m x.kept) (K.t2m x.kept) (K.xi x.kept) y.p y.h :=
      ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.putBRaw hkr.t12 _ _ _, hkr.x.putBRaw _ _ _, hpr⟩
    obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1', ht2', hrest⟩ :=
      K.back hkept hsok ⟨by rw [hst]; exact storePut_refl _ _, putBRaw_shape _ _ _ _⟩ hkr' (LocRel.of_eq (K.lrel hkept) hl1 hl2 hl3)
        ((memoLive_iff _).2 ⟨liveU_putBRaw ((memoLive_iff _).1 (K.live hkept)).1 e (a, b) r, headLam_pairOnly (K.live hkept).2 (putBRaw_only σ e (a, b) r)⟩) (LocLive.of_loc (K.llive hkept) hl1 (by rw [hst]; exact Store.Ext.refl _))
        (by rw [hst]; exact K.rbase hkept) rfl rfl rfl rfl g1 g2 g3 g4 hnum rfl rfl rfl rfl rfl rfl
    refine ⟨k', hpi, hhi, ⟨?_, ?_, ?_, ?_, hk'ok⟩, hgeom, fun S B => ?_⟩
    · rw [hst]; exact hsok
    · rw [hst]; exact htok
    · rw [hst]; exact henv
    · rw [hst]; exact hhok
    · show XCells S (K.xi k') ∗ LGCells S (K.li k') ∗ T1MCells S (K.t1m k') ∗ T2MCells S (K.t2m k') ∗ K.rest S B k' = _
      rw [hxi, hli, ht1', ht2', hrest]; rfl

/-- **`defeq`'s lasting write at the whole view.** -/
theorem pairPutI_whole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    PairPutI (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (pairOfKept (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L)) :=
  pairPutI_of_kept (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L) (fun h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩)

end ConLecheX86.Hand.Compose.DefeqPairKept
