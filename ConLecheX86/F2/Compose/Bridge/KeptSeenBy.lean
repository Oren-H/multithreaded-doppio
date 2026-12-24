import ConLecheX86.F2.Compose.Bridge.KeptSeen
import ConLecheX86.Hand.Link.SeenBy
import ConLecheX86.Hand.Prove.Kept.XSeenByLink
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Hand.Model.SeenBy

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Hand.Model.SeenBy (markOf seenByAns seenByPut xSeenByH xSeenByH_run)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

/-! ## The mark changes only `xrec` -/

/-- The mark's state is the old one with its `xrec` replaced. -/
theorem seenByPut_eq (s : RState) (h : Handle) (i : Nat) : seenByPut s h i = { s with xrec := (seenByPut s h i).xrec } := by
  unfold seenByPut
  split
  · exact ConLecheX86.Link.RState.xPut_eq s h _
  · rfl

theorem seenByPut_store (s : RState) (h : Handle) (i : Nat) : (seenByPut s h i).store = s.store := by
  rw [seenByPut_eq]

theorem seenByPut_t1 (s : RState) (h : Handle) (i : Nat) : (seenByPut s h i).t1 = s.t1 := by
  rw [seenByPut_eq]

theorem seenByPut_t2 (s : RState) (h : Handle) (i : Nat) : (seenByPut s h i).t2 = s.t2 := by
  rw [seenByPut_eq]

theorem seenByPut_loc (s : RState) (h : Handle) (i : Nat) : (seenByPut s h i).loc = s.loc := by
  rw [seenByPut_eq]

theorem seenByPut_lgen (s : RState) (h : Handle) (i : Nat) : (seenByPut s h i).lgen = s.lgen := by
  rw [seenByPut_eq]

theorem seenByPut_localLog (s : RState) (h : Handle) (i : Nat) : (seenByPut s h i).localLog = s.localLog := by
  rw [seenByPut_eq]

/-- The mark keeps both memo sets (`memos_xPut_mark`). -/
theorem seenByPut_memos (s : RState) (h : Handle) (i : Nat) (e : Bool) : (seenByPut s h i).memos e = s.memos e := by
  unfold seenByPut
  split
  · exact ConLecheX86.Hand.Link.SeenBy.memos_xPut_mark s _ h e
  · rfl

/-- The mark keeps the PAIR's relation. -/
theorem PairRel.seenByPut {s : RState} {p : PairImg} {q : ConLecheX86.F2.Prove.Kept.PairHome.HImg} (hr : PairRel s p q) (h : Handle) (i : Nat) : PairRel (seenByPut s h i) p q := by
  rw [seenByPut_eq]
  exact hr.congr rfl rfl rfl

/-- The mark keeps no new head form. -/
theorem seenByPut_getW {s : RState} {h : Handle} {i : Nat} {p q : Handle} (hw : (seenByPut s h i).getW p = some q) : s.getW p = some q := by
  unfold seenByPut at hw
  split at hw
  · exact getW_mark hw
  · exact hw

/-- The mark keeps every stored answer live. -/
theorem memoLive_seenByPut {s : RState} (hl : MemoLive s) (h : Handle) (i : Nat) : MemoLive (seenByPut s h i) := by
  refine ⟨fun e sl k v hg => ?_, hl.2.mono (fun _ _ h => seenByPut_getW h) (by rw [seenByPut_store]; exact Store.Ext.refl _)⟩
  rw [seenByPut_memos] at hg
  rw [seenByPut_store]
  exact hl.1 e sl k v hg

/-- `kr_x_seen_by`'s answer is at most 2. -/
theorem seenBy_ans_le (x : ConLecheX86.Hand.Prove.Kept.XSeenBy.Args) : ConLecheX86.Hand.Prove.Kept.XSeenBy.ans x ≤ 2 := by
  unfold ConLecheX86.Hand.Prove.Kept.XSeenBy.ans
  split
  · decide
  · split
    · split
      · decide
      · split
        · decide
        · split <;> decide
    · split <;> decide

variable {V : ConLecheX86.F2.Prove.F7.KView} [XHost] {L2 : ConLecheX86.Model.Lim2}

/-- The ghost of a `kr_x_seen_by` call at the knot image `x`: the arena's units, the X-map, the key, the asker's number. -/
abbrev seenByArgs (K : KeptKRel L2 V) (x : ConLecheX86.F2.Prove.F7.KImg V) (h i : Nat) :
    ConLecheX86.Hand.Prove.Kept.XSeenBy.Args :=
  ⟨x.img.us, K.xi x.kept, h, i⟩

theorem seenBy_next (K : KeptKRel L2 V) {fe : ConLecheX86.Model.EnvV} {x : ConLecheX86.F2.Prove.F7.KImg V} {σ : RState} (h i : Nat) (hrep : ConLecheX86.F2.Prove.F7.KRep V fe x σ)
    (hlive : ConLecheX86.Prove.F7.LiveE σ.store h) :
    ∃ x' : ConLecheX86.F2.Prove.F7.KImg V, ConLecheX86.F2.Prove.F7.KRep V fe x' (seenByPut σ h i) ∧ ConLecheX86.F2.Prove.F7.KGeom V x x' ∧
      ConLecheX86.Hand.Prove.Kept.XSeenBy.ans (seenByArgs K x h i) = seenByAns σ h i ∧ ConLecheX86.F2.Prove.F7.KPadsKept σ.store (seenByPut σ h i).store x.img x'.img ∧
      ∀ (S B lim : BitVec 64) (φ : Nat) (e : Bool) (M : SepProp), (ConLecheX86.F2.Prove.F7.KCells V S B x' ∗ KnotWords S lim φ e ∗ emp ∗ M) =
        ((X86WP.Heap.pointsToWords32 B x.img.us ∗ XCells S (ConLecheX86.Hand.Prove.Kept.XSeenBy.after (seenByArgs K x h i))) ∗ seenFrame K S B x lim φ e M) := by
  obtain ⟨hsi, htok, henv, hhok, hkept⟩ := id hrep
  obtain ⟨hne, -, hcap, hlt, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  have hkr := K.krel hkept
  have hn : ConLecheX86.F2.Prove.Kept.nres x.img.us h = !σ.store.resBit h :=
    ConLecheX86.F2.Prove.Kept.nres_eq_res hsi (ConLecheX86.Link.decodeE_isSome_of_view hsi.wf2.toWF (Option.get_mem hlive))
  have hst := seenByPut_store σ h i
  have hans := ConLecheX86.Hand.Prove.Kept.XSeenBy.ans_eq_seenByAns hkr.x i hh32 hn
  have hkr' : KRel L2 (seenByPut σ h i) x.img.us (K.t1m x.kept) (K.t2m x.kept)
      (ConLecheX86.Hand.Prove.Kept.XSeenBy.after (seenByArgs K x h i)) (K.pi x.kept) (K.hi x.kept) :=
    ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.congr hkr.t12 (seenByPut_t1 _ _ _) (seenByPut_t2 _ _ _) hst (by rw [seenByPut_eq]),
      ConLecheX86.Hand.Prove.Kept.XSeenBy.rel_seenByPut hkr.x i hh32 hne hn, PairRel.seenByPut hkr.pair h i⟩
  have hstep : PutStep σ (seenByPut σ h i) x.img x.img := by
    refine ⟨?_, ?_⟩
    · rw [hst]; exact storePut_refl _ _
    · rw [seenByPut_eq σ h i]
  have hlrel' : LocRel (seenByPut σ h i) (K.li x.kept) :=
    LocRel.of_eq (K.lrel hkept) (seenByPut_loc _ _ _) (seenByPut_lgen _ _ _) (seenByPut_localLog _ _ _)
  have hllive' : LocLive (seenByPut σ h i) :=
    LocLive.of_loc (K.llive hkept) (seenByPut_loc _ _ _) (by rw [hst]; exact ext_refl _)
  have hrb' : ConLecheX86.Prove.View.RBase (seenByPut σ h i).store fe := by
    rw [hst]; exact K.rbase hkept
  have hg : (ConLecheX86.Hand.Prove.Kept.XSeenBy.after (seenByArgs K x h i)).mbase = (K.xi x.kept).mbase ∧
      (ConLecheX86.Hand.Prove.Kept.XSeenBy.after (seenByArgs K x h i)).slots.length = (K.xi x.kept).slots.length ∧
      ((ConLecheX86.Hand.Prove.Kept.XSeenBy.after (seenByArgs K x h i)).rbase, (ConLecheX86.Hand.Prove.Kept.XSeenBy.after (seenByArgs K x h i)).base2) =
        ((K.xi x.kept).rbase, (K.xi x.kept).base2) ∧
      (ConLecheX86.Hand.Prove.Kept.XSeenBy.after (seenByArgs K x h i)).recs.length = (K.xi x.kept).recs.length := by
    unfold ConLecheX86.Hand.Prove.Kept.XSeenBy.after
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ConLecheX86.Compose.Bridge.Kept.putK_geom _ _ _ _
  obtain ⟨g1, g2, g3, g4⟩ := hg
  obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1, ht2, hrest⟩ :=
    K.back hkept hsi hstep hkr' hlrel' (memoLive_seenByPut (K.live hkept) h i) hllive' hrb'
      g1 g2 g3 g4 rfl rfl rfl rfl (K.hbound hkept).1 rfl rfl rfl rfl rfl rfl
  refine ⟨⟨x.img, x.tv, x.env, k', x.hs⟩, ⟨by rw [hst]; exact hsi, by rw [hst]; exact htok, by rw [hst]; exact henv, by rw [hst]; exact hhok, hk'ok⟩,
    ⟨(kgeom_refl x).1, V.tGeom_refl _, rfl, rfl, hgeom⟩, hans, fun _ _ _ => rfl, fun S B lim φ e M => ?_⟩
  rw [pre_seen K S B ⟨x.img, x.tv, x.env, k', x.hs⟩ lim φ e]
  unfold seenFrame
  dsimp only
  rw [hxi, hpi, hhi, hli, ht1, ht2, hrest]

/-! ## `kr_x_seen_by` meets its knot form -/

end ConLecheX86.F2.Compose.Bridge.Kept
