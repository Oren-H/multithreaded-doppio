import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafStep
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.F2.Roots.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Flush.Interns2
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Model2.RepairC2Back
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Model.Cap16 (agree_e)

namespace ConLecheX86.F2.Prove.Cap16.GoBignat
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16
open ConLecheX86.F2.Flush.Promote (CacheZero2)
open ConLecheX86.Prove.Cap16 (KeepsBelow)
open ConLecheX86.F2.Prove.Cap16.GoTable
open_if_ns ConLecheX86.F2.Prove.Cap16

/-! ## The model step -/

/-- **The bignat arm is a promotion.** The node at `h` of the READ store `src` (at or above the scratch base) is
the natural literal `n`; `st_mk_bignat`'s model `mkNatLitC2 n` (pad first, then find or add) returns `h'` in `st'`.
Then `h'` is a promotion of `h` out of `src`, from `st` to `st'`. -/
theorem promoted_bigNat {src st st' : Store} {sb h h' : Handle} {n : Nat} (hwf : st.WF2) (hwfS : src.WF)
    (hn : src.node? h = some (.e (.natLit n))) (hsb : sb ≤ h) (hm : st.mkNatLitC2 n = some (h', st')) :
    Promoted src st st' sb h h' := by
  have hi : st.internC2 (.e (.natLit n)) = some (h', st') := hm
  have hk : st.KidsOK (.e (.natLit n)) := trivial
  obtain ⟨hwf', hx', hN', -⟩ := ConLecheX86.Model.Store.internC2_spec_WF2 hwf hk hi
  have hkeep : KeepsBelow st st' sb := by
    intro k _ hk2
    have hne : ¬ placeU st.top (.e (.natLit n)) = k := by
      intro he
      have h1 : st.top ≤ k := he ▸ top_le_place st.top (.e (.natLit n))
      exact Nat.not_le.mpr hk2 h1
    rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
    · rfl
    · rfl
    · rw [ConLecheX86.Link.addNode2_nodes, if_neg hne]
  have hlive : h' < st'.top := by
    have hN2 := hN'
    simp only [Store.node?, Option.map_eq_some_iff] at hN2
    obtain ⟨ent, he, -⟩ := hN2
    exact hwf'.toWF.lt_top he
  have hag : ConLecheX86.Cap16.denoteAgree src st' h h' := by
    refine agree_e hn hN' ?_
    have hnew : st'.decodeE h' = some (ConLeche.Expr.lit (.natVal n)) :=
      decodeE_view_lt (viewE_of_node hN') (hwf'.toWF.kids_lt hN')
    have hold : src.decodeE h = some (ConLeche.Expr.lit (.natVal n)) :=
      decodeE_view_lt (viewE_of_node hn) (hwfS.kids_lt hn)
    rw [hnew, hold]
  exact { wf := hwf', ext := hx', keeps := hkeep,
          packed := fun hp => ConLecheX86.Model.Store.TiledS2.of_internC2_below
            (ConLecheX86.Model.Store.WF2.nodesBelow2 hwf) hi hp,
          grows := ConLecheX86.Link.Kept.intern_growsC2 hwf.toWF hk hi, live := hlive, agree := hag }

/-! ## The name-word clause across a chunk maker -/

/-- **`internC2` keeps the name-word clause** (`GoLeafArms.nwZero_intern` over `internC2`): a found node leaves the
nodes as they were (a fixed kind: the same store; a chunk: `padTop2`, the same nodes), so every name node is old and
keeps its word (`nw_old`); an added node is the maker's own, whose word 2 the maker's `Fresh02 _ _ _ 2` zeroes. -/
theorem nwZero_internC2 {st0 st1 st2 : Store} {img1 img2 : StoreImg2} {v' : Node} {h' : Handle}
    (hi : st1.internC2 v' = some (h', st2)) (hwf1 : st1.WF) (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2)
    (hfresh : ∀ v, v' = .n v → Fresh02 img1 img2 h' 2) (h1 : GoLeafArms.NwZero st0 st1 img1) :
    GoLeafArms.NwZero st0 st2 img2 := by
  intro h v hn2 hn0
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact GoLeafArms.nw_old hwf1 hok1 hgr hn2 (h1 h v hn2 hn0)
  · rw [ConLecheX86.Model.Store.hitSt_node?] at hn2
    exact GoLeafArms.nw_old hwf1 hok1 hgr hn2 (h1 h v hn2 hn0)
  · rw [ConLecheX86.Link.addNode2_node?] at hn2
    split at hn2
    · rename_i heq
      subst heq
      have hv : v' = .n v := Option.some.inj hn2
      have hf := hfresh v hv (by rw [hok1.top]; exact top_le_place _ _)
      unfold ConLecheX86.F2.Prove.Env.nw
      rw [show placeU st1.top v' + 4 = placeU st1.top v' + 2 * 2 from rfl, hf]
      simp [ConLecheX86.Prove.Store.fld]
    · exact GoLeafArms.nw_old hwf1 hok1 hgr hn2 (h1 h v hn2 hn0)

/-! ## The cache clause across a chunk maker -/

/-- **`internC2` keeps the cache clause** (`GoLeafArms.cz_intern` over `internC2`): an old node keeps its units
(`cz_old`); after a found chunk (`padTop2`) every node is old, so it lies below the old top (`cz_span`) and no node
sits in `[st1.top, placeU st1.top v')`; an added node is the maker's own at `placeU st1.top v'`, whose cache words
the maker's `Fresh02` zeroes. -/
theorem cz_internC2 {st1 st2 : Store} {img1 img2 : StoreImg2} {v' : Node} {h' : Handle} {P : Nat}
    (hi : st1.internC2 v' = some (h', st2)) (hwf1 : st1.WF) (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2)
    (hfr2 : ((∃ e, v' = .e e ∧ (Node.e e).small = false) ∨ (∃ l, v' = .l l) ∨ (∃ v, v' = .n v)) →
      Fresh02 img1 img2 h' 2)
    (hfr3 : (∃ n us, v' = .e (.const n us)) → Fresh02 img1 img2 h' 3)
    (h1 : CacheZero2 st1 img1.us P) : CacheZero2 st2 img2.us P := by
  have h1' := GoLeafArms.cz_old hwf1 hok1 hgr h1
  have hlt_of : ∀ (g : Nat) (w : Node), st1.node? g = some w → g < st1.top := fun g w hw => by
    have hsp := (GoLeafArms.cz_span hwf1 hw).2
    have := Node.words_pos w
    omega
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact h1'
  · intro h hP _
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · simp only [ConLecheX86.Model.Store.hitSt_node?] at hk
      have hlt : h < st1.top := by
        rcases hk with ⟨e, hn, _⟩ | ⟨l, hn⟩ | ⟨v, hn⟩
        · exact hlt_of _ _ hn
        · exact hlt_of _ _ hn
        · exact hlt_of _ _ hn
      exact (h1' h hP hlt).1 hk
    · simp only [ConLecheX86.Model.Store.hitSt_node?] at hk
      obtain ⟨n, us, hn⟩ := hk
      exact (h1' h hP (hlt_of _ _ hn)).2 ⟨n, us, hn⟩
  · intro h hP ht
    have hle : img1.top ≤ placeU st1.top v' := by rw [hok1.top]; exact top_le_place _ _
    by_cases heq : placeU st1.top v' = h
    · subst heq
      have hn0 := ConLecheX86.Link.addNode2_node? st1 v' (placeU st1.top v')
      rw [if_pos rfl] at hn0
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · have hf := hfr2 (by
          rcases hk with ⟨e, he, hs⟩ | ⟨l, hl⟩ | ⟨v, hv⟩
          · rw [hn0] at he; exact Or.inl ⟨e, Option.some.inj he, hs⟩
          · rw [hn0] at hl; exact Or.inr (Or.inl ⟨l, Option.some.inj hl⟩)
          · rw [hn0] at hv; exact Or.inr (Or.inr ⟨v, Option.some.inj hv⟩)) hle
        exact hf
      · obtain ⟨n, us, hc⟩ := hk
        rw [hn0] at hc
        exact hfr3 ⟨n, us, Option.some.inj hc⟩ hle
    · have hnode := ConLecheX86.Link.addNode2_node? st1 v' h
      rw [if_neg heq] at hnode
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · rw [hnode] at hk
        have hlt : h < st1.top := by
          rcases hk with ⟨e, hn, _⟩ | ⟨l, hn⟩ | ⟨v, hn⟩
          · exact hlt_of _ _ hn
          · exact hlt_of _ _ hn
          · exact hlt_of _ _ hn
        exact (h1' h hP hlt).1 hk
      · rw [hnode] at hk
        obtain ⟨n, us, hn⟩ := hk
        exact (h1' h hP (hlt_of _ _ hn)).2 ⟨n, us, hn⟩

/-! ## The five clauses after a chunk maker -/

end ConLecheX86.F2.Prove.Cap16.GoBignat
