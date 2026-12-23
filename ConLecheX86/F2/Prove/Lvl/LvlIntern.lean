import ConLecheX86.F2.Prove.Lvl.LvlLemmas
import ConLecheX86.F2.Prove.F5.MkAppNTables2
import ConLecheX86.F2.Store.InternC2Core

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Lvl.LvlC

open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 isL_of_decodeL)

set_option linter.unusedSimpArgs false in
/-- `internLHF2` on a successful `intern2` of a level node: the store replaced, nothing else. -/
theorem internLH_ok {σ : RState} {v : NodeL} {h : Handle} {st' : Store}
    (hi : σ.store.intern2 (.l v) = some (h, st')) :
    internLHF2 v σ = .ok (h, { σ with store := st' }) := by
  have hc : σ.store.internC2 (.l v) = some (h, st') := by rw [internC2_fixed rfl]; exact hi
  unfold internLHF2
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure,
    Except.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hc, hi]

/-- A level node made or found by `intern2` keeps `LsRel`. -/
theorem LsRel.intern {σ : RState} {img img' : StoreImg2} {v : NodeL} {h : Handle} {st' : Store}
    (hl : LsRel σ img.us) (hok : StoreImgOK2 σ.store img) (hk : σ.store.KidsOK (.l v))
    (hi : σ.store.intern2 (.l v) = some (h, st')) (hg : Grow2 img img') (hf : Fresh02 img img' h 2) :
    LsRel { σ with store := st' } img'.us := by
  have hwf := hok.wf2
  obtain ⟨-, hx, -, -⟩ := intern2_spec_WF2 hwf hk hi
  have hold : ∀ g, IsL σ.store g → img'.us.getD (g + 4) 0#32 = img.us.getD (g + 4) 0#32 := by
    intro g hlg
    have := IsL.span2 hwf hlg
    exact hg.old (g + 4) (by rw [hok.top]; omega)
  refine ⟨fun g hgl => ?_, fun g w hgw => (hl.dom g w hgw).ext hx, fun a b hab => ?_⟩
  · show σ.lsimp.get? g = dec32 (img'.us.getD (g + 4) 0#32).toNat
    rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
    · rw [hold g hgl]; exact hl.cell g hgl
    · by_cases hgt : g = placeU σ.store.top (.l v)
      · subst hgt
        have hpl := top_le_place σ.store.top (Node.l v)
        have hnone : σ.lsimp.get? (placeU σ.store.top (.l v)) = none := by
          cases hv : σ.lsimp.get? (placeU σ.store.top (.l v)) with
          | none => rfl
          | some w =>
            have := IsL.span2 hwf (hl.dom _ w hv)
            omega
        have h0 : u64At img'.us (placeU σ.store.top (.l v) + 2 * 2) = 0 := hf (by rw [hok.top]; exact hpl)
        have hlo := WordsU.u64At_lo img'.us (placeU σ.store.top (.l v) + 2 * 2)
        rw [h0] at hlo
        have e4 : placeU σ.store.top (.l v) + 2 * 2 = placeU σ.store.top (.l v) + 4 := by omega
        rw [e4] at hlo
        rw [hnone, ← hlo]; rfl
      · have hgl' : IsL σ.store g := by
          obtain ⟨w, hw⟩ := hgl
          refine ⟨w, ?_⟩
          unfold Store.viewL? at hw ⊢
          simp only [addNode2_node?, Ne.symm hgt, ↓reduceIte] at hw
          exact hw
        rw [hold g hgl']; exact hl.cell g hgl'
  · obtain ⟨lu, h1, h2⟩ := hl.back a b hab
    exact ⟨lu, decodeL_ext hx h1, decodeL_ext hx h2⟩

/-- The node a level `intern2` made has its cache word 0 (`Fresh02` at word 2). -/
theorem intern_fresh {σ : RState} {img img' : StoreImg2} {v : NodeL} {h : Handle} {st' : Store}
    (hok : StoreImgOK2 σ.store img) (hi : σ.store.intern2 (.l v) = some (h, st')) (hf : Fresh02 img img' h 2) :
    ∀ (g : Handle) (ent : Entry), st'.nodes[g]? = some ent → σ.store.nodes[g]? = none →
      ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 ent.node, u64At img'.us (g + 2 * w) = 0#64 ∨
        (w = 2 ∧ IsL st' g ∧ img'.us.getD (g + 5) 0#32 = 0#32) := by
  intro g ent h1 h2 w hw
  rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · rw [h1] at h2; exact absurd h2 (Option.some_ne_none _)
  · rw [addNode2_nodes] at h1
    split at h1
    · rename_i e
      subst e
      obtain rfl := Option.some.inj h1
      have hw2 : w = 2 := by
        cases v <;> simpa [ConLecheX86.F2.Prove.F7.cacheWords2, Node.small, ConLecheX86.Prove.F7.cacheWords] using hw
      subst hw2
      exact Or.inl (hf (by rw [hok.top]; exact top_le_place _ _))
    · rw [h1] at h2; exact absurd h2 (Option.some_ne_none _)

theorem LPost.intern {V : Tables2} {S : BitVec 64} {σ : RState} {img img' : StoreImg2} {vi' : V.Img} {v : NodeL}
    {h : Handle} {st' : Store} (hl : LsRel σ img.us) (hok : StoreImgOK2 σ.store img) (hk : σ.store.KidsOK (.l v))
    (hi : σ.store.intern2 (.l v) = some (h, st')) (hok' : StoreImgOK2 st' img') (hv : V.ok st' img' vi')
    (ha : V.acc S vi') (hg : Grow2 img img') (hf : Fresh02 img img' h 2) :
    LPost V S σ { σ with store := st' } img img' vi' :=
  ⟨hok', hv, ha, hl.intern hok hk hi hg hf, LGrow.of_grow hg, (intern2_spec_WF2 hok.wf2 hk hi).2.1, rfl,
    intern_fresh hok hi hf, by rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> rfl,
    by rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> rfl,
    by rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> rfl,
    ConLecheX86.Prove.View.storeStepR_intern2 hok.wf hk rfl hi⟩

end ConLecheX86.F2.Prove.Lvl.LvlC
