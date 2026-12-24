import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.TiledEnd2

open Kraken.X64

set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.Cap16.Top.Units

variable [XHost]

omit [XHost] in
/-- The image with other units from the top on is a growth of the image that makes nothing. -/
theorem grow_us {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us1 : List (BitVec 32)}
    (hlen : us1.length = img.us.length) (hag : ∀ j, j < st.top → us1.getD j 0 = img.us.getD j 0) :
    Grow2 img { img with us := us1 } :=
  ⟨hlen, fun j hj => hag j (by rw [← hok.top]; exact hj), Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **The store's image stands for the store at other units from the top on.** -/
theorem imgok_us {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us1 : List (BitVec 32)}
    (hlen : us1.length = img.us.length) (hag : ∀ j, j < st.top → us1.getD j 0 = img.us.getD j 0) :
    StoreImgOK2 st { img with us := us1 } := by
  have hp : ∀ top : Nat, ConLecheX86.Model.placeU top (.e (.app 0 0)) = top := fun _ => rfl
  have h := ConLecheX86.F2.Prove.Store.GenChunkMk.StoreImgOK2.pad (.e (.app 0 0)) hok us1 hlen
    (fun j hj => hag j (by rw [← hok.top]; exact hj)) (by rw [hp]; exact hok.wf2.top_le)
    (fun hlt => absurd hlt (by rw [hp]; exact Nat.lt_irrefl _))
  exact h

omit [XHost] in
/-- **The environment's view** at other units from the top on. -/
theorem envRep_us {st : Store} {img : StoreImg2} {W : EnvV} {e : ConLecheX86.Prove.Env.EnvImg}
    (hok : StoreImgOK2 st img) (hr : EnvRep st W img e) {us1 : List (BitVec 32)}
    (hlen : us1.length = img.us.length) (hag : ∀ j, j < st.top → us1.getD j 0 = img.us.getD j 0) :
    EnvRep st W { img with us := us1 } e :=
  ConLecheX86.F2.Prove.Env.EnvRep.of_step hok hr (ConLecheX86.Model.Store.Ext.refl st) rfl (grow_us hok hlen hag)
    (fun h v h1 h2 => by rw [h1] at h2; cases h2)

omit [XHost] in
/-- **The tiling** reads the units of its pads, all below its end. -/
theorem tiles_us {st : Store} {us us1 : List (BitVec 32)} {a b : Nat} (h : Tiles2 st us a b)
    (hag : ∀ j, j < b → us1.getD j 0 = us.getD j 0) : Tiles2 st us1 a b := by
  induction h with
  | refl a => exact .refl a
  | node a b ent he _ ih => exact .node a b ent he (ih hag)
  | pad a b ho hn hz ht ih =>
    refine .pad a b ho hn ?_ (ih hag)
    rw [hag a (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (ConLecheX86.Model.Store.Tiles2.le2 ht))]
    exact hz

/-! ## The other tables -/

/-- **`V` does not look at the arena's units from the top on.** -/
def AboveLaw (V : Tables2) : Prop :=
  ∀ {st : Store} {img : StoreImg2} {vi : V.Img} {us1 : List (BitVec 32)}, StoreImgOK2 st img →
    us1.length = img.us.length → (∀ j, j < st.top → us1.getD j 0 = img.us.getD j 0) →
    V.ok st img vi → V.ok st { img with us := us1 } vi

theorem above_storeT2 : AboveLaw storeT2 := fun hok _ hag h =>
  ⟨h.1, h.2.1, ConLecheX86.F2.Prove.Store.GenChunkMk.PayloadOK2.of_agree hok.wf2 h.2.2 hag⟩

theorem above_dlT {V : Tables2} (hV : AboveLaw V) : AboveLaw (ConLecheX86.F2.Compose.Bridge.dlT V) :=
  fun hok hlen hag h => ⟨hV hok hlen hag h.1, h.2⟩

theorem above_dwT {V : Tables2} (hV : AboveLaw V) : AboveLaw (ConLecheX86.F2.Compose.Bridge.dwT V) := by
  intro st img vi us1 hok hlen hag h
  refine ⟨hV hok hlen hag h.1, fun g hg => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, st.node? g = some (.n v) := by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hg
    have hi := ConLecheX86.Link.decodeN_inv hn
    cases n with
    | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN hi⟩
    | str p x => obtain ⟨_, _, hv, -⟩ := hi; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
    | num p k => obtain ⟨_, hv, -⟩ := hi; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  have hlt := ConLecheX86.F2.Prove.Env.name_word_lt_top2 hok.wf2 hv
  have e : u64At us1 (g + 4) = u64At img.us (g + 4) :=
    u64At_congr (fun m hm => hag m (by simp only [Handle] at *; omega))
  show (u64At us1 (g + 4)).toNat % 2 ^ 32 = 0 ↔ st.declOf g = 0
  rw [e]
  exact h.2 g hg

/-- The family with the promotion's memo: the memo's words are in the walk area, not in the arena. -/
theorem above_memT {V : Tables2} (hV : AboveLaw V) (src : Store) (gen : BitVec 32) (wb : BitVec 64) :
    AboveLaw (ConLecheX86.F2.Prove.Cap16.memT V src gen wb) :=
  fun hok hlen hag h => ⟨hV hok hlen hag h.1, h.2⟩

/-- **The family of the composition**. -/
theorem above_PV : AboveLaw (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.dlT storeT2)) :=
  above_dwT (above_dlT above_storeT2)

end ConLecheX86.F2.Prove.Cap16.Top.Units
