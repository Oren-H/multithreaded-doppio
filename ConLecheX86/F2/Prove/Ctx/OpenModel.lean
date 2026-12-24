import ConLecheX86.F2.Prove.Ctx.CtxOpenC
import ConLecheX86.F2.Prove.Ctx.CtxSteps

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx

/-- What makers of variables leave of the store and its image. -/
structure Made (st₀ : Store) (img₀ : StoreImg2) (st : Store) (img : StoreImg2) : Prop where
  ok : StoreImgOK2 st img
  grow : Grow2 img₀ img
  ext : Store.Ext st₀ st
  pads : Store.PadsOK2 st₀ img₀.us → Store.PadsOK2 st img.us
  /-- a made node lies whole below the top, its cache words are 0 -/
  new : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st₀.nodes[h]? = none → h + 6 ≤ img.top ∧ u64At img.us (h + 4) = 0#64

variable {st₀ st₁ st₂ : Store} {img₀ img₁ img₂ : StoreImg2} {i T v : Nat}

theorem grow_trans {a b c : StoreImg2} (h : Grow2 a b) (h' : Grow2 b c) : Grow2 a c := ConLecheX86.Prove.Store.Grow2.comp h h'

/-- **One maker of a variable.** -/
theorem Made.one (hok₀ : StoreImgOK2 st₀ img₀) (hT : (st₀.decodeE T).isSome) (hi : st₀.internE2 (.fvar i T) = some (v, st₁)) (hok : StoreImgOK2 st₁ img₁)
    (hg : Grow2 img₀ img₁) (hf : Fresh02 img₀ img₁ v 2) (hp : Store.PadsOK2 st₀ img₀.us → Store.PadsOK2 st₁ img₁.us) :
    Made st₀ img₀ st₁ img₁ ∧ st₁.viewE? v = some (.fvar i T) := by
  obtain ⟨-, hX, hN, -⟩ := intern2_spec (v := .e (.fvar i T)) hok₀.wf (by simp only [KidsOK]; exact hT) hi
  refine ⟨⟨hok, hg, hX, hp, ?_⟩, viewE_of_node hN⟩
  intro h ent hent hnone
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, hv, hst⟩
  · rw [hnone] at hent; exact absurd hent (by simp)
  · have hh : h = v := by
      by_cases e : h = v
      · exact e
      · exfalso
        rw [hst] at hent
        unfold addNode2 at hent
        simp only [Std.HashMap.getElem?_insert] at hent
        rw [hv] at e
        simp [Ne.symm e, hnone] at hent
    subst hh
    refine ⟨?_, hf (by rw [hok₀.top, hv]; exact top_le_place _ _)⟩
    have hs := (hok.wf2.span h ent hent).2
    have hn : ent.node = .e (.fvar i T) := by
      obtain ⟨e', he', hen⟩ := node?_eq_some hN
      rw [hent] at he'; cases he'; exact hen
    rw [hn] at hs
    rw [hok.top]
    exact hs

/-- **Two makers, one behind the other.** -/
theorem Made.trans (h₁ : Made st₀ img₀ st₁ img₁) (h₂ : Made st₁ img₁ st₂ img₂) : Made st₀ img₀ st₂ img₂ where
  ok := h₂.ok
  grow := grow_trans h₁.grow h₂.grow
  ext := h₁.ext.trans h₂.ext
  pads := fun h => h₂.pads (h₁.pads h)
  new := by
    intro h ent hent hnone
    cases h1 : st₁.nodes[h]? with
    | none => exact h₂.new h ent hent h1
    | some e₁ =>
      obtain ⟨hs, hz⟩ := h₁.new h e₁ h1 hnone
      have hl : ∀ j, j < h + 6 → img₂.us.getD j 0 = img₁.us.getD j 0 := fun j hj => h₂.grow.old j (Nat.lt_of_lt_of_le hj hs)
      refine ⟨Nat.le_trans hs h₂.grow.top, ?_⟩
      rw [← hz]
      unfold u64At
      rw [hl (h + 4 + 1) (Nat.lt_succ_self _), hl (h + 4) (by exact Nat.lt_succ_of_lt (Nat.lt_succ_self _))]

/-! ## The place words -/

theorem CtxPlaces.padTo {l : List Handle} {us : List (BitVec 32)} (h : CtxPlaces l us) (d : Nat) : CtxPlaces (padTo l d) us := by
  intro p w hp h0
  refine h p w ?_ h0
  unfold ConLecheX86.Model.padTo at hp
  rcases Nat.lt_or_ge p (l.take d).length with hl | hl
  · rw [List.getElem?_append_left hl] at hp
    rw [List.length_take] at hl
    rwa [List.getElem?_take_of_lt (by omega)] at hp
  · rw [List.getElem?_append_right hl] at hp
    exact absurd (List.eq_of_mem_replicate (List.mem_of_getElem? hp)) h0

/-- A grown image keeps the place words of the names given. -/
theorem CtxPlaces.grow {st : Store} {l : List Handle} {lows : List Nat} {top : BitVec 64} {ws : List (BitVec 32)} {img img' : StoreImg2} (h : CtxPlaces l img.us)
    (hT : CtxTab st l lows top ws) (hok : StoreImgOK2 st img) (hg : Grow2 img img') : CtxPlaces l img'.us := by
  intro p w hp h0
  obtain ⟨T, -, hv⟩ := hT.ty hp h0
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (node?_of_viewE hv)
  have hs := (hok.wf2.span w ent hent).2
  rw [hev, ← hok.top] at hs
  have hs' : w + 6 ≤ img.top := hs
  have e := hg.old (w + 5) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hs')
  rw [show (0#32 : BitVec 32) = 0 from rfl, e]
  exact h p w hp h0

/-! ## What a growing store and the nest's place before keep -/

/-- The counts of the names given are the same in a store that has grown. -/
theorem CtxTab.count_ext {st st' : Store} {l : List Handle} {lows : List Nat} {top : BitVec 64} {ws : List (BitVec 32)} (h : CtxTab st l lows top ws) (hx : Store.Ext st st')
    (p : Nat) (T : Handle) : tyCount st' l p T = tyCount st l p T := by
  unfold tyCount
  apply List.countP_congr
  intro v hv
  by_cases h0 : v = 0
  · simp [h0]
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take hv)
    obtain ⟨T', hT'⟩ := h.name q v hq h0
    have e : st'.varTy v = st.varTy v := by unfold Store.varTy; rw [hT', hx.viewE? hT']
    rw [e]

/-- **The least handle of the nest up to the place before `d`** stands in that place's fourth word. -/
theorem CtxTab.before {st : Store} {l : List Handle} {lows : List Nat} {top : BitVec 64} {ws : List (BitVec 32)} {d : Nat} {w : Handle}
    (h : CtxTab st (padTo l d) (padTo lows d) top ws) (hl : lows.length = l.length) (h0 : 0 < d) (hw : l[d - 1]? = some w) (hz : w ≠ 0) :
    lows[d - 1]?.getD 0 = cwd ws (d - 1) 3 := by
  have hlt : d - 1 < l.length := by
    rcases Nat.lt_or_ge (d - 1) l.length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at hw; exact absurd hw (by simp)
  have e : ∀ (k : List Nat), k.length = l.length → (padTo k d)[d - 1]? = k[d - 1]? := by
    intro k hk
    rw [padTo_le (by omega), List.getElem?_take_of_lt (by omega)]
  have := h.low (d - 1) w (by rw [e l rfl]; exact hw) hz
  rw [e lows hl] at this
  rw [this]; rfl

/-! ## The model's opening -/

variable {opened : List Handle} {d : Nat}

theorem openS_first (hd : d < 65536) (hi : st₀.internE2 (.fvar nameBase T) = some (v, st₁)) (hn : nameCount st₁ opened d T = 0) : openS st₀ opened d T = some (v, st₁) := by
  unfold openS
  simp [hd, hi, hn]

theorem openS_again {v₀ : Handle} (hd : d < 65536) (hi : st₀.internE2 (.fvar nameBase T) = some (v₀, st₁)) (hn : nameCount st₁ opened d T ≠ 0)
    (hj : st₁.internE2 (.fvar (nameBase + nameCount st₁ opened d T) T) = some (v, st₂)) : openS st₀ opened d T = some (v, st₂) := by
  unfold openS
  simp [hd, hi, hn, hj]

/-- The names given up to `d`, in the form of the contract. -/
theorem openedAt_near (hd : d < 65536) : openedAt opened d v = padTo opened d ++ [v] := by unfold openedAt; simp [hd]

theorem lowsAt_near {lows : List Nat} {first : Bool} (hd : d < 65536) : lowsAt lows d v first = padTo lows d ++ [if first then v else min v (lows[d - 1]?.getD 0)] := by
  unfold lowsAt; simp [hd]

/-- The count reads the first `d` places alone; the empty ones behind them are no names. -/
theorem nameCount_padTo {st : Store} (hwf : st.WF) : nameCount st opened d T = tyCount st (padTo opened d) (padTo opened d).length T := by
  rw [tyCount_eq hwf]
  unfold nameCount
  rw [List.take_length]
  unfold padTo
  rw [List.countP_append]
  have : (List.replicate (d - opened.length) (0 : Handle)).countP (fun v => decide (st.varTy v = some T)) = 0 := by
    rw [List.countP_eq_zero]
    intro w hw
    rw [List.eq_of_mem_replicate hw, varTy_zero hwf]
    simp
  omega

end ConLecheX86.F2.Prove.Ctx
