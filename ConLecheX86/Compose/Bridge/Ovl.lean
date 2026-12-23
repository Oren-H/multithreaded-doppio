import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.Blk.InstallView
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Compose.LinkF8.Ct
import ConLecheX86.Compose.LinkF8.CtCross
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Prove.Kept.ModelT12
import ConLecheX86.Compose.Bridge.KeptLbv
import ConLecheX86.Prove.View.LitView
import ConLecheX86.Tactic.XentU2
import X86WP.Mech.Conseq
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf

namespace ConLecheX86.Compose.Bridge

/-! ## The model: the lookup facts at the new view -/

/-- A push keeps a fact of every found constant when the pushed constant has it. -/
theorem ovl_found_push {P : CInfoH → Prop} {st : Store} {fe : EnvV} {c : CInfoH}
    (h : ∀ n c', fe.findV st n = some c' → P c') (hc : P c) :
    ∀ n c', (fe.pushOvl c).findV st n = some c' → P c' := by
  intro n c' hf
  cases hb : (c.cv.name == n)
  · simp only [EnvV.findV, EnvV.pushOvl, List.find?_cons, hb] at hf
    exact h n c' hf
  · simp only [EnvV.findV, EnvV.pushOvl, List.find?_cons, hb, Option.some.injEq] at hf
    subst hf; exact hc

/-- A name handle that decodes is a NAME node. -/
theorem ovl_isName_of_live {st : Store} {h : Handle} (hl : LiveNm st h) : IsNameN st h := by
  unfold LiveNm at hl
  cases hn : st.node? h with
  | none =>
    unfold Store.decodeN at hl
    simp only [Store.viewN?, hn] at hl
    exact absurd hl (by decide)
  | some nd =>
    cases nd with
    | n v => exact ⟨v, hn⟩
    | _ =>
      unfold Store.decodeN at hl
      simp only [Store.viewN?, hn] at hl
      exact absurd hl (by decide)

/-- The common data of a live constant (`CVLiveN`) on a well-formed store: its type decodes, its name and its level
parameters are NAME nodes. -/
theorem ovl_cv_of_live {st : Store} (hwf : st.WF) {cv : CValH} (h : G2.CVLiveN st cv) :
    (st.decodeE cv.type).isSome = true ∧ IsNameN st cv.name ∧ ∀ p ∈ cv.lps, IsNameN st p := by
  obtain ⟨⟨-, ht⟩, hn, hp⟩ := h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
  exact ⟨ConLecheX86.Link.decodeE_isSome_of_view hwf hw, ovl_isName_of_live hn,
    fun p hm => ovl_isName_of_live (hp p hm)⟩

/-- The common data of a live constant decodes: its name and its level parameters (`ConstDecs`' first two parts). -/
theorem ovl_decs_of_live {st : Store} {cv : CValH} (h : G2.CVLiveN st cv) :
    (st.decodeN cv.name).isSome = true ∧ ∀ p ∈ cv.lps, (st.decodeN p).isSome = true :=
  ⟨h.2.1, h.2.2⟩

/-- **The caller's fact for a push** (`ovlPushICN`'s `PushOK`): a record that `ib_crec_make` made from a descriptor
(`DescAt`, kinds IND, CTOR, REC without rules) whose handles are live (`CInfoLive`), on a well-formed store. -/
theorem ovl_pushOK_of_desc {b : Blk} {R : RO} {W : G2.WR} {dw : List (BitVec 64)} {st : Store} (hwf : st.WF) :
    ∀ {c : CInfoH}, G2.DescAt b R W dw c → G2.CInfoLive st c → G2.PushOK st c
  | .indInfo _ _, _, ⟨hcv, ha, hc⟩ => by
    obtain ⟨ht, hn, hp⟩ := ovl_cv_of_live hwf hcv
    obtain ⟨hdn, hdp⟩ := ovl_decs_of_live hcv
    exact ⟨⟨fun h hm => ovl_isName_of_live (hc h hm), fun h hm => ovl_isName_of_live (ha h hm)⟩, ht,
      ⟨hn, hp, trivial⟩, hdn, hdp, (fun _ _ _ hd => nomatch hd), fun _ _ _ _ _ hd => nomatch hd⟩
  | .ctorInfo _ _ _ _, _, ⟨hcv, hT⟩ => by
    obtain ⟨ht, hn, hp⟩ := ovl_cv_of_live hwf hcv
    obtain ⟨hdn, hdp⟩ := ovl_decs_of_live hcv
    exact ⟨ovl_isName_of_live hT, ht, ⟨hn, hp, trivial⟩, hdn, hdp, (fun _ _ _ hd => nomatch hd),
      fun _ _ _ _ _ hd => nomatch hd⟩
  | .recInfo _ _ _ _ _, hd, hcv => by
    obtain ⟨ht, hn, hp⟩ := ovl_cv_of_live hwf hcv
    obtain ⟨hdn, hdp⟩ := ovl_decs_of_live hcv
    refine ⟨fun rl hr => ?_, ht, ⟨hn, hp, fun rl hr => ?_⟩, hdn, hdp, (fun _ _ _ hd => nomatch hd),
      fun _ _ _ _ _ hc rl hr => ?_⟩
    · rw [hd.1] at hr; exact absurd hr List.not_mem_nil
    · rw [hd.1] at hr; exact absurd hr List.not_mem_nil
    · cases hc; rw [hd.1] at hr; exact absurd hr List.not_mem_nil

theorem lcells_gen (S : BitVec 64) (l : ConLecheX86.Prove.Kept.LImg) (g : Nat) :
    ConLecheX86.Prove.Kept.LCells S { l with gen := g } = ConLecheX86.Prove.Kept.LCells S l := rfl

section Bridges

variable [XHost]

end Bridges

end ConLecheX86.Compose.Bridge
