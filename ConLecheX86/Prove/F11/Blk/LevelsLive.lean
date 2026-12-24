-- Follows con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE) in part.
import ConLecheX86.M1.LinkBase

namespace ConLecheX86.Prove.F11.Blk

open ConLecheX86.Model ConLecheX86.Link

private theorem decodeLList_mem {st : Store} :
    ∀ (us : List Handle) {L : List ConLeche.Level}, st.decodeLList us = some L →
      ∀ u ∈ us, (st.decodeL u).isSome
  | [], _, _, u, hu => absurd hu List.not_mem_nil
  | v :: vs, L, h, u, hu => by
    rw [Store.decodeLList] at h
    obtain ⟨a, b, ha, hb, -⟩ := opt2_eq_some.1 h
    rcases List.mem_cons.1 hu with rfl | hu'
    · rw [ha]; rfl
    · exact decodeLList_mem vs hb u hu'

/-- **The handles held by a level-list node decode as levels**, on a well-formed store. This is the level
half of `FireLive` at a `.nested` fire, and of `LpsAt`-style clauses that name a level list. -/
theorem decodeL_of_viewLs {st : Store} (hwf : st.WF) {h : Handle} {us : List Handle}
    (hv : st.viewLs? h = some us) : ∀ u ∈ us, (st.decodeL u).isSome := by
  obtain ⟨US, hd⟩ := Option.isSome_iff_exists.1 (decodeLs_isSome_of_view hwf hv)
  obtain ⟨hs, hv', -, hl⟩ := decodeLs_inv hd
  rw [hv] at hv'
  cases hv'
  exact decodeLList_mem _ hl

end ConLecheX86.Prove.F11.Blk
