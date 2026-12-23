import ConLecheX86.F2.Prove.F11.Blk.ElimLive110
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockLps
import ConLecheX86.F2.Prove.F11.Blk.RecsCv202

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Blk.Elim

open ConLecheX86.F2.Prove.F11.Blk.ReadBlockLps (bind_ok pure_ok pure_err_ne)

section Gen

variable {σ : Type} [IndCtx σ]

/-- **Where `readBlockShapeMkF2`'s `elim` comes from**: a level
parameter of a record of the block (large elimination), or the anonymous name the read interns last (small
elimination). -/
theorem readBlockShape_elim {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : readBlockShapeMkF2 nPd block s = .ok (.ok p, s')) :
    (∃ c ∈ block, p.elim ∈ c.cv.lps) ∨
      ∃ s0 : σ, (internNNodeF2 NodeN.anonymous : AM σ Handle) s0 = .ok (p.elim, s') := by
  unfold readBlockShapeMkF2 at h
  rcases hb : blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rw [hb] at h; exact (pure_err_ne h).elim
  rw [hb] at h
  rcases cvTs with _ | ⟨cvT0, cvTs'⟩
  · exact (pure_err_ne h).elim
  rcases rs with _ | ⟨⟨cvR0, a1, a2, a3, a4⟩, rs'⟩
  · exact (pure_err_ne h).elim
  dsimp only at h
  obtain ⟨r0, s1, -, h⟩ := bind_ok h
  rcases r0 with e | ns
  · exact (pure_err_ne h).elim
  dsimp only at h
  cases htl : (cvT0 :: cvTs').all (fun c => c.levelParams == cvT0.levelParams)
  · simp only [htl, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [htl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcp : cs.all (fun c => c.2.1 == nPd)
  · simp only [hcp, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [hcp, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcl : cs.all (fun c => c.1.levelParams == cvT0.levelParams)
  · simp only [hcl, Bool.not_false, ite_true] at h
    split at h <;> exact (pure_err_ne h).elim
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have key : ∀ (groups : List (List (CValH × Nat))) (recsL : List RecShape) (o : Option Handle)
      {sv' : Handle} {ip : Bool} {st : σ},
      (match o with
        | some elim => pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, elim, sv', true, ip, none⟩)
        | none => do
          let anon ← internNNodeF2 .anonymous
          pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, anon, sv', false, ip, none⟩) : AM σ (Except CheckError BlockShape)) st
        = .ok (.ok p, s') →
      (∃ e, o = some e ∧ p.elim = e) ∨
        ∃ s0 : σ, (internNNodeF2 NodeN.anonymous : AM σ Handle) s0 = .ok (p.elim, s') := by
    intro groups recsL o sv' ip st ho
    rcases o with _ | elim
    · obtain ⟨anon, s8, han, ho⟩ := bind_ok ho
      obtain ⟨hp, hs⟩ := pure_ok ho
      cases hp
      subst hs
      exact Or.inr ⟨st, han⟩
    · obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      exact Or.inl ⟨elim, rfl, rfl⟩
  obtain ⟨c0, hc0, hc0cv⟩ :=
    ConLecheX86.F2.Prove.F11.Blk.PartRecs.split_mem block hb (cvR0, a1, a2, a3, a4) (List.mem_cons_self ..)
  have hlarge : ∀ e : Handle, (match cvR0.levelParams with
      | [] => none
      | elim :: relps => if relps == cvT0.levelParams && !cvT0.levelParams.contains elim then some elim
          else none) = some e → ∃ c ∈ block, e ∈ c.cv.lps := by
    intro e he
    refine ⟨c0, hc0, ?_⟩
    rw [hc0cv]
    show e ∈ cvR0.levelParams
    revert he
    cases cvR0.levelParams with
    | nil => intro he; cases he
    | cons a r =>
      intro he
      dsimp only at he
      split at he
      · cases he; exact List.mem_cons_self ..
      · cases he
  obtain ⟨sv, s2, -, h⟩ := bind_ok h
  rcases sv with _ | q
  · dsimp only at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨recsL, s7, -, h⟩ := bind_ok h
    rcases key _ _ _ h with ⟨e, hoe, hpe⟩ | hin
    · rw [hpe]; exact Or.inl (hlarge e hoe)
    · exact Or.inr hin
  · dsimp only at h
    obtain ⟨d, s3, -, h⟩ := bind_ok h
    cases d <;> (try dsimp only at h) <;>
    · obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨recsL, s7, -, h⟩ := bind_ok h
      rcases key _ _ _ h with ⟨e, hoe, hpe⟩ | hin
      · rw [hpe]; exact Or.inl (hlarge e hoe)
      · exact Or.inr hin

/-- **`readBlockF2`'s answer**: the same, through the flags step (which
keeps `elim`). -/
theorem readBlock_elim {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : readBlockF2 nPd block s = .ok (.ok p, s')) :
    (∃ c ∈ block, p.elim ∈ c.cv.lps) ∨
      ∃ s0 : σ, (internNNodeF2 NodeN.anonymous : AM σ Handle) s0 = .ok (p.elim, s') := by
  unfold readBlockF2 at h
  obtain ⟨r, s1, h1, h⟩ := bind_ok h
  rcases r with e | p0
  · exact (pure_err_ne h).elim
  obtain ⟨hp, hs⟩ := pure_ok h
  cases hp
  subst hs
  exact readBlockShape_elim (p := p0) h1

end Gen

/-! ## At the tier -/

theorem readBlock_elim_live (T : ConLecheX86.F2.Prove.F11.TierI) {st : Store} {nPd : Nat} {block : List CInfoH}
    {s s' : RState} {p : BlockShape} (h : @readBlockF2 RState T.I nPd block s = .ok (.ok p, s'))
    (hlive : ∀ c ∈ block, ConLecheX86.Prove.F11.G2.CVLiveN st c.cv) (hx : st.Ext s'.store)
    (hwf' : s'.store.WF) :
    ConLecheX86.Prove.F11.Leaf.LiveNm s'.store p.elim := by
  rcases @readBlock_elim RState T.I nPd block s s' p h with ⟨c, hc, he⟩ | ⟨s0, h0⟩
  · exact ConLecheX86.Link.isSome_decodeN_ext hx ((hlive c hc).2.2 _ he)
  · exact anon_live T h0 hwf'

end ConLecheX86.F2.Prove.F11.Blk.Elim
