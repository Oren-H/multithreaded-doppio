import ConLecheX86.Compose.Bridge.InstBridgeWhole
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.Prove.Env.BlockRep
import ConLecheX86.Prove.Env.BlockLit
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.Kept.ModelGrow
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Compose.LinkF8.CtCross
import ConLecheX86.Prove.Store.GenKeep
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Env.Block
open ConLecheX86.Prove.View

namespace ConLecheX86.Compose.Bridge.InstWords123

variable [X86WP.XHost]

/-! ## The store after the installs -/

theorem instAll_ext (wk : Wk) (L : List CInfoH) (st : Store) (E : EnvT) : st.Ext (instAll wk L (st, E)).1 := by
  obtain ⟨⟨h1, -, h3, h4, -⟩, -⟩ := instAll_same wk L (st, E)
  exact ⟨fun h ent hh => by rw [h1]; exact hh, Nat.le_of_eq h3.symm, h4, instAll_ctx wk L (st, E)⟩

/-- **The reverse of `instAll_ext`.** The installs change no node, no `top` and no `cap`
(`instAll_same`), so the step back is an extension as well. `keptOKW_of_install` needs it because the LBV
invariant travels by an EQUATION of the two walks, which `looseBVarInS_ext` gives at a well-formed store on
either side, and its callers hold the `WF` of the store AFTER the installs only. -/
theorem instAll_ext_rev (wk : Wk) (L : List CInfoH) (st : Store) (E : EnvT) :
    (instAll wk L (st, E)).1.Ext st := by
  obtain ⟨⟨h1, -, h3, h4, -⟩, -⟩ := instAll_same wk L (st, E)
  exact ⟨fun h ent hh => by rw [← h1]; exact hh, Nat.le_of_eq h3, h4.symm, (instAll_ctx wk L (st, E)).symm⟩

theorem words_e_ge3 (w : NodeE) : 3 ≤ (Node.e w).words := by
  cases w <;> simp only [Node.words] <;> (try split) <;> omega

/-! ## The words `nwFold` keeps -/

/-! ## The store's other tables -/

/-! ## The kept tables' EQUAL STATE -/

/-! ## The literal flags folded over the installs -/

theorem foundBaseWk_setLitRes (st : Store) (fe : EnvV) (ks : List WkN) (a : Bool) (b : Bool × Bool) :
    foundBaseWk (st.setLitRes a b) fe ks = foundBaseWk st fe ks := rfl

theorem foundBaseWk_envAfter (wk : Wk) (st st' : Store) (E : EnvT) (L : List CInfoH) (Q : List ProjTableH)
    (ks : List WkN) :
    foundBaseWk st' (EnvV.ofT (envAfter wk st E L Q) wk) ks =
      foundBaseWk st' (EnvV.ofT (instAll wk L (st, E)).2 wk) ks := rfl

theorem instStep_snd (wk : Wk) (st : Store) (E : EnvT) (c : CInfoH) :
    (instStep wk (st, E) c).2 = (EnvT.pushConst st E c).2 := rfl

theorem instStep_declOf (wk : Wk) (st : Store) (E : EnvT) (c : CInfoH) (h : Nat) :
    (instStep wk (st, E) c).1.declOf h = (EnvT.pushConst st E c).1.declOf h := by
  unfold instStep; split <;> rfl

/-- One install keeps every declaration number inside the table. -/
theorem instStep_hlt (wk : Wk) (st : Store) (E : EnvT) (c : CInfoH)
    (hlt : ∀ h k, st.declOf h = k + 1 → k < E.consts.size) :
    ∀ h k, (instStep wk (st, E) c).1.declOf h = k + 1 → k < (instStep wk (st, E) c).2.consts.size := by
  intro h k hd
  rw [instStep_declOf] at hd
  rw [instStep_snd]
  show k < (E.consts.push c).size
  rw [Array.size_push]
  unfold EnvT.pushConst at hd
  dsimp only at hd
  rw [ConLecheX86.Prove.Env.Block.declOf_setDecl] at hd
  split at hd
  · omega
  · have := hlt h k hd; omega

theorem instStep_lit (wk : Wk) (st : Store) (E : EnvT) (c : CInfoH)
    (hlt : ∀ h k, st.declOf h = k + 1 → k < E.consts.size)
    (hn : st.natRes = foundBaseWk st (EnvV.ofT E wk) natWk)
    (hs : st.strRes = (foundBaseWk st (EnvV.ofT E wk) (natWk ++ byteWk ++ strWk),
      foundBaseWk st (EnvV.ofT E wk) (natWk ++ byteWk))) :
    (instStep wk (st, E) c).1.natRes =
        foundBaseWk (instStep wk (st, E) c).1 (EnvV.ofT (instStep wk (st, E) c).2 wk) natWk ∧
      (instStep wk (st, E) c).1.strRes =
        (foundBaseWk (instStep wk (st, E) c).1 (EnvV.ofT (instStep wk (st, E) c).2 wk) (natWk ++ byteWk ++ strWk),
          foundBaseWk (instStep wk (st, E) c).1 (EnvV.ofT (instStep wk (st, E) c).2 wk) (natWk ++ byteWk)) := by
  have hfree : ∀ k ∈ natWk ++ byteWk ++ strWk, st.declOf (wk.get k) ≠ E.consts.size + 1 := by
    intro k _ hd
    have := hlt _ _ hd
    omega
  rw [instStep_snd]
  by_cases hl : litNameH wk c.cv.name = true
  · have e1 : (instStep wk (st, E) c).1 = (EnvT.pushConst st E c).1.setLitRes
        (natLitH (EnvT.pushConst st E c).1 (EnvV.ofT (EnvT.pushConst st E c).2 wk) wk)
        (litFlagsH (EnvT.pushConst st E c).1 (EnvV.ofT (EnvT.pushConst st E c).2 wk) wk) := by
      unfold instStep; exact if_pos hl
    rw [e1]
    refine ⟨?_, ?_⟩
    · show natLitH _ _ wk = _
      rw [natLitH_eq_found (E := (EnvT.pushConst st E c).2) (wk := wk)
        (fe := EnvV.ofT (EnvT.pushConst st E c).2 wk) _ rfl rfl, foundBaseWk_setLitRes]
    · show litFlagsH _ _ wk = _
      rw [litFlagsH_eq_found (E := (EnvT.pushConst st E c).2) (wk := wk)
        (fe := EnvV.ofT (EnvT.pushConst st E c).2 wk) _ rfl rfl, foundBaseWk_setLitRes, foundBaseWk_setLitRes]
  · have hl' : litNameH wk c.cv.name = false := Bool.eq_false_iff.mpr hl
    have hne := ne_of_litNameH_false hl'
    have e1 : (instStep wk (st, E) c).1 = (EnvT.pushConst st E c).1 := by
      unfold instStep; exact if_neg hl
    rw [e1, foundBaseWk_pushConst natWk (st := st) (E := E) (c := c) (fe := EnvV.ofT E wk)
        (fe' := EnvV.ofT (EnvT.pushConst st E c).2 wk) rfl rfl rfl
        (fun k hk => hne k (List.mem_append_left _ (List.mem_append_left _ hk)))
        (fun k hk => hfree k (List.mem_append_left _ (List.mem_append_left _ hk))),
      foundBaseWk_pushConst (natWk ++ byteWk ++ strWk) (st := st) (E := E) (c := c) (fe := EnvV.ofT E wk)
        (fe' := EnvV.ofT (EnvT.pushConst st E c).2 wk) rfl rfl rfl hne hfree,
      foundBaseWk_pushConst (natWk ++ byteWk) (st := st) (E := E) (c := c) (fe := EnvV.ofT E wk)
        (fe' := EnvV.ofT (EnvT.pushConst st E c).2 wk) rfl rfl rfl
        (fun k hk => hne k (List.mem_append_left _ hk)) (fun k hk => hfree k (List.mem_append_left _ hk))]
    exact ⟨hn, hs⟩

/-- **The store's literal flags are the literal basis of its table, across the installs of a block**, when every
declaration number points into the table (the install's slot is then free of the well-known names). -/
theorem instAll_lit (wk : Wk) : ∀ (L : List CInfoH) (st : Store) (E : EnvT),
    (∀ h k, st.declOf h = k + 1 → k < E.consts.size) →
    st.natRes = foundBaseWk st (EnvV.ofT E wk) natWk →
    st.strRes = (foundBaseWk st (EnvV.ofT E wk) (natWk ++ byteWk ++ strWk),
      foundBaseWk st (EnvV.ofT E wk) (natWk ++ byteWk)) →
    (instAll wk L (st, E)).1.natRes =
        foundBaseWk (instAll wk L (st, E)).1 (EnvV.ofT (instAll wk L (st, E)).2 wk) natWk ∧
      (instAll wk L (st, E)).1.strRes =
        (foundBaseWk (instAll wk L (st, E)).1 (EnvV.ofT (instAll wk L (st, E)).2 wk) (natWk ++ byteWk ++ strWk),
          foundBaseWk (instAll wk L (st, E)).1 (EnvV.ofT (instAll wk L (st, E)).2 wk) (natWk ++ byteWk))
  | [], _, _, _, hn, hs => ⟨hn, hs⟩
  | c :: L, st, E, hlt, hn, hs => by
    have e : instAll wk (c :: L) (st, E) =
        instAll wk L ((instStep wk (st, E) c).1, (instStep wk (st, E) c).2) := rfl
    obtain ⟨hn', hs'⟩ := instStep_lit wk st E c hlt hn hs
    rw [e]
    exact instAll_lit wk L _ _ (instStep_hlt wk st E c hlt) hn' hs'

/-- `KeptMore.lit` before the installs gives the flags as the basis. -/
theorem flags_of_lit {st : Store} {fe : EnvV} {lr : BitVec 64} (h : LitBasisWk st fe lr ∧ LitResOK st lr) :
    st.natRes = foundBaseWk st fe natWk ∧
      st.strRes = (foundBaseWk st fe (natWk ++ byteWk ++ strWk), foundBaseWk st fe (natWk ++ byteWk)) :=
  have h2 := ConLecheX86.Prove.F7.LitOk.litResOK_iff.mp h.2
  ⟨h2.1.symm.trans h.1.1, h2.2.symm.trans h.1.2⟩

/-! ## The literal basis after the installs (residue 3) -/

end ConLecheX86.Compose.Bridge.InstWords123
