import ConLecheX86.Hand.F2.Prove.F9.DeclStepCurR
import ConLecheX86.F2.Prove.F9.FlushInstTheMAt
import ConLecheX86.Prove.F1.DeclView

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG GrowsW LiveGW StretchW CurW LiveE RecHandlesW max_root)
open ConLecheX86.F2.Prove.F9.Cur (curNext)

namespace ConLecheX86.F2.Prove.F9.Cur

variable [X86WP.XHost] {L2 : Lim2} {O : Outer L2}

/-- The later of the cursor and a root to which the arena is laid out. -/
theorem curW_max {σ σ' : St L2} {g g' : DG O} {h : Handle} (hc : CurW O σ g) (hg : GrowsW O σ g σ' g') (hn : ∃ e : Entry, σ.rs.store.nodes[h]? = some e) (h32 : h < 2 ^ 32)
    (hs : σ.rs.store.Stretch g.w.img.us 2 h) (he : σ'.cur = max σ.cur h) : CurW O σ' g' := by
  rcases Nat.le_total h σ.cur with hle | hle
  · rw [Nat.max_eq_left hle] at he
    exact hc.grows O hg he
  · rw [Nat.max_eq_right hle] at he
    obtain ⟨hx, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk⟩ := hg
    obtain ⟨e, hn⟩ := hn
    unfold CurW
    rw [he]
    exact ⟨h32, .inr ⟨e, hx.nodes _ _ hn⟩, ConLecheX86.Model.Store.Stretch.grow hx hk hs⟩

/-- **The cursor's fact behind a record.** -/
theorem curW_next {σ σ' : St L2} {g g' : DG O} {r : DeclH} (hl : LiveGW O σ g r) (hc : CurW O σ g) (hg : GrowsW O σ g σ' g') (he : σ'.cur = curNext r σ.cur) : CurW O σ' g' := by
  obtain ⟨-, hh, -, hs⟩ := hl
  have h32 : ∀ {t v : Handle}, LiveE σ t → LiveE σ v → max t v < 2 ^ 32 := fun ht hv => Nat.max_lt.mpr ⟨ht.1.2, hv.1.2⟩
  cases r with
  | defnDecl cv v hint => exact curW_max hc hg (max_root hh.1.2 hh.2).1 (h32 hh.1.2 hh.2) hs he
  | thmDecl cv v => exact curW_max hc hg (max_root hh.1.2 hh.2).1 (h32 hh.1.2 hh.2) hs he
  | opaqueDecl cv v => exact curW_max hc hg (max_root hh.1.2 hh.2).1 (h32 hh.1.2 hh.2) hs he
  | axiomDecl cv => exact hc.grows O hg he
  | quotDecl k cv => exact hc.grows O hg he
  | indDecl b nP => exact hc.grows O hg he

omit [X86WP.XHost] in
theorem curNext_words {dw ws : List (BitVec 64)} {top k : Nat} {r : DeclH} (h : ConLecheX86.Prove.F1.Decl.RecAt dw ws top k r) (c : Nat) :
    curNext r c = if 2 ≤ (dw.getD (4 * k) 0#64).toNat % 256 ∧ (dw.getD (4 * k) 0#64).toNat % 256 ≤ 4 then
      max (max c ((dw.getD (4 * k + 2) 0#64).toNat % 2 ^ 32)) ((dw.getD (4 * k + 2) 0#64).toNat / 2 ^ 32) else c := by
  have ht := ConLecheX86.Prove.F1.Decl.DeclAt.tag h
  cases r with
  | defnDecl cv v hint =>
    obtain ⟨-, ⟨-, -, h1⟩, h2, -⟩ := h
    rw [ht, h1, h2, if_pos (by simp [ConLecheX86.Prove.F1.Decl.declTag]), Nat.max_assoc]; rfl
  | thmDecl cv v =>
    obtain ⟨-, ⟨-, -, h1⟩, h2, -⟩ := h
    rw [ht, h1, h2, if_pos (by simp [ConLecheX86.Prove.F1.Decl.declTag]), Nat.max_assoc]; rfl
  | opaqueDecl cv v =>
    obtain ⟨-, ⟨-, -, h1⟩, h2, -⟩ := h
    rw [ht, h1, h2, if_pos (by simp [ConLecheX86.Prove.F1.Decl.declTag]), Nat.max_assoc]; rfl
  | axiomDecl cv => rw [ht, if_neg (by simp [ConLecheX86.Prove.F1.Decl.declTag])]; rfl
  | quotDecl k cv => rw [ht, if_neg (by simp [ConLecheX86.Prove.F1.Decl.declTag])]; rfl
  | indDecl b nP => rw [ht, if_neg (by simp [ConLecheX86.Prove.F1.Decl.declTag])]; rfl

/-! ## The fold's own form: the cursor lies in the part that a flush keeps -/

open ConLecheX86.F2.Prove.F9.FlushInst (CapView LiveFW TiledW FlStoreW FlMoveW growsW_o)

/-- **The cursor's fact in the fold**: `CurW`, and the cursor lies below the promotion top, or at the arena's first node. -/
def CurF (C : CapView O) (σ : St L2) (g : DG O) : Prop := CurW O σ g ∧ (σ.cur = 2 ∨ σ.cur < C.pt g.o)

theorem CurF.start {C : CapView O} {σ : St L2} {g : DG O} (h : σ.cur = 2) (hc : CurW O σ g) : CurF C σ g := ⟨hc, .inl h⟩

/-- **Behind a record.** -/
theorem CurF.step {C : CapView O} {σ σ' : St L2} {g g' : DG O} {r : DeclH} (hl : LiveFW C σ g r) (hc : CurF C σ g) (hg : GrowsW O σ g σ' g')
    (he : σ'.cur = curNext r σ.cur) : CurF C σ' g' := by
  refine ⟨curW_next hl.1 hc.1 hg he, ?_⟩
  have hp : C.pt g'.o = C.pt g.o := C.pt_grows _ _ _ _ (growsW_o hg)
  have hb := hl.2
  have num : ∀ c t v p : Nat, t < p → v < p → (c = 2 ∨ c < p) → max c (max t v) = 2 ∨ max c (max t v) < p := by intro c t v p h1 h2 h3; omega
  have key : ∀ {t v : Handle}, t ∈ r.hs → v ∈ r.hs → σ'.cur = max σ.cur (max t v) → σ'.cur = 2 ∨ σ'.cur < C.pt g'.o := by
    intro t v ht hv he
    rw [he, hp]
    exact num _ _ _ _ (hb t ht) (hb v hv) hc.2
  have same : σ'.cur = σ.cur → σ'.cur = 2 ∨ σ'.cur < C.pt g'.o := fun h => by rw [h, hp]; exact hc.2
  cases r with
  | defnDecl cv v hint => exact key (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs]) (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs]) he
  | thmDecl cv v => exact key (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs]) (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs]) he
  | opaqueDecl cv v => exact key (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs]) (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs]) he
  | axiomDecl cv => exact same he
  | quotDecl k cv => exact same he
  | indDecl b nP => exact same he

/-- **Behind a flush.** -/
theorem CurF.flush {C : CapView O} {σ σ' : St L2} {g g' : DG O} (hc : CurF C σ g) (hF : FlStoreW C σ g σ' g') (he : σ'.cur = σ.cur) : CurF C σ' g' := by
  obtain ⟨hpt, -, hn, hT⟩ := hF
  rcases hc.2 with h | h
  · exact .start (he.trans h) (.start O (he.trans h) g')
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := hc
    rcases h2 with h2 | ⟨e, h2⟩
    · exact .start (he.trans h2) (.start O (he.trans h2) g')
    · obtain ⟨e', h4, -⟩ := ConLecheX86.Model.Store.nodes_of_node? ((hn _ h).trans (ConLecheX86.Model.Store.node?_of_nodes h2))
      refine ⟨⟨by rw [he]; exact h1, .inr ⟨e', by rw [he]; exact h4⟩, ?_⟩, .inr (by rw [he]; exact Nat.lt_of_lt_of_le h hpt)⟩
      rw [he]
      exact h3.keep hn (Nat.le_trans hpt (Nat.le_trans hT.pt_sb hT.sb_top)) (fun u hu => hT.pt_pads u (Nat.lt_of_lt_of_le hu hpt)) h2 h

/-- **Behind a step of the flush relation.** -/
theorem CurF.move {C : CapView O} {σ σ' : St L2} {g g' : DG O} (hc : CurF C σ g) (hF : FlMoveW C σ g σ' g') (he : σ'.cur = σ.cur) : CurF C σ' g' :=
  hF.elim (hc.flush · he) fun h => h.elim (P := CurF C) fun _ _ => hc

end ConLecheX86.F2.Prove.F9.Cur
