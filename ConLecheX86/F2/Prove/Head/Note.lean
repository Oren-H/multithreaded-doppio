import ConLecheX86.F2.Models.Head.ForceLink
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Walk.WnMemo
import ConLecheX86.F2.Prove.Walk.WnCount
import ConLecheX86.F2.Prove.Walk.WkLaw

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Head

structure WMem (W : KView) where
  gen : W.Kept → BitVec 32
  old : W.Kept → BitVec 32
  walk : W.Kept → List (BitVec 64) × ConLecheX86.Hand.Kept.WkTab.WkSt
  /-- the kept cells without the two words' -/
  rest : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cells : ∀ S B k, W.keptCells S B k = (rest S B k ∗ ((S + 3640#64) ↦₃₂ gen k) ∗ ((S + 3644#64) ↦₃₂ old k))
  rest0 : BitVec 64 → BitVec 64 → W.Kept → SepProp
  opener : ∀ S B k, rest S B k = (memRegion (S + 4020#64) 4 ∗ rest0 S B k)

/-- The number that a word holds. -/
def numOf (g : BitVec 32) : Nat := g.toNat / 65536

/-- What the slots with the number of the word `gen` hold when the array `args` has `n` values. -/
def TabTrue (args : Array Handle) (n : Nat) (st : Store) (gen : BitVec 32) (ws : List (BitVec 64) × ConLecheX86.Hand.Kept.WkTab.WkSt) : Prop :=
  ConLecheX86.F2.Prove.Walk.Wn.NInv args n n st (numOf gen) ws.1 ∧ ConLecheX86.F2.Prove.Walk.Wn.WkInv ConLecheX86.F2.Prove.Walk.Rest.none args n n st (numOf gen) ws.2

/-- What the slots hold stands at a larger store. -/
theorem TabTrue.ext {args : Array Handle} {n : Nat} {st st' : Store} {g : BitVec 32} {ws : List (BitVec 64) × ConLecheX86.Hand.Kept.WkTab.WkSt} {As : Array Expr} (h : TabTrue args n st g ws)
    (hn : n ≤ args.size) (hwf : st.WF) (ha : ArgsDec st args As) (hwf' : st'.WF) (hx : st.Ext st') : TabTrue args n st' g ws :=
  ⟨ConLecheX86.F2.Prove.Walk.Wn.NInv.ext hn h.1 hwf ha hwf' hx, ConLecheX86.F2.Prove.Walk.Wn.WkInv.ext_none hn h.2 hwf ha hwf' hx⟩

/-- The note's word for the environment with the top `e` and the number's word `g`. -/
def noteW (e : Nat) (g : BitVec 32) : BitVec 64 := BitVec.ofNat 64 (Area.off e * 2 ^ 32 + g.toNat)

/-- **The note is true.** -/
def NoteOK {W : KView} (m : WMem W) (lo : Nat) (nt : BitVec 64) (A : Area) (st : Store) (k : W.Kept) : Prop :=
  ∀ e, e ≤ Area.nSlots → nt = noteW e (m.gen k) → m.gen k ≠ 0#32 ∧ ∃ (n : Nat) (As : Array Expr), lo + n ≤ e ∧ (∀ j, j < n → A.h (e - 1 - j) ≠ 0 ∧ st.lbr (A.h (e - 1 - j)) = 0) ∧
    ArgsDec st (A.hsBelow e n) As ∧ TabTrue (A.hsBelow e n) n st (m.gen k) (m.walk k)

variable {W : KView} {m : WMem W} {lo : Nat} {nt : BitVec 64} {A : Area} {st : Store} {k : W.Kept}

theorem noteW_ne {e : Nat} {g : BitVec 32} (he : e ≤ Area.nSlots) : noteW e g ≠ 0#64 := by
  intro h
  have h' := congrArg BitVec.toNat h
  have hg := g.isLt
  simp only [noteW, BitVec.toNat_ofNat, Area.off, Area.nSlots] at h' he
  lia

theorem NoteOK.zero : NoteOK m lo 0#64 A st k := fun _ he h => absurd h.symm (noteW_ne he)

theorem NoteOK.mono {lo' : Nat} (h : NoteOK m lo nt A st k) (hl : lo' ≤ lo) : NoteOK m lo' nt A st k := fun e he hn => by
  obtain ⟨h0, n, As, h1, h2, h3, h4⟩ := h e he hn
  exact ⟨h0, n, As, by lia, h2, h3, h4⟩

/-- The handles below a top depend on those slots alone. -/
theorem hsBelow_congr {A A' : Area} {e n : Nat} (hn : n ≤ e) (h : ∀ j, j < n → A'.h (e - 1 - j) = A.h (e - 1 - j)) : A'.hsBelow e n = A.hsBelow e n := by
  apply Array.ext
  · simp [Area.hsBelow]
  · intro i h1 _
    have hi : i < n := by simpa [Area.hsBelow] using h1
    have := h (n - 1 - i) (by lia)
    rw [show e - 1 - (n - 1 - i) = e - n + i by lia] at this
    simpa [Area.hsBelow] using this

/-- A slot among them holds a node. -/
theorem argsDec_slot {e n : Nat} {As : Array Expr} (hn : n ≤ e) (h : ArgsDec st (A.hsBelow e n) As) {j : Nat} (hj : j < n) :
    ∃ X, st.decodeE (A.h (e - 1 - j)) = some X := by
  have hk : n - 1 - j < (A.hsBelow e n).size := by simp [Area.hsBelow]; lia
  have h2 := h.2 (n - 1 - j) hk (by rw [← h.1]; exact hk)
  rw [show (A.hsBelow e n)[n - 1 - j]'hk = A.h (e - 1 - j) by
    simp only [Area.hsBelow, List.getElem_toArray, List.getElem_map, List.getElem_range]; congr 1; lia] at h2
  exact ⟨_, h2⟩

/-- **The note stays true** while no built slot at or above `lo` changes, the number and the table stay, and the store grows. -/
theorem NoteOK.step {A' : Area} {st' : Store} {k' : W.Kept} (h : NoteOK m lo nt A st k) (hs : ∀ i, lo ≤ i → A.h i ≠ 0 → A'.h i = A.h i)
    (hg : m.gen k' = m.gen k) (hw : m.walk k' = m.walk k) (hwf : st.WF2) (hwf' : st'.WF2) (hx : st.Ext st') : NoteOK m lo nt A' st' k' := fun e he hn => by
  rw [hg] at hn
  obtain ⟨h0, n, As, h1, h2, h3, h4⟩ := h e he hn
  have hh : ∀ j, j < n → A'.h (e - 1 - j) = A.h (e - 1 - j) := fun j hj => hs _ (by lia) (h2 j hj).1
  have hb := hsBelow_congr (by lia) hh
  refine ⟨by rw [hg]; exact h0, n, As, h1, fun j hj => ?_, ?_, ?_⟩
  · rw [hh j hj]
    obtain ⟨X, hX⟩ := argsDec_slot (by lia) h3 hj
    exact ⟨(h2 j hj).1, by rw [ConLecheX86.Link.Head.lbr_ext hx hX]; exact (h2 j hj).2⟩
  · rw [hb]; exact ArgsDec.ext h3 hx
  · rw [hb, hg, hw]; exact h4.ext (by simp [Area.hsBelow]) hwf.toWF h3 hwf'.toWF hx

/-- **The table's slots, true for the values nearest to a top, are true for more of them**: no node in them has a variable that the first values do not cover. -/
theorem TabTrue.grow {A : Area} {e n n' : Nat} {st : Store} {g : BitVec 32} {ws : List (BitVec 64) × ConLecheX86.Hand.Kept.WkTab.WkSt} {As : Array Expr} (hn : n ≤ n') (he : n' ≤ e) (hwf : st.WF)
    (ha : ArgsDec st (A.hsBelow e n') As) (h : TabTrue (A.hsBelow e n) n st g ws) : TabTrue (A.hsBelow e n') n' st g ws := by
  refine ⟨fun j hj t d hk ht hd => ?_, fun p hp t d hk ht hd hc => ?_⟩
  · obtain ⟨h1, ⟨E, hE, hb⟩, h3, h4⟩ := h.1 j hj t d hk ht hd
    have hb' : E.looseBVarsBounded (d + n') = true := bounded_iff.mpr (Nat.le_trans (bounded_iff.mp hb) (by lia))
    exact ⟨h1, ⟨E, hE, hb'⟩, h3, (ConLecheX86.F2.Prove.Walk.stableAt_hsBelow A hn he hwf ha hE hb hb').mp h4⟩
  · obtain ⟨E, hE, hs⟩ := h.2 p hp t d hk ht hd hc
    have hq : ConLecheX86.F2.Prove.Walk.Rest.none.other E = false := rfl
    refine ⟨E, hE, ?_⟩
    rw [hq, ite_eq_right (by decide)] at hs ⊢
    obtain ⟨h1, hb, h3, h4⟩ := hs
    have hb' : E.looseBVarsBounded (d + n') = true := bounded_iff.mpr (Nat.le_trans (bounded_iff.mp hb.1) (by lia))
    exact ⟨h1, ⟨hb', hb.2⟩, h3, (ConLecheX86.F2.Prove.Walk.stableAt_hsBelow A hn he hwf ha hE hb.1 hb').mp h4⟩

end ConLecheX86.F2.Prove.Head
