import ConLecheX86.F2.Models.Head.ForceLink
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Walk (StampsLe MemoOK)
open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Head

/-- **Where the kept image holds the walk table**: its generation and its words; the generation's cell apart. -/
structure WMem (W : KView) where
  gen : W.Kept → BitVec 32
  walk : W.Kept → List (BitVec 64)
  setGen : W.Kept → BitVec 32 → W.Kept
  /-- the kept cells without the generation's -/
  rest : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cells : ∀ S B k, W.keptCells S B k = (rest S B k ∗ ((S + 532#64) ↦₃₂ gen k))
  rest_set : ∀ S B k g, rest S B (setGen k g) = rest S B k
  gen_set : ∀ k g, gen (setGen k g) = g
  set_gen : ∀ k, setGen k (gen k) = k

/-- What the live slots of the generation `gen` hold when the array `args` has `n` values. -/
def TabTrue (args : Array Handle) (n : Nat) (st : Store) (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  ConLecheX86.F2.Prove.Walk.MemoInv ConLecheX86.F2.Prove.Walk.Rest.none args n st gen ws

/-- The note's word for the environment with the top `e` and the generation `g`. -/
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
  omega

theorem NoteOK.zero : NoteOK m lo 0#64 A st k := fun _ he h => absurd h.symm (noteW_ne he)

theorem NoteOK.mono {lo' : Nat} (h : NoteOK m lo nt A st k) (hl : lo' ≤ lo) : NoteOK m lo' nt A st k := fun e he hn => by
  obtain ⟨h0, n, As, h1, h2, h3, h4⟩ := h e he hn
  exact ⟨h0, n, As, by omega, h2, h3, h4⟩

/-- The handles below a top depend on those slots alone. -/
theorem hsBelow_congr {A A' : Area} {e n : Nat} (hn : n ≤ e) (h : ∀ j, j < n → A'.h (e - 1 - j) = A.h (e - 1 - j)) : A'.hsBelow e n = A.hsBelow e n := by
  apply Array.ext
  · simp [Area.hsBelow]
  · intro i h1 _
    have hi : i < n := by simpa [Area.hsBelow] using h1
    have := h (n - 1 - i) (by omega)
    rw [show e - 1 - (n - 1 - i) = e - n + i by omega] at this
    simpa [Area.hsBelow] using this

/-- A slot among them holds a node. -/
theorem argsDec_slot {e n : Nat} {As : Array Expr} (hn : n ≤ e) (h : ArgsDec st (A.hsBelow e n) As) {j : Nat} (hj : j < n) :
    ∃ X, st.decodeE (A.h (e - 1 - j)) = some X := by
  have hk : n - 1 - j < (A.hsBelow e n).size := by simp [Area.hsBelow]; omega
  have h2 := h.2 (n - 1 - j) hk (by rw [← h.1]; exact hk)
  rw [show (A.hsBelow e n)[n - 1 - j]'hk = A.h (e - 1 - j) by
    simp only [Area.hsBelow, List.getElem_toArray, List.getElem_map, List.getElem_range]; congr 1; omega] at h2
  exact ⟨_, h2⟩

/-- **The note stays true** while no built slot at or above `lo` changes, the generation and the table stay, and the store grows. -/
theorem NoteOK.step {A' : Area} {st' : Store} {k' : W.Kept} (h : NoteOK m lo nt A st k) (hs : ∀ i, lo ≤ i → A.h i ≠ 0 → A'.h i = A.h i)
    (hg : m.gen k' = m.gen k) (hw : m.walk k' = m.walk k) (hwf : st.WF2) (hwf' : st'.WF2) (hx : st.Ext st') : NoteOK m lo nt A' st' k' := fun e he hn => by
  rw [hg] at hn
  obtain ⟨h0, n, As, h1, h2, h3, h4⟩ := h e he hn
  have hh : ∀ j, j < n → A'.h (e - 1 - j) = A.h (e - 1 - j) := fun j hj => hs _ (by omega) (h2 j hj).1
  have hb := hsBelow_congr (by omega) hh
  refine ⟨by rw [hg]; exact h0, n, As, h1, fun j hj => ?_, ?_, ?_⟩
  · rw [hh j hj]
    obtain ⟨X, hX⟩ := argsDec_slot (by omega) h3 hj
    exact ⟨(h2 j hj).1, by rw [ConLecheX86.Link.Head.lbr_ext hx hX]; exact (h2 j hj).2⟩
  · rw [hb]; exact ArgsDec.ext h3 hx
  · rw [hb, hg, hw]; exact ConLecheX86.F2.Prove.Walk.GoM.memoInv_ext (by simp [Area.hsBelow]) h4 hwf h3 hwf' hx

end ConLecheX86.F2.Prove.Head
