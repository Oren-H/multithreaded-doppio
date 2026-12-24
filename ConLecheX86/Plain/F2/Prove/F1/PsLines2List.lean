import ConLecheX86.Plain.F2.Prove.F1.PsLines2Tab
import ConLecheX86.F2.Prove.F1.PsLines2Canon
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Model2.RepairRenum
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.InternC2Core

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.Link.Parse.Grow (Inv applyLineM_growsF2)
open ConLecheX86.Link.Parse.Entries (ebind_eq_ok epure_eq_ok nextId_eq_ok liftO_eq_ok lk_eq_ok)
open ConLecheX86.F2.Prove.F1.Lines (lineStep)
open ConLecheX86.Prove.F1 (bytesU)
open ConLecheX86.Prove.F1.Canon (UsText)
open X86WP.Heap

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- The handles of a list of level ids. -/
def lvHs (p : PState) (us : List Nat) : List Handle := us.map fun u => p.levels[u]?.getD 0

/-- The first `n` bytes of `L` are the text of the list `us` with its bracket. -/
def ListAt (L : List (BitVec 8)) (n : Nat) (us : List Nat) : Prop :=
  ∃ s : List UInt8, UsText s us ∧ bytesU (L.take n) = s ++ [0x5D]

/-- What the table of level lists says of a text. -/
def lgList (p : PState) (t : BitVec 64) (v n : BitVec 32) : Prop :=
  ∃ (d : Nat) (us : List Nat) (l : List (BitVec 8)), t = wordOfBytes .W64 l ∧ l.length = 8 ∧ d ≤ 8 ∧ n = BitVec.ofNat 32 d ∧
    ListAt l d us ∧ (∀ u ∈ us, u < p.levels.size) ∧ p.st.index[Node.ls (lvHs p us)]? = some v.toNat

/-- A line that is read leaves the levels before it as they were. -/
theorem applyLine_levels {room : Room} {p p' : PState} {r : ConLeche.Frontend.LineRec} {n : Nat}
    (h : applyLineMF2 room p r n = .ok p') : ∀ u, u < p.levels.size → p'.levels[u]? = p.levels[u]? := by
  intro u hu
  unfold applyLineMF2 at h
  by_cases hpl : r.placed (n == 0) = true
  · rw [ite_eq_left hpl] at h
    cases r with
    | header => cases h; rfl
    | name i x => rw [(ConLecheX86.Link.Renum.nameEntry_sizesF2 h).2.2.2.1]
    | level i x =>
      obtain ⟨g, hg⟩ : ∃ g, p'.levels = p.levels.push g := by
        cases x with
        | succ u =>
          simp only [levelEntryF2, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at h
          obtain ⟨_, _, _, _, ⟨_, _⟩, _, rfl⟩ := h; exact ⟨_, rfl⟩
        | max u v =>
          simp only [levelEntryF2, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at h
          obtain ⟨_, _, _, _, _, _, ⟨_, _⟩, _, rfl⟩ := h; exact ⟨_, rfl⟩
        | imax u v =>
          simp only [levelEntryF2, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at h
          obtain ⟨_, _, _, _, _, _, ⟨_, _⟩, _, rfl⟩ := h; exact ⟨_, rfl⟩
        | param n =>
          simp only [levelEntryF2, ebind_eq_ok, epure_eq_ok, nextId_eq_ok, liftO_eq_ok, lk_eq_ok] at h
          obtain ⟨_, _, _, _, ⟨_, _⟩, _, rfl⟩ := h; exact ⟨_, rfl⟩
      rw [hg, Array.getElem?_push_lt hu, Array.getElem?_eq_getElem hu]
    | expr i x =>
      simp only [exprEntryF2, ebind_eq_ok, epure_eq_ok, nextId_eq_ok] at h
      obtain ⟨_, _, _, _, rfl⟩ := h
      rfl
    | decl d =>
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          rfl
        · cases h
  · rw [ite_eq_right (by simpa using hpl)] at h
    cases h

/-- **The table of level lists stays right over a line.** -/
theorem lgList_keep {room : Room} {p p' : PState} {l : List UInt8} (hp : Inv p) (h : lineStep room p l = .ok p') :
    ∀ t v n, lgList p t v n → lgList p' t v n := by
  intro t v n hg
  unfold lineStep at h
  cases hr : ConLeche.Frontend.lineRecord l with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    obtain ⟨hp', hgr⟩ := applyLineM_growsF2 hp h
    have hlv := applyLine_levels h
    obtain ⟨d, us, l, h1, h2, h3, h4, h5, h6, h7⟩ := hg
    have hsz : ∀ u, u < p.levels.size → u < p'.levels.size := by
      intro u hu
      have := hlv u hu
      rw [Array.getElem?_eq_getElem hu] at this
      exact (Array.getElem?_eq_some_iff.1 this).1
    refine ⟨d, us, l, h1, h2, h3, h4, h5, fun u hu => hsz u (h6 u hu), ?_⟩
    have he : lvHs p' us = lvHs p us := by
      unfold lvHs
      apply List.map_congr_left
      intro u hu
      rw [hlv u (h6 u hu)]
    rw [he]
    exact (hp'.wf.index _ _).mpr (hgr.ext.node? ((hp.wf.index _ _).mp h7))

/-- **What a hit in the table is**: the maker of the level list gives the table's handle and leaves the store as it is. -/
theorem lgList_use {p : PState} {L : List (BitVec 8)} {o : Nat} {v n : BitVec 32} (hL : o + 8 ≤ L.length)
    (h : lgList p (win L o) v n) :
    ∃ (d : Nat) (us : List Nat), d ≤ 8 ∧ n = BitVec.ofNat 32 d ∧ ListAt (L.drop o) d us ∧ (∀ u ∈ us, u < p.levels.size) ∧
      p.st.internLsC2 (us.map fun u => p.levels[u]?.getD 0) = some (v.toNat, p.st) := by
  obtain ⟨d, us, l, h1, h2, h3, h4, ⟨s, hs, hb⟩, h6, h7⟩ := h
  have he : (L.drop o).take 8 = l := wob_inj (by simp; omega) h2 h1
  refine ⟨d, us, h3, h4, ⟨s, hs, ?_⟩, h6, Store.internC2_ls_hit h7⟩
  rw [← hb, ← he, List.take_take, show min d 8 = d by omega]

/-- **What the routine puts in**: the list just read at `o`, its text of at most eight bytes, and the handle its maker gave. -/
theorem lgList_put {p : PState} {st' : Store} {L : List (BitVec 8)} {o d : Nat} {us : List Nat} {v : BitVec 32}
    (hL : o + 8 ≤ L.length) (hd : d ≤ 8) (h : ListAt (L.drop o) d us) (hu : ∀ u ∈ us, u < p.levels.size)
    (hv : st'.index[Node.ls (lvHs p us)]? = some v.toNat) :
    lgList { p with st := st' } (win L o) v (BitVec.ofNat 32 d) ∧ win L o ≠ 0#64 := by
  obtain ⟨s, hs, hb⟩ := h
  have hl8 : ((L.drop o).take 8).length = 8 := by simp; omega
  have hb' : bytesU (((L.drop o).take 8).take d) = s ++ [0x5D] := by
    rw [List.take_take, show min d 8 = d by omega]; exact hb
  refine ⟨⟨d, us, _, rfl, hl8, hd, rfl, ⟨s, hs, hb'⟩, hu, hv⟩, ?_⟩
  intro h0
  have h0' : (L.drop o).take 8 = List.replicate 8 0#8 := by
    refine wob_inj hl8 (by simp) (h0.trans (by decide))
  rw [h0'] at hb'
  have hm : (0x5D : UInt8) ∈ bytesU ((List.replicate 8 0#8).take d) := by rw [hb']; simp
  unfold bytesU at hm
  obtain ⟨b, hb1, hb2⟩ := List.mem_map.1 hm
  have := List.eq_of_mem_replicate (List.mem_of_mem_take hb1)
  subst this
  exact absurd hb2 (by decide)

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
