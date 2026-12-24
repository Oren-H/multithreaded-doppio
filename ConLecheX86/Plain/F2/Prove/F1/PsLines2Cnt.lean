import ConLecheX86.Plain.F2.Prove.F1.PsLines2Mem

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

/-- A number taken from the counter, when it does not wrap. -/
theorem toInt_sub {c : BitVec 64} {n : Nat} (hn : n < 2 ^ 63) (h2 : -(2 : Int) ^ 63 ≤ c.toInt - n) :
    (c - BitVec.ofNat 64 n).toInt = c.toInt - n := by
  have e : (BitVec.ofNat 64 n).toInt = n := by
    rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> omega
  have hc := BitVec.toInt_lt (x := c)
  rw [BitVec.toInt_sub, e, Int.bmod_eq_of_le] <;> omega

/-- **One line on.** The line takes `n` from the counter, and has taken `e` before: it has at least two and a half times as many bytes (LF included), and, while the counter is positive,
at most `64 n`, `4 n` units, `n` slots of T_APP and `n` ids. -/
theorem CntOK.sub {ls : List (List UInt8)} {k top limit room ne cap top' limit' room' ne' e : Nat} {c : BitVec 64} (n : Nat)
    (h : CntOK ls k top limit room ne cap c e) (hL : (enc ls).length < 2 ^ 64) (hk : k < ls.length)
    (hn : 5 * (n + e) ≤ 2 * (ls[k].length + 1))
    (H : 0 < c.toInt → ls[k].length + 1 ≤ 64 * n ∧ limit' = limit ∧ top' ≤ top + 4 * n ∧ room ≤ room' + n ∧ ne' ≤ ne + n) :
    CntOK ls (k + 1) top' limit' room' ne' cap (c - BitVec.ofNat 64 n) := by
  have hs := off_succ hk
  have hle := off_lt hk
  have hlow := h.low
  have e : (c - BitVec.ofNat 64 n).toInt = c.toInt - n := toInt_sub (by omega) (by omega)
  refine ⟨by rw [e, hs]; push_cast; omega, ?_, ?_, ?_, ?_⟩ <;> rw [e] <;> intro h0 <;> obtain ⟨h1, h2, h3, h4, h5⟩ := H (by omega)
  · have := h.bytes (by omega); rw [hs]; push_cast; omega
  · have := h.arena (by omega); subst h2; omega
  · have := h.slots (by omega); omega
  · have := h.ids (by omega); omega

/-! ## What a maker does to the arena's top -/

/-- A made node takes its units and at most one pad; the arena's end stays. -/
theorem intern2_top {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st'.top ≤ st.top + v.units + 1 ∧ st'.cap = st.cap := by
  unfold Store.intern2 at hi
  split at hi
  · cases hi; exact ⟨by omega, rfl⟩
  · split at hi
    · cases hi
      have := place_le_succ st.top v
      exact ⟨by show placeU st.top v + v.units ≤ _; omega, rfl⟩
    · cases hi

theorem internC2_top {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    st'.top ≤ st.top + v.units + 1 ∧ st'.cap = st.cap := by
  rcases ConLecheX86.Model.Store.internC2_or hi with ⟨h1, -⟩ | ⟨-, -, -, h1⟩
  · exact intern2_top h1
  · unfold Store.internP2 Store.intern2 at h1
    have := place_le_succ st.top v
    split at h1
    · cases h1; exact ⟨by show placeU st.top v ≤ _; omega, rfl⟩
    · split at h1
      · cases h1
        refine ⟨?_, rfl⟩
        show placeU (placeU st.top v) v + v.units ≤ _
        rw [show placeU (placeU st.top v) v = placeU st.top v by unfold placeU; split <;> omega]; omega
      · cases h1

variable {V : Tables2} {W : RestView} [XHost]

/-- **The counter behind `ps_plain__made`**: an expression line of 12 to 192 bytes whose maker took at most 12 units and 3 slots; the longer, the more the line has taken before. -/
theorem CntOK.made {x : LsArgs V (withTab W)} {k : Nat} {p p' : PState} {q q' : PImg V (withTab W)} {g : Rd} {e : Nat} (h : LoopCnt x k q g e)
    (hLA : LinesAt x.ls x.L) (hk : k < x.ls.length) (h12 : 5 * (3 + e) ≤ 2 * (x.ls[k].length + 1))
    (hq : StoreImgOK2 p.st q.img) (hq' : StoreImgOK2 p'.st q'.img)
    (H : 0 < g.cnt.toInt → x.ls[k].length + 1 ≤ 192 ∧ p'.st.top ≤ p.st.top + 12 ∧ p'.st.cap = p.st.cap ∧
      q'.img.tapp.limit = q.img.tapp.limit ∧ q'.img.tapp.count ≤ q.img.tapp.count + 3) :
    CntOK x.ls (k + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) q.ids.cap (g.cnt - 3#64) := by
  have hL : (enc x.ls).length < 2 ^ 64 := by have := hLA.2.2.1; have := hLA.2.2.2; omega
  refine CntOK.sub 3 h hL hk (by omega) fun h0 => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := H h0
  exact ⟨by omega, by rw [hq'.limit, hq.limit, h3], by rw [hq'.top, hq.top]; omega, by omega, by omega⟩

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
