import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.M3a.WhnfCore
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ProjLit
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

theorem view_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    Red.view h σ = .ok (v, σ) := by
  simp [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

/-- The low byte of a live expression node's header unit is its tag. -/
theorem tag8 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  apply BitVec.eq_of_toNat_eq
  rw [ConLecheX86.F2.Prove.F5.Spine.tag_byte, ht, BitVec.toNat_ofNat]
  omega

theorem not_strLit_of_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : (BitVec.setWidth 8 (us.getD h 0#32) == 10#8) = false) :
    ∀ sh, e ≠ .strLit sh := by
  rw [tag8 har hv] at ht
  intro sh he
  subst he
  simp [tagOf] at ht

theorem strLit_of_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.setWidth 8 (us.getD h 0#32) = 10#8) :
    ∃ sh, e = .strLit sh := by
  rw [tag8 har hv] at ht
  cases e <;> simp [tagOf] at ht ⊢

end ConLecheX86.F2.Prove.F7.ProjLit
