import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.F11.Blk.RecsCv202
import ConLecheX86.Prove.F11.DmatchLvls
import ConLecheX86.Prove.F11.DgenLiveQ

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Blk.Elim

theorem intern2_run (T : ConLecheX86.F2.Prove.F11.TierI) {s s' : RState} {v : Node} {h : Handle}
    (hr : @internF2 RState T.I v s = .ok (h, s')) : s.store.intern2 v = some (h, s'.store) := by
  rw [ConLecheX86.F2.Prove.F11.tier_intern] at hr
  unfold Red.runW at hr
  cases hi : s.store.intern2 v with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, Except.pure] at hr
    cases hr
  | some p =>
    obtain ⟨a, st'⟩ := p
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, set, StateT.set,
      Except.bind, pure, Except.pure, StateT.pure] at hr
    cases hr
    rfl

/-- **The anonymous name, interned at the tier, decodes** in the answer's store when that store is well formed: a hit
leaves the store as it was (the index names the node), a new node sits at its place. -/
theorem anon_live (T : ConLecheX86.F2.Prove.F11.TierI) {s s' : RState} {h : Handle}
    (hr : @internNNodeF2 RState T.I NodeN.anonymous s = .ok (h, s')) (hwf' : s'.store.WF) :
    ConLecheX86.Prove.F11.Leaf.LiveNm s'.store h := by
  have hr' : @internF2 RState T.I (.n .anonymous) s = .ok (h, s') := hr
  have hi := intern2_run T hr'
  have hn : s'.store.node? h = some (.n .anonymous) := by
    rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, hst⟩ | ⟨-, -, -, hh, hst⟩
    · exact (hwf'.index _ _).mp (by rw [hst]; exact hidx)
    · rw [hst, hh]; exact ConLecheX86.Link.addNode2_node_place _ _
  unfold ConLecheX86.Prove.F11.Leaf.LiveNm
  rw [ConLecheX86.Link.decodeN_view_lt (ConLecheX86.Link.viewN_of_node hn) (hwf'.kids_lt hn)]
  rfl

end ConLecheX86.F2.Prove.F11.Blk.Elim
