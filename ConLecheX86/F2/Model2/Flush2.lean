module

public import ConLecheX86.M2.Flush
public import ConLecheX86.F2.Store.Store2

@[expose] public section

namespace ConLecheX86.Model

/-- Whether the node at handle `h` of `st` is a 12-byte node (application, lambda, pi); `false` at a handle with
no node. -/
def Store.smallAt (st : Store) (h : Handle) : Bool :=
  match st.node? h with
  | some v => v.small
  | none => false

def RState.flushT2 (K : Handle → Bool) (st' : Store) (s : RState) : RState :=
  { s with
    store := st'
    t1 := s.t1.keep fun k v => K k && K v && !s.store.smallAt k
    t2 := s.t2.keep fun k v => K k && K v && !s.store.smallAt k
    xrec := {}
    pair := {}
    pair2 := {}
    constTy := s.constTy.keep fun k v => K k && (v == 1 || K v)
    constVal := s.constVal.keep fun k v => K k && K v
    ruleC := {}
    lsimp := s.lsimp.keep fun k v => K k && K v
    lnz := s.lnz.keep fun k _ => K k
    leqvC := {}
    inst := {}
    hm := s.hm.flush
    opened := []
    lows := [] }

end ConLecheX86.Model

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

theorem SubT.flushT2 (K : Handle → Bool) (st' : Store) (s : RState) : SubT K s (s.flushT2 K st') := by
  refine ⟨fun eager sl k v h => ?_, fun eager a b r h => ?_, fun k i h => ?_, fun k i h => ?_,
    fun c j ls i h => ?_, fun u v h => ?_, fun u b h => ?_, fun u v b h => ?_, fun k vs d r h => ?_, fun _ h => List.eq_of_mem_replicate h,
    (fun i => by show ({} : Std.HashMap Nat AskSlot).get? i = none; simp), (fun k W h => by simp [RState.getW, RState.flushT2] at h),
    (fun i => by show ({} : Std.HashMap Nat RkSlot).get? i = none; simp), (fun _ _ _ _ _ _ hx => by simp [RState.wayAt, RState.flushT2] at hx), fun _ _ _ _ hx => by simp [RState.flushT2] at hx⟩
  · cases eager <;> cases sl <;>
      simp only [RState.getU, RState.flushT2, Std.HashMap.getElem?_empty, Option.bind_none,
        reduceCtorEq] at h ⊢
    · obtain ⟨h1, hp⟩ := Memo.get?_keep h
      simp only [Bool.and_eq_true] at hp
      exact ⟨h1, hp.1.1, hp.1.2, fun h => nomatch h⟩
    · obtain ⟨h1, hp⟩ := Memo.get?_keep h
      simp only [Bool.and_eq_true] at hp
      exact ⟨h1, hp.1.1, hp.1.2, fun h => nomatch h⟩
  · have hz : ∀ t : RState, t.pair = {} → t.getB eager (a, b) = none := by
      intro t ht
      simp only [RState.getB, ht, Std.HashMap.getElem?_empty]
    rw [hz (s.flushT2 K st') rfl] at h
    cases h
  · obtain ⟨h0, hp⟩ := Memo.get?_keep (t := s.constTy) h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    exact ⟨h0, hp⟩
  · obtain ⟨h0, hp⟩ := Memo.get?_keep (t := s.constVal) h
    simp only [Bool.and_eq_true] at hp
    exact ⟨h0, hp⟩
  · have hz : ∀ t : RState, t.ruleC = {} → t.ruleBody.get? (c, j, ls) = none := by
      intro t ht
      simp only [RState.ruleBody, ht, Std.HashMap.getElem?_empty]
    rw [hz (s.flushT2 K st') rfl] at h
    cases h
  · obtain ⟨h0, hp⟩ := Memo.get?_keep (t := s.lsimp) h
    simp only [Bool.and_eq_true] at hp
    exact ⟨h0, hp⟩
  · obtain ⟨h0, hp⟩ := Memo.get?_keep (t := s.lnz) h
    exact ⟨h0, hp⟩
  · have hz : ∀ t : RState, t.leqvC = {} → t.eqv.get? (u, v) = none := by
      intro t ht
      simp only [RState.eqv, ht, Std.HashMap.getElem?_empty]
    rw [hz (s.flushT2 K st') rfl] at h
    cases h
  · simp [RState.flushT2, Memo.get?_empty] at h

theorem KOK.flushT2 {P env : Env} {fe fe' : EnvV} {s : RState} {K : Handle → Bool} {st' : Store}
    (h : KOK P env fe s) (hk : DecKept s.store st' K) (hwf : st'.WF) (hb : EnvOK st' fe'.base P)
    (hv : EnvOKV st' fe' env) (hres : st'.ResOK P) (hctx : st'.ctx = []) : KOK P env fe' (s.flushT2 K st') :=
  KOK.sub h hk (SubT.flushT2 K st' s) hwf hb hv hres (OpenedOK.nil st') (CtxOK.nil hctx) h.strict

end ConLecheX86.Link.Kept
