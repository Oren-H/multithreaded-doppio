import ConLecheX86.Prove.F9.PinsC.SubstAllPutMissLemmas
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLemmas
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllDefs
import ConLecheX86.F2.Prove.F9.PinsC.SubstMemo
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Model2.Repair1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA.PM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.SCA
open_if_ns ConLecheX86.Prove.F9.PinsC.SCA.PM
open_if_ns ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.SCA

/-! ## The binary arms (app, lam, forallE): the node, the model -/

theorem bin_tag {f a : Nat} {ctor : Handle → Handle → NodeE} {mkS : Store → Handle → Handle → Option (Handle × Store)}
    (hk3 : (ctor = NodeE.app ∧ mkS = Store.mkApp2) ∨ (ctor = NodeE.lam ∧ mkS = Store.mkLam2) ∨
      (ctor = NodeE.forallE ∧ mkS = Store.mkForallE2)) :
    tagOf (.e (ctor f a)) = 5 ∨ tagOf (.e (ctor f a)) = 6 ∨ tagOf (.e (ctor f a)) = 7 := by
  rcases hk3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [tagOf]

/-- **A binary node's two children** in the arena's units. -/
theorem bin_word {st : Store} {au : List (BitVec 32)} (har : ArenaOK2 st au) {e f a : Nat} {ent : Entry}
    {ctor : Handle → Handle → NodeE} (hc : ctor = NodeE.app ∨ ctor = NodeE.lam ∨ ctor = NodeE.forallE)
    (hent : st.nodes[e]? = some ent) (hn : ent.node = .e (ctor f a)) :
    au.getD (e + 1) 0#32 = BitVec.ofNat 32 f ∧ au.getD (e + 2) 0#32 = BitVec.ofNat 32 a := by
  have := (har.node _ ent hent).2
  rw [hn] at this
  rcases hc with rfl | rfl | rfl <;> exact this

/-- **The model of a binary arm** (`scaM_app`, `scaM_lam`, `scaM_forallE` in one form). -/
theorem scaM_bin {n r : Handle} {N : Name} {R : Expr} {st : Store} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) {e f a : Handle} {ctor : Handle → Handle → NodeE}
    {mkS : Store → Handle → Handle → Option (Handle × Store)}
    (hk3 : (ctor = NodeE.app ∧ mkS = Store.mkApp2) ∨ (ctor = NodeE.lam ∧ mkS = Store.mkLam2) ∨
      (ctor = NodeE.forallE ∧ mkS = Store.mkForallE2)) (hv : st.viewE? e = some (ctor f a)) :
    scaM n r st e = (match scaM n r st f with
      | some (f', st1) =>
        match scaM n r st1 a with
        | some (a', st2) => if f' == f && a' == a then some (e, st2) else mkS st2 f' a'
        | none => none
      | none => none) := by
  rcases hk3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact scaM_app hwf hn hr hv
  · exact scaM_lam hwf hn hr hv
  · exact scaM_forallE hwf hn hr hv

/-- **The walk's result decodes**, and the store only grew. -/
theorem scaM_res {n r : Handle} {st st' : Store} {e e' : Handle} (hwf : st.WF) (hn : (st.decodeN n).isSome)
    (hr : (st.decodeE r).isSome) (hd : (st.decodeE e).isSome) (h : scaM n r st e = some (e', st')) :
    (st'.decodeE e').isSome ∧ st'.WF ∧ st.Ext st' := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  have hF : substAllF n r st e = some (e', st') := by rw [← scaM'_eq_F hwf hN hR]; exact h
  obtain ⟨g, d⟩ := substAllF_spec hwf hN hR hE hF
  obtain ⟨w', x'⟩ := g.wf_ext hwf
  exact ⟨by rw [d]; rfl, w', x'⟩

/-- **The memo invariant at a grown store** (every live slot's key decodes: `ScaP_ext`). -/
theorem memo_ext {n r : Handle} {st st' : Store} {gen : BitVec 32} {ws : List (BitVec 64)} (hwf : st.WF)
    (hwf' : st'.WF) (hx : st.Ext st') (hn : (st.decodeN n).isSome) (hr : (st.decodeE r).isSome)
    (hm : MemoOK (ScaP n r st) kSall gen ws) : MemoOK (ScaP n r st') kSall gen ws := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  exact Walk.MemoOK.mono hm (fun key res hp => ⟨isSome_decodeE_ext hx hp.1, ScaP_ext hwf hwf' hx hN hR hp.1 hp.2⟩)

/-! ## A store function's step -/

theorem MakeStep.S'' {T : Tables2} {x y : QX T} (h : MakeStep x y) : y.S = x.S := h.1
theorem MakeStep.B'' {T : Tables2} {x y : QX T} (h : MakeStep x y) : y.B = x.B := h.2.1
theorem MakeStep.ext'' {T : Tables2} {x y : QX T} (h : MakeStep x y) : x.st.Ext y.st := h.2.2.1.1
theorem MakeStep.lo'' {T : Tables2} {x y : QX T} (h : MakeStep x y) : y.lo = x.lo := h.2.2.2.2.2.2.2.2.2.2.1

theorem QAcc_of_step [XHost] {T : Tables2} {x x' : QX T} (hs : MakeStep x x') (h : QAcc x) : QAcc x' := by
  obtain ⟨hS, hB, ⟨-, hg, -, -⟩, -, -, he, hhs, -, -, hwb, -, hta, -⟩ := hs
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨?_, hta a2, ?_, ?_, ?_, by rw [hS]; exact a6⟩
  · rw [hS, hB]; exact StoreAcc2.of_grow a1 hg
  · rw [he]; exact a3
  · rw [hS, hhs]; exact a4
  · rw [hwb]; exact a5

/-- The arm a binary node's tag selects. -/
theorem bin_sel {f a : Nat} {ctor : Handle → Handle → NodeE} {mkS : Store → Handle → Handle → Option (Handle × Store)}
    (hk3 : (ctor = NodeE.app ∧ mkS = Store.mkApp2) ∨ (ctor = NodeE.lam ∧ mkS = Store.mkLam2) ∨
      (ctor = NodeE.forallE ∧ mkS = Store.mkForallE2)) {c : Nat} (ht : tagOf (Node.e (ctor f a)) = c) :
    (c = 5 ∧ ctor = NodeE.app ∧ mkS = Store.mkApp2) ∨ (c = 6 ∧ ctor = NodeE.lam ∧ mkS = Store.mkLam2) ∨
      (c = 7 ∧ ctor = NodeE.forallE ∧ mkS = Store.mkForallE2) := by
  rcases hk3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨ht.symm, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨ht.symm, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨ht.symm, rfl, rfl⟩)

end ConLecheX86.F2.Prove.F9.PinsC.SCA.PM

/-! Axiom guards. -/
