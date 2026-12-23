import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.M4a.NamesLink
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.View.Whole

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.View
open X86WP X86WP.Heap

namespace ConLecheX86.F2.Compose.Bridge.PinLaws

open ConLecheX86.F2.Prove.F11 (TierI)

/-! ## 1. Interning a present name is a hit -/

theorem internF2_hit (T : TierI) {σ : RState} {v : Node} {h : Handle} (hwf : σ.store.WF)
    (hv : σ.store.node? h = some v) : @Ind.internF2 RState T.I v σ = .ok (h, σ) := by
  have hi : σ.store.intern2 v = some (h, σ.store) := ConLecheX86.Prove.Store.intern2_hit hwf hv
  unfold Ind.internF2
  simp only [Ind.getStore, Ind.setStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind, Except.pure,
    T.store_eq, hi]
  rw [T.setStore_eq]

theorem internNameF2_str (T : TierI) (pre : ConLeche.Name) (x : String) :
    @Ind.internNameF2 RState T.I (.str pre x) = (do
      let p ← @Ind.internNameF2 RState T.I pre
      let sh ← @Ind.internSF2 RState T.I x
      @Ind.internNNodeF2 RState T.I (.str p sh)) := rfl

theorem internNameF2_num (T : TierI) (pre : ConLeche.Name) (k : Nat) :
    @Ind.internNameF2 RState T.I (.num pre k) = (do
      let p ← @Ind.internNameF2 RState T.I pre
      @Ind.internNNodeF2 RState T.I (.num p k)) := rfl

theorem internNameF2_hit (T : TierI) {σ : RState} (hwf : σ.store.WF) :
    ∀ (N : ConLeche.Name) {h : Handle}, σ.store.decodeN h = some N → @Ind.internNameF2 RState T.I N σ = .ok (h, σ)
  | .anonymous, h, hd => by
    have hv := ConLecheX86.Link.decodeN_inv hd
    simp only at hv
    exact internF2_hit T hwf (ConLecheX86.Link.node?_of_viewN hv)
  | .str pre x, h, hd => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := ConLecheX86.Link.decodeN_inv hd
    have ip := internNameF2_hit T hwf pre hp
    have is : @Ind.internSF2 RState T.I x σ = .ok (xh, σ) :=
      internF2_hit T hwf (ConLecheX86.Link.node?_of_viewS hx)
    have in2 : @Ind.internNNodeF2 RState T.I (.str ph xh) σ = .ok (h, σ) :=
      internF2_hit T hwf (ConLecheX86.Link.node?_of_viewN hv)
    rw [internNameF2_str, ConLecheX86.Prove.F7.RM.bind_ok ip, ConLecheX86.Prove.F7.RM.bind_ok is, in2]
  | .num pre k, h, hd => by
    obtain ⟨ph, hv, -, hp⟩ := ConLecheX86.Link.decodeN_inv hd
    have ip := internNameF2_hit T hwf pre hp
    have in2 : @Ind.internNNodeF2 RState T.I (.num ph k) σ = .ok (h, σ) :=
      internF2_hit T hwf (ConLecheX86.Link.node?_of_viewN hv)
    rw [internNameF2_num, ConLecheX86.Prove.F7.RM.bind_ok ip, in2]

/-! ## 2. The laws as written in their first text are vacuous -/

/-! ## 3. With the later store well formed, both hold -/

/-- A pin law with the later store well formed. -/
def PinsLawWF (pins : List (ConLeche.Name × Nat)) (T : TierI) : Prop :=
  ∀ fe st hs, T.V.hOK fe st hs → ∀ q ∈ pins, q.2 < hs.length ∧ ∀ s : RState, st.Ext s.store → s.store.WF →
    (@Ind.internNameF2 RState T.I q.1) s = .ok ((hs.getD q.2 0#32).toNat, s)

/-- **A well-known name's slot**: inside the H area, and its name interned as a hit at its handle, the state
unchanged. -/
theorem wkPin (T : TierI) {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (h : HOKW fe st hs) (k : WkN) :
    k.idx < hs.length ∧ ∀ s : RState, st.Ext s.store → s.store.WF →
      (@Ind.internNameF2 RState T.I k.name) s = .ok ((hs.getD k.idx 0#32).toNat, s) := by
  refine ⟨(h.wk k).1, fun s hx hwf => ?_⟩
  rw [(h.wk k).2]
  exact internNameF2_hit T hwf k.name (ConLecheX86.Link.WkOK.ext hx h.wkOK k)

theorem hwk_of_hOKW {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (h : HOKW fe st hs) :
    hs.length = 4096 ∧ (hs.getD 17 0#32).toNat = fe.wk.get .stringOfListName :=
  ⟨h.bi.1, (h.wk .stringOfListName).2⟩

theorem pinsLawWF_of_hOK (T : TierI) (hH : ∀ fe st hs, T.V.hOK fe st hs → HOKW fe st hs) :
    PinsLawWF ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.declPins T := by
  intro fe st hs hok q hq
  have h : HOKW fe st hs := hH fe st hs hok
  simp only [ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.declPins, List.mem_cons, List.mem_nil_iff,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wkPin _ h .stringOfByteArrayName
  · exact wkPin _ h .listNilName
  · exact wkPin _ h .listConsName
  · exact wkPin _ h .boolName
  · exact wkPin _ h .byteArrayMkName
  · exact wkPin _ h .arrayMkName
  · exact wkPin _ h .uint8OfNatName

theorem boolPinsLawWF_of_hOK (T : TierI) (hH : ∀ fe st hs, T.V.hOK fe st hs → HOKW fe st hs) :
    PinsLawWF ConLecheX86.Prove.F11.Drv.boolPins T := by
  intro fe st hs hok q hq
  have h : HOKW fe st hs := hH fe st hs hok
  simp only [ConLecheX86.Prove.F11.Drv.boolPins, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact wkPin _ h .boolTrueName
  · exact wkPin _ h .boolFalseName

theorem pinsLawWF2_of_WF {pins : List (ConLeche.Name × Nat)} {T : TierI} (h : PinsLawWF pins T) :
    ∀ fe st hs, T.V.hOK fe st hs → ∀ q ∈ pins, q.2 < hs.length ∧ ∀ s : RState, st.Ext s.store → s.store.WF2 →
      (@Ind.internNameF2 RState T.I q.1) s = .ok ((hs.getD q.2 0#32).toNat, s) :=
  fun fe st hs hok q hq => ⟨(h fe st hs hok q hq).1, fun s hx hw => (h fe st hs hok q hq).2 s hx hw.toWF⟩

section Whole

variable [X86WP.XHost]

end Whole

end ConLecheX86.F2.Compose.Bridge.PinLaws

/-! Axiom prints. -/
