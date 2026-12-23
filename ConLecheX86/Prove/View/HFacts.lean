import ConLecheX86.Prove.View.HSlots
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.F7.SlcLink
import ConLecheX86.M1.LinkHC
import ConLecheX86.M3b.Runs

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin (PinsOK gH)

namespace ConLecheX86.Prove.View

variable {fe : EnvV} {st : Store} {hs : List (BitVec 32)}

/-- The two names of the pinned table's slots are one function (no evaluation: both unfold to the same match). -/
theorem biGhostH_eq : biGhostH = gH := by
  unfold biGhostH F9.Pin.gH F9.Pin.gRun
  generalize runG biStrs biSteps ⟨emptyG, []⟩ = r
  cases r <;> rfl

theorem biSlotsOK_iff_pins : BiSlotsOK st hs ↔ PinsOK st hs := by
  unfold BiSlotsOK PinsOK
  rw [biGhostH_eq]
  exact Iff.rfl

/-! ## The pinned table's slots read here -/

/-- A level slot read (`gL`) that answers is the slot's level. -/
theorem gL_some {H : Nat → Option BV} {i : Nat} {x : Level} (h : gL H i = some x) : H i = some (.l x) := by
  unfold gL at h
  split at h
  · rename_i y hy
    cases h
    exact F9.Pin.rdS_some hy
  · cases h

/-- **Slot 66 of the pinned table is `Level.zero`** (`wkG`'s `lZero`). -/
theorem gH_lzero : gH 66 = some (.l .zero) := by
  have h := F9.Pin.wkG_gH
  rw [F9.Pin.wkG_eq] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, lZ, hlZ, _, -, _, -, _, -, heq⟩ := h
  rw [F9.Pin.wkExpected_eq] at heq
  simp only [WKV.mk.injEq] at heq
  rw [gL_some hlZ, ← heq.2.2.1]

/-- **Slot 69 of the pinned table is `const Nat []`.** -/
theorem gH_nat : gH 69 = some (.e (.const natName [])) := by decide +kernel

/-- **Slot 82 of the pinned table is `const String []`.** -/
theorem gH_string : gH 82 = some (.e (.const stringName [])) := by decide +kernel

/-- **Slot 70 of the pinned table is `const Nat.zero []`.** -/
theorem gH_natZero : gH 70 = some (.e (.const natZeroName [])) := by decide +kernel

/-- **Slot 71 of the pinned table is `const Nat.succ []`.** -/
theorem gH_natSucc : gH 71 = some (.e (.const natSuccName [])) := by decide +kernel

/-! ## The facts -/

/-- The area has 4096 slots. -/
theorem hsLen_of_pins (hbi : PinsOK st hs) : 83 ≤ hs.length := by
  rw [hbi.1]; decide

/-- **The well-known table decodes to its names**. -/
theorem wkOK_of_slots (hwk : ∀ k : WkN, k.idx < hs.length ∧ (hs.getD k.idx 0#32).toNat = fe.wk.get k)
    (hbi : PinsOK st hs) : WkOK st fe.wk := fun k => by
  rw [← (hwk k).2]; exact F9.PinsB.pins_wk hbi k

/-- A handle with a node is not `0` (`WF.span`: entries lie in `[1, top)`). -/
theorem ne_zero_of_node (hwf : st.WF) {h : Handle} {v : Node} (hn : st.node? h = some v) : h ≠ 0 := by
  unfold Store.node? at hn
  obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp hn
  exact Nat.pos_iff_ne_zero.mp (hwf.span h ent he).1

theorem sorryLive_of_wkOK (hwf : st.WF) (hok : WkOK st fe.wk) :
    fe.wk.get .sorryAxName ≠ 0 ∧ ∃ v, st.node? (fe.wk.get .sorryAxName) = some (.n v) := by
  obtain ⟨v, hv⟩ := F9.PinsB.node_of_decodeN (hok .sorryAxName)
  exact ⟨ne_zero_of_node hwf hv, v, hv⟩

/-- The first 23 well-known names in `WkN.all` sit at their own index. -/
theorem wkN_all_idx : ∀ j < 23, (WkN.all[j]?).map (·.idx) = some j := by decide

/-- **A well-known name slot holds a live NAME node.** -/
theorem nameNode_of_pins (hbi : PinsOK st hs) (k : WkN) :
    ∃ v, st.node? (hs.getD k.idx 0#32).toNat = some (.n v) :=
  F9.PinsB.node_of_decodeN (F9.PinsB.pins_wk hbi k)

/-- **Every slot below 23 (the first well-known names) holds a live NAME node.** -/
theorem nameNode_of_slot (hbi : PinsOK st hs) {j : Nat} (hj : j < 23) :
    ∃ v, st.node? (hs.getD j 0#32).toNat = some (.n v) := by
  obtain ⟨k, -, hk⟩ := Option.map_eq_some_iff.1 (wkN_all_idx j hj)
  rw [← hk]
  exact nameNode_of_pins hbi k

theorem hnames_of_pins (hbi : PinsOK st hs) :
    23 ≤ hs.length ∧ ∀ j, (3 ≤ j ∧ j < 6) ∨ (16 ≤ j ∧ j < 23) →
      ∃ v, st.node? (hs.getD j 0#32).toNat = some (.n v) := by
  refine ⟨by rw [hbi.1]; decide, fun j hj => nameNode_of_slot hbi ?_⟩
  omega

/-- **Slot 66 holds the handle the intern finds for `Level.zero`**. -/
theorem lzero_of_pins (hwf : st.WF) (hbi : PinsOK st hs) :
    hs.length = 4096 ∧ st.index[Node.l .zero]? = some (hs.getD 66 0#32).toNat := by
  refine ⟨hbi.1, ?_⟩
  have hd : st.decodeL (hs.getD 66 0#32).toNat = some .zero := hbi.2 66 _ gH_lzero
  have hv : st.viewL? (hs.getD 66 0#32).toNat = some .zero := decodeL_inv hd
  exact (hwf.index _ _).2 (node?_of_viewL hv)

/-- A level list that decodes to `[]` is the node `.ls []`. -/
theorem ls_nil_of_decode {h : Handle} (hd : st.decodeLs h = some []) : st.node? h = some (.ls []) := by
  obtain ⟨l, hv, -, hl⟩ := decodeLs_inv hd
  cases l with
  | nil => exact node?_of_viewLs hv
  | cons u us =>
    simp only [decodeLList, opt2] at hl
    split at hl <;> cases hl

end ConLecheX86.Prove.View
