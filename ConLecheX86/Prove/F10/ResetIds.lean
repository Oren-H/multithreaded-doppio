import ConLecheX86.Prove.F1.Apply
import ConLecheX86.Prove.Store.AccGrow
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.Prove.F10.ResetIds

/-- The id maps' cells cover the capacity (their contents are any values). -/
structure IdsRoom (ids : IdImg) : Prop where
  maps : Rooms ids
  exm : ids.exm.length = ids.xl
  xl : ids.xl ≤ 2 ^ 28
  lvm : ids.lvm.length = 2 ^ 17
  pos : 1 ≤ ids.cap

theorem IdsRoom.nm {ids : IdImg} (h : IdsRoom ids) : ids.nm.cells.length = ids.cap + ids.xl := h.maps.nm
theorem IdsRoom.lv {ids : IdImg} (h : IdsRoom ids) : ids.lv.cells.length = ids.cap := h.maps.lv
theorem IdsRoom.ex {ids : IdImg} (h : IdsRoom ids) : ids.ex.cells.length = ids.cap + ids.xl := h.maps.ex
theorem IdsRoom.le {ids : IdImg} (h : IdsRoom ids) : ids.cap ≤ 2 ^ 32 := Nat.le_trans (Nat.le_add_right _ _) h.maps.le

variable [XHost]

omit [XHost] in
/-- The grant of `dg + 16` bytes below the entry `rsp` `r`: the pad word, the call's return slot, the maker's grant. -/
theorem grantPad (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by lia) hd, show dg + 16 - 8 = dg + 8 by lia]
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by lia) (by lia), show dg + 8 - 8 = dg by lia]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hb, hc]

omit [XHost] in
/-- The memory after a call whose post opens three ghost values under a pure fact. -/
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- `sat_open3` under a WP judgement. -/
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-- A map of one entry, written at cell 0 of an empty one. -/
theorem mapOK_one {m : MapImg} {cap : Nat} (hlen : cap ≤ m.cells.length) (hz : ∀ k, m.cells.getD k 0#32 = 0#32) (hpos : 1 ≤ cap) {v : BitVec 64}
    {a : Handle} (hv : v.toNat = a) (ha : a < 2 ^ 32) :
    MapOK #[a] ⟨m.base, m.cells.set 0 (BitVec.setWidth 32 v)⟩ 1 cap := by
  refine ⟨rfl, by simp only [List.length_set]; exact hlen, hpos, fun k hk => ?_, fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), ← List.getD_eq_getElem?_getD]; exact hz k⟩
  have hk0 : k = 0 := by simp at hk; lia
  subst hk0
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by lia)]
  simp only [Option.getD_some, BitVec.toNat_setWidth, hv, List.getElem_toArray, List.getElem_singleton]
  exact Nat.mod_eq_of_lt ha

/-- The empty expression map. -/
theorem mapOK_empty {m : MapImg} {cap : Nat} (hlen : cap ≤ m.cells.length) (hz : ∀ k, m.cells.getD k 0#32 = 0#32) : MapOK #[] m 0 cap :=
  ⟨rfl, hlen, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), fun k _ => hz k⟩

end ConLecheX86.Prove.F10.ResetIds
