import ConLecheX86.Prove.Kept.Fresh
import ConLecheX86.Prove.Kept.FreshLemmas
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.Kept.Ret
import X86WP.Heap.Field
import ConLecheX86.Prove.Kept.ResWalkLemmas
import ConLecheX86.M4a.WalksLink
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.Kept.Fresh

variable [XHost]

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

omit [XHost] in
theorem freshStore_phase {st : Store} {V : EnvV} {h : Handle} (hv : V.ovl ≠ []) : freshStore st V h = some st := by
  simp [freshStore, List.isEmpty_iff, hv]

omit [XHost] in
theorem freshStore_bound {st : Store} {V : EnvV} {h : Handle} {b : Bool} {vis' : HSet} (hv : V.ovl = [])
    (hres : crGo { st with res := {} } V st.natRes st.strRes {} h st.res = some (b, vis')) :
    freshStore st V h = some { st with res := vis' } := by
  simp [freshStore, resMarkH, hv, hres]

omit [XHost] in
theorem hot_res {keyOf : Node → Option (BitVec 64)} {st : Store} {t : HotImg} (h : HotOK keyOf st t)
    (vis : HSet) : HotOK keyOf { st with res := vis } t :=
  ⟨h.lg_pos, h.lg_le, h.len, h.count, h.limit, h.limit_lt, h.sound, h.complete⟩

omit [XHost] in
/-- The reservation in two words: `res_walk`'s return cell and the pad. -/
theorem split16 {r : BitVec 64} : memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide),
    show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega]

end ConLecheX86.Prove.Kept.Fresh
