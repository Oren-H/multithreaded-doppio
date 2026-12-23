import ConLecheX86.Prove.F9.LpsEqRW
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.G4T.K53DEq
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

/-! ## Lists and words -/

section Pure

theorem d_drop_min {α : Type} (l : List α) (p : Nat) : l.drop (min p l.length) = l.drop p := by
  rcases Nat.le_total p l.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]

theorem d_cells32_append (l : List Handle) (d : Nat) :
    G0.cells32 l = G0.cells32 (l.take d) ++ G0.cells32 (l.drop d) := by
  simp only [G0.cells32, ← List.map_append, List.take_append_drop]

theorem d_cells32_length (l : List Handle) : (G0.cells32 l).length = l.length := by
  simp only [G0.cells32, List.length_map]

theorem d_toNat_cells32 {l : List Handle} (h : ∀ a ∈ l, a < 2 ^ 32) : (G0.cells32 l).map BitVec.toNat = l := by
  unfold G0.cells32
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (h a ha)

theorem d_sl_full {v : List (BitVec 32)} {n : Nat} (h : v.length = n) : ConLecheX86.Prove.F9.LpsEqRW.sl v 0 n = v := by
  simp only [ConLecheX86.Prove.F9.LpsEqRW.sl, List.drop_zero]
  exact List.take_of_length_le (by omega)

theorem d_le_sub {a b c d : Nat} (h1 : b ≤ a) (h2 : a + c ≤ d) : a - b + c ≤ d - b := by omega

theorem d_allLive_drop {st : Store} {l : List Handle} (h : AllLiveH st l) (d : Nat) : AllLiveH st (l.drop d) :=
  fun a ha => h a (List.mem_of_mem_drop ha)

theorem d_allLive_ext {st st' : Store} {l : List Handle} (h : AllLiveH st l) (he : st.Ext st') :
    AllLiveH st' l :=
  fun a ha => (h a ha).ext he

theorem d_allLive_lt {st : Store} (hwf : st.WF2) {l : List Handle} (h : AllLiveH st l) : ∀ a ∈ l, a < 2 ^ 32 :=
  fun a ha => ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf (h a ha)

end Pure

/-! ## The room's lists -/

section Room

variable [XHost]

/-- A W_IB list of handles split at `d`. -/
theorem d_lst_split (a : BitVec 64) (l : List Handle) {d : Nat} (hd : d ≤ l.length) :
    Lst a (G0.cells32 l) = IbList a (G0.cells32 (l.take d)) ∗
      (IbList (a + BitVec.ofNat 64 (4 * d)) (G0.cells32 (l.drop d)) ∗
        memRegion (a + BitVec.ofNat 64 (4 * l.length)) (round8 (4 * l.length) - 4 * l.length)) := by
  unfold Lst IbList
  rw [d_cells32_length, d_cells32_append l d, X86WP.Heap.WordList.words32_append, d_cells32_length,
    List.length_take, Nat.min_eq_left hd, sepConj_assoc]

theorem d_lst_join (a : BitVec 64) (l : List Handle) {d : Nat} (hd : d ≤ l.length) :
    IbList a (G0.cells32 (l.take d)) ∗
      (IbList (a + BitVec.ofNat 64 (4 * d)) (G0.cells32 (l.drop d)) ∗
        memRegion (a + BitVec.ofNat 64 (4 * l.length)) (round8 (4 * l.length) - 4 * l.length)) ⊢
      Lst a (G0.cells32 l) := by
  rw [d_lst_split a l hd]; exact entails_refl _

/-- The list an erasure hands back, with its pad: a W_IB list. -/
theorem d_out_lst (rt : BitVec 64) {v : List Handle} {k : Nat} (h : v.length = k) :
    IbList rt (v.map (BitVec.ofNat 32)) ∗ memRegion (rt + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k) ⊢
      Lst rt (v.map (BitVec.ofNat 32)) := by
  unfold Lst; rw [List.length_map, h]; exact entails_refl _

end Room

/-! ## Memory helpers -/

section Mem

variable [XHost]

theorem d_end_any {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem d_wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem d_ent_conv {P A B Q : SepProp} (he : P ⊢ A ∗ Q) (hab : A ⊢ B) : P ⊢ B ∗ Q :=
  entails_trans he (sepConj_mono_left hab)

/-- The return slot given back to the stack area. -/
theorem d_stack_join {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion (r - BitVec.ofNat 64 8) 8 ∗ memRegion lo (r.toNat - 8 - lo.toNat) ⊢
      memRegion lo (r.toNat - lo.toNat) := by
  rw [memRegion_split_below h]; exact entails_refl _

theorem d_out_noRO (nd : Nat) : ∀ (a : K53Erase.Args) (v : List Handle) (s : MachineData) (rt rt' : BitVec 64),
    SepProp.NoRO ((K53Erase.sig nd).out a v s rt rt') := by
  intro a v s rt rt'
  simp only [K53Erase.sig, K53Erase.out]
  exact (SepProp.NoRO.pure _).sepConj ((words32_noRO _ _).sepConj (SepProp.NoRO.memRegion _ _))

end Mem

/-! ## The region -/

section Region

variable (T : TierI) [XHost]

end Region

end ConLecheX86.F2.Prove.F11.G4T.K53
