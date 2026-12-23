import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.PinsF2MRest
import ConLecheX86.F2.Walk.Support

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.F2.Entries (RegionCell SupportedIn)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_memRegion supportedIn_intro toNat_eq_add_sub)

namespace ConLecheX86.F2.Compose.PinsM.Supp

/-! ## 1. `SupportedIn` plumbing -/

/-- A supported whole gives its first part supported. -/
theorem supportedIn_fst {Q : BitVec 64 → HeapCell → Prop} {A B : SepProp} :
    SupportedIn Q (A ∗ B) ⊢ SupportedIn Q A ∗ B := by
  rintro _ ⟨⟨g1, g2, hd, rfl, hA, hB⟩, hs, hm⟩
  refine ⟨g1, g2, hd, rfl, ⟨hA, fun x c hc => hs x c ?_, fun x => ?_⟩, hB⟩
  · show (g1.phys x).or (g2.phys x) = some c
    rw [hc]; rfl
  · have h' : (g1.mapped x || g2.mapped x) = false := hm x
    cases e : g1.mapped x
    · rfl
    · rw [e] at h'; cases h'

theorem supportedIn_mono {Q : BitVec 64 → HeapCell → Prop} {P P' : SepProp} (h : P ⊢ P') :
    SupportedIn Q P ⊢ SupportedIn Q P' :=
  fun hh hp => ⟨h hh hp.1, hp.2.1, hp.2.2⟩

/-- The kept part's `anyHeap` leaves the support: `SupportedIn Q (A ∗ (T ∗ anyHeap)) ∗ anyHeap` gives
`SupportedIn Q (A ∗ T) ∗ anyHeap`. -/
theorem supportedIn_merge_any {Q : BitVec 64 → HeapCell → Prop} (A T : SepProp) :
    SupportedIn Q (A ∗ (T ∗ anyHeap)) ∗ anyHeap ⊢ SupportedIn Q (A ∗ T) ∗ anyHeap := by
  refine entails_trans (sepConj_mono_left (supportedIn_mono (Entails.of_eq (sepConj_assoc A T anyHeap).symm))) ?_
  refine entails_trans (sepConj_mono_left supportedIn_fst) ?_
  exact entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right (entails_anyHeap _))

/-! ## 2. The stack area lies in the work block -/

/-! ## 3. The absorption step, supported -/

section Absorb

open ConLecheX86.Prove.F9.Decl (Iface Cells OrderCells StackCells AccD DeclShape RecsV)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOutE)

variable [XHost]

theorem absorb_exPTE_S {I : Iface} {b pb : ByteArray} {S B lo : BitVec 64} {t : MachineData} {α : Sort _}
    (Rg : BitVec 64 → HeapCell → Prop)
    (E : I.G → Prop) (φ : α → Prop) (C X : α → SepProp) (Fr : SepProp) (qOf : α → FrontGhost I)
    (hpure : ∀ g, φ g → I.P.front b pb = .ok ((qOf g).σ0, (qOf g).rs) ∧ DeclShape (qOf g).d ∧
      (qOf g).os.length < 2 ^ 32 ∧ RecsV I (qOf g).d (qOf g).os (qOf g).rs ∧
      (∀ r ∈ (qOf g).rs, I.Live (qOf g).σ0 r) ∧ I.LoOK (qOf g).g0 lo ∧
      AccD I S B (qOf g).d ∧ RdOK (qOf g).ob (4 * (qOf g).os.length))
    (hE : ∀ g, φ g → E (qOf g).g0)
    (hcells : ∀ g, φ g → C g ∗ Fr ⊢ ((Cells I S B (qOf g).d (qOf g).σ0 (qOf g).g0 ∗
      OrderCells S (qOf g).ob (qOf g).os) ∗ X g) ∗ anyHeap)
    (hsupp : ∀ g, φ g → Supp Rg (Cells I S B (qOf g).d (qOf g).σ0 (qOf g).g0 ∗
      OrderCells S (qOf g).ob (qOf g).os))
    (hsx : ∀ g, φ g → Supp Rg (X g))
    (hst : Supp Rg (StackCells lo t)) :
    ((∃∗ g, ⌜φ g⌝ ∗ C g) ∗ StackCells lo t) ∗ Fr ⊢
      SupportedIn Rg (FrontOutE I E b pb S B lo t ∗ (∃∗ g, ⌜φ g⌝ ∗ X g)) ∗ anyHeap := by
  rw [sepExists_sepConj, sepExists_sepConj]
  refine sepExists_elim fun g => ?_
  refine entails_trans (Entails.of_eq
    (P := ((⌜φ g⌝ ∗ C g) ∗ StackCells lo t) ∗ Fr)
    (Q := ⌜φ g⌝ ∗ ((C g ∗ Fr) ∗ StackCells lo t)) (by ac_rfl)) ?_
  refine pure_elim fun h => ?_
  refine entails_trans (sepConj_mono_left (hcells g h)) ?_
  refine entails_trans (Entails.of_eq
    (P := (((Cells I S B (qOf g).d (qOf g).σ0 (qOf g).g0 ∗ OrderCells S (qOf g).ob (qOf g).os) ∗ X g) ∗
      anyHeap) ∗ StackCells lo t)
    (Q := (((Cells I S B (qOf g).d (qOf g).σ0 (qOf g).g0 ∗ OrderCells S (qOf g).ob (qOf g).os) ∗
      StackCells lo t) ∗ X g) ∗ anyHeap) (by ac_rfl)) ?_
  refine sepConj_mono_left (entails_trans
    (supportedIn_intro (supp_sepConj (supp_sepConj (hsupp g h) hst) (hsx g h))) (supportedIn_mono ?_))
  exact sepConj_mono
    (ConLecheX86.Compose.FrPost.frontOutE_of I E b pb S B lo t (qOf g) (hpure g h) (hE g h))
    (entails_trans (pure_intro h) (fun _ hh => ⟨g, hh⟩))

end Absorb

end ConLecheX86.F2.Compose.PinsM.Supp

/-! ## 4. `fr_post_jc5TET`, supported -/

section FrPost

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.Decl (Iface Cells OrderCells StackCells AccD DeclShape RecsV)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args frMainC)
open ConLecheX86.Compose.Bridge (withArea)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsJ FrontPureJ)
open ConLecheX86.F2.Compose.FrPostM.HalfMT (XT)
open ConLecheX86.F2.Prove.F10.FrMainC16.Twin (frMainCT)
open ConLecheX86.F2.Entries (RegionCell SupportedIn)
open ConLecheX86.F2.Walk.Support (Supp)

namespace ConLecheX86.F2.Compose.PinsM.Supp

variable [XHost]

end ConLecheX86.F2.Compose.PinsM.Supp

end FrPost

section HpostT

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (Code CallArgs SliceOk)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut FrontOutE FrontGhost)
open ConLecheX86.Prove.F9.Decl (Cells OrderCells)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args Out frMainC)
open ConLecheX86.F2.Prove.F10.FrMainC16.Twin (frMainCT)
open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hiKeep16)
open ConLecheX86.Compose.Bridge (withArea)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)
open ConLecheX86.F2.Compose.Value (prelude3)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsJ FrontPureJ)
open ConLecheX86.F2.Compose.FrPostM.HalfMT (XT)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf mapAtOf_M)
open ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc (TIimc)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.FrPost.HqJ5At (imAtAt QJSAt)
open ConLecheX86.F2.Entries (RegionCell SupportedIn)
open ConLecheX86.F2.Walk.Support (Supp)

namespace ConLecheX86.F2.Compose.PinsM.Supp

variable [XHost]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

end ConLecheX86.F2.Compose.PinsM.Supp

end HpostT

/-! ## 6. At `ERec2` and the twin ghost -/

section Pay

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontOutE FrontGhost)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.PinsM (ERec2 PinE2 qOf154_pinAreaM)
open ConLecheX86.F2.Entries (RegionCell SupportedIn)
open ConLecheX86.F2.Walk.Support (Supp)

namespace ConLecheX86.F2.Compose.PinsM.Supp

end ConLecheX86.F2.Compose.PinsM.Supp

end Pay
