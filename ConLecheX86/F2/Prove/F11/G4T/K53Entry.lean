import ConLecheX86.Prove.F11.G4T.K53EntryH
import ConLecheX86.F2.Prove.F11.G4T.K53EntryS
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
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F5.Spine2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

section EntryModel

/-- A strip of `k` pis from a live node: `k` domains, each live. -/
theorem stripP_facts {st : Store} (hwf : st.WF2) :
    ∀ (k : Nat) {h : Handle}, (st.viewE? h).isSome = true → ∀ {ds : List Handle} {b : Handle},
      G0.StripModel.stripP st 7 k h = some (ds, b) → ds.length = k ∧ (∀ d ∈ ds, (st.viewE? d).isSome = true)
  | 0, h, _, ds, b, hp => by
    simp only [G0.StripModel.stripP, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, -⟩ := hp
    exact ⟨rfl, fun d hd => absurd hd (List.not_mem_nil)⟩
  | k + 1, h, hh, ds, b, hp => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hh
    cases hb : G0.StripModel.bindT 7 v with
    | none => rw [G0.StripModel.stripP_ne hv hb] at hp; cases hp
    | some tb =>
      obtain ⟨t, b'⟩ := tb
      rw [G0.StripModel.stripP_bind hv hb] at hp
      have hpi : v = .forallE t b' := by
        rcases G0.StripModel.bindT_some hb with rfl | rfl
        · simp [G0.StripModel.bindT] at hb
        · rfl
      subst hpi
      have hk := ConLecheX86.Prove.F11.echild2 hwf.toWF hv (Or.inr (Or.inr rfl))
      cases hq : G0.StripModel.stripP st 7 k b' with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        simp only [Option.map_some, Option.some.injEq] at hp
        obtain ⟨hl, hlive⟩ := stripP_facts hwf k hk.2.1 (ds := q.1) (b := q.2) (by rw [hq])
        simp only [Prod.mk.injEq] at hp
        obtain ⟨rfl, -⟩ := hp
        refine ⟨by simp [hl], ?_⟩
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hk.1
        · exact hlive d hd

end EntryModel

section EntryLib

variable [XHost]

/-- The entry's stack below the return cell: 19 cells of 8 bytes and the area below them. -/
theorem frame19 {lo r : BitVec 64} (h : lo.toNat + 152 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 152#64) 8 ∗
      memRegion (r - 144#64) 8 ∗
      memRegion (r - 136#64) 8 ∗
      memRegion (r - 128#64) 8 ∗
      memRegion (r - 120#64) 8 ∗
      memRegion (r - 112#64) 8 ∗
      memRegion (r - 104#64) 8 ∗
      memRegion (r - 96#64) 8 ∗
      memRegion (r - 88#64) 8 ∗
      memRegion (r - 80#64) 8 ∗
      memRegion (r - 72#64) 8 ∗
      memRegion (r - 64#64) 8 ∗
      memRegion (r - 56#64) 8 ∗
      memRegion (r - 48#64) 8 ∗
      memRegion (r - 40#64) 8 ∗
      memRegion (r - 32#64) 8 ∗
      memRegion (r - 24#64) 8 ∗
      memRegion (r - 16#64) 8 ∗
      memRegion (r - 8#64) 8 ∗
      memRegion lo ((r - 152#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have hsub : (r - 152#64).toNat = r.toNat - 152 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 152) h, hsub]
  have st : ∀ k : Nat, k + 8 ≤ 152 → r - BitVec.ofNat 64 (k + 8) + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 k := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [show r - BitVec.ofNat 64 152 = r - 152#64 from rfl,
    IbTargetMajorOf.region_cut (r - 152#64) (r - 144#64) 8 144 152 (st 144 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 144#64) (r - 136#64) 8 136 144 (st 136 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 136#64) (r - 128#64) 8 128 136 (st 128 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 128#64) (r - 120#64) 8 120 128 (st 120 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 120#64) (r - 112#64) 8 112 120 (st 112 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 112#64) (r - 104#64) 8 104 112 (st 104 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 104#64) (r - 96#64) 8 96 104 (st 96 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 96#64) (r - 88#64) 8 88 96 (st 88 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 88#64) (r - 80#64) 8 80 88 (st 80 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 80#64) (r - 72#64) 8 72 80 (st 72 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 72#64) (r - 64#64) 8 64 72 (st 64 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 64#64) (r - 56#64) 8 56 64 (st 56 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 56#64) (r - 48#64) 8 48 56 (st 48 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 48#64) (r - 40#64) 8 40 48 (st 40 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 40#64) (r - 32#64) 8 32 40 (st 32 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 32#64) (r - 24#64) 8 24 32 (st 24 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 24#64) (r - 16#64) 8 16 24 (st 16 (by decide)) rfl (by decide),
    IbTargetMajorOf.region_cut (r - 16#64) (r - 8#64) 8 8 16 (st 8 (by decide)) rfl (by decide)]
  simp only [sepConj_assoc]

theorem sat_pure_l' {m : Mem 64} {φ : Prop} {R : SepProp} (h : m ⊨ ⌜φ⌝ ∗ R) : φ ∧ m ⊨ R := by
  obtain ⟨hh, h1, hk⟩ := h
  rw [pure_sepConj] at h1
  exact ⟨h1.1, hh, h1.2, hk⟩

theorem wpS_pure_x' {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} (he : P ⊢ ⌜φ⌝ ∗ F) (h : φ → wpS p Q E s (Satisfies F)) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨hφ, hm'⟩ := sat_pure_l' (Satisfies.mono he hm)
  exact h hφ m hm'

/-- An existential in the middle of a memory assertion, taken to the context. -/
theorem wpS_ex2' {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {C : α → SepProp}
    (h : ∀ v, wpS p Q E s (Satisfies (A ∗ (C v ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((∃∗ v, C v) ∗ F))) := by
  intro m hm
  rw [sepExists_sepConj, sepConj_sepExists] at hm
  obtain ⟨hh, ⟨v, hv⟩, hk⟩ := hm
  exact h v m ⟨hh, hv, hk⟩

/-- A memory fact ends as any heap with the frame. -/
theorem sat_end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- Two owned regions never share a byte. -/
theorem region_share' {m : Mem 64} {a b x : BitVec 64} {n k : Nat} {F : SepProp}
    (hm : m ⊨ memRegion a n ∗ (memRegion b k ∗ F)) (ha : InRegion a n x) (hb : InRegion b k x) : False := by
  obtain ⟨h, ⟨h1, h2, hd, rfl, ⟨f, hf⟩, ⟨h21, h22, -, rfl, ⟨g, hg⟩, -⟩⟩, -⟩ := hm
  have hf' : h1 = regionHeap a n f := hf
  have hg' : h21 = regionHeap b k g := hg
  subst hf' hg'
  have := hd.1 x
  simp only [Heap.CellDisjoint, regionHeap, Heap.union, ha, hb, ↓reduceIte, Option.some_or] at this
  rcases this with h | h | ⟨_, h, _⟩ <;> cases h

theorem no_wrap' {m : Mem 64} {top lim x : BitVec 64} {r : Nat} {F1 F2 F3 : SepProp} (hr : r < 2 ^ 64)
    (htl : top.toNat ≤ lim.toNat)
    (h12 : m ⊨ memRegion top r ∗ (memRegion (top + BitVec.ofNat 64 r)
      (lim.toNat - (top + BitVec.ofNat 64 r).toNat) ∗ F1))
    (h13 : m ⊨ memRegion top r ∗ (memRegion x 8 ∗ F2))
    (h23 : m ⊨ memRegion (top + BitVec.ofNat 64 r) (lim.toNat - (top + BitVec.ofNat 64 r).toNat) ∗
      (memRegion x 8 ∗ F3)) :
    top.toNat + r < 2 ^ 64 := by
  have ht := top.isLt
  have hl := lim.isLt
  have hx := x.isLt
  rcases Nat.lt_or_ge (top.toNat + r) (2 ^ 64) with hok | hw
  · exact hok
  exfalso
  have ht' : (top + BitVec.ofNat 64 r).toNat = top.toNat + r - 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rcases Nat.lt_or_ge top.toNat lim.toNat with hlt | hge
  · refine region_share' h12 (x := top) ?_ ?_
    · simp only [InRegion, BitVec.sub_self, BitVec.toNat_zero]; lia
    · simp only [InRegion, BitVec.toNat_sub, ht']; lia
  · by_cases hd : (x - top).toNat < r
    · exact region_share' h13 hd (by simp only [InRegion, BitVec.sub_self, BitVec.toNat_zero]; lia)
    · refine region_share' h23 ?_ (x := x) (by simp only [InRegion, BitVec.sub_self, BitVec.toNat_zero]; lia)
      simp only [InRegion, BitVec.toNat_sub, ht'] at hd ⊢
      lia

/-- **The strip's list fits without wrapping**, from the memory: the room at the new top, the list with its pad
(G0's `IbOut`), and 8 other owned bytes at `x`. -/
theorem strip_nowrap' {m : Mem 64} {S base top lim x : BitVec 64} {tys : List Handle} {F : SepProp}
    (hn : tys.length < 2 ^ 32) (htl : top.toNat ≤ lim.toNat)
    (hm : m ⊨ (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * tys.length))) lim ∗ IbList top (G0.cells32 tys) ∗
        memRegion (top + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length)) ∗
        (memRegion x 8 ∗ F)) :
    top.toNat + round8 (4 * tys.length) < 2 ^ 64 := by
  have h4 : 4 * tys.length ≤ round8 (4 * tys.length) := by unfold round8; lia
  have hr : round8 (4 * tys.length) < 2 ^ 64 := by unfold round8; lia
  have hlist : IbList top (G0.cells32 tys) ∗
      memRegion (top + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length) ⊢
      memRegion top (round8 (4 * tys.length)) := by
    rw [show round8 (4 * tys.length) = 4 * tys.length + (round8 (4 * tys.length) - 4 * tys.length) by lia,
      memRegion_split _ _ _ (by lia), Nat.add_sub_cancel_left]
    have hl : (G0.cells32 tys).length = tys.length := by simp [G0.cells32]
    have := IbTargetMajorOf.ibl_region top (G0.cells32 tys) (by rw [hl]; lia)
    rw [hl] at this
    exact sepConj_mono_left this
  have hm2 : m ⊨ memRegion top (round8 (4 * tys.length)) ∗
      (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * tys.length))) lim ∗ (memRegion x 8 ∗ F)) :=
    Satisfies.mono (entails_trans (show _ ⊢ (IbList top (G0.cells32 tys) ∗
      memRegion (top + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length)) ∗
      (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * tys.length))) lim ∗ (memRegion x 8 ∗ F)) by xent)
      (sepConj_mono_left hlist)) hm
  simp only [IbRoom] at hm2
  exact no_wrap' hr htl (Satisfies.mono (by xent) hm2) (Satisfies.mono (by xent) hm2) (Satisfies.mono (by xent) hm2)

/-- A fact of the memory, taken to the context. -/
theorem wpS_of_sat' {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (hφ : ∀ m, m ⊨ P → φ) (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := fun m hm => h (hφ m hm) m hm

end EntryLib

section Entry

variable [XHost] (T : TierI)

/-- The frame's slots, as offsets from the entry `rsp`. -/
theorem fr_addr (r : BitVec 64) :
    r - 152#64 + 8#64 = r - 144#64 ∧
    r - 152#64 + 16#64 = r - 136#64 ∧
    r - 152#64 + 24#64 = r - 128#64 ∧
    r - 152#64 + 32#64 = r - 120#64 ∧
    r - 152#64 + 40#64 = r - 112#64 ∧
    r - 152#64 + 48#64 = r - 104#64 ∧
    r - 152#64 + 56#64 = r - 96#64 ∧
    r - 152#64 + 64#64 = r - 88#64 ∧
    r - 152#64 + 72#64 = r - 80#64 ∧
    r - 152#64 + 80#64 = r - 72#64 ∧
    r - 152#64 + 88#64 = r - 64#64 ∧
    r - 152#64 + 96#64 = r - 56#64 ∧
    r - 152#64 + 104#64 = r - 48#64 ∧
    r - 152#64 + 112#64 = r - 40#64 ∧
    r - 152#64 + 120#64 = r - 32#64 ∧
    r - 152#64 + 128#64 = r - 24#64 ∧
    r - 152#64 + 136#64 = r - 16#64 ∧
    r - 152#64 + 144#64 = r - 8#64 ∧
    r - 152#64 + 152#64 = r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem k53_pre_eq [XHost] (nd : Nat) (x : IArgs T Args) (t : MachineData) :
    (k53C T nd).pre x t = (ConLecheX86.F2.Prove.F7.KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb x.rt x.rl ∗ cells x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) :=
  rfl

end Entry

end ConLecheX86.F2.Prove.F11.G4T.K53
