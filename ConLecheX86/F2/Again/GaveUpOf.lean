import ConLecheX86.F2.Again.FoldHead
import ConLecheX86.Isa.OutKeep
import ConLecheX86.F2.Again.GiveUpMem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs bytesOf textImage SliceOk)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT2 (FrontAt)
open ConLecheX86.Prove.F9.ClCheck (padOf Wof Lof BootOK)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.Isa ConLecheX86.Isa.Loose ConLecheX86.Isa.OutKeep
open ConLecheX86.Check.V2.DomKeep (SameKeys)

namespace ConLecheX86.F2.Again

variable [XHost]

/-! ## The whole host -/

/-- The region from the state block on may be written. -/
theorem wr_block {x : CallArgs} (hb : BootOK x) (hw : WrOK x.work x.wlen) : WrOK (Wof x) (Lof x) :=
  ConLecheX86.Prove.F9.ClCheck.wr_from x.work hw (by have h : (padOf x.work).toNat + 2097152 ≤ x.wlen := hb; lia)

/-- **What a fold asks of the host and of the call, at the host of the second call.** -/
theorem goOK_wide [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) {x : CallArgs} (hb : BootOK x) (hel : P.ElOK x) (hs : SliceOk x.work x.wlen)
    (hw : WrOK x.work x.wlen) (htbl : RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length)) : GoOK P x := by
  obtain ⟨hSA, hroom, htal, hw8⟩ := P.stk x hb hel hs hw
  have hwr := wr_block hb hw
  have hL : (padOf x.work).toNat + 2097152 ≤ x.wlen := hb
  have h56 : WrOK (Wof x) 56 := by
    have h := hwr.sub 0 56 (by show 0 + 56 ≤ x.wlen - (padOf x.work).toNat; lia)
    rwa [show Wof x + BitVec.ofNat 64 0 = Wof x from BitVec.add_zero _] at h
  exact ⟨hb, hel, hs, hSA, hroom, htal, hw8, fun e h14 h15 hsp => P.ct_acc2 x e h14 h15 hsp hel hb hs hwr, htbl, RdOK.of_wr h56⟩

/-! ## The memories at the give-up -/

omit [XHost] in
/-- The region from the state block on, out of the region's bytes. -/
theorem region_block {x : CallArgs} (hb : BootOK x) (hs : SliceOk x.work x.wlen) {m : DataMem} {w : List (BitVec 8)} {F : SepProp} (hl : w.length = x.wlen) (h : m ⊨ (x.work ↦ₛ w) ∗ F) :
    m ⊨ memRegion (Wof x) (Lof x) ∗ anyHeap := by
  have hL : (padOf x.work).toNat + 2097152 ≤ x.wlen := hb
  have hs' : x.work.toNat + x.wlen ≤ 2 ^ 64 := hs
  have e : m ⊨ memRegion x.work x.wlen ∗ anyHeap := by
    refine Satisfies.mono (sepConj_mono ?_ (entails_anyHeap _)) h
    rw [← hl]; exact pointsToBytes_memRegion x.work w
  have c := region_carve (a := x.work) (n := x.wlen) (l := [(Wof x, Lof x)]) (List.pairwise_singleton _ _) (fun p hp y hy => by
    rw [List.mem_singleton.mp hp] at hy
    have hy' : (y - (x.work + padOf x.work)).toNat < x.wlen - (padOf x.work).toNat := hy
    show (y - x.work).toNat < x.wlen
    have := y.isLt; have := x.work.isLt; have := (padOf x.work).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add] at hy'
    rw [BitVec.toNat_sub]; lia)
  refine Satisfies.mono ?_ e
  refine entails_trans (sepConj_mono_left c) ?_
  unfold pieces pieces
  rw [sepConj_emp, sepConj_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem beside_any (A : SepProp) : A ⊢ A ∗ anyHeap := by
  have h := sepConj_mono_right (P := A) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

omit [XHost] in
/-- A memory that holds a region holds it beside no other cell. -/
theorem region_alone {m : DataMem} {a : BitVec 64} {n : Nat} {F : SepProp} (h : m ⊨ memRegion a n ∗ F) : m ⊨ memRegion a n ∗ exactly Heap.empty := by
  show m ⊨ memRegion a n ∗ emp
  rw [sepConj_emp]
  obtain ⟨_, ⟨h1, h2, -, rfl, ha, -⟩, hm⟩ := h
  exact ⟨h1, ha, Heap.KMatches.union_left hm⟩

/-- **From the walk's facts to what is given of the two memories.** -/
theorem gaveUp_of [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} {P : PartsF2 code ro k0 k1} {x : CallArgs} {w : Saved} {ra v0 v : BitVec 64} {R0 R M : SepProp} {hT hE hF0 hF : Heap}
    {ws : List (BitVec 64)} {m m0 mg : DataMem} {W : Nat → Prop} {E : (MMi x).I.G → Prop} {q : FrontGhost (MMi x).I} {bs : List (BitVec 8)} {F : SepProp}
    (hM : Marked1 P x w hT hE ws) (hf0 : (FirstFrame code ro k0 k1 x w ra v0 hE ws R0).holds hF0) (hm0 : m0 ⊨ (exactly hT ∗ M) ∗ exactly hF0)
    (hf : (FirstFrame code ro k0 k1 x w ra v hE ws R).holds hF)
    (htop : P.top x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x) (hB : P.B x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (hel : ElOK x) (hs : SliceOk x.work x.wlen)
    (hl : bs.length = x.wlen) (hbs : m ⊨ (x.work ↦ₛ bs) ∗ F) (hk0 : SameKeys m m0)
    (hfront : m0 ⊨ FrontAt (MMi x).I E x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) q ∗ anyHeap)
    (hkeys : SameKeys m0 mg) (hout : SameOut W m0 mg) (hmg : mg ⊨ anyHeap ∗ exactly hF)
    (hin : ∀ y : BitVec 64, W y.toNat → InRegion x.work x.wlen y) (hmay : MayWrite (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (storeAt x q) W) (hv : ws.getD 273 0#64 ≠ 0#64) :
    GaveUp x E q ws w v W Heap.empty m0 mg := by
  have hfF := exactly_of hf
  have hfF0 := exactly_of hf0
  have hwE := exactly_of hM.words
  have hb0 : m0 ⊨ (Wof x ↦₆₄* ws) ∗ anyHeap := by
    refine Satisfies.mono ?_ hm0
    refine entails_trans (sepConj_mono_right hfF0) ?_
    unfold FirstFrame
    generalize (Wof x + 57737216#64) ↦₆₄* ws = C
    generalize Flag (Wof x) v0 = Fl
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = (exactly hT ∗ exactly hE) ∗ (M ∗ (C ∗ Fl ∗ RO2 code ro k0 k1 x ∗ ((w.ersp ↦₆₄ ra) ∗ R0))))) ?_
    rw [← exactly_union hM.disj]
    refine entails_trans (sepConj_mono_left hM.block) ?_
    rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)
  have hw0 : m0 ⊨ BlockWords x w (P.top x) (P.B x) ∗ anyHeap := by
    refine Satisfies.mono ?_ hm0
    refine entails_trans (sepConj_mono_right (entails_trans hfF0 (by unfold FirstFrame; exact sepConj_mono hwE (entails_anyHeap _)))) ?_
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = BlockWords x w (P.top x) (P.B x) ∗ ((exactly hT ∗ M) ∗ anyHeap))) ?_
    exact sepConj_mono_right (entails_anyHeap _)
  have hlen := hM.len
  have hg : mg ⊨ FirstFrame code ro k0 k1 x w ra v hE ws R ∗ anyHeap := by
    refine Satisfies.mono ?_ hmg
    rw [sepConj_comm]; exact sepConj_mono_left hfF
  have hreg : m0 ⊨ memRegion (Wof x) (Lof x) ∗ exactly Heap.empty :=
    region_alone (sat_region_again hk0 (hF := Heap.empty) (fun a c h => by cases h) (region_alone (region_block hM.boot hs hl hbs)))
  refine ⟨hM.boot, hel, hs, hfront, hlen, hb0, ?_, ?_, hreg, hkeys, hout, hin, hmay, (fun a c h => by cases h), ?_, ?_, hv, ?_⟩
  · exact (words_getD (i := 152) hb0 (by lia) (Satisfies.mono (drop_right (drop_left (drop_right (beside_any _)))) hw0)).trans htop
  · exact (words_getD (i := 268) hb0 (by lia) (Satisfies.mono (drop_right (drop_left (drop_left (drop_right (beside_any _))))) hw0)).trans hB
  · exact Satisfies.mono (drop_right (drop_left (drop_right (beside_any _)))) hg
  · exact Satisfies.mono (drop_right (drop_left (drop_left (drop_right (beside_any _))))) hg
  · refine Satisfies.mono (drop_right ?_) hg
    unfold FirstFrame
    exact entails_trans (sepConj_mono_left hwE) (drop_right (drop_right (beside_any _)))

end ConLecheX86.F2.Again
