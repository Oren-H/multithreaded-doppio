import DoppioParAsm.WordSwap
import ConLecheX86.F2.Again.Twice

/-!
# A later try's start with a smaller count

Behind a restart of a worker the state block and its copy hold the lowered count `l` at 1200, where the release's proof has the
front's own count `h`. `LowMem` says that of a memory: with `h` in the one word it would be a start as the release knows it
(`StartMem`). `low_step` is the release's `start_step` (from the restart to the call of the fold) for such a memory. The text there
reads other words of the state block only.
-/

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Prove.View (wT)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.PinsM (ERec2)
open ConLecheX86.F2.Again
open ConLecheX86.Isa
open ConLecheX86.Isa.Loose (Owns owns_sepConj owns_word64 owns_exists)

namespace Doppio.Par.Second

open Doppio.Par.EntryR (disj_swap word_right Off)

/-- The word of the state block `S` that holds the number of records. -/
abbrev cntAt (S : BitVec 64) : BitVec 64 := S + 1200#64

theorem word_heap_of (a v : BitVec 64) : ∃ c : Heap, (a ↦₆₄ v).holds c :=
  ⟨_, by rw [pointsTo64_eq_pointsToBytes]; exact pointsToBytes_holds.mpr ⟨by show 8 ≤ 2 ^ 64; decide, rfl⟩⟩

variable [XHost]

/-- **A start with the count `l` where the release has `h`**, beside the frame `G`. -/
def LowMem (x : CallArgs) (h l : BitVec 64) (G : SepProp) (m : DataMem) : Prop :=
  ∃ K : Heap, ((cntAt (Wof x) ↦₆₄ h) ∗ exactly K ⊢ StartMem x) ∧ m ⊨ (cntAt (Wof x) ↦₆₄ l) ∗ (exactly K ∗ G)

theorem low_intro {x : CallArgs} {h l : BitVec 64} {B G : SepProp} {m : DataMem} (hB : (cntAt (Wof x) ↦₆₄ h) ∗ B ⊢ StartMem x) (hm : m ⊨ (cntAt (Wof x) ↦₆₄ l) ∗ (B ∗ G)) :
    LowMem x h l G m := by
  obtain ⟨_, ⟨c, r, hd, rfl, hc, k, g, hd2, rfl, hk, hg⟩, hm⟩ := hm
  exact ⟨k, entails_trans (sepConj_mono_right (exactly_of hk)) hB, _, ⟨c, _, hd, rfl, hc, k, g, hd2, rfl, rfl, hg⟩, hm⟩

/-- The start as the release knows it, as a heap. -/
theorem low_heap {x : CallArgs} {h l : BitVec 64} {G : SepProp} {m : DataMem} {K : Heap} (hm : m ⊨ (cntAt (Wof x) ↦₆₄ l) ∗ (exactly K ∗ G)) :
    ∃ g : Heap, ((cntAt (Wof x) ↦₆₄ h) ∗ exactly K).holds g := by
  obtain ⟨_, ⟨c, r, hd, rfl, hc, k, g, hd2, rfl, hk, hg⟩, -⟩ := hm
  rw [show k = K from hk] at hd
  obtain ⟨c', hc'⟩ := word_heap_of (cntAt (Wof x)) h
  have h1 := disj_swap (owns_word64 _ l) (owns_word64 _ h) hd hc hc'
  refine ⟨c'.union K, c', K, ⟨fun y => ?_, fun y => ?_⟩, rfl, hc', rfl⟩
  · rcases h1.1 y with e | e | ⟨b, e, e'⟩
    · exact Or.inl e
    · refine Or.inr (Or.inl ?_)
      have e2 : (K.phys y).or (g.phys y) = none := e
      cases e3 : K.phys y with
      | none => rfl
      | some z => rw [e3] at e2; cases e2
    · exact absurd e (((owns_word64 _ h) c' hc').2.1 y b)
  · exact Or.inl (((owns_word64 _ h) c' hc').2.2 y)

/-- The words beside the body at a start: the return cell, the table of the numbers' names, and any others. -/
noncomputable abbrev Beside (x : CallArgs) : SepProp :=
  memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap

theorem start_holds {x : CallArgs} {g : Heap} (h : (StartMem x).holds g) : ∃ q : FrontGhost (MMi x).I,
    (ConLecheX86.Prove.F9.ClCheckCap.frontPure (MMi x).I x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) q ∧ ERec2 x q.g0) ∧
      (frontBody x q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ∗ Beside x).holds g := by
  unfold StartMem StartAt ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE at h
  rw [sepExists_sepConj, sepExists_sepConj] at h
  obtain ⟨q, h1⟩ := h
  dsimp only at h1
  rw [sepConj_assoc, sepConj_assoc, pure_sepConj] at h1
  refine ⟨q, h1.1, ?_⟩
  unfold frontBody
  rw [sepConj_assoc]
  exact h1.2

omit [XHost] in
theorem owns_spent (S : BitVec 64) : Owns (ConLecheX86.F2.Prove.Ctx.placeSpent S) (InRegion (S + 3976#64) 8) :=
  fun g hg => owns_exists (fun w => owns_word64 (S + 3976#64) w) g (ConLecheX86.F2.Prove.Ctx.placeSpent_out S g hg)

omit [XHost] in
theorem seven_apart {S y : BitVec 64} (h : InRegion (cntAt S) 8 y) : ¬ (InRegion (S + 216#64) 8 y ∨ InRegion (S + 224#64) 8 y ∨ InRegion (S + 280#64) 8 y ∨ InRegion (S + 288#64) 8 y ∨
    InRegion (S + 352#64) 8 y ∨ InRegion (S + 2072#64) 8 y ∨ InRegion (S + 2080#64) 8 y) := by
  unfold InRegion cntAt at *
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem mark_apart {S y : BitVec 64} (h : InRegion (cntAt S) 8 y) : ¬ (InRegion (S + 96#64) 8 y ∨ InRegion (S + 3976#64) 8 y) := by
  unfold InRegion cntAt at *
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **The wider limits** (`wide_runs`) over a start with the lowered count. -/
theorem low_wide {k : Nat} (hk : XInfixAt moreWide k) {x : CallArgs} {h l : BitVec 64} {G : SepProp} {t : MachineData} (h14 : t.regs.r14.toBitVec = Wof x) (hw : WrOK (Wof x) 4096)
    (hm : LowMem x h l G t.dmem) {T : MachineState → Prop}
    (hT : ∀ s : MachineData, s.regs = t.regs → s.df = t.df → LowMem x h l G s.dmem → Runs (Kraken.Labels.label! "cl_again__go") s T) :
    Runs (Kraken.Labels.label! "cl_again_more__wide") t T := by
  obtain ⟨K, hK, hm1⟩ := hm
  obtain ⟨g, hg⟩ := low_heap (h := h) hm1
  obtain ⟨q, ⟨hq, hE⟩, hb⟩ := start_holds (hK g hg)
  rw [body_out, sepConj_assoc, pure_sepConj, sepConj_assoc] at hb
  obtain ⟨hP, hb⟩ := hb
  have hO := show Owns (sevenOf (Wof x) (gOf q).w.img (gOf q).w.tv.gen (gOf q).o.2) (fun y => InRegion (Wof x + 216#64) 8 y ∨ InRegion (Wof x + 224#64) 8 y ∨ InRegion (Wof x + 280#64) 8 y ∨
      InRegion (Wof x + 288#64) 8 y ∨ InRegion (Wof x + 352#64) 8 y ∨ InRegion (Wof x + 2072#64) 8 y ∨ InRegion (Wof x + 2080#64) 8 y) from by
    unfold sevenOf Seven
    exact owns_sepConj (owns_word64 _ _) (owns_sepConj (owns_word64 _ _) (owns_sepConj (owns_word64 _ _) (owns_sepConj (owns_word64 _ _) (owns_sepConj (owns_word64 _ _)
      (owns_sepConj (owns_word64 _ _) (owns_word64 _ _))))))
  obtain ⟨r, hr1, hr2⟩ := word_right (Off.of hO fun y => seven_apart) hg hb
  have hm2 : t.dmem ⊨ sevenOf (Wof x) (gOf q).w.img (gOf q).w.tv.gen (gOf q).o.2 ∗ ((cntAt (Wof x) ↦₆₄ l) ∗ (exactly r ∗ G)) := by
    refine Satisfies.mono (entails_trans (sepConj_mono_right (sepConj_mono_left hr1)) (Entails.of_eq ?_)) hm1
    ac_rfl
  have hi : StoreImgOK2 (sOf q).rs.store (gOf q).w.img := hP.1.1
  have ht : wT.ok (sOf q).rs.store (gOf q).w.img (gOf q).w.tv := hP.1.2.1
  have hl := hi.tlam
  have hp := hi.tpi
  have hge : GenOKx (sOf q).rs.store (gOf q).w.tv.gen := ht.2.1
  have back : ∀ (A : SepProp) (m : DataMem), (A ∗ BodyLess x q ⊢ StartAt x) → m ⊨ A ∗ ((cntAt (Wof x) ↦₆₄ l) ∗ (exactly r ∗ G)) → LowMem x h l G m := fun A m hA hm => by
    refine low_intro (B := A ∗ exactly r) ?_ (Satisfies.mono (Entails.of_eq (by ac_rfl)) hm)
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = A ∗ ((cntAt (Wof x) ↦₆₄ h) ∗ exactly r))) ?_
    refine entails_trans (sepConj_mono_right hr2) ?_
    rw [← sepConj_assoc]
    exact sepConj_mono_left hA
  refine wide_words hk h14 hw hm2 (fun s hr hd h => hT s hr hd (back _ _ ?_ h)) (fun e1 e2 e3 s hr hd h => hT s hr hd (back _ _ ?_ h))
  · refine entails_trans ?_ (start_of hq hE)
    rw [body_out]
    exact pure_intro hP
  · refine entails_trans (Entails.of_eq ?_) (start_wide (d := 14680064) hq hE hP ⟨limit_room e1 hl.limit_lt hl.lg_le31, limit_room e2 hp.limit_lt hp.lg_le31, limit_room e3 hge.limit_lt hge.lg_le31⟩)
    refine congrArg (fun A => A ∗ BodyLess x q) ?_
    show _ = Seven (Wof x) (BitVec.ofNat 64 ((gOf q).w.img.tlam.limit + 14680064 - (gOf q).w.img.tlam.count)) (BitVec.ofNat 64 ((gOf q).w.img.tlam.limit + 14680064))
      (BitVec.ofNat 64 ((gOf q).w.img.tpi.limit + 14680064 - (gOf q).w.img.tpi.count)) (BitVec.ofNat 64 ((gOf q).w.img.tpi.limit + 14680064)) (BitVec.ofNat 64 ((gOf q).w.tv.gen.limit + 14680064))
      ((gOf q).o.2.tlamMark + BitVec.ofNat 64 14680064) ((gOf q).o.2.tpiMark + BitVec.ofNat 64 14680064)
    rw [← room_add hl.limit, ← room_add hp.limit, BitVec.ofNat_add (gOf q).w.img.tlam.limit, BitVec.ofNat_add (gOf q).w.img.tpi.limit, BitVec.ofNat_add (gOf q).w.tv.gen.limit]

omit [XHost] in
theorem ac_low (c m p g f z : SepProp) : c ∗ (((m ∗ p) ∗ g) ∗ (f ∗ z)) = m ∗ (f ∗ (p ∗ (c ∗ (g ∗ z)))) := by ac_rfl

omit [XHost] in
theorem ac_up (c m p g : SepProp) : c ∗ ((m ∗ p) ∗ g) = m ∗ (p ∗ (c ∗ g)) := by ac_rfl

/-- **From the restart to the call of the fold** (`start_step`), over a start with the lowered count. -/
theorem low_step {k kw : Nat} (hk : XInfixAt firstRest k) (hkw : XInfixAt moreWide kw) {x : CallArgs} (hw : WrOK (Wof x) 4096) (hf : RdOK (Wof x + 57741312#64) 8) {v h l : BitVec 64} {G : SepProp}
    (hG : G ⊢ Flag (Wof x) v ∗ anyHeap) {t : MachineData} (hs : StartRegs x t) (hm : LowMem x h l G t.dmem) :
    Runs (Host.addrOf k) t (fun st => (∃ b, AtCall b st) ∧ StartRegs x st.data ∧ LowMem x h l G st.data.dmem) := by
  obtain ⟨h14, h15, hsp, hdf⟩ := hs
  obtain ⟨K, hK, hm1⟩ := hm
  rw [← sepConj_assoc] at hm1
  obtain ⟨h2, hm1, hback⟩ := frame_word hG hm1
  rw [sepConj_assoc] at hm1
  obtain ⟨g, hg⟩ := low_heap (h := h) hm1
  obtain ⟨q, ⟨hq, hE⟩, hb⟩ := start_holds (hK g hg)
  obtain ⟨mk, Z, hz1, hz2⟩ := start_was hq hE
  rw [hz1, show ∀ A B : SepProp, ((_ ↦₆₄ mk) ∗ (A ∗ Z)) ∗ B = ((_ ↦₆₄ mk) ∗ A) ∗ (Z ∗ B) from fun A B => by ac_rfl] at hb
  obtain ⟨r, hr1, hr2⟩ := word_right (Off.of (owns_sepConj (owns_word64 _ mk) (owns_spent (Wof x))) fun y => mark_apart) hg hb
  have hm3 : t.dmem ⊨ ((Wof x + 96#64) ↦₆₄ mk) ∗ (Flag (Wof x) v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent (Wof x) ∗ ((cntAt (Wof x) ↦₆₄ l) ∗ (exactly r ∗ exactly h2)))) := by
    refine Satisfies.mono (entails_trans (sepConj_mono_right (sepConj_mono_left hr1)) (Entails.of_eq (ac_low _ _ _ _ _ _))) hm1
  have back : ∀ (mk' : BitVec 64) (m : DataMem), m ⊨ ((Wof x + 96#64) ↦₆₄ mk') ∗ (Flag (Wof x) v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent (Wof x) ∗ ((cntAt (Wof x) ↦₆₄ l) ∗ (exactly r ∗ exactly h2)))) →
      LowMem x h l G m := fun mk' m hm => by
    refine low_intro (B := (((Wof x + 96#64) ↦₆₄ mk') ∗ ConLecheX86.F2.Prove.Ctx.placeSpent (Wof x)) ∗ exactly r) ?_
      (Satisfies.mono (entails_trans (Entails.of_eq (ac_low _ _ _ _ _ _).symm) (sepConj_mono_right (sepConj_mono_right hback))) hm)
    refine entails_trans (Entails.of_eq (ac_up _ _ _ _)) ?_
    refine entails_trans (sepConj_mono_right (sepConj_mono_right hr2)) ?_
    refine entails_trans (Entails.of_eq (by rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc ((Wof x + 96#64) ↦₆₄ mk')])) (sepConj_mono_left (hz2 mk'))
  refine look_words hk h14 (hw.sub 96 8 (by decide)) (hw.sub 3976 8 (by decide)) hf hm3 (fun mk' s hs h => ?_) (fun mk' s k' hk' hs h => ?_)
  · refine low_wide hkw (by rw [hs.1]; exact h14) hw (back mk' _ h) fun s' hr hd h => Runs.done ⟨⟨true, rfl⟩, ⟨by rw [hr, hs.1]; exact h14, by rw [hr, hs.2.1]; exact h15, by rw [hr, hs.2.2.1]; exact hsp, by rw [hd, hs.2.2.2]; exact hdf⟩, h⟩
  · exact ⟨⟨false, k', hk', rfl⟩, ⟨by rw [hs.1]; exact h14, by rw [hs.2.1]; exact h15, by rw [hs.2.2.1]; exact hsp, by rw [hs.2.2.2]; exact hdf⟩, back mk' _ h⟩

end Doppio.Par.Second

#print axioms Doppio.Par.Second.low_step
