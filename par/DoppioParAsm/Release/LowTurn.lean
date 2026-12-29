import DoppioParAsm.Release.Cycle
import DoppioParAsm.Release.LowStart
import DoppioParAsm.Release.LowHead
import DoppioParAsm.EntryHead

/-!
# The cycle of tries with a smaller count

`cycle_of` speaks of memories with the front's number of records `h`; a worker's memories have the lowered number `l`, at 1200 of the
state block and of its copy. `LowSt` says of a worker's memory that it is a start of the release's cycle once the two words hold
`h`. `low_turn` is one turn of the cycle for these memories: the release's turn, with the two words exchanged before and after.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.Isa
open ConLecheX86.Isa.OutKeep
open ConLecheX86.Check.V2.DomKeep (SameKeys)
open ConLecheX86.F2.Again

namespace Doppio.Par.Second

open Doppio.Par.EntryR (Pair AtPair SameBut some_pair other_pair pair_fst pair_snd raised_keys raised_out word_at word_agree words_agree word_read set_same)

/-- The word in the copy. -/
abbrev cpyAt (S : BitVec 64) : BitVec 64 := (S + 57737216#64) + 1200#64

/-- **The frame of a start, with the count in the copy taken out.** -/
theorem frame_split [XHost] {code ro : Program} {k0 k1 : Nat} {x : CallArgs} {w : Saved} {ra v : BitVec 64} {hE hF : Heap} {R : SepProp} {ws : List (BitVec 64)} (hl : ws.length = 512)
    (hf : (FirstFrame code ro k0 k1 x w ra v hE ws R).holds hF) :
    ∃ f : Heap, exactly hF = (cpyAt (Wof x) ↦₆₄ ws.getD 150 0#64) ∗ exactly f ∧ ∀ u, (cpyAt (Wof x) ↦₆₄ u) ∗ exactly f ⊢ FirstFrame code ro k0 k1 x w ra v hE (ws.set 150 u) R := by
  obtain ⟨K, hK⟩ := word_at 150 (Wof x + 57737216#64) ws (by rw [hl]; decide)
  have e : ∀ u, FirstFrame code ro k0 k1 x w ra v hE (ws.set 150 u) R = (cpyAt (Wof x) ↦₆₄ u) ∗ (exactly hE ∗ K ∗ Flag (Wof x) v ∗ ConLecheX86.F2.Compose.B.RO2 code ro k0 k1 x ∗ ((w.ersp ↦₆₄ ra) ∗ R)) := fun u => by
    unfold FirstFrame
    rw [hK]
    generalize Flag (Wof x) v = G
    show exactly hE ∗ ((cpyAt (Wof x) ↦₆₄ u) ∗ K) ∗ _ = _
    ac_rfl
  have e0 := e (ws.getD 150 0#64)
  rw [set_same _ (by rw [hl]; decide)] at e0
  rw [e0] at hf
  obtain ⟨c, f, hd, rfl, hc, hr⟩ := hf
  refine ⟨f, by rw [ConLecheX86.F2.Again.exactly_union hd, ConLecheX86.F2.Again.word_exact hc], fun u => ?_⟩
  rw [e]; exact sepConj_mono_right (exactly_of hr)

theorem ac_count (C a n o Y T : SepProp) : ((C ∗ (a ∗ n ∗ o)) ∗ Y) ∗ T = n ∗ (((C ∗ (a ∗ o)) ∗ Y) ∗ T) := by ac_rfl

/-- The number of records in a start's memory. -/
theorem start_count [XHost] {x : CallArgs} {g : Heap} (h : (StartMem x).holds g) :
    ∃ (n : BitVec 64) (B : SepProp), ((cntAt (Wof x) ↦₆₄ n) ∗ B).holds g ∧ ((cntAt (Wof x) ↦₆₄ n) ∗ B ⊢ StartMem x) := by
  obtain ⟨q, ⟨hq, hE⟩, hb⟩ := start_holds h
  have e : ∃ B, frontBody x q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) = (cntAt (Wof x) ↦₆₄ BitVec.ofNat 64 q.os.length) ∗ B := by
    unfold frontBody ConLecheX86.Prove.F9.Decl.OrderCells
    generalize ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (ConLecheX86.F2.Compose.ValueM.mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) = T
    generalize ConLecheX86.Prove.F9.Decl.Cells (MMi x).I (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) q.d q.σ0 q.g0 = C
    generalize memRegion _ _ = Y
    exact ⟨((C ∗ (((Wof x + 1192#64) ↦₆₄ q.ob) ∗ (q.ob ↦₃₂* q.os))) ∗ Y) ∗ T, ac_count _ _ _ _ _ _⟩
  obtain ⟨B, e⟩ := e
  rw [e, sepConj_assoc] at hb
  refine ⟨_, B ∗ Beside x, hb, ?_⟩
  rw [← sepConj_assoc, ← e]
  exact sepConj_mono_left (start_of hq hE)

theorem ac_pair (a b K f : SepProp) : a ∗ (K ∗ (b ∗ f)) = (a ∗ b) ∗ (K ∗ f) := by ac_rfl

section

variable (X : XHost) {code ro : Program} {k0 k1 : Nat} {x : CallArgs} {w : Saved} {ra : BitVec 64} {R : SepProp} {hE hR0 : Heap} {ws : List (BitVec 64)} {Q : Nat → Prop} {St : BitVec 64 → DataMem → Prop}

/-- **A worker's start** with the flag `v` and the count `l`: with the count `h` it is one of the release's (`St`). -/
def LowSt (St : BitVec 64 → DataMem → Prop) (S h l : BitVec 64) (v : BitVec 64) (m : DataMem) : Prop :=
  ∃ m' : DataMem, SameBut (AtPair S) m m' ∧ St v m' ∧ m ⊨ Pair S l l ∗ anyHeap ∧ m' ⊨ Pair S h h ∗ anyHeap

/-- **One turn of a worker's cycle**, as `Turn`; `f`: the frame without the copy's count. -/
def LowTurn (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (w : Saved) (ra : BitVec 64) (R : SepProp) (hE hR0 : Heap) (ws : List (BitVec 64)) (Q : Nat → Prop)
    (St : BitVec 64 → DataMem → Prop) (l v : BitVec 64) (m : DataMem) : Prop :=
  ∃ f : Heap, ((cpyAt (Wof x) ↦₆₄ l) ∗ exactly f ⊢ FirstFrame code ro k0 k1 x w ra v hE (ws.set 150 l) (exactly hR0)) ∧
    @LowMem (X.narrow Q) x (ws.getD 150 0#64) l ((cpyAt (Wof x) ↦₆₄ l) ∗ exactly f) m ∧
    (∀ m', SameKeys m m' → SameOut (fun y => X.wr y ∧ Q y) m m' → @LowMem (X.narrow Q) x (ws.getD 150 0#64) l ((cpyAt (Wof x) ↦₆₄ l) ∗ exactly f) m' → LowSt St (Wof x) (ws.getD 150 0#64) l v m') ∧
    (v ≠ 0#64 → ∀ mg : DataMem, SameKeys m mg → SameOut (fun y => X.wr y ∧ Q y) m mg → mg ⊨ anyHeap ∗ ((cpyAt (Wof x) ↦₆₄ l) ∗ exactly f) →
      ∃ (h : HeadArgs) (F : SepProp), h.w = w ∧ h.S = Wof x ∧ h.v = v ∧ h.B = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x ∧ h.top = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x ∧
        (∀ s : MachineData, s.regs.r14.toBitVec = Wof x → s.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x → s.df = false → @HeadArgs.OK X h s) ∧
        (F ⊢ anyHeap ∗ R) ∧ mg ⊨ h.mem ∗ ((w.ersp ↦₆₄ ra) ∗ F) ∧
        ∀ (v' : BitVec 64) (m1 : DataMem) (s : MachineData), SameKeys mg m1 →
          m1 ⊨ (@capRestartC X).post h.toRsArgs s s ∗ (Flag h.S v' ∗ (memRegion (h.top - 40#64) 40 ∗ ((w.ersp ↦₆₄ ra) ∗ F))) → LowSt St (Wof x) (ws.getD 150 0#64) l v' m1)

set_option maxHeartbeats 1000000 in
/-- **The release's turn gives a worker's.** -/
theorem low_turn (hl : ws.length = 512) (hturn : ∀ v m, St v m → Turn X code ro k0 k1 x w ra R hE hR0 ws Q St v m) {l v : BitVec 64} {m : DataMem} (hs : LowSt St (Wof x) (ws.getD 150 0#64) l v m) :
    LowTurn X code ro k0 k1 x w ra R hE hR0 ws Q St l v m := by
  obtain ⟨n, hb, hst, hp, hp'⟩ := hs
  obtain ⟨hF, hf, hm, hcl, hup⟩ := hturn v n hst
  obtain ⟨f, ef, hfl⟩ := frame_split hl hf
  have hlow : @LowMem (X.narrow Q) x (ws.getD 150 0#64) l ((cpyAt (Wof x) ↦₆₄ l) ∗ exactly f) m := by
    obtain ⟨_, ⟨g1, g2, hd, rfl, k1, k2⟩, hk⟩ := hm
    obtain ⟨n', B, b1, b2⟩ := @start_count (X.narrow Q) x g1 k1
    have h1 : n ⊨ ((cntAt (Wof x) ↦₆₄ n') ∗ B) ∗ exactly hF := ⟨_, ⟨g1, g2, hd, rfl, b1, k2⟩, hk⟩
    rw [ef, sepConj_assoc] at h1
    have e : n' = ws.getD 150 0#64 := word_agree h1 (pair_fst hp')
    subst e
    rw [ac_pair] at h1
    have h2 := other_pair hb.symm (show n ⊨ Pair (Wof x) _ _ ∗ _ from h1) hp
    refine @low_intro (X.narrow Q) x _ l B _ m b2 ?_
    rw [ac_pair]; exact h2
  refine ⟨f, hfl l, hlow, fun m' hk ho hm' => ?_, fun hv mg hk ho hmg => ?_⟩
  · obtain ⟨K, hK, hm'⟩ := hm'
    rw [ac_pair] at hm'
    obtain ⟨n', hb', hn'⟩ := some_pair (show m' ⊨ Pair (Wof x) l l ∗ _ from hm') (ws.getD 150 0#64) (ws.getD 150 0#64)
    refine ⟨n', hb', hcl n' (raised_keys hb hb' hk) (raised_out hb hb' hp' hn' ho) ?_, Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) hm', Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) hn'⟩
    have h1 : n' ⊨ (cntAt (Wof x) ↦₆₄ ws.getD 150 0#64) ∗ (exactly K ∗ ((cpyAt (Wof x) ↦₆₄ ws.getD 150 0#64) ∗ exactly f)) := by rw [ac_pair]; exact hn'
    rw [ef]
    rw [← sepConj_assoc] at h1
    exact Satisfies.mono (sepConj_mono_left hK) h1
  -- the give-up: the count of the state block has some value, the copy's is `l`
  obtain ⟨u, hu⟩ : ∃ u, mg ⊨ Pair (Wof x) u l ∗ exactly f := by
    obtain ⟨K, -, hm1⟩ := hlow
    obtain ⟨_, ⟨c, r, hd, rfl, hc, k, g, hd2, rfl, -, hg⟩, hk1⟩ := hm1
    have eg : (cpyAt (Wof x) ↦₆₄ l) ∗ exactly f = exactly g := by
      obtain ⟨c2, f', hd3, rfl, hc2, hf'⟩ := hg
      rw [show f' = f from hf'] at hd3 ⊢
      rw [ConLecheX86.F2.Again.exactly_union hd3, ConLecheX86.F2.Again.word_exact hc2]
    rw [eg] at hmg
    have hgm : g.KMatches mg := by
      obtain ⟨_, ⟨a, g', hd3, rfl, -, hg'⟩, hk2⟩ := hmg
      rw [show g' = g from hg'] at hd3 hk2
      exact Heap.KMatches.union_right hd3 hk2
    obtain ⟨u, hu⟩ := word_read (a := cntAt (Wof x)) hgm fun y hy => by
      have hcy := ((Loose.owns_word64 _ l) c hc)
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp ((hcy.1 y).mp hy)
      have h1 := Heap.KMatches.union_left hk1 y z hz
      rw [Std.ExtHashMap.get?_eq_getElem?] at h1
      refine ⟨(hk y).mpr (Std.ExtHashMap.isSome_getElem?_iff_mem.mp (by rw [h1]; rfl)), ?_⟩
      rcases hd.1 y with e | e | ⟨b, e, -⟩
      · rw [hz] at e; cases e
      · have e' : (k.phys y).or (g.phys y) = none := e
        cases e2 : k.phys y with
        | none => rw [e2] at e'; exact e'
        | some z' => rw [e2] at e'; cases e'
      · exact absurd e (hcy.2.1 y b)
    refine ⟨u, ?_⟩
    rw [← eg, ← sepConj_assoc] at hu
    exact hu
  obtain ⟨ng, hbg, hng⟩ := some_pair hu (ws.getD 150 0#64) (ws.getD 150 0#64)
  have hng' : ng ⊨ anyHeap ∗ exactly hF := by
    rw [ef]
    refine Satisfies.mono ?_ hng
    unfold Pair
    rw [sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)
  obtain ⟨h, F, hhw, hhS, hhv, hhB, hht, hOK, hhF, hmem, hnext⟩ := hup hv ng (raised_keys hb hbg hk) (raised_out hb hbg hp' hng ho) hng'
  have H0 := hOK (stateAt (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) 0#64 ∅) rfl rfl rfl
  have hwl : h.ws.length = 512 := H0.args.2.2.1
  have ews : h.ws = ws := by
    refine words_agree (p := Wof x + 57737216#64) (hwl.trans hl.symm) (m := ng) (F := anyHeap) (G := anyHeap) ?_ ?_
    · rw [← hhS]
      refine Satisfies.mono ?_ hmem
      unfold HeadArgs.mem
      exact drop_right (drop_left (drop_right (beside_any _)))
    · refine Satisfies.mono (drop_left (entails_trans (exactly_of hf) ?_)) hng'
      unfold FirstFrame
      exact drop_left (drop_right (beside_any _))
  obtain ⟨K, em, eml⟩ := lowHead_mem hwl H0.len u l
  refine ⟨lowHead h u l, F, hhw, hhS, hhv, hhB, hht, fun s h1 h2 h3 => lowHead_ok (hOK s h1 h2 h3) u l, hhF, ?_, fun v' m1 s hk1 hm1 => ?_⟩
  · rw [eml, hhS, sepConj_assoc]
    rw [em, hhS, sepConj_assoc] at hmem
    exact other_pair hbg.symm hmem hu
  · obtain ⟨K2, p1, p2⟩ := lowHead_post hwl u l s
    have hm2 := Satisfies.mono (sepConj_mono_left p1) hm1
    rw [sepConj_assoc] at hm2
    obtain ⟨n1, hb1, hn1⟩ := some_pair hm2 (ws.getD 150 0#64) (ws.getD 150 0#64)
    rw [hhS] at hb1 hm2
    refine ⟨n1, hb1, hnext v' n1 s (raised_keys hbg hb1 hk1) ?_, Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) hm2, by rw [← hhS]; exact Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) hn1⟩
    rw [← sepConj_assoc] at hn1
    rw [← ews] at hn1
    exact Satisfies.mono (sepConj_mono_left p2) hn1

end

end Doppio.Par.Second

#print axioms Doppio.Par.Second.low_turn
