import ConLecheX86.F2.Again.RetryParts
import ConLecheX86.F2.Again.GaveUpOf
import ConLecheX86.F2.Again.FirstRuns
import ConLecheX86.F2.Again.SecondFront
import ConLecheX86.F2.Again.ROApart
import ConLecheX86.F2.Again.FrameStays
import ConLecheX86.F2.Again.KeptOn

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE frontPure)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.F2.Prove.F9.ClCheckCap (topRoom)
open ConLecheX86.F2.Prove.F0.LayoutMap (small)
open ConLecheX86.F2.Compose.ValueM (mapAtOf mapAtOf_M)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT2 (FrontAt FrontAtQ viewImg Placed)
open ConLecheX86.F2.Compose.PinsM (ERec2)
open ConLecheX86.F2.Entries (RegionCell)
open ConLecheX86.F2.Compose.FrPost.AreasZero (AreasZ)
open ConLecheX86.Isa.Loose ConLecheX86.Isa.OutKeep
open ConLecheX86.Check.V2.DomKeep (SameKeys)

namespace ConLecheX86.F2.Again

/-- A state with the three registers and a memory. -/
def stateAt (S B top : BitVec 64) (m : DataMem) : MachineData := { regs := { r14 := UInt64.ofBitVec S, r15 := UInt64.ofBitVec B, rsp := UInt64.ofBitVec top }, dmem := m }

variable [XHost]

/-- What `cl_again` asks for says of the state only the two registers and the direction flag. -/
theorem HeadArgs.OK.move {h : HeadArgs} {t s : MachineData} (H : h.OK t) (h14 : s.regs.r14.toBitVec = h.S) (h15 : s.regs.r15.toBitVec = h.B) (hdf : s.df = false) : h.OK s := by
  obtain ⟨⟨-, -, hargs⟩, hacc, l, s0, s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, -⟩ := H
  exact ⟨⟨h14, h15, hargs⟩, hacc, l, s0, s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, hdf⟩

/-- **The witness in the view's heap**, with what the junction says of it; `T`: the words of the tiers. -/
structure Wit (x : CallArgs) (T : SepProp) (hT : Heap) (q : FrontGhost (MMi x).I) : Prop where
  front : (FrontAt (MMi x).I (ERec2 x) x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) q ∗ (T ∗ anyHeap)).holds hT
  entry : AtEntry x q.g0
  reading : AtReadingQ x q
  placed : Placed x q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length (viewImg x q.g0).img.us.length (viewImg x q.g0).hs.length

/-- **A fold's start**, as the text's parts read it. -/
noncomputable def StartAt (x : CallArgs) : SepProp :=
  FrontOutRE (MMi x).I (ERec2 x) x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ∗
    topRoom (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x)

/-- The body at a witness is a fold's start. -/
theorem start_of {x : CallArgs} {q : FrontGhost (MMi x).I} (hq : frontPure (MMi x).I x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) q) (hE : ERec2 x q.g0) :
    frontBody x q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ⊢ StartAt x := by
  unfold frontBody StartAt FrontOutRE
  exact sepConj_mono_left (entails_trans (pure_intro ⟨hq, hE⟩) (fun _ hh => ⟨q, hh⟩))

/-- What the witness's front says without memory, and its body. -/
theorem wit_body {x : CallArgs} {hT : Heap} {q : FrontGhost (MMi x).I} (h : Wit x (topRoom (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x)) hT q) :
    (frontPure (MMi x).I x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) q ∧ ERec2 x q.g0) ∧
      (frontBody x q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ∗ anyHeap).holds hT := by
  have h1 := h.front
  unfold FrontAt FrontAtQ at h1
  rw [sepConj_assoc, pure_sepConj] at h1
  refine ⟨h1.1, ?_⟩
  unfold frontBody
  rw [sepConj_assoc]
  exact h1.2

omit [XHost] in
theorem ac_two (A T : SepProp) : (A ∗ (T ∗ anyHeap)) ∗ anyHeap = A ∗ (T ∗ (anyHeap ∗ anyHeap)) := by ac_rfl

omit [XHost] in
theorem ac_swap (a b c : SepProp) : a ∗ (b ∗ c) = b ∗ (a ∗ c) := by ac_rfl

omit [XHost] in
theorem ac_copy (b s e y f B T : SepProp) : (b ∗ (T ∗ (s ∗ (e ∗ (y ∗ (f ∗ B)))))) = y ∗ (f ∗ (b ∗ (T ∗ (s ∗ (e ∗ B))))) := by ac_rfl

omit [XHost] in
theorem ac_later (b s e y f T t o r R : SepProp) : f ∗ (y ∗ (b ∗ (T ∗ (s ∗ (e ∗ (t ∗ (o ∗ (r ∗ R)))))))) = (b ∗ s ∗ t ∗ T) ∗ (e ∗ y ∗ f ∗ o ∗ (r ∗ R)) := by ac_rfl

omit [XHost] in
theorem exact_right {m : DataMem} {A B : SepProp} (h : m ⊨ A ∗ B) : ∃ hB : Heap, B.holds hB ∧ m ⊨ A ∗ exactly hB := by
  obtain ⟨_, ⟨h1, h2, hd, rfl, ha, hb⟩, hm⟩ := h
  exact ⟨h2, hb, _, ⟨h1, h2, hd, rfl, ha, rfl⟩, hm⟩

theorem post_copy {x : RsArgs} {t s : MachineData} {m : DataMem} {G : SepProp} {S : BitVec 64} {ws : List (BitVec 64)} (hS : x.S = S) (hws : x.ws = ws) (h : m ⊨ capRestartC.post x t s ∗ G) :
    m ⊨ ((S + 57737216#64) ↦₆₄* ws) ∗ anyHeap := by
  subst hS hws
  obtain ⟨_, ⟨g1, g2, hd, rfl, ⟨img', g', bv, hp⟩, hG⟩, hm⟩ := h
  dsimp only at hp
  rw [pure_sepConj] at hp
  refine Satisfies.mono ?_ (⟨_, ⟨g1, g2, hd, rfl, hp.2, hG⟩, hm⟩ : m ⊨ _ ∗ G)
  exact drop_right (drop_left (drop_right (beside_any _)))

structure LaterStart (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (w : Saved) (ra : BitVec 64) (hE : Heap) (ws : List (BitVec 64)) (hR : Heap) (q : FrontGhost (MMi x).I) (m0 : DataMem) (v : BitVec 64)
    (m : DataMem) : Prop where
  keys : SameKeys m0 m
  out : SameOut (FirstMay x q) m0 m
  start : ∃ (q' : FrontGhost (MMi x).I) (hT hF : Heap), SameWitness q q' ∧
    frontPure (MMi x).I x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) q' ∧ ERec2 x q'.g0 ∧ AtEntry x q'.g0 ∧
    (frontBody x q' (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64)).holds hT ∧ (∀ y c, hT.phys y = some c → RegionCell code ro k0 k1 x y c) ∧
    (FirstFrame code ro k0 k1 x w ra v hE ws (exactly hR)).holds hF ∧
    m ⊨ (exactly hT ∗ memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap) ∗ exactly hF

set_option maxHeartbeats 1000000 in
theorem retry_step [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} {P : PartsF2 code ro k0 k1} {x : CallArgs} {w : Saved} {ra v0 : BitVec 64} {R T F0 : SepProp} {hT hE hF0 : Heap}
    {ws : List (BitVec 64)} {m m0 : DataMem} {q : FrontGhost (MMi x).I} {bs : List (BitVec 8)}
    (hM : Marked1 P x w hT hE ws) (hf0 : (FirstFrame code ro k0 k1 x w ra v0 hE ws R).holds hF0)
    (h0 : m0 ⊨ (exactly hT ∗ memRegion (P.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ exactly hF0)
    (htop : P.top x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x) (hBe : P.B x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (hel : ElOK x) (hs : SliceOk x.work x.wlen)
    (hl : bs.length = x.wlen) (hbs : m ⊨ (x.work ↦ₛ bs) ∗ F0) (hk0 : SameKeys m m0) (hw : WrOK x.work x.wlen) (hre : RdOK w.ersp 8)
    (hq : Wit x T hT q) (hTe : T = topRoom (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x)) :
    ∃ hR : Heap, R.holds hR ∧ (FirstFrame code ro k0 k1 x w ra v0 hE ws (exactly hR)).holds hF0 ∧ LaterStart code ro k0 k1 x w ra hE ws hR q m0 v0 m0 ∧
      (ws.getD 273 0#64 ≠ 0#64 → ∀ (v : BitVec 64) (hF : Heap) (mg : DataMem), (FirstFrame code ro k0 k1 x w ra v hE ws (exactly hR)).holds hF → SameKeys m0 mg → SameOut (FirstMay x q) m0 mg →
        mg ⊨ anyHeap ∗ exactly hF →
        ∃ (h : HeadArgs) (F : SepProp), h.w = w ∧ h.S = Wof x ∧ h.B = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x ∧ h.top = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x ∧ h.v = v ∧
          (∀ s : MachineData, s.regs.r14.toBitVec = Wof x → s.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x → s.df = false → h.OK s) ∧
          (F ⊢ anyHeap ∗ R) ∧ mg ⊨ h.mem ∗ ((w.ersp ↦₆₄ ra) ∗ F) ∧
          ∀ (v' : BitVec 64) (m1 : DataMem) (s : MachineData), SameKeys mg m1 →
            m1 ⊨ capRestartC.post h.toRsArgs s s ∗ (Flag h.S v' ∗ (memRegion (h.top - 40#64) 40 ∗ ((w.ersp ↦₆₄ ra) ∗ F))) → LaterStart code ro k0 k1 x w ra hE ws hR q m0 v' m1) := by
  subst hTe
  obtain ⟨hB, hR0, hp⟩ := parted_of hM hf0 h0
  have hT0 : m0 ⊨ exactly hT ∗ anyHeap := Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) hp.mem
  have hfront : m0 ⊨ FrontAt (MMi x).I (ERec2 x) x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) q ∗ anyHeap := by
    refine Satisfies.mono ?_ hT0
    refine entails_trans (sepConj_mono_left (exactly_of hq.front)) ?_
    rw [ac_two]; exact sepConj_mono_right (entails_anyHeap _)
  have hz : m0 ⊨ AreasZ x ∗ anyHeap := Satisfies.mono (drop_right hM.whole.areas) hT0
  obtain ⟨⟨hpure, hE2⟩, hbody⟩ := wit_body hq
  obtain ⟨g0, g1, hd01, hTu, hg0, -⟩ := hbody
  have hreg0 : ∀ y c, g0.phys y = some c → RegionCell code ro k0 k1 x y c := fun y c hc => hM.whole.reg y c (by rw [hTu]; show (g0.phys y).or (g1.phys y) = _; rw [hc]; rfl)
  have hTe : exactly hT ⊢ exactly g0 ∗ anyHeap := by
    rintro g rfl
    exact ⟨g0, g1, hd01, hTu, rfl, trivial⟩
  have hTbl : exactly hB ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ (RO2 code ro k0 k1 x ∗ ((w.ersp ↦₆₄ ra) ∗ exactly hR0)) := entails_trans (exactly_of hp.holds) (by unfold BesideCells; exact entails_refl _)
  refine ⟨hR0, hp.own, hp.frame, ⟨fun _ => Iff.rfl, fun _ _ => rfl, q, g0, hF0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hpure, hE2, hq.entry, hg0, hreg0, hp.frame, ?_⟩, fun hv v hF mg hf hkeys hout hmg => ?_⟩
  · refine Satisfies.mono (sepConj_mono_left ?_) h0
    rw [htop]
    refine entails_trans (sepConj_mono_left hTe) (Entails.of_eq (by ac_rfl))
  have hG := gaveUp_of hM hf0 h0 hf htop hBe hel hs hl hbs hk0 hfront hkeys hout hmg first_inside (first_may hfront) hv
  have hcell : mg ⊨ (w.ersp ↦₆₄ ra) ∗ anyHeap :=
    Satisfies.mono (drop_left (entails_trans (exactly_of hf) (drop_left (drop_left (drop_left (drop_left (drop_right (beside_any _)))))))) hmg
  obtain ⟨f, Rst, hR1, hok, hsin, hsat, hown⟩ := first_since (t := stateAt (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) 0#64 ∅) hG hq.entry hq.reading hq.placed hz (wr_block hM.boot hw) hre rfl rfl rfl
    hcell hp.ret
  have hQm : hR0.KMatches mg := frame_has hf (by
    obtain ⟨_, ⟨_, _, hd, rfl, -, rfl⟩, hm⟩ := hmg
    exact Heap.KMatches.union_right hd hm)
  obtain ⟨hR', hs1, hs2, hs3⟩ := over_frame (owns_sepConj (owns_mem (headOf x q ws w v f Rst)) (owns_word64 w.ersp ra)) (Satisfies.mono (Entails.of_eq (sepConj_assoc _ _ _).symm) hsat) hQm
    (fun y hy => hy.elim (fun h1 => hp.outR y (hown y h1)) (hp.cell y))
  rw [sepConj_assoc] at hs1
  refine ⟨headOf x q ws w v f Rst, exactly hR', rfl, rfl, rfl, rfl, rfl, fun s h1 h2 h3 => hok.move h1 h2 h3, ?_, hs1, fun v' m1 s hk1 hm1 => ?_⟩
  · refine entails_trans hs2 ?_
    rw [sepConj_comm]
    exact sepConj_mono_right (exactly_of hp.own)
  obtain ⟨hk01, ho01⟩ := atGo_same (headOf x q ws w v f Rst) (placesOf x q) m0 mg hR' ra v' (stateAt (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) 0#64 ∅)
    ⟨stateAt (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x) m1, Kraken.Labels.label! "cl_again_more__wide"⟩ hok.args (hsin.frame_mono hs3) hs1 hk1
    ⟨rfl, rfl, rfl, rfl, rfl, hm1⟩
  have hsm : (mapAtOf x).M = small (Lof x) := (mapAtOf_M hel).trans hG.small
  have hnro : ∀ y, InRegion x.work x.wlen y → ∀ b, hT.phys y ≠ some (.ro b) := fun y hy b hb => by
    rcases hM.whole.own y hy with hn | ⟨c, hc⟩
    · obtain ⟨_, ⟨t, u, hd, rfl, ht, i, j, hd', rfl, hi, -⟩, -⟩ := hp.mem
      rw [show t = hT from ht] at hd
      obtain ⟨c, hc⟩ := owns_inside hM.words hM.len hi hn
      have hu : (i.union j).phys y = some (.rw c) := by show (i.phys y).or (j.phys y) = _; rw [hc]; rfl
      rcases hd.1 y with e | e | ⟨c', -, e⟩
      · rw [hb] at e; cases e
      · rw [hu] at e; cases e
      · rw [hu] at e; cases e
    · rw [hc] at hb; cases hb
  have hro := roApart_of hq.entry ⟨g0, g1, hd01, hTu, hg0, trivial⟩ hnro
  have h0' : m0 ⊨ exactly g0 ∗ (anyHeap ∗ (InsideCells (Wof x) (P.top x) v0 hE ws ∗ exactly hB)) := by
    refine Satisfies.mono ?_ hp.mem
    refine entails_trans (sepConj_mono_left hTe) ?_
    rw [sepConj_assoc]; exact entails_refl _
  obtain ⟨q', hsw, hq1, hE1, hA1, g', hg', hreg', h1⟩ := second_start_in hel hsm q hpure hE2 hq.entry hro (byKind_region x) hk01 ho01 hg0 hreg0 h0' (x := (headOf x q ws w v f Rst).toRsArgs) (t := s) (s := s) rfl rfl rfl rfl rfl
    hq.entry.2.bv.symm hm1
  have hst := frame_stays_exact (x := x) (w := w) (top := P.top x) (B := P.B x) (v := v0) (ws := ws) (hE := hE) (hB := hB) (p := placesOf x q) rfl rfl rfl hM.words (by rw [hM.len]; decide)
    (fun y hy hr => hy (hp.out y hr))
  have h2 : m1 ⊨ memRegion (Wof x + 57737216#64) (8 * ws.length) ∗ ((∃∗ v', Flag (Wof x) v') ∗ (exactly g' ∗ (anyHeap ∗ (memRegion (P.top x - 8#64) 8 ∗ (exactly hE ∗ exactly hB))))) := by
    refine Satisfies.mono ?_ h1
    refine entails_trans (sepConj_mono_right (entails_trans loose_sepConj (sepConj_mono (entails_anyHeap _) (entails_trans (loose_mono (Entails.of_eq ?_)) hst)))) (Entails.of_eq (ac_copy _ _ _ _ _ _ _))
    unfold InsideCells
    simp only [sepConj_assoc]
  have h3 := sat_swap (owns_region _ _) (owns_words64 (Wof x + 57737216#64) ws) h2 (post_copy (S := Wof x) (ws := ws) rfl rfl hm1)
  have h4 : m1 ⊨ Flag (Wof x) v' ∗ anyHeap := Satisfies.mono (drop_left (drop_right (beside_any _))) hm1
  have h5 := sat_swap (owns_exists fun v => owns_word64 (Wof x + 57741312#64) v) (owns_word64 (Wof x + 57741312#64) v') (Satisfies.mono (Entails.of_eq (ac_swap _ _ _)) h3) h4
  obtain ⟨hF', hf', h6⟩ := exact_right (A := exactly g' ∗ memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap)
    (B := FirstFrame code ro k0 k1 x w ra v' hE ws (exactly hR0)) (Satisfies.mono (by
      rw [htop]
      refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hTbl)))))) ?_
      exact Entails.of_eq (ac_later _ _ _ _ _ _ _ _ _ _)) h5)
  have ht : (imgAt x q).top = (storeAt x q).top := (front_img hfront).top
  exact ⟨hk01, fun y hy => ho01 y fun h => hy (outside1_may ht y h), q', g', hF', hsw, hq1, hE1, hA1, hg', hreg', hf', h6⟩

end ConLecheX86.F2.Again
