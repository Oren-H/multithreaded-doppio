import ConLecheX86.F2.Again.RetryParts
import ConLecheX86.F2.Again.GaveUpOf
import ConLecheX86.F2.Again.FirstRuns
import ConLecheX86.F2.Again.SecondFront
import ConLecheX86.F2.Again.ROApart
import ConLecheX86.F2.Again.FrameStays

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
theorem ac_flag (b s e y B f : SepProp) : b ∗ (y ∗ (s ∗ (e ∗ (f ∗ (anyHeap ∗ B))))) = f ∗ (b ∗ (s ∗ (e ∗ (y ∗ (anyHeap ∗ B))))) := by ac_rfl

omit [XHost] in
theorem ac_end (f b s e t o r R y1 : SepProp) : f ∗ (b ∗ (s ∗ (e ∗ (y1 ∗ (anyHeap ∗ (t ∗ (o ∗ (r ∗ R)))))))) = (b ∗ s ∗ t ∗ y1) ∗ (e ∗ (r ∗ (f ∗ ((anyHeap ∗ o) ∗ R)))) := by ac_rfl

set_option maxHeartbeats 1000000 in
/-- **From the give-up of the first fold to the second fold's start.** -/
theorem retry_back [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} {P : PartsF2 code ro k0 k1} {x : CallArgs} {w : Saved} {ra : BitVec 64} {R T F0 : SepProp} {hT hE hF : Heap}
    {ws : List (BitVec 64)} {m m0 mg : DataMem} {q : FrontGhost (MMi x).I} {bs : List (BitVec 8)}
    (hM : Marked1 P x w hT hE ws) (hf : (FirstFrame code ro k0 k1 x w ra hE ws R).holds hF)
    (h0 : m0 ⊨ (exactly hT ∗ memRegion (P.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ exactly hF)
    (htop : P.top x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x) (hBe : P.B x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (hel : ElOK x) (hs : SliceOk x.work x.wlen)
    (hl : bs.length = x.wlen) (hbs : m ⊨ (x.work ↦ₛ bs) ∗ F0) (hk0 : SameKeys m m0) (hw : WrOK x.work x.wlen) (hre : RdOK w.ersp 8)
    (hq : Wit x T hT q) (hTe : (mapAtOf x).M = small (Lof x) → T = topRoom (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x))
    (hv : ws.getD 273 0#64 ≠ 0#64) (hkeys : SameKeys m0 mg) (hout : SameOut (FirstMay x q) m0 mg) (hmg : mg ⊨ anyHeap ∗ exactly hF) :
    ∃ (h : HeadArgs) (F : SepProp), h.w = w ∧ h.S = Wof x ∧ h.B = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x ∧ h.top = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x ∧
      (∀ s : MachineData, s.regs.r14.toBitVec = Wof x → s.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x → s.df = false → h.OK s) ∧
      (F ⊢ anyHeap ∗ R) ∧ mg ⊨ h.mem ∗ ((w.ersp ↦₆₄ ra) ∗ F) ∧
      ∀ (m1 : DataMem) (s : MachineData), SameKeys mg m1 → m1 ⊨ capRestartC.post h.toRsArgs s s ∗ (Flag h.S 0#64 ∗ (memRegion (h.top - 40#64) 40 ∗ ((w.ersp ↦₆₄ ra) ∗ F))) →
        m1 ⊨ (StartAt x ∗ memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap) ∗
          (ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ (Flag (Wof x) 0#64 ∗ (anyHeap ∗ R)))) := by
  obtain ⟨hB, hR0, hp⟩ := parted_of hM hf h0
  have hT0 : m0 ⊨ exactly hT ∗ anyHeap := Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) hp.mem
  have hfront : m0 ⊨ FrontAt (MMi x).I (ERec2 x) x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) q ∗ anyHeap := by
    refine Satisfies.mono ?_ hT0
    refine entails_trans (sepConj_mono_left (exactly_of hq.front)) ?_
    rw [ac_two]; exact sepConj_mono_right (entails_anyHeap _)
  have hG := gaveUp_of hM hf h0 htop hBe hel hs hl hbs hk0 hfront hkeys hout hmg first_inside (first_may hfront) hv
  have hcell : mg ⊨ (w.ersp ↦₆₄ ra) ∗ anyHeap :=
    Satisfies.mono (drop_left (entails_trans (exactly_of hf) (drop_left (drop_left (drop_left (drop_left (drop_right (beside_any _)))))))) hmg
  have hz : m0 ⊨ AreasZ x ∗ anyHeap := Satisfies.mono (drop_right hM.whole.areas) hT0
  obtain ⟨f, Rst, hR1, hok, hsin, hsat, hown⟩ := first_since (t := stateAt (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) 0#64 ∅) hG hq.entry hq.reading hq.placed hz (wr_block hM.boot hw) hre rfl rfl rfl
    hcell hp.ret
  have hQm : hR0.KMatches mg := hp.sub mg (by
    obtain ⟨_, ⟨_, _, hd, rfl, -, rfl⟩, hm⟩ := hmg
    exact Heap.KMatches.union_right hd hm)
  obtain ⟨hR', hs1, hs2, hs3⟩ := over_frame (owns_sepConj (owns_mem (headOf x q ws w (ws.getD 273 0#64) f Rst)) (owns_word64 w.ersp ra)) (Satisfies.mono (Entails.of_eq (sepConj_assoc _ _ _).symm) hsat) hQm
    (fun y hy => hy.elim (fun h1 => hp.outR y (hown y h1)) (hp.cell y))
  rw [sepConj_assoc] at hs1
  refine ⟨headOf x q ws w (ws.getD 273 0#64) f Rst, exactly hR', rfl, rfl, rfl, rfl, fun s h1 h2 h3 => hok.move h1 h2 h3, ?_, hs1, fun m1 s hk1 hm1 => ?_⟩
  · refine entails_trans hs2 ?_
    rw [sepConj_comm]
    exact sepConj_mono_right (exactly_of hp.own)
  obtain ⟨hk01, ho01⟩ := atGo_same (headOf x q ws w (ws.getD 273 0#64) f Rst) (placesOf x q) m0 mg hR' ra (stateAt (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) 0#64 ∅)
    ⟨stateAt (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x) m1, Kraken.Labels.label! "cl_again_more__wide"⟩ hok.args (hsin.frame_mono hs3) hs1 hk1
    ⟨rfl, rfl, rfl, rfl, rfl, hm1⟩
  have hsm : (mapAtOf x).M = small (Lof x) := (mapAtOf_M hel).trans hG.small
  rw [hTe hsm] at hq
  obtain ⟨⟨hpure, hE2⟩, hbody⟩ := wit_body hq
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
  have hro := roApart_of hq.entry hbody hnro
  have h0' : m0 ⊨ frontBody x q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ∗
      (anyHeap ∗ (InsideCells (Wof x) (P.top x) (ws.getD 273 0#64) hE ws ∗ exactly hB)) := by
    refine Satisfies.mono ?_ hp.mem
    refine entails_trans (sepConj_mono_left (exactly_of hbody)) ?_
    rw [sepConj_assoc]; exact entails_refl _
  obtain ⟨q', -, hq1, hE1, -, h1⟩ := second_start hel hsm q hpure hE2 hq.entry hro hk01 ho01 h0' (x := (headOf x q ws w (ws.getD 273 0#64) f Rst).toRsArgs) (t := s) (s := s) rfl rfl rfl rfl rfl
    hq.entry.2.bv.symm hm1
  have hst := frame_stays (x := x) (w := w) (top := P.top x) (B := P.B x) (v := ws.getD 273 0#64) (ws := ws) (hE := hE) (hB := hB) (p := placesOf x q) rfl rfl rfl hM.words (fun y hy hr => hy (hp.out y hr))
  have h2 : m1 ⊨ (∃∗ v', Flag (Wof x) v') ∗ (frontBody x q' (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ∗
      (memRegion (P.top x - 8#64) 8 ∗ (ExitCells (Wof x) w ∗ (anyHeap ∗ (anyHeap ∗ exactly hB))))) := by
    refine Satisfies.mono ?_ h1
    refine entails_trans (sepConj_mono_right (entails_trans loose_sepConj (sepConj_mono (entails_anyHeap _) (entails_trans (loose_mono (Entails.of_eq ?_)) hst)))) (Entails.of_eq (ac_flag _ _ _ _ _ _))
    unfold InsideCells
    simp only [sepConj_assoc]
  have h3 : m1 ⊨ Flag (Wof x) 0#64 ∗ anyHeap := Satisfies.mono (drop_left (drop_right (beside_any _))) hm1
  have h4 := sat_swap (owns_exists fun v => owns_word64 (Wof x + 57741312#64) v) (owns_word64 (Wof x + 57741312#64) 0#64) h2 h3
  refine Satisfies.mono ?_ h4
  have hBs : exactly hB ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ (RO2 code ro k0 k1 x ∗ ((w.ersp ↦₆₄ ra) ∗ R)) :=
    entails_trans (exactly_of hp.holds) (by unfold BesideCells; exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (exactly_of hp.own))))
  refine entails_trans (sepConj_mono_right (sepConj_mono (start_of hq1 hE1) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hBs)))))) ?_
  rw [ac_end, htop]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _)))))

end ConLecheX86.F2.Again
