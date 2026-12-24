import ConLecheX86.F2.Prove.F7.Mask.WalkQl

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

attribute [local xside] rdA rdAhi rdAlo wrA

section Regions

variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
/-- An open node as the next question: no head is left for it, or the walk, one head deeper. -/
theorem r_qin (hrec : ∀ lv', lv' < lv → (walkC (KView.withEnv W) walkM np lv').Meets 0 (Kraken.Labels.label! "proj_mask_walk"))
    (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E Q : List MV) (up : Bool) (kk top : Nat) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.qin g w h E Q up kk top) := by
  xenter hk
  obtain ⟨hP, hS, h13, hQ, hbx, h12, hdi, hax, h11, hl0, hlb, htop, hER, hE⟩ := hpre
  have hlen := hP.len
  have h4 : AtW x.a.A (s.regs.rbp.toBitVec + 32#64) 4 0 := ⟨by rw [hP.rbp], by decide, by decide⟩
  have hr4 : RdOK (s.regs.rbp.toBitVec + 32#64) 8 := h4.rd hP.rd (by decide)
  have hw4 : WrOK (s.regs.rbp.toBitVec + 32#64) 8 := h4.wr hP.wr (by decide)
  simp only [Cut.mem, MemF]
  xstep 2
  xstep 1
  obtain ⟨B, hB⟩ : ∃ B, s.regs.rbp.toBitVec + 14336#64 = B := ⟨_, rfl⟩
  rw [hB]
  have hBl : B = s.regs.r11.toBitVec ↔ lv = 0 := by rw [← hB, hP.rbp, h11]; exact frame_last hS.area.lv
  have hBn : ∀ h : lv = 0, s.regs.r11.toBitVec = B := fun h => (hBl.2 h).symm
  have hsi : s.regs.rbp.toBitVec + s.regs.rax.toBitVec = x.a.A + BitVec.ofNat 64 (8 * top) := by rw [hP.rbp, hax]
  have F := fun (_ : Unit) => (⟨hB, hax, h11, hbx, h12, hsi⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hB hax h11 hbx h12 hsi
  xstep 2
  ·
    rename_i h0
    have hlv := hBl.1 h0.symm
    subst hlv
    xcut (.no g w)
    · exact ⟨hP.same, hS.wait_no, hE⟩
    · simp only [Cut.mem, MemF]; exact hm
    · show 2 < 9 + 2 * Q.length; omega
  · rename_i h0
    have hlv : lv ≠ 0 := by
      intro h
      rw [hBn h, beq_self_eq_true] at h0
      exact Bool.noConfusion h0
    obtain ⟨lv, rfl⟩ : ∃ l, lv = l + 1 := ⟨lv - 1, by omega⟩
    clear hlv hBl hBn h0
    xstep 2
    obtain ⟨ws1, hws1⟩ : ∃ ws1, g.ws.set 4 (g.ws.getD 4 0#64 - 256#64) = ws1 := ⟨_, rfl⟩
    rw [hws1]
    have hl1 : ws1.length = 2048 := by rw [← hws1, List.length_set]; exact hlen
    have hg4 : ws1.getD 4 0#64 = frameP x.a.A lv := by rw [← hws1, getD_set_self _ (by omega), hS.frame]; exact (frameP_succ _ _).1
    have hgi : ∀ i, 4 ≠ i → ws1.getD i 0#64 = g.ws.getD i 0#64 := fun i hi => by rw [← hws1]; exact getD_set_ne _ hi
    clear hws1
    have hA1 : AreaSt x.a.A ws1 x.a.M w lv := by
      have H := hS.area
      have h7 := H.lv
      exact ⟨hl1, by rw [hgi 0 (by decide)]; exact H.nx, by rw [hgi 1 (by decide)]; exact H.row, by rw [hgi 2 (by decide)]; exact H.steps,
        by rw [hgi 3 (by decide)]; exact H.wait, hg4, by omega⟩
    have hER1 : ERep x.a.M g.σ.store ws1 top E := hER.keep (LKeep.refl _) fun i h5 _ => hgi i (by omega)
    refine wpS_callW _ (F := ?F1) (by xtgt) (hrec lv (Nat.lt_succ_self _)) (KArgs.next (KView.withEnv W) x g.xi g.σ g.φ (⟨x.a.A, ws1, x.a.M, w, h, E, 0⟩ : WA))
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem => simp only [WAt]; xent
    case h14 => exact hP.r14
    case h15 => exact hP.r15
    case hregs => exact ⟨hdi, rfl, hP.rbp, hl0, hlb, Nat.zero_le _, .inr ⟨top, (F ()).2.2.2.2.2, htop, hER1⟩, hA1⟩
    case hrep => exact hP.rep
    case htop => exact hP.fuel
    case hlo => exact hP.lim
    case hneed => exact hP.deeper
    case hacc => exact hP.kacc
    case hxacc => exact ⟨hP.rd, hP.wr⟩
    case hdf => exact hP.df
    case harea => exact hP.area
    case hal => exact hP.al
    case hend =>
      intro ra' a' s' hg' hm'
      exact X86WP.Runs.done (Or.inl (out_end hg' hP.e14 hP.e15 hP.kept (MajorIsProof.end_any hm' (by xent))))
    case hret =>
      intro s1 b w1 ws2 σ1 x1 φ1 hm1 hres1 hend1 hrep1 hgeo1 hext1 hφ1 hpk1
      have hP1 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1 (s' := s)
      have hl2 : ws2.length = 2048 := hend1.1
      have h42 : 4 < ws2.length := by omega
      have hrun : walkM lv x.fe ⟨x.a.A, ws1, x.a.M, w, h, E, 0⟩ g.σ = maskPlaceF2 x.fe (lv + 1) h E w g.σ := rfl
      have hm2 : maskPlaceF2 x.fe (lv + 1) h E w g.σ = .ok ((b, w1), σ1) := hrun.symm.trans hm1
      have hE1 : walkM (lv + 1) x.fe x.a x.σ = (if b = true then maskAsk (maskPlaceF2 x.fe (lv + 1)) Q w1 else pure (false, w1) : RM (Bool × MW)) σ1 := hE.trans (bind_val hm2)
      simp only [WAt]
      have hgi2 : ∀ i, 4 ≠ i → ∀ v, (ws2.set 4 v).getD i 0#64 = ws2.getD i 0#64 := fun i hi v => getD_set_ne _ hi
      cases b with
      | false =>
        have hr1 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by rw [show s1.regs.rax.toBitVec = 0#64 from hres1]; rfl
        have hw3 := hend1.2.2 rfl
        clear hend1 hres1 hgi hg4 hER1 hA1 hrun
        xrun hk
        · xcut (.no { g with σ := σ1, xi := x1, φ := φ1, ws := ws2.set 4 (ws2.getD 4 0#64 + 256#64) } w1)
          · refine ⟨(hP1.store (by rw [List.length_set, hl2]; exact hlen.symm)).same (hdf := hP.df.symm), ?_, hE1⟩
            show (ws2.set 4 _).getD 3 0#64 ≠ 0#64 ↔ _
            rw [hgi2 3 (by decide)]; exact hw3
          · show m ⊨ MemF _ x R ra t _ s.regs.rsp.toBitVec
            simp only [MemF]
            xsep hm
          · show 2 < 9 + 2 * Q.length; omega
      | true =>
        have hr1 : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by rw [show s1.regs.rax.toBitVec = 1#64 from hres1]; rfl
        obtain ⟨hA2, hn2, hk2⟩ := hend1.2.1 rfl
        have hx := LKeep.of_ext hext1
        have h7 := hS.area.lv
        clear hend1 hres1 hER1 hA1 hrun
        xrun hk
        · xcut (.ql { g with σ := σ1, xi := x1, φ := φ1, ws := ws2.set 4 (ws2.getD 4 0#64 + 256#64) } w1 Q up kk)
          · have hfr : ∀ i, frameAt (lv + 1) ≤ i → (ws2.set 4 (ws2.getD 4 0#64 + 256#64)).getD i 0#64 = g.ws.getD i 0#64 := fun i hi => by
              have h5 : 4 ≠ i := by unfold frameAt at hi; omega
              rw [hgi2 i h5, hk2.2.2.2 i hi, hgi i h5]
            have hev : ∀ i, 5 ≤ i → i < 5 + w.nx → (ws2.set 4 (ws2.getD 4 0#64 + 256#64)).getD i 0#64 = g.ws.getD i 0#64 := fun i hi hi2 => by
              rw [hgi2 i (by omega), hk2.2.2.1 i hi hi2, hgi i (by omega)]
            have h4f : (ws2.set 4 (ws2.getD 4 0#64 + 256#64)).getD 4 0#64 = frameP x.a.A (lv + 1) := by
              rw [getD_set_self _ h42, show ws2.getD 4 0#64 = frameP x.a.A lv from hA2.frame]; exact (frameP_succ _ _).2
            refine ⟨(hP1.store (by rw [List.length_set, hl2]; exact hlen.symm)).same (hdf := hP.df.symm), ⟨?_, Nat.le_trans hS.nx hn2, ?_⟩, h13,
              QRep.keep hQ hx (Nat.add_le_add_left hn2 5) hev hfr, (F ()).2.2.2.1, (F ()).2.2.2.2.1, hE1⟩
            · exact ⟨by rw [List.length_set]; exact hl2, by rw [hgi2 0 (by decide)]; exact hA2.nx, by rw [hgi2 1 (by decide)]; exact hA2.row,
                by rw [hgi2 2 (by decide)]; exact hA2.steps, by rw [hgi2 3 (by decide)]; exact hA2.wait, h4f, h7⟩
            · obtain ⟨-, k2, k3, k4⟩ := hS.kept
              refine ⟨by rw [List.length_set]; exact hl2, ?_, fun i h5 h6 => ?_, fun i h5 => ?_⟩
              · rw [h4f, ← hS.frame]; exact k2
              · rw [hev i h5 (by have := hS.nx; omega)]; exact k3 i h5 h6
              · rw [hfr i (by unfold frameAt at h5 ⊢; omega)]; exact k4 i h5
          · show m ⊨ MemF _ x R ra t _ s.regs.rsp.toBitVec
            simp only [MemF]
            xsep hm
          · show 8 + 2 * Q.length < 9 + 2 * Q.length; omega

end Regions

end ConLecheX86.F2.Prove.F7.Mask
