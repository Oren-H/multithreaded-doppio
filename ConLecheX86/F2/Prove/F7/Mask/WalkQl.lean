import ConLecheX86.F2.Prove.F7.Mask.WalkAsk
import ConLecheX86.F2.Prove.F7.Mask.WalkStuck

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

attribute [local xside] rdA rdAhi rdAlo wrA

section
variable {M : Nat} {st : Store} {ws : List (BitVec 64)} {b p : Nat} {v : MV} {Q : List MV} {up : Bool} {k : Nat}

/-- Where the next question stands in the frame. -/
def qIx (Q : List MV) (up : Bool) (k : Nat) : Nat := if up then k else Q.length

/-- **The next question's word, and the questions behind it.** -/
theorem QRep.next (h : QRep M st ws b p (v :: Q) up k) : qIx Q up k < 31 ∧ VRep M st ws p (ws.getD (b + qIx Q up k) 0#64) v ∧ QRep M st ws b p Q up (k + 1) := by
  cases up with
  | true =>
    obtain ⟨h1, h2⟩ := h
    rw [List.length_cons] at h1
    refine ⟨?_, h2 0 (Nat.zero_lt_succ _), ?_, fun i hi => ?_⟩
    · show k < 31; lia
    · lia
    · have := h2 (i + 1) (by rw [List.length_cons]; lia)
      rw [show k + (i + 1) = k + 1 + i by lia] at this
      exact this
  | false =>
    obtain ⟨h1, h2⟩ := h
    rw [List.length_cons] at h1
    refine ⟨?_, h2 0 (Nat.zero_lt_succ _), by lia, fun i hi => ?_⟩
    · show Q.length < 31; lia
    · have := h2 (i + 1) (by rw [List.length_cons]; lia)
      have e : (v :: Q).length - 1 - (i + 1) = Q.length - 1 - i := by rw [List.length_cons]; lia
      rw [e] at this
      exact this

/-- The register that counts the questions' places, one further. -/
theorem qReg {r d : BitVec 64} (hr : r = if up then BitVec.ofNat 64 k else BitVec.ofNat 64 (v :: Q).length - 1#64) (hd : d = if up then 1#64 else -1#64)
    (hk : qIx Q up k < 31) : r.toNat = qIx Q up k ∧ d + r = if up then BitVec.ofNat 64 (k + 1) else BitVec.ofNat 64 Q.length - 1#64 := by
  cases up with
  | true =>
    simp only [qIx, if_true] at hk hr hd ⊢
    subst hr hd
    exact ⟨by rw [BitVec.toNat_ofNat]; lia, by rw [BitVec.ofNat_add, BitVec.add_comm]⟩
  | false =>
    simp only [qIx, Bool.false_eq_true, if_false, List.length_cons] at hk hr hd ⊢
    subst hr hd
    have e : BitVec.ofNat 64 (Q.length + 1) - 1#64 = BitVec.ofNat 64 Q.length := by rw [BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]
    exact ⟨by rw [BitVec.toNat_ofNat]; lia, by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩

/-- **The questions stay** where the area's words that they read stay, in a store that has grown. -/
theorem QRep.keep {st' : Store} {ws' : List (BitVec 64)} {p' : Nat} (h : QRep M st ws b p Q up k) (hx : LKeep st st') (hp : p ≤ p')
    (he : ∀ i, 5 ≤ i → i < p → ws'.getD i 0#64 = ws.getD i 0#64) (hf : ∀ i, b ≤ i → ws'.getD i 0#64 = ws.getD i 0#64) : QRep M st' ws' b p' Q up k := by
  cases up with
  | true => exact ⟨h.1, fun i hi => by rw [hf _ (by lia)]; exact ((h.2 i hi).keep hx he).mono hp⟩
  | false => exact ⟨h.1, fun i hi => by rw [hf _ (by lia)]; exact ((h.2 i hi).keep hx he).mono hp⟩

/-- `cmpq 14336(%rbp), %r11`: no head is allowed below this one. -/
theorem frame_last {A : BitVec 64} {lv : Nat} (hl : lv ≤ maskLevels) : A + 14336#64 = frameP A lv ↔ lv = 0 := by
  have h7 : maskLevels = 7 := rfl
  unfold frameP frameAt
  constructor
  · intro h
    have h1 : (14336#64 : BitVec 64) = BitVec.ofNat 64 (8 * (1792 + 32 * lv)) := by
      have := congrArg (fun z => z - A) h
      simpa [BitVec.add_comm A, BitVec.add_sub_cancel] using this
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at h2
    lia
  · rintro rfl; rfl

theorem frameP_succ (A : BitVec 64) (lv : Nat) : frameP A (lv + 1) - 256#64 = frameP A lv ∧ frameP A lv + 256#64 = frameP A (lv + 1) := by
  have e : frameP A (lv + 1) = frameP A lv + 256#64 := by
    unfold frameP frameAt
    rw [BitVec.add_assoc, show (256#64 : BitVec 64) = BitVec.ofNat 64 256 from rfl, BitVec.ofNat_add_ofNat]; congr 2
  rw [e]
  exact ⟨by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), rfl⟩

end

section Regions

variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
/-- The next question. -/
theorem r_ql (g : St (KView.withEnv W)) (w : MW) (Q : List MV) (up : Bool) (kk : Nat) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.ql g w Q up kk) := by
  xenter hk
  obtain ⟨hP, hS, h13, hQ, hbx, h12, hE⟩ := hpre
  have hlen := hP.len
  have h4 : AtW x.a.A (s.regs.rbp.toBitVec + 32#64) 4 0 := ⟨by rw [hP.rbp], by decide, by decide⟩
  have hr4 : RdOK (s.regs.rbp.toBitVec + 32#64) 8 := h4.rd hP.rd (by decide)
  have hM := hS.area.row.2.2
  have h32 := hP.lt32
  have hn5 : 5 + w.nx < 2048 := by have h1 := hS.area.nx.2; have h2 : maskEnvCap = 1787 := rfl; lia
  cases Q with
  | nil =>
    have hz : s.regs.r13.toBitVec.ult 1#64 = true := by rw [BitVec.ult, h13]; rfl
    simp only [Cut.mem, MemF]
    xstep 3
    · xcut (.yes g w)
      · exact ⟨hP.same, hS, hE⟩
      · simp only [Cut.mem, MemF]; exact hm
      · show 2 < 8 + 2 * 0; decide
    · rename_i h; rw [hz] at h; exact absurd h (by decide)
  | cons v Q =>
    have hz : s.regs.r13.toBitVec.ult 1#64 = false := by rw [BitVec.ult, h13, List.length_cons]; exact decide_eq_false (by simp)
    have h13' : (s.regs.r13.toBitVec - 1#64).toNat = Q.length := by
      rw [BitVec.toNat_sub, h13, List.length_cons]
      have : Q.length < 31 := by
        cases up with
        | true => have := hQ.1; rw [List.length_cons] at this; lia
        | false => have := hQ.1; rw [List.length_cons] at this; lia
      simp only [BitVec.toNat_ofNat]; lia
    obtain ⟨hix, hv, hQ'⟩ := hQ.next
    obtain ⟨hbn, hbx'⟩ := qReg hbx h12 hix
    have h12' := h12
    have hat : AtW x.a.A (g.ws.getD 4 0#64 + s.regs.rbx.toBitVec * 8#64) (frameAt lv + qIx Q up kk) 0 := by
      have := frame_at x.a.A hS.area.lv (i := qIx Q up kk) (by lia)
      rw [hS.frame]
      refine ⟨?_, this.lt, this.c8⟩
      rw [← this.eq]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hbn, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
    have hrat : RdOK (g.ws.getD 4 0#64 + s.regs.rbx.toBitVec * 8#64) 8 := hat.rd hP.rd (by decide)
    have hbit := hv.bit hM hn5 h32
    have hlo := hv.lo hM hn5 h32
    have htl := hat.lt
    clear hbx h12 hmem h13 hQ
    simp only [Cut.mem, MemF]
    xstep 3
    · rename_i h; rw [hz] at h; exact absurd h (by decide)
    have hmsb : (g.ws.getD (frameAt lv + qIx Q up kk) 0#64).msb = v.isOpen := by rw [BitVec.msb_eq_getLsbD_last]; exact hbit
    cases v with
    | clo t' V' o =>
      have hl0 : LiveE g.σ.store t' := hv.clo_inv.1
      cases o with
      | false =>
        have hmsb' : (g.ws.getD (frameAt lv + qIx Q up kk) 0#64).msb = false := hmsb
        xstep 5
        · xcut (.ql g w Q up (kk + 1))
          · exact ⟨hP.same, hS, h13', hQ', hbx', h12', hE⟩
          · simp only [Cut.mem, MemF]; exact hm
          · show 8 + 2 * Q.length < 8 + 2 * (Q.length + 1); lia
        · rename_i h; rw [hmsb'] at h; exact absurd h (by decide)
      | true =>
        have hmsb' : (g.ws.getD (frameAt lv + qIx Q up kk) 0#64).msb = true := hmsb
        have hne : (BitVec.setWidth 32 (g.ws.getD (frameAt lv + qIx Q up kk) 0#64) == 0#32) = false := by
          rw [beq_eq_false_iff_ne]
          intro h
          rw [h] at hlo
          obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hl0
          have h2 := (ConLecheX86.F2.Prove.F5.Spine.live_facts hP.rep.1 hv0).2.2.1
          have h3 : 0 = t' := hlo
          exact absurd (h3 ▸ h2 : 2 ≤ 0) (by decide)
        xstep 5
        · rename_i h; rw [hmsb'] at h; exact absurd h (by decide)
        · xstep 5
          ·
            obtain ⟨-, hlb, top, hXc, htop, ⟨-, -, ho⟩ | hER⟩ := hv.clo_inv
            · exact absurd ho (by decide)
            have ht32 := h32 _ hl0
            have hlo' : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.ws.getD (frameAt lv + qIx Q up kk) 0#64))).toNat = t' := by
              rw [BitVec.toNat_setWidth, hlo]; exact Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))
            have henv : BitVec.setWidth 64 (BitVec.setWidth 32 (g.ws.getD (frameAt lv + qIx Q up kk) 0#64 >>> 32) &&& 2147483647#32) = BitVec.ofNat 64 (8 * top) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, hXc, cloW_env ht32 (by lia), BitVec.toNat_ofNat]
            rw [henv]
            xcut (.qin g w t' V' Q up (kk + 1) top)
            · exact ⟨hP.same, hS, h13', hQ', hbx', h12', hlo', rfl, hS.frame, hl0, hlb, htop, hER, hE⟩
            · simp only [Cut.mem, MemF]; exact hm
            · show 9 + 2 * Q.length < 8 + 2 * (Q.length + 1); lia
          · rename_i h; rw [h] at hne; exact absurd hne (by decide)
    | hole j =>
      obtain ⟨hj, hX⟩ := hv.hole_inv
      have hmsb' : (g.ws.getD (frameAt lv + qIx Q up kk) 0#64).msb = true := hmsb
      have hj16 : j < 16 := by lia
      have hz2 : BitVec.setWidth 32 (g.ws.getD (frameAt lv + qIx Q up kk) 0#64) = 0#32 := BitVec.eq_of_toNat_eq hlo
      xstep 5
      · rename_i h; rw [hmsb'] at h; exact absurd h (by decide)
      xstep 5
      · rename_i h; rw [hz2] at h; exact absurd h (by decide)
      have hEn := holeW_env j hj16
      rw [← hX] at hEn
      obtain ⟨e, he⟩ : ∃ e, BitVec.setWidth 32 (g.ws.getD (frameAt lv + qIx Q up kk) 0#64 >>> 32) &&& 2147483647#32 = e := ⟨_, rfl⟩
      rw [he] at hEn ⊢
      have hyr : g.ws.getD 1 0#64 = rowWord w.row := hS.area.row.1
      have hR := hS.area.row.2.1
      have h1 : AtW x.a.A (s.regs.rbp.toBitVec + 8#64) 1 0 := ⟨by rw [hP.rbp], by decide, by decide⟩
      have hr1 : RdOK (s.regs.rbp.toBitVec + 8#64) 8 := h1.rd hP.rd (by decide)
      have hw1 : WrOK (s.regs.rbp.toBitVec + 8#64) 8 := h1.wr hP.wr (by decide)
      have hT := (row_test hR hM hj16 hEn).1
      have hL := rowWord_len hR hM
      rw [← hyr] at hT hL
      have F := fun (_ : Unit) => (⟨hX, hyr, he⟩ : _ ∧ _ ∧ _)
      clear hz2 hX hyr he
      xstep 5
      ·
        rename_i h
        have hm1 : j ∈ w.row := by
          apply Decidable.byContradiction
          intro hn
          rw [hT.2 hn] at h; exact absurd h (by decide)
        xcut (.ql g w Q up (kk + 1))
        · refine ⟨hP.same, hS, h13', hQ', hbx', h12', ?_⟩
          rw [ask_in hm1] at hE; exact hE
        · simp only [Cut.mem, MemF]; exact hm
        · show 8 + 2 * Q.length < 8 + 2 * (Q.length + 1); lia
      · rename_i h
        have hm1 := hT.1 h
        xstep 4
        ·
          rename_i h6
          have hl6 : w.row.length = maskRow := by
            have := congrArg BitVec.toNat h6
            rw [hL] at this; exact this
          rw [ask_full hm1 hl6] at hE
          xcut (.no g w)
          · exact ⟨hP.same, hS.wait_no, hE⟩
          · simp only [Cut.mem, MemF]; exact hm
          · show 2 < 8 + 2 * (Q.length + 1); lia
        · rename_i h6
          have hl6 : w.row.length ≠ maskRow := by
            intro h7
            have h8 : BitVec.setWidth 32 (g.ws.getD 1 0#64) >>> 24 = 6#32 := BitVec.eq_of_toNat_eq (by rw [hL, h7]; rfl)
            rw [h8] at h6; exact absurd h6 (by decide)
          rw [ask_note hm1 hl6] at hE
          xstep 11
          have hN := row_note hR hM hj hm1 hl6 hEn
          rw [← (F ()).2.1] at hN
          xcut (.ql { g with ws := g.ws.set 1 (rowWord (w.row ++ [j])) } { w with row := w.row ++ [j] } Q up (kk + 1))
          · refine ⟨(hP.store (List.length_set ..)).same, ⟨?_, hS.nx, ?_⟩, h13', ?_, hbx', h12', hE⟩
            · have H := hS.area
              refine ⟨by rw [List.length_set]; exact H.len, ?_, ⟨?_, rowOK_note hR hM hj hm1 hl6, hM⟩, ?_, ?_, ?_, H.lv⟩
              · rw [getD_set_ne _ (by decide)]; exact H.nx
              · rw [getD_set_self _ (by rw [H.len]; decide)]; rfl
              · rw [getD_set_ne _ (by decide)]; exact H.steps
              · rw [getD_set_ne _ (by decide)]; exact H.wait
              · rw [getD_set_ne _ (by decide)]; exact H.frame
            · obtain ⟨k1, k2, k3, k4⟩ := hS.kept
              refine ⟨by rw [List.length_set]; exact k1, ?_, fun i h5 h6 => ?_, fun i h5 => ?_⟩
              · rw [getD_set_ne _ (by decide)]; exact k2
              · rw [getD_set_ne _ (by lia)]; exact k3 i h5 h6
              · rw [getD_set_ne _ (by unfold frameAt at h5; lia)]; exact k4 i h5
            · refine hQ'.keep (LKeep.refl _) (Nat.le_refl _) (fun i h5 _ => getD_set_ne _ (by lia)) fun i h5 => getD_set_ne _ (by unfold frameAt at h5; lia)
          · show m ⊨ MemF _ x R ra t _ s.regs.rsp.toBitVec
            rw [← hN]
            simp only [MemF, noteE]
            xsep hm
          · show 8 + 2 * Q.length < 8 + 2 * (Q.length + 1); lia

end Regions

end ConLecheX86.F2.Prove.F7.Mask
