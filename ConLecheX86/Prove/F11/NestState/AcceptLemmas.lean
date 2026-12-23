import ConLecheX86.Prove.F11.NestState.AcceptCuts
import ConLecheX86.Prove.F11.RoomRegainRO

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.Walk (lo_putW0 hi_putW0 lo_putW4 hi_putW4)

namespace ConLecheX86.Prove.F11.NestSt.Accept

open ConLecheX86.Prove.F11.Nest (KeyRO KChain NsCells NsAcc nsOut NfsChain GrpRO)

/-! ## Owned bytes as owned words -/

/-- A list of four. -/
theorem list4 {α : Type} (l : List α) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, l⟩
  · simp at h
  rcases l with _ | ⟨b, l⟩
  · simp at h
  rcases l with _ | ⟨c, l⟩
  · simp at h
  rcases l with _ | ⟨d, l⟩
  · simp at h
  rcases l with _ | ⟨e, l⟩
  · exact ⟨a, b, c, d, rfl⟩
  · simp at h

theorem region_words64 (a : BitVec 64) (k : Nat) (hk : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    refine Entails.sepExists_right ([] : List (BitVec 64)) ?_
    rw [pointsToWords64_nil]
    exact pure_intro rfl
  | succ k ih =>
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, memRegion_split a 8 (8 * k) (by omega), memRegion_eight,
      show a + BitVec.ofNat 64 8 = a + 8#64 from rfl]
    refine entails_trans (sepConj_mono_right (ih (a + 8#64) (by omega))) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun v => ?_
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun ws => ?_
    refine Entails.sepExists_right (v :: ws) ?_
    rw [pointsToWords64_cons, sepConj_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans ?_ (pure_intro (show (v :: ws).length = k + 1 by simp [hl]))
    exact Entails.refl _

theorem wpS_words_mid [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B Rest : SepProp} {a : BitVec 64} {k : Nat} (hk : 8 * k ≤ 2 ^ 64)
    (h : ∀ cw : List (BitVec 64), cw.length = k →
      wpS p Q E s (A ∗ (B ∗ ((a ↦₆₄* cw) ∗ Rest))).Satisfies) :
    wpS p Q E s (A ∗ (B ∗ (memRegion a (8 * k) ∗ Rest))).Satisfies := by
  have hent : (A ∗ (B ∗ (memRegion a (8 * k) ∗ Rest))) ⊢
      ∃∗ cw : List (BitVec 64), ⌜cw.length = k⌝ ∗ (A ∗ (B ∗ ((a ↦₆₄* cw) ∗ Rest))) := by
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (region_words64 a k hk)))) ?_
    rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
    refine sepExists_elim fun cw => Entails.sepExists_right cw ?_
    rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm]
    exact Entails.refl _
  refine wpS_conseq (fun m hm => Satisfies.mono hent hm) ?_
  exact wpS_sepExists fun cw => wpS_pureL fun hl => h cw hl

/-! ## The call-entry state's registers -/

/-- A call does not touch `r14`. -/
theorem callEntry_regs_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- A call does not touch `rdi` (the first argument; text unchanged). -/
theorem callEntry_regs_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-! ## The room one allocation on -/

/-- **The room one allocation on.** `ib_alloc` of 32 bytes moves the top word by 32: the new top does not
wrap and the room's invariant holds again. `hfit` is the pure part of `ibAllocC.post`. -/
theorem room_alloc32 {base top lim : BitVec 64} (h : IbRoomOK base top lim)
    (hfit : 32 ≤ lim.toNat - top.toNat) :
    (top + 32#64).toNat = top.toNat + 32 ∧ IbRoomOK base (top + 32#64) lim := by
  have hl := lim.isLt
  have h1 := h.le1
  have h2 := h.le2
  have h3 := h.al_top
  have e : (top + 32#64).toNat = top.toNat + 32 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨e, ⟨by rw [e]; omega, by rw [e]; omega, by rw [e]; omega, h.al_lim⟩⟩

/-- **The room's access facts move with the top.** The bytes above a higher top are a part of the bytes above
the old one. -/
theorem roomAcc_mono [XHost] {S top top' lim : BitVec 64} (h : IbRoomAcc S top lim)
    (h1 : top.toNat ≤ top'.toNat) (h2 : top'.toNat ≤ lim.toNat) : IbRoomAcc S top' lim :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within (by bv_omega)⟩

/-- The same two halves in the plain `setWidth` form a field goal has after `show`. -/
theorem lo32_put04 (w : BitVec 64) (a b : BitVec 32) :
    BitVec.setWidth 32 (putW (putW w 0 Width.W32 a) 4 Width.W32 b) = a := by
  rw [lo_putW4, lo_putW0]

/-- The high half is the second `movl`'s value. -/
theorem hi32_putW4 (w : BitVec 64) (v : BitVec 32) :
    BitVec.setWidth 32 (putW w 4 Width.W32 v >>> 32) = v := hi_putW4 w v

/-! ## The new KEY cell joins the state's chain -/

/-- A 32-byte KEY cell at `A`, read-only, is the chain one key longer (`KChain_cons_intro` with the KEY
built by `keyRO_intro`). -/
theorem cell_chain {A nx dsp : BitVec 64} {kw : List (BitVec 64)} {k : NestKey} {ks : List NestKey}
    [XHost] (hA : A ≠ 0#64) (hrd : RdOK A 32) (h1 : kw.length = 3)
    (h2 : (lo32 kw 0).toNat = k.cname) (h3 : (hi32 kw 0).toNat = k.lvls)
    (h4 : (lo32 kw 2).toNat = k.ds.length) (h6 : kw.getD 1 0#64 = dsp) :
    (A ↦₆₄ᵣ* (nx :: kw)) ∗ (HsRO dsp k.ds ∗ KChain nx ks) ⊢ KChain A (k :: ks) := by
  have hrd8 : RdOK (A + 8#64) 24 := hrd.sub 8 24 (by omega)
  refine entails_trans ?_ (KChain_cons_intro (nx := nx) hA hrd)
  rw [pointsToWords64RO_cons, sepConj_assoc]
  refine sepConj_mono_right ?_
  rw [← sepConj_assoc]
  exact sepConj_mono_left (keyRO_intro h1 h2 h3 h4 hrd8 h6)

/-- `sat_cell_chain` with the room's growth: the frozen cell is held twice (`Lend.dup`, it
is read-only), once closing the chain and once as the 32 room bytes `[A, A + 32)` the one `ib_alloc` gave. -/
theorem sat_cell_chainR {m : Mem 64} {A nx dsp : BitVec 64} {kw : List (BitVec 64)} {k : NestKey}
    {ks : List NestKey} {Big Rest : SepProp} [XHost] (hA : A ≠ 0#64) (hrd : RdOK A 32)
    (h1 : kw.length = 3) (h2 : (lo32 kw 0).toNat = k.cname) (h3 : (hi32 kw 0).toNat = k.lvls)
    (h4 : (lo32 kw 2).toNat = k.ds.length) (h6 : kw.getD 1 0#64 = dsp)
    (hpick : Big ⊢ (A ↦₆₄* (nx :: kw)) ∗ (HsRO dsp k.ds ∗ (KChain nx ks ∗ Rest)))
    (h : m ⊨ Big) :
    m ⊨ (KChain A (k :: ks) ∗ RoomBytes A 32) ∗ (HsRO dsp k.ds ∗ Rest) := by
  have hdup : m ⊨ ((A ↦₆₄* (nx :: kw)) ∗ (HsRO dsp k.ds ∗ KChain nx ks)) ∗ (HsRO dsp k.ds ∗ Rest) := by
    refine Satisfies.mono (entails_trans hpick ?_) h
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (HsRO_dup dsp k.ds))) ?_
    exact (show (A ↦₆₄* (nx :: kw)) ∗ ((HsRO dsp k.ds ∗ HsRO dsp k.ds) ∗ (KChain nx ks ∗ Rest)) ⊢
      ((A ↦₆₄* (nx :: kw)) ∗ (HsRO dsp k.ds ∗ KChain nx ks)) ∗ (HsRO dsp k.ds ∗ Rest) from by xent)
  refine Satisfies.mono (sepConj_mono_left ?_) (sat_freeze (lends_words64 A (nx :: kw)) hdup)
  have hw : 8 * (nx :: kw).length = 32 := by rw [List.length_cons, h1]
  refine entails_trans (sepConj_mono_left (Lend.dup (ROPlain.pointsToWords64RO A (nx :: kw)))) ?_
  refine entails_trans (show ((A ↦₆₄ᵣ* (nx :: kw)) ∗ (A ↦₆₄ᵣ* (nx :: kw))) ∗ (HsRO dsp k.ds ∗ KChain nx ks) ⊢
      ((A ↦₆₄ᵣ* (nx :: kw)) ∗ (HsRO dsp k.ds ∗ KChain nx ks)) ∗ (A ↦₆₄ᵣ* (nx :: kw)) from by xent) ?_
  refine sepConj_mono (cell_chain hA hrd h1 h2 h3 h4 h6) ?_
  have hr := roomBytes_of_words64RO A (nx :: kw) (by rw [hw]; omega)
  rw [hw] at hr
  exact hr

/-! ## One part absorbed into `anyHeap` -/

/-- Every part but the frame `R` is dropped into `anyHeap`. -/
theorem any_frame' {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- One part next to `anyHeap` is absorbed into it. -/
theorem any_absorb' {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame' hm

macro "fkdrop " h:ident : tactic =>
  `(tactic| ((try simp only [sepConj_assoc] at $h:ident); repeat (first | exact $h:ident | replace $h:ident := any_absorb' $h:ident)))

end ConLecheX86.Prove.F11.NestSt.Accept
