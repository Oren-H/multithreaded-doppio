import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.LeafCall
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveL LiveLs u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.Prove.Env (EnvImg)

/-- The top 8 bytes of a stack area. -/
theorem split8 {lo r q : BitVec 64} (hq : r = q + 8#64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion q 8 ∗ memRegion lo (q.toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = q := by rw [hq]; exact BitVec.add_sub_cancel _ _
  have e2 : r.toNat - 8 = q.toNat := by
    have hr := r.isLt
    have : q = r - 8#64 := by rw [hq]; exact (BitVec.add_sub_cancel _ _).symm
    rw [this, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  rw [e1, e2]

/-- Two byte ranges, one after the other, are one. -/
theorem junk_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    (memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)) = memRegion a (c.toNat - a.toNat) := by
  have := c.isLt
  have e : c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) := by lia
  rw [e, memRegion_split _ _ _ (by lia)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- A word list is owned bytes. -/
theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | cons w ws ih =>
    have hl : 8 * (w :: ws).length = 8 + 8 * ws.length := by simp only [List.length_cons]; lia
    have h' : 8 * ws.length ≤ 2 ^ 64 := by rw [hl] at h; lia
    rw [pointsToWords64_cons, hl, memRegion_split a 8 _ (by lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ h')

/-- Eight owned bytes are a word. -/
theorem region8_word (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ w : BitVec 64, (a ↦₆₄ w) := by
  intro h hh
  rw [memRegion_holds (by decide)] at hh
  obtain ⟨bs, hbl, rfl⟩ := hh
  obtain ⟨w, hw⟩ := bytesW_W64_surj bs hbl
  refine ⟨w, ?_⟩
  show (a ↦₆₄ w).holds _
  rw [pointsTo64_eq, ← bytesW_W64, hw]
  exact pointsToBytes_holds.mpr ⟨by lia, rfl⟩

/-- `8 n` owned bytes are `n` words. -/
theorem region_words (a : BitVec 64) (n : Nat) (hn : 8 * n ≤ 2 ^ 64) :
    memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws) := by
  induction n generalizing a with
  | zero =>
    intro h hh
    refine ⟨[], ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨rfl, ?_⟩
    rw [pointsToWords64_nil]
    rw [Nat.mul_zero, memRegion_zero] at hh
    exact hh
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 + 8 * n by lia, memRegion_split a 8 _ (by lia)]
    intro h hh
    obtain ⟨h1, h2, hd, rfl, h1p, h2p⟩ := hh
    obtain ⟨w, hw⟩ := region8_word a h1 h1p
    obtain ⟨ws, hws⟩ := ih (a + BitVec.ofNat 64 8) (by lia) h2 h2p
    dsimp only at hws
    rw [pure_sepConj] at hws
    refine ⟨w :: ws, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨by simp [hws.1], ?_⟩
    rw [pointsToWords64_cons]
    exact ⟨h1, h2, hd, rfl, hw, hws.2⟩

/-- **The frame of the entry**: the 13 words below `r` (four pushes, the 9 slots), the area below them. -/
theorem frame13 {lo r : BitVec 64} (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 72#64) 8 ∗ (memRegion (r - 80#64) 8 ∗ (memRegion (r - 88#64) 8 ∗
      (memRegion (r - 96#64) 8 ∗ (memRegion (r - 104#64) 8 ∗
        memRegion lo ((r - 104#64).toNat - lo.toNat))))))))))))) := by
  have hr := r.isLt
  have hk : ∀ c : Nat, c ≤ 104 → (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    intro c hc; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split8 (q := r - 8#64) (BitVec.sub_add_cancel _ _).symm (by lia)]
  rw [split8 (q := r - 16#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 8 (by lia)]; lia)]
  rw [split8 (q := r - 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 16 (by lia)]; lia)]
  rw [split8 (q := r - 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 24 (by lia)]; lia)]
  rw [split8 (q := r - 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 32 (by lia)]; lia)]
  rw [split8 (q := r - 48#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 40 (by lia)]; lia)]
  rw [split8 (q := r - 56#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 48 (by lia)]; lia)]
  rw [split8 (q := r - 64#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 56 (by lia)]; lia)]
  rw [split8 (q := r - 72#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 64 (by lia)]; lia)]
  rw [split8 (q := r - 80#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 72 (by lia)]; lia)]
  rw [split8 (q := r - 88#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 80 (by lia)]; lia)]
  rw [split8 (q := r - 96#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 88 (by lia)]; lia)]
  rw [split8 (q := r - 104#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 96 (by lia)]; lia)]

/-- **The frame at the return**, from the cuts' `rsp` `p` (the entry's `p + 104`). -/
theorem frame13s {lo p : BitVec 64} (h : lo.toNat + 104 ≤ (p + 104#64).toNat) :
    memRegion lo ((p + 104#64).toNat - lo.toNat) = memRegion (p + 96#64) 8 ∗ (memRegion (p + 88#64) 8 ∗
      (memRegion (p + 80#64) 8 ∗ (memRegion (p + 72#64) 8 ∗ (memRegion (p + 64#64) 8 ∗
      (memRegion (p + 56#64) 8 ∗ (memRegion (p + 48#64) 8 ∗ (memRegion (p + 40#64) 8 ∗
      (memRegion (p + 32#64) 8 ∗ (memRegion (p + 24#64) 8 ∗ (memRegion (p + 16#64) 8 ∗
      (memRegion (p + 8#64) 8 ∗ (memRegion p 8 ∗ memRegion lo (p.toNat - lo.toNat))))))))))))) := by
  rw [frame13 h]
  have e : ∀ c : Nat, c ≤ 104 → p + 104#64 - BitVec.ofNat 64 c = p + BitVec.ofNat 64 (104 - c) := by
    intro c hc; apply BitVec.eq_of_toNat_eq
    have := p.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e 8 (by lia), e 16 (by lia), e 24 (by lia), e 32 (by lia), e 40 (by lia), e 48 (by lia),
    e 56 (by lia), e 64 (by lia), e 72 (by lia), e 80 (by lia), e 88 (by lia), e 96 (by lia),
    e 104 (by lia)]
  simp only [Nat.reduceSub, BitVec.add_zero]

/-- **The frame's cells as bytes** (at the return): the return slot, the four saved words, the nine slots. -/
theorem frameA_regions {p ra v96 v88 v80 v72 v48 v40 v32 v24 v16 v8 v0 : BitVec 64} {S64 S56 X : SepProp}
    (h64 : S64 ⊢ memRegion (p + 64#64) 8) (h56 : S56 ⊢ memRegion (p + 56#64) 8) :
    ((p + 104#64) ↦₆₄ ra) ∗ ((p + 96#64) ↦₆₄ v96) ∗ ((p + 88#64) ↦₆₄ v88) ∗ ((p + 80#64) ↦₆₄ v80) ∗
      ((p + 72#64) ↦₆₄ v72) ∗ S64 ∗ S56 ∗ ((p + 48#64) ↦₆₄ v48) ∗
      ((p + 40#64) ↦₆₄ v40) ∗ ((p + 32#64) ↦₆₄ v32) ∗ ((p + 24#64) ↦₆₄ v24) ∗ ((p + 16#64) ↦₆₄ v16) ∗
      ((p + 8#64) ↦₆₄ v8) ∗ (p ↦₆₄ v0) ∗ X ⊢
    memRegion (p + 104#64) 8 ∗ memRegion (p + 96#64) 8 ∗ memRegion (p + 88#64) 8 ∗ memRegion (p + 80#64) 8 ∗
      memRegion (p + 72#64) 8 ∗ memRegion (p + 64#64) 8 ∗ memRegion (p + 56#64) 8 ∗ memRegion (p + 48#64) 8 ∗
      memRegion (p + 40#64) 8 ∗ memRegion (p + 32#64) 8 ∗ memRegion (p + 24#64) 8 ∗ memRegion (p + 16#64) 8 ∗
      memRegion (p + 8#64) 8 ∗ memRegion p 8 ∗ X :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono h64 (sepConj_mono h56
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _))))))))))))))

/-! ## The model's head: the levels and the parameters -/

variable (T : TierI)

/-- The levels, then the parameters (`iotaPartsAt`'s first two steps). -/
noncomputable def headRun (cv : CValH) (cnP rP : Nat) (rl : RecRuleH) : RM (Handle × List Handle) := do
  let l ← @ctorLevelsAtMkF2 RState T.I rl cv.levelParams
  let p ← @iotaParamsAtF2 RState T.I rl rP cnP
  pure (l, p)

theorem headRun_ok {cv : CValH} {cnP rP : Nat} {rl : RecRuleH} {s0 s1 s2 : RState} {lvls : Handle}
    {params : List Handle} (h1 : @ctorLevelsAtMkF2 RState T.I rl cv.levelParams s0 = .ok (lvls, s1))
    (h2 : @iotaParamsAtF2 RState T.I rl rP cnP s1 = .ok (params, s2)) :
    headRun T cv cnP rP rl s0 = .ok ((lvls, params), s2) := by
  unfold headRun
  rw [RM.bind_ok h1, RM.bind_ok h2]; rfl

theorem headRun_inv {cv : CValH} {cnP rP : Nat} {rl : RecRuleH} {s0 s2 : RState} {lvls : Handle}
    {params : List Handle} (h : headRun T cv cnP rP rl s0 = .ok ((lvls, params), s2)) :
    ∃ s1, @ctorLevelsAtMkF2 RState T.I rl cv.levelParams s0 = .ok (lvls, s1) ∧
      @iotaParamsAtF2 RState T.I rl rP cnP s1 = .ok (params, s2) := by
  unfold headRun at h
  cases h1 : @ctorLevelsAtMkF2 RState T.I rl cv.levelParams s0 with
  | error e => rw [RM.bind_err h1] at h; cases h
  | ok p =>
    obtain ⟨l, s1⟩ := p
    rw [RM.bind_ok h1] at h
    cases h2 : @iotaParamsAtF2 RState T.I rl rP cnP s1 with
    | error e => rw [RM.bind_err h2] at h; cases h
    | ok q =>
      obtain ⟨ps, s2'⟩ := q
      rw [RM.bind_ok h2] at h
      change Except.ok ((l, ps), s2') = Except.ok ((lvls, params), s2) at h
      cases h
      exact ⟨s1, rfl, h2⟩

def RecC (r : BitVec 64) (w : List (BitVec 64)) : SepProp :=
  (r ↦₆₄ w.getD 0 0#64) ∗ ((r + 8#64) ↦₆₄ w.getD 1 0#64) ∗ ((r + 16#64) ↦₆₄ w.getD 2 0#64) ∗
    ((r + 24#64) ↦₆₄ w.getD 3 0#64) ∗ ((r + 32#64) ↦₆₄ w.getD 4 0#64) ∗ ((r + 40#64) ↦₆₄ w.getD 5 0#64) ∗
    ((r + 48#64) ↦₆₄ w.getD 6 0#64) ∗ ((r + 56#64) ↦₆₄ w.getD 7 0#64) ∗ ((r + 64#64) ↦₆₄ w.getD 8 0#64)

/-- Nine words are their cells (at `r'`, the same address in another form). -/
theorem words9 {r r' : BitVec 64} {w : List (BitVec 64)} (hr : r = r') (hl : w.length = 9) :
    (r ↦₆₄* w) = RecC r' w := by
  subst hr
  match w, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8], _ =>
    simp only [RecC, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, List.getD_cons_zero,
      List.getD_cons_succ]
    have e : ∀ c d : Nat, r + BitVec.ofNat 64 c + BitVec.ofNat 64 d = r + BitVec.ofNat 64 (c + d) := by
      intro c d; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rw [e 8 8, e 16 8, e 24 8, e 32 8, e 40 8, e 48 8, e 56 8]

/-! ## Access facts of the room -/

theorem rec_wr [XHost] {S rt rl r : BitVec 64} (hra : IbRoomAcc S rt rl) (hr : r = rt)
    (hrl : rt.toNat + 72 ≤ rl.toNat) (c : Nat) (hc : c + 8 ≤ 72) : WrOK (r + BitVec.ofNat 64 c) 8 := by
  subst hr
  refine hra.2.2.2.within ?_
  have := rl.isLt
  rw [show r + BitVec.ofNat 64 c - r = BitVec.ofNat 64 c by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]
  lia

theorem rec_rd [XHost] {S rt rl r : BitVec 64} (hra : IbRoomAcc S rt rl) (hr : r = rt)
    (hrl : rt.toNat + 72 ≤ rl.toNat) (c : Nat) (hc : c + 8 ≤ 72) : RdOK (r + BitVec.ofNat 64 c) 8 :=
  RdOK.of_wr (rec_wr hra hr hrl c hc)

/-- Bytes `[ea, ea + n)` of the room. -/
theorem room_wr [XHost] {S rt rl ea : BitVec 64} {n : Nat} (hra : IbRoomAcc S rt rl)
    (h1 : rt.toNat ≤ ea.toNat) (h2 : ea.toNat + n ≤ rl.toNat) : WrOK ea n := by
  refine hra.2.2.2.within ?_
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia)]
  lia

theorem roomAcc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

theorem wpS_pure_front' [XHost] {φ : Prop} {P : SepProp} {p : Program} {Qp : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (hw : φ → wpS p Qp E s (SepProp.Satisfies P)) :
    wpS p Qp E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨h, hP, hk⟩ := hm
  rw [pure_sepConj] at hP
  exact hw hP.1 m ⟨h, hP.2, hk⟩

/-- A pure fact and a memory are the pure fact's conjunction. -/
theorem sat_pure_intro {φ : Prop} {Q : SepProp} {m : Mem 64} (hφ : φ) (hm : m ⊨ Q) : m ⊨ ⌜φ⌝ ∗ Q :=
  Satisfies.mono (Entails.pure_right hφ (SepProp.entails_refl _)) hm

/-- `xcallKWa hc with y (frame := f)`: a call to an `ibKW` callee (`wpS_callKW`, the image kept). -/
syntax "xcallKWa " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKWa $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callKW _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The cuts -/

variable [XHost] (L : EnvLink T.V)

structure G (T : TierI) where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  w : List (BitVec 64)
  q : BitVec 64

inductive Cut (T : TierI)
  | entry
  | plp (g : G T) (us : List Handle) (A : BitVec 64)
  | lv (g : G T) (lvls : Handle)
  | nbv (g : G T) (lvls : Handle)
  | bv (g : G T) (lvls : Handle) (bvs : List Handle)
  | pcp (g : G T) (lvls : Handle) (pins : List Handle) (i : Nat) (A : BitVec 64)
  | pd (g : G T) (lvls : Handle) (params : List Handle)
  | nlp (g : G T) (lvls : Handle) (params vs : List Handle)
  | dd (g : G T) (lvls : Handle) (params pd fd args : List Handle)
  | none (g : G T)

/-- The constructor's parameters, the recursor's major index and rule prefix, the rule's fields. -/
abbrev aCnP (a : IArgs T PA) : Nat := PA.cnP a.a.cij
abbrev aMI (a : IArgs T PA) : Nat := IR.mI a.a.ci
abbrev aRP (a : IArgs T PA) : Nat := IR.rP a.a.ci
abbrev aNF (a : IArgs T PA) : Nat := a.a.rl.nfields
abbrev aLps (a : IArgs T PA) : List Handle := a.a.cij.cv.levelParams

/-- **The registers and the ghost at every cut but the entry.** -/
def Regs (nd : Nat) (a : IArgs T PA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 ∧
    s.regs.rbx.toBitVec = a.rt ∧ s.regs.r12.toBitVec = a.a.cj ∧ s.regs.r13.toBitVec = a.a.cb ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (iotaPartsAtLL T L nd).args a s0 ∧
      (iotaPartsAtLL T L nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ g.x.env = a.x.env ∧ KAcc T.V a.S a.B g.x ∧
    a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧ a.rt.toNat + 72 ≤ g.q.toNat ∧ g.q.toNat ≤ g.rt.toNat ∧
    IbRoomOK a.rb g.rt a.rl ∧ g.w.length = 9 ∧
    aCnP T a < 2 ^ 32 ∧ aMI T a < 2 ^ 32 ∧ aRP T a < 2 ^ 32 ∧ aNF T a < 2 ^ 32

/-- The frame's words (the slots `+64`, `+56` as the cut has them: `S64`, `S56`), the knot's cells, the room above
`g.rt`, the stack area below, the caller's frame. -/
def FrameB (a : IArgs T PA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (S64 S56 : SepProp) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗ S64 ∗ S56 ∗
    ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ BitVec.ofNat 64 (aNF T a)) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ BitVec.ofNat 64 (aCnP T a)) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (aMI T a)) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 (aRP T a)) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ a.a.rb) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.a.rla) ∗
    (s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The frame with the slots `+64`, `+56` any. -/
def FrameA (a : IArgs T PA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  FrameB T a R ra t s g (memRegion (s.regs.rsp.toBitVec + 64#64) 8) (memRegion (s.regs.rsp.toBitVec + 56#64) 8)

def RoomU (a : IArgs T PA) (g : G T) (C : SepProp) : SepProp :=
  (a.rt ↦₆₄* g.w) ∗ memRegion (a.rt + 72#64) (g.q.toNat - (a.rt + 72#64).toNat) ∗ C

/-- A u32 list at `q` in the room and the pad after it to a word. -/
def LChunk (q : BitVec 64) (hs : List Handle) : SepProp :=
  IbList q (u32s hs) ∗ memRegion (q + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * hs.length) - 4 * hs.length)

/-- A u32 list of `n` cells at `q`, its first `hs` written. -/
def LPart (q : BitVec 64) (n : Nat) (hs : List Handle) : SepProp :=
  IbList q (u32s hs) ∗ memRegion (q + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * n) - 4 * hs.length)

/-- Is the rule nested (its parameters the recorded pins)? -/
def isNested : RecRuleFireH → Bool
  | .nested _ _ => true
  | _ => false

def ParL (g : G T) (params : List Handle) : SepProp :=
  ⌜g.rt.toNat = g.q.toNat + round8 (4 * params.length)⌝ ∗ LChunk g.q params

def qPD (g : G T) (params : List Handle) : BitVec 64 := g.q + BitVec.ofNat 64 (round8 (4 * params.length))

/-- FD's address: after PD's chunk. -/
def qFD (g : G T) (params pd : List Handle) : BitVec 64 := qPD T g params + BitVec.ofNat 64 (round8 (4 * pd.length))

/-- The arguments' cells (`ib_alloc (4 |args|)`, `spine_fill`): after FD's chunk. -/
def qA (g : G T) (params pd fd : List Handle) : BitVec 64 :=
  qFD T g params pd + BitVec.ofNat 64 (round8 (4 * fd.length))

def DdL (g : G T) (params pd fd args : List Handle) : SepProp :=
  ⌜g.rt.toNat = g.q.toNat + round8 (4 * params.length) + round8 (4 * pd.length) + round8 (4 * fd.length) +
      round8 (4 * args.length)⌝ ∗
    LChunk g.q params ∗ LChunk (qPD T g params) pd ∗ LChunk (qFD T g params pd) fd ∗ LChunk (qA T g params pd fd) args

def cuts (nd : Nat) (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_iota_parts_at"
    | .plp .. => "ib_iota_parts_at__plp"
    | .lv .. => "ib_iota_parts_at__lvdone"
    | .nbv .. => "ib_iota_parts_at__nbv"
    | .bv .. => "ib_iota_parts_at__bv"
    | .pcp .. => "ib_iota_parts_at__pcp"
    | .pd .. => "ib_iota_parts_at__parsdone"
    | .nlp .. => "ib_iota_parts_at__nlp"
    | .dd .. => "ib_iota_parts_at__dropdone"
    | .none .. => "ib_iota_parts_at__none"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (iotaPartsAtLL T L nd).args a s ∧ (iotaPartsAtLL T L nd).acc a s
    | .plp g us A => fun s => Regs T L nd a t s g ∧ a.a.rl.fire = .plain ∧
        Leaf.EnvListAt (L.img a.x.env) A (aLps T a) ∧
        s.regs.rbp.toBitVec.toNat = us.length ∧ us.length ≤ (aLps T a).length ∧ g.q = a.rt + 72#64 ∧
        g.rt.toNat = g.q.toNat + round8 (4 * (aLps T a).length) ∧
        (@paramLevels.goF2 RState T.I (aLps T a)) a.σ =
          (@ConLecheX86.F2.Prove.F11.Leaf.ParamLevels.restRun RState T.I ((aLps T a).drop us.length) us) g.σ ∧
        (∀ h ∈ us, LiveL g.σ.store h)
    | .lv g lvls => fun s => Regs T L nd a t s g ∧ s.regs.rax.toBitVec.toNat = lvls ∧ g.q = g.rt ∧
        @ctorLevelsAtMkF2 RState T.I a.a.rl (aLps T a) a.σ = .ok (lvls, g.σ) ∧ LiveLs g.σ.store lvls
    | .nbv g lvls => fun s => Regs T L nd a t s g ∧ isNested a.a.rl.fire = false ∧
        s.regs.rax.toBitVec.toNat = min (aCnP T a) (aRP T a) ∧ g.q = g.rt ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧
        @ctorLevelsAtMkF2 RState T.I a.a.rl (aLps T a) a.σ = .ok (lvls, g.σ) ∧ LiveLs g.σ.store lvls
    | .bv g lvls bvs => fun s => Regs T L nd a t s g ∧ isNested a.a.rl.fire = false ∧
        s.regs.rbp.toBitVec.toNat = bvs.length ∧ bvs.length ≤ min (aCnP T a) (aRP T a) ∧
        g.rt.toNat = g.q.toNat + round8 (4 * min (aCnP T a) (aRP T a)) ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧ g.w.getD 5 0#64 = g.q ∧
        g.w.getD 6 0#64 = BitVec.ofNat 64 (min (aCnP T a) (aRP T a)) ∧
        (∀ v σ', @bvRest RState T.I (aRP T a) (min (aCnP T a) (aRP T a)) bvs.length bvs g.σ = .ok (v, σ') →
          headRun T a.a.cij.cv (aCnP T a) (aRP T a) a.a.rl a.σ = .ok ((lvls, v), σ')) ∧
        LiveLs g.σ.store lvls ∧ (∀ h ∈ bvs, LiveE g.σ.store h)
    | .pcp g lvls pins i A => fun s => Regs T L nd a t s g ∧ (∃ lv, a.a.rl.fire = .nested lv pins) ∧
        EnvU32At (L.img a.x.env) A pins ∧ s.regs.rbp.toBitVec.toNat = i ∧ i ≤ pins.length ∧
        pins.length < 2 ^ 32 ∧ g.rt.toNat = g.q.toNat + round8 (4 * pins.length) ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧ g.w.getD 5 0#64 = g.q ∧
        g.w.getD 6 0#64 = BitVec.ofNat 64 pins.length ∧
        @ctorLevelsAtMkF2 RState T.I a.a.rl (aLps T a) a.σ = .ok (lvls, g.σ) ∧ LiveLs g.σ.store lvls ∧
        (∀ h ∈ pins, LiveE g.σ.store h)
    | .pd g lvls params => fun s => Regs T L nd a t s g ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧ g.w.getD 6 0#64 = BitVec.ofNat 64 params.length ∧
        g.w.getD 5 0#64 = g.q ∧
        headRun T a.a.cij.cv (aCnP T a) (aRP T a) a.a.rl a.σ = .ok ((lvls, params), g.σ) ∧
        LiveLs g.σ.store lvls ∧ (∀ h ∈ params, LiveE g.σ.store h)
    | .nlp g lvls params vs => fun s => Regs T L nd a t s g ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧ g.w.getD 6 0#64 = BitVec.ofNat 64 params.length ∧
        g.w.getD 5 0#64 = g.q ∧
        headRun T a.a.cij.cv (aCnP T a) (aRP T a) a.a.rl a.σ = .ok ((lvls, params), g.σ) ∧
        g.σ.store.viewLs? lvls = some vs ∧ (∀ h ∈ params, LiveE g.σ.store h) ∧
        s.regs.rax.toBitVec.toNat = lvls ∧ s.regs.rdx.toBitVec.toNat = min (aLps T a).length vs.length ∧
        (∃ A, Leaf.EnvListAt (L.img a.x.env) A (aLps T a) ∧ s.regs.rdi.toBitVec = A + 4#64)
    | .dd g lvls params pd fd args => fun s => Regs T L nd a t s g ∧
        g.w.getD 0 0#64 = qFD T g params pd ∧ g.w.getD 1 0#64 = BitVec.ofNat 64 (aNF T a) ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧ g.w.getD 5 0#64 = g.q ∧
        g.w.getD 6 0#64 = BitVec.ofNat 64 params.length ∧ g.w.getD 7 0#64 = qPD T g params ∧
        g.w.getD 8 0#64 = BitVec.ofNat 64 (aCnP T a) ∧
        pd.length = aCnP T a ∧ fd.length = aNF T a ∧ 4 * args.length < 2 ^ 64 ∧
        s.regs.rax.toBitVec.toNat = args.length - aCnP T a ∧
        (aCnP T a ≤ args.length → s.regs.rdx.toBitVec = qA T g params pd fd + BitVec.ofNat 64 (4 * aCnP T a)) ∧
        @iotaPartsAtF2 RState T.I a.a.cij.cv (aCnP T a) (aMI T a) (aRP T a) a.a.rl a.σ =
          .ok ((if params.length = aCnP T a ∧ aRP T a ≤ aMI T a ∧ (args.drop (aCnP T a)).length = aMI T a - aRP T a
            then some (⟨fd, args.drop (aCnP T a), lvls, params⟩, pd) else none), g.σ) ∧
        lvls < 2 ^ 32 ∧ (∀ h ∈ params, h < 2 ^ 32) ∧ (∀ h ∈ pd, LiveE g.σ.store h) ∧
        (∀ h ∈ fd, LiveE g.σ.store h) ∧ (∀ h ∈ args, h < 2 ^ 32)
    | .none g => fun s => Regs T L nd a t s g ∧
        @iotaPartsAtF2 RState T.I a.a.cij.cv (aCnP T a) (aMI T a) (aRP T a) a.a.rl a.σ = .ok (none, g.σ)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((iotaPartsAtLL T L nd).pre a t.noMem ∗ R))
    | .plp g us A => fun s => SepProp.Satisfies (RoomU T a g (LPart g.q (aLps T a).length us) ∗
        FrameB T a R ra t s g ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ A)
          ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ g.q))
    | .lv g _ | .nbv g _ => fun s => SepProp.Satisfies (RoomU T a g emp ∗ FrameA T a R ra t s g)
    | .bv g _ bvs => fun s => SepProp.Satisfies (RoomU T a g (LPart g.q (min (aCnP T a) (aRP T a)) bvs) ∗
        FrameA T a R ra t s g)
    | .pcp g _ pins i A => fun s => SepProp.Satisfies (RoomU T a g (LPart g.q pins.length (pins.take i)) ∗
        FrameB T a R ra t s g ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ A) (memRegion (s.regs.rsp.toBitVec + 56#64) 8))
    | .pd g _ params | .nlp g _ params _ => fun s => SepProp.Satisfies (RoomU T a g (ParL T g params) ∗
        FrameA T a R ra t s g)
    | .dd g _ params pd fd args => fun s => SepProp.Satisfies (RoomU T a g (DdL T g params pd fd args) ∗
        FrameA T a R ra t s g)
    | .none g => fun s => SepProp.Satisfies (memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ FrameA T a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 36
    | .plp _ us _ => fun _ => 2 ^ 35 + 6 + ((aLps T a).length - us.length)
    | .lv .. => fun _ => 2 ^ 34 + 5
    | .nbv .. => fun _ => 2 ^ 34 + 4
    | .bv _ _ bvs => fun _ => 4 + (min (aCnP T a) (aRP T a) - bvs.length)
    | .pcp _ _ pins i _ => fun _ => 4 + (pins.length - i)
    | .pd .. => fun _ => 3
    | .nlp .. => fun _ => 2
    | .dd .. => fun _ => 1
    | .none _ => fun _ => 0

end ConLecheX86.F2.Prove.F11.Iota.PA
