import ConLecheX86.F2.Prove.Head.WmHeadLoop
import ConLecheX86.F2.Prove.Walk.LiftModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.WmHead

/-- The array's end is the place of no argument, and of none else. -/
theorem argAt_end (b : BitVec 64) {c : Nat} (hc : c ≤ 8) : argAt b c = b + 80#64 ↔ c = 0 := by
  unfold argAt
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp h)
    simp only [BitVec.toNat_ofNat] at h1
    omega
  · rintro rfl; rfl

/-- The next place up. -/
theorem argAt_succ (b : BitVec 64) {c : Nat} (hc : c < 8) : argAt b (c + 1) + 4#64 = argAt b c := by
  rw [← argAt_pred b hc]; exact BitVec.sub_add_cancel _ _

/-- A unit that holds a handle, read into a register. -/
theorem unit_handle {w : BitVec 32} {a : Nat} (h : w = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) : (BitVec.setWidth 64 w).toNat = a := by
  rw [h, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- `cmpb $6` of the tag's byte. -/
theorem lam_of_byte {us : List (BitVec 32)} {h : Nat} {v : NodeE} (htag : ConLecheX86.Prove.Store.fld (hdrAt us h) 0 8 = tagOf (.e v))
    (hb : BitVec.setWidth 8 (us.getD h 0#32) = 6#8) : ∃ ty b, v = .lam ty b := by
  have h6 : tagOf (.e v) = 6 := by rw [← htag, ← F2.Prove.F5.Spine.tag_byte, hb]; rfl
  cases v <;> simp [tagOf] at h6 ⊢

theorem not_lam_of_byte {us : List (BitVec 32)} {h : Nat} {v : NodeE} (htag : ConLecheX86.Prove.Store.fld (hdrAt us h) 0 8 = tagOf (.e v))
    (hb : (BitVec.setWidth 8 (us.getD h 0#32) == 6#8) = false) : ∀ ty b, v ≠ .lam ty b := by
  rintro ty b rfl
  have h6 : BitVec.setWidth 8 (us.getD h 0#32) = 6#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [F2.Prove.F5.Spine.tag_byte, htag]; rfl
  rw [h6] at hb
  exact absurd hb (by decide)

section

variable [XHost] {W : KView} (K : EnvV → Nat → Bool → KnotH) (num : EnvV → Handle → Nat)

set_option maxHeartbeats 1600000 in
/-- **`wm_head__take`.** -/
theorem r_take {k : Nat} (hk : XInfixAt code k) (n : Nat) (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData)
    (b : BitVec 64) (g : HG W) (Q : Handle) (ts vs : List Handle) (j : Nat) (w₀ : Handle) (bs : List Handle) (i : Nat) (w : Handle) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.take g Q ts vs j w₀ bs i w) := by
  xenter hk
  obtain ⟨hC, hO, hj, hw8, hA, hi, htk, hr13, hrsi, hcore⟩ := hpre
  have hok := hC.rep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hO.liveE
  have hb15 : s.regs.r15.toBitVec = y.B := by rw [hC.r15]; exact hC.ent.h15
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := hb15 ▸ (hC.ent.acc.of_geom hC.geom).1.2.1
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hok hv
  have hb : s.regs.r12.toBitVec.toNat + 2 < g.x.img.us.length := by rw [hO.r12]; omega
  have h8 := hA.le8
  simp only [HMem, KCells, StoreCells2, Loc]
  rw [← hb15]
  have hbn : s.regs.rbp.toBitVec + 80#64 = b + 80#64 := by rw [hC.rbp]
  have hend : s.regs.rsi.toBitVec = s.regs.rbp.toBitVec + 80#64 ↔ i = bs.length := by
    rw [hrsi, hbn, argAt_end b (by omega)]; omega
  have hne : (s.regs.rsi.toBitVec == s.regs.rbp.toBitVec + 80#64) = false → i < bs.length := fun h => by
    have : i ≠ bs.length := fun e => by rw [hend.mpr e] at h; simp at h
    omega
  have htk' : Taken g.σ.store bs.length w₀ i w := htk
  xrun hk
  ·
    rename_i h
    xcut (.put g Q ts vs j w₀ bs i w)
    · exact ⟨hC.same rfl rfl hC.df rfl rfl, hO.words g.L48 g.w8 g.w88 rfl rfl, hj, hw8, hA, hi, htk'.all (hend.mp h), hr13, hrsi, hcore⟩
    · simp only [HMem, KCells, StoreCells2, Loc]
      rw [← hb15]
      xsep hm
    · show 100 + 32 * j + 1 < 100 + 32 * j + 10 + (bs.length - i)
      omega
  ·
    rename_i h h6
    xcut (.put g Q ts vs j w₀ bs i w)
    · exact ⟨hC.same rfl rfl hC.df rfl rfl, hO.words g.L48 g.w8 g.w88 rfl rfl, hj, hw8, hA, hi,
        htk'.stop hv (not_lam_of_byte htag (by rw [← hO.r12]; exact h6)), hr13, hrsi, hcore⟩
    · simp only [HMem, KCells, StoreCells2, Loc]
      rw [← hb15]
      xsep hm
    · show 100 + 32 * j + 1 < 100 + 32 * j + 10 + (bs.length - i)
      omega
  ·
    rename_i h h6
    have hlt := hne h
    obtain ⟨ty, bd, rfl⟩ := lam_of_byte htag (by rw [← hO.r12]; exact h6)
    obtain ⟨vb, hvb⟩ := ConLecheX86.Prove.Walk.view_of_isSome (ConLecheX86.F2.Prove.Walk.kids_lam hok.wf hv).2
    have hlb : LiveE g.σ.store bd := by show (g.σ.store.viewE? bd).isSome = true; rw [hvb]; rfl
    have hbl : bd < 2 ^ 32 := (F2.Prove.F5.Spine.live_facts hok hvb).2.2.2.2
    have hw2 : g.x.img.us.getD (s.regs.r12.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 bd := by rw [hO.r12]; exact hfl1.2
    xcut (.take g Q ts vs j w₀ bs (i + 1) bd)
    · refine ⟨hC.same rfl rfl hC.df rfl rfl, { hO with r12 := ?_, liveE := hlb }, hj, hw8, hA, hlt, htk'.lam hlt hv, hr13, ?_, hcore⟩
      · show (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.r12.toBitVec.toNat + 2) 0#32)).toNat = bd
        exact unit_handle hw2 hbl
      · show s.regs.rsi.toBitVec + 4#64 = _
        rw [hrsi, show bs.length - i = bs.length - (i + 1) + 1 by omega, argAt_succ b (by omega)]
    · simp only [HMem, KCells, StoreCells2, Loc]
      rw [← hb15]
      xsep hm
    · show 100 + 32 * j + 10 + (bs.length - (i + 1)) < 100 + 32 * j + 10 + (bs.length - i)
      omega

end

end ConLecheX86.F2.Prove.Head.WmHead
