import ConLecheX86.F2.Prove.Head.WmHeadC
import ConLecheX86.F2.Prove.Head.WmHeadSpine
import ConLecheX86.F2.Prove.F7.PrepareMajor

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.WmHead

/-! ## The frame's eight units -/

/-- A unit of an array, with those before and behind it. -/
theorem units_cell (p : BitVec 64) (l : List (BitVec 32)) {k : Nat} (hk : k < l.length) :
    X86WP.Heap.pointsToWords32 p l = X86WP.Heap.pointsToWords32 p (l.take k) ∗ ((p + BitVec.ofNat 64 (4 * k)) ↦₃₂ l.getD k 0#32) ∗
      X86WP.Heap.pointsToWords32 (p + BitVec.ofNat 64 (4 * k) + 4#64) (l.drop (k + 1)) := by
  induction l generalizing p k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons v l ih =>
    cases k with
    | zero => simp [X86WP.Heap.pointsToWords32_nil, X86WP.Heap.pointsToWords32_cons, emp_sepConj]
    | succ k =>
      rw [X86WP.Heap.pointsToWords32_cons, ih (p + 4#64) (Nat.lt_of_succ_lt_succ hk), List.take_succ_cons, X86WP.Heap.pointsToWords32_cons, List.drop_succ_cons, sepConj_assoc,
        show p + 4#64 + BitVec.ofNat 64 (4 * k) = p + BitVec.ofNat 64 (4 * (k + 1)) by
          rw [Nat.mul_add, Nat.add_comm (4 * k), BitVec.ofNat_add, BitVec.add_assoc]]
      rfl

/-- The unit written. -/
theorem units_set (p : BitVec 64) (l : List (BitVec 32)) {k : Nat} (hk : k < l.length) (v : BitVec 32) :
    X86WP.Heap.pointsToWords32 p (l.set k v) = X86WP.Heap.pointsToWords32 p (l.take k) ∗ ((p + BitVec.ofNat 64 (4 * k)) ↦₃₂ v) ∗
      X86WP.Heap.pointsToWords32 (p + BitVec.ofNat 64 (4 * k) + 4#64) (l.drop (k + 1)) := by
  have hk' : k < (l.set k v).length := by rw [List.length_set]; exact hk
  rw [units_cell p _ hk', List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _), List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some]

/-- The place before the first argument's. -/
theorem argAt_pred (b : BitVec 64) {c : Nat} (hc : c < 8) : argAt b c - 4#64 = argAt b (c + 1) := by
  unfold argAt
  rw [show 80 - 4 * c = 80 - 4 * (c + 1) + 4 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

/-- It is a unit of the array. -/
theorem argAt_unit (b : BitVec 64) {c : Nat} (hc : c < 8) : b + 48#64 + BitVec.ofNat 64 (4 * (7 - c)) = argAt b (c + 1) := by
  unfold argAt
  rw [show 80 - 4 * (c + 1) = 48 + 4 * (7 - c) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]

/-- The spine's units around the place before the first argument's. -/
theorem slots_cell (b : BitVec 64) {l : List (BitVec 32)} (hl : l.length = 8) {c : Nat} (hc : c < 8) :
    X86WP.Heap.pointsToWords32 (b + 48#64) l = X86WP.Heap.pointsToWords32 (b + 48#64) (l.take (7 - c)) ∗ ((argAt b c - 4#64) ↦₃₂ l.getD (7 - c) 0#32) ∗
      X86WP.Heap.pointsToWords32 (argAt b c) (l.drop (7 - c + 1)) := by
  rw [units_cell (b + 48#64) l (k := 7 - c) (by omega), argAt_unit b hc, ← argAt_pred b hc, BitVec.sub_add_cancel]

theorem slots_set (b : BitVec 64) {l : List (BitVec 32)} (hl : l.length = 8) {c : Nat} (hc : c < 8) (v : BitVec 32) :
    X86WP.Heap.pointsToWords32 (b + 48#64) (l.set (7 - c) v) = X86WP.Heap.pointsToWords32 (b + 48#64) (l.take (7 - c)) ∗ ((argAt b c - 4#64) ↦₃₂ v) ∗
      X86WP.Heap.pointsToWords32 (argAt b c) (l.drop (7 - c + 1)) := by
  rw [units_set (b + 48#64) l (k := 7 - c) (by omega), argAt_unit b hc, ← argAt_pred b hc, BitVec.sub_add_cancel]

/-- An argument goes before those that stand there. -/
theorem args_push {l : List (BitVec 32)} {as : List Handle} (hl : l.length = 8) (h : l.drop (8 - as.length) = as.map (BitVec.ofNat 32)) (hc : as.length < 8) (a : Handle) :
    (l.set (7 - as.length) (BitVec.ofNat 32 a)).drop (8 - (a :: as).length) = (a :: as).map (BitVec.ofNat 32) := by
  have hk : 7 - as.length < (l.set (7 - as.length) (BitVec.ofNat 32 a)).length := by rw [List.length_set]; omega
  rw [List.length_cons, show 8 - (as.length + 1) = 7 - as.length by omega, List.drop_eq_getElem_cons hk, List.getElem_set_self,
    List.drop_set_of_lt (Nat.lt_succ_self _), show (7 - as.length).succ = 8 - as.length by omega, h, List.map_cons]

/-- `movzbl 1(..)`, `andl $1`: the header's bit for a variable, as a number. -/
theorem fv_byte (w : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 8)) &&& 1#32)).toNat = if w.toNat.testBit 8 then 1 else 0 := by
  have hw := w.isLt
  have e : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 8)) &&& 1#32)).toNat = w.toNat / 2 ^ 8 % 2 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  rw [e, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : w.toNat / 2 ^ 8 % 2 = 1
  · rw [h]; rfl
  · rw [show w.toNat / 2 ^ 8 % 2 = 0 by omega]; rfl

section

variable [XHost] {W : KView}

/-- What every cut keeps, at registers that a region did not touch. -/
theorem Core.same {n : Nat} {y : KArgs (KView.withEnv W) HA} {t : MachineData} {b : BitVec 64} {g : HG W} {s q : MachineData} (h : Core n y t b g s)
    (h1 : q.regs.rsp = s.regs.rsp) (h2 : q.regs.rbp = s.regs.rbp) (h3 : q.df = false) (h4 : q.regs.r14 = s.regs.r14) (h5 : q.regs.r15 = s.regs.r15) : Core n y t b g q :=
  { h with rsp := by rw [h1]; exact h.rsp, rbp := by rw [h2]; exact h.rbp, df := h3, r14 := by rw [h4]; exact h.r14, r15 := by rw [h5]; exact h.r15 }

/-- The frame's own words changed. -/
theorem Core.words {n : Nat} {y : KArgs (KView.withEnv W) HA} {t : MachineData} {b : BitVec 64} {g : HG W} {s : MachineData} (h : Core n y t b g s) {l : List (BitVec 32)}
    (hl : l.length = 8) (w8 w80 w88 : BitVec 64) : Core n y t b { g with L48 := l, w8 := w8, w80 := w80, w88 := w88 } s :=
  { h with l48 := hl }

/-- The binders do not see the spine's units nor the count of the steps. -/
theorem Open.words {y : KArgs (KView.withEnv W) HA} {g : HG W} {Q E : Handle} {ts vs : List Handle} {s q : MachineData} (h : Open y g Q ts vs E s) (l : List (BitVec 32))
    (w8 w88 : BitVec 64) (h1 : q.regs.rbx = s.regs.rbx) (h2 : q.regs.r12 = s.regs.r12) : Open y { g with L48 := l, w8 := w8, w88 := w88 } Q ts vs E q where
  binds := { h.binds with }
  pos := h.pos
  w80 := h.w80
  rbx := by rw [h1]; exact h.rbx
  r12 := by rw [h2]; exact h.r12
  liveE := h.liveE

variable (K : EnvV → Nat → Bool → KnotH) (num : EnvV → Handle → Nat)

omit [XHost] in
theorem get_bind {β : Type} (f : RState → RM β) (σ : RState) : ((get : RM RState) >>= f) σ = f σ σ := rfl

omit [XHost] in
theorem rm_bind {α β : Type} {c : RM α} {f : α → RM β} {a : α} {σ σ' : RState} (h : c σ = .ok (a, σ')) : (c >>= f) σ = f a σ' := by
  show (c σ) >>= _ = _
  rw [h]; rfl

/-- Without a piece the steps are over: `E` is the last term. -/
theorem steps_over {n : Nat} {y : KArgs (KView.withEnv W) HA} {Q E : Handle} {ts vs : List Handle} {j : Nat} {σ : RState} (h0 : σ.store.lbr E = 0)
    (h : headPiece y.fe (num y.fe) σ.store E = none) : stepsM K num n y Q ts vs (j + 1) E σ = headEndHF2 y.a.d Q ts vs (some E) σ := by
  have h1 : headLoopHF2 y.fe (num y.fe) (K y.fe n y.e) (y.a.d + vs.length) (j + 1) E σ = .ok (some E, σ) := by
    rw [headLoopHF2]
    show (if σ.store.lbr E ≠ 0 then _ else _ : RM _) σ = _
    rw [ite_eq_right (fun hne => hne h0)]
    rw [get_bind, h]; rfl
  unfold stepsM
  exact rm_bind h1

/-- The frame may be written. -/
theorem Core.wr {n : Nat} {y : KArgs (KView.withEnv W) HA} {t : MachineData} {b : BitVec 64} {g : HG W} {s : MachineData} (h : Core n y t b g s) : WrOK b 136 := by
  have h1 := h.ent.area
  have h2 := h.ent.need
  unfold hNeed at h2
  rw [h.fr]
  exact h1.2.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)

set_option maxHeartbeats 1600000 in
/-- **`wm_head__arg`.** -/
theorem r_arg {k : Nat} (hk : XInfixAt code k) (n : Nat) (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64)
    (g : HG W) (Q E : Handle) (ts vs : List Handle) (j : Nat) (e : Handle) (as : List Handle) (mv : Nat) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.arg g Q E ts vs j e as mv) := by
  xenter hk
  obtain ⟨hC, hO, hj, hw8, hA, hle, hlE, hle0, hcnt, hsp, hax, hcx, hr8, hr13, hcore⟩ := hpre
  have hok := hC.rep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hle
  have hb15 : s.regs.r15.toBitVec = y.B := by rw [hC.r15]; exact hC.ent.h15
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := hb15 ▸ (hC.ent.acc.of_geom hC.geom).1.2.1
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hok hv
  have hb : s.regs.rax.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have h8 := hA.le8
  have hult : s.regs.rcx.toBitVec.ult 8#64 = decide (as.length < 8) := by simp only [BitVec.ult, hcx, BitVec.toNat_ofNat]
  simp only [HMem, KCells, StoreCells2, Loc]
  rw [← hb15]
  by_cases hc : as.length < 8
  · have hw13 : WrOK (s.regs.r13.toBitVec - 4#64) 4 := by
      rw [hr13, argAt_pred b hc]; unfold argAt; exact hC.wr.sub _ 4 (by omega)
    rw [slots_cell b hC.l48 hc, ← hr13]
    xrun hk
    ·
      rename_i h5
      have hn := F2.Prove.F5.Spine.not_app_of_tag htag (by rw [← hax]; exact h5)
      xcut (.head g Q E ts vs j e as mv)
      · exact ⟨hC.same rfl rfl hC.df rfl rfl, hO.words g.L48 g.w8 g.w88 rfl rfl, hj, hw8, hA, hle, hlE, hcnt, spine_end hsp hv hn, hax, hcx, hr8, hr13, hcore⟩
      · simp only [HMem, KCells, StoreCells2, Loc]
        rw [← hb15, slots_cell b hC.l48 hc, ← hr13]
        xsep hm
      · show 100 + 32 * j + 20 < 100 + 32 * j + 31 - as.length
        omega
    ·
      rename_i h
      rw [hult, decide_eq_true hc] at h
      exact absurd h (by decide)
    ·
      rename_i h5 _ _
      obtain ⟨f, a, rfl⟩ := F2.Prove.F5.Spine.app_of_tag htag (by rw [← hax]; exact h5)
      obtain ⟨hflt, halt, hlf, hla⟩ := F2.Prove.F5.Spine.app_kids hok.wf hv
      obtain ⟨hu1, hu2⟩ := hfl1
      obtain ⟨hf0, ha0⟩ := app_range hok.wf hv hle0
      have hw1 : g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by rw [hax]; exact hu1
      have hw2 : g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hax]; exact hu2
      have hbit := (fv_byte (g.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32)).trans
        (show _ = if g.σ.store.hasFV e then 1 else 0 by rw [hax, ← ConLecheX86.F2.Prove.F7.DefeqCtorT.hasFV_bit hok.arena hv])
      have hl48 : (g.L48.set (7 - as.length) (BitVec.ofNat 32 a)).length = 8 := by rw [List.length_set]; exact hC.l48
      xcut (.arg { g with L48 := g.L48.set (7 - as.length) (BitVec.ofNat 32 a) } Q E ts vs j f (a :: as) (if g.σ.store.hasFV e then mv + 1 else mv))
      · refine ⟨(hC.words hl48 g.w8 g.w80 g.w88).same rfl rfl hC.df rfl rfl, hO.words _ g.w8 g.w88 rfl rfl, hj, hw8,
          ⟨by rw [List.length_cons]; omega, args_push hC.l48 hA.aw hc a, ?_, ?_⟩, hlf, hlE, hf0, spine_count hcnt, spine_arg hsp hv hc, ?_, ?_, ?_, ?_, hcore⟩
        · exact fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hla) (hA.live x)
        · exact fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ ha0) (hA.rng x)
        · show (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f
          rw [hw1, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        · show (s.regs.rcx.toBitVec + 1#64).toNat = _
          rw [BitVec.toNat_add, hcx, List.length_cons]; simp only [BitVec.toNat_ofNat]; omega
        · show (_ + s.regs.r8.toBitVec).toNat = _
          rw [BitVec.toNat_add, hbit, hr8]
          cases g.σ.store.hasFV e
          · show (0 + mv) % 2 ^ 64 = mv
            omega
          · show (1 + mv) % 2 ^ 64 = mv + 1
            omega
        · show s.regs.r13.toBitVec - 4#64 = _
          rw [hr13, argAt_pred b hc, List.length_cons]
      · simp only [HMem, KCells, StoreCells2, Loc]
        rw [← hb15, slots_set b hC.l48 hc, ← hr13]
        rw [hw2] at hm
        xsep hm
      · show 100 + 32 * j + 31 - (a :: as).length < 100 + 32 * j + 31 - as.length
        rw [List.length_cons]; omega
  ·
    have hc8 : as.length = 8 := by omega
    xstep 3
    ·
      rename_i h5
      have hn := F2.Prove.F5.Spine.not_app_of_tag htag (by rw [← hax]; exact h5)
      xcut (.head g Q E ts vs j e as mv)
      · exact ⟨hC.same rfl rfl hC.df rfl rfl, hO.words g.L48 g.w8 g.w88 rfl rfl, hj, hw8, hA, hle, hlE, hcnt, spine_end hsp hv hn, hax, hcx, hr8, hr13, hcore⟩
      · simp only [HMem, KCells, StoreCells2, Loc]
        rw [← hb15]
        xsep hm
      · show 100 + 32 * j + 20 < 100 + 32 * j + 31 - as.length
        omega
    · xstep 2
      ·
        rename_i h5 _
        obtain ⟨f, a, rfl⟩ := F2.Prove.F5.Spine.app_of_tag htag (by rw [← hax]; exact h5)
        xcut (.close g Q E ts vs)
        · exact ⟨hC.same rfl rfl hC.df rfl rfl, hO.words g.L48 g.w8 g.w88 rfl rfl,
            hcore.trans (under_congr (steps_over K num hlE (piece_none (spine_full hsp hv hc8))))⟩
        · simp only [HMem, KCells, StoreCells2, Loc]
          rw [← hb15]
          xsep hm
        · show 50 < 100 + 32 * j + 31 - as.length
          omega
      · rename_i h
        rw [hult, decide_eq_false hc] at h
        exact absurd h (by decide)

end

end ConLecheX86.F2.Prove.Head.WmHead
