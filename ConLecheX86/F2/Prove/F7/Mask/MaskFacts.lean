import ConLecheX86.F2.Prove.F7.Mask.MaskCuts
import ConLecheX86.F2.Prove.Head.ProjModel
import ConLecheX86.F2.Prove.Kept.NresBit
import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.MaskTop
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.Mask (YBelow walkM walkC walkNeed WA RowOK maskC WAt wpS_callW MaskMeets AreaSt)

theorem zx {r : BitVec 64} {v : Nat} (h : r.toNat = v) (hv : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h]; lia

theorem place_add (S c : BitVec 64) (n : Nat) : S + BitVec.ofNat 64 n * 8#64 + c = S + c + BitVec.ofNat 64 (8 * n) := by
  have e : BitVec.ofNat 64 n * 8#64 = BitVec.ofNat 64 (8 * n) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  rw [e]
  ac_rfl

theorem entry_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r14 = s.regs.r14 := rfl

theorem entry_r15 (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r15 = s.regs.r15 := rfl

theorem sep_move (K p q r F : SepProp) : ((K ∗ (p ∗ (q ∗ r))) ∗ F) = (p ∗ (((q ∗ r) ∗ K) ∗ F)) := by ac_rfl

/-- The number of the open arguments in a word of the table. -/
theorem five_bits (w : BitVec 64) : (BitVec.setWidth 32 (w >>> 32) >>> 27).toNat = w.toNat / 2 ^ 59 := by
  have := w.isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  lia

variable [XHost] {W : KView} (hs : W.Stk)

/-- A weaker memory before the code. -/
theorem wk_mem {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) := fun m hm => h m (Satisfies.mono he hm)

/-- The frame given back. -/
theorem frame_back {x : KArgs (KView.withEnv W) Handle} {R : SepProp} {ra : Int64} {t : MachineData} {g : G (KView.withEnv W)} {b : BitVec 64} {mm : DataMem}
    (hlo : x.lo.toNat ≤ b.toNat) (hb : b.toNat + 40 < 2 ^ 64) (hm : mm ⊨ MemF x R ra t g emp b) :
    mm ⊨ memRegion (b + 40#64) 8 ∗ ((KCells (KView.withEnv W) x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ emp ∗ memRegion x.lo ((b + 40#64).toNat - x.lo.toNat)) ∗ R) := by
  have e : (b + 40#64).toNat = b.toNat + 40 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [frame40 (lo := x.lo) (r := b + 40#64) (by lia), show b + 40#64 - 8#64 = b + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b + 40#64 - 16#64 = b + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 40#64 - 24#64 = b + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b + 40#64 - 32#64 = b + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b + 40#64 - 40#64 = b by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) ?_
  xent

/-- The explicit stack's facts. -/
theorem stk_facts {nk M : Nat} {x : KArgs (KView.withEnv W) Handle} {t : MachineData} (hS : Stat nk M x t) :
    (areaAt hs x).toNat ≤ (hs.stk x.x).lim.toNat ∧ (hs.stk x.x).lim.toNat + 65536 ≤ 2 ^ 64 ∧ x.σ.hm.room = (hs.stk x.x).lim.toNat - (areaAt hs x).toNat := by
  obtain ⟨h1, -, -, -, h5⟩ := hs.acc hS.acc.2.2.2.2
  exact ⟨h1, Nat.le_trans (Nat.add_le_add_left (by decide) _) h5, hs.krep_room hS.rep⟩

/-- The range test of the term. -/
theorem range_test {nk M : Nat} {x : KArgs (KView.withEnv W) Handle} {t : MachineData} (hS : Stat nk M x t) {r : BitVec 64} (hr : r.toNat = x.a) {c : Bool}
    (h : (BitVec.setWidth 16 (x.x.img.us.getD r.toNat 0#32 >>> 16) == 0#16) = c) : c = true ↔ x.σ.store.lbr x.a = 0 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hS.live
  have e := ConLecheX86.F2.Prove.Head.Pj.rng16 hS.rep.1 hv
  rw [← h, beq_iff_eq, hr, ← e]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

/-- The area's words are a part of the explicit stack again. -/
theorem mem_close {x : KArgs (KView.withEnv W) Handle} {R : SepProp} {ra : Int64} {b : BitVec 64} {ws : List (BitVec 64)} {mm : DataMem} (hr : Room hs x) (hl : ws.length = 2048)
    (h : mm ⊨ MemY hs x R ra ws b) : mm ⊨ Mem0 x R ra b := by
  refine Satisfies.mono ?_ h
  have h1 : (areaAt hs x ↦₆₄* ws) ⊢ memRegion (hs.stk x.x).top 16384 := by
    have := ConLecheX86.F2.Prove.F7.ProjField.words_region (areaAt hs x) ws
    rwa [hl] at this
  unfold MemY Mem0
  rw [hs.kcells_open (n := 16384) hr]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h1)))))) ?_
  show _ ⊢ _
  xent

/-- The return with nothing changed. -/
theorem ret0 {nk M : Nat} {x : KArgs (KView.withEnv W) Handle} {R : SepProp} {ra : Int64} {t s st : MachineData} (hS : Stat nk M x t) (hp : Pre0 M x t s) {y : Nat}
    (hM : projMaskHF2 x.fe x.a M x.σ = .ok (y, x.σ)) (hy : y < 2 ^ 32) (hb : YBelow y M) (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hrax : st.regs.rax.toBitVec.toNat = y)
    (hm : st.dmem ⊨ Mem0 x R ra s.regs.rsp.toBitVec) : (maskC (KView.withEnv W) nk M).Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨hsp, -⟩ := hp
  refine rmC.out_ret (KView.withEnv W) y x.σ x.x x.φ (by rw [hrsp, hsp]) hdf hsaved hkept
    ⟨hM, ⟨hrax, hy, hb⟩, hS.rep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _⟩ ?_
  rw [← hsp]
  have h2 := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion s.regs.rsp.toBitVec ra.toBitVec)) hm
  simp only [emp_sepConj]
  exact h2

/-- The arena's bounds at the term. -/
theorem arena_at {nk M : Nat} {x : KArgs (KView.withEnv W) Handle} {t : MachineData} (hS : Stat nk M x t) {s : MachineData} (h15 : s.regs.r15.toBitVec = x.B) {r : BitVec 64} (hr : r.toNat = x.a) :
    RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) ∧ r.toNat < x.x.img.us.length ∧ x.x.img.us.length ≤ 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hS.live
  have hok := hS.rep.1
  have hsp := viewE_span hok hv
  simp only [Handle] at hsp
  refine ⟨by rw [h15]; exact hS.acc.1.2.1, by rw [hr]; lia, by rw [hok.arena.len]; exact hok.wf2.cap_le⟩

/-- The words that the walk is called with. -/
theorem area_start {b : BitVec 64} {ws : List (BitVec 64)} {M : Nat} (hl : ws.length = 2048) (hM : M ≤ 16) :
    AreaSt b ((((ws.set 0 40#64).set 4 (b + 16128#64)).set 1 0#64 |>.set 2 1024#64).set 3 0#64) M ⟨0, [], maskSteps, false⟩ maskLevels := by
  have hg : ∀ (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64), l.length = 2048 → i < 2048 → (l.set i v).getD j 0#64 = if i = j then v else l.getD j 0#64 := by
    intro l i j v hl hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (by lia)]; rfl
    · rw [ite_eq_right h, ite_eq_right h]
  refine ⟨by simp only [List.length_set]; exact hl, ⟨?_, by unfold maskEnvCap; exact Nat.zero_le _⟩, ⟨?_, ⟨List.nodup_nil, Nat.zero_le _, fun j h => absurd h List.not_mem_nil⟩, hM⟩, ⟨?_, Nat.le_refl _⟩,
    ⟨?_, rfl⟩, ?_, Nat.le_refl _⟩ <;>
  · repeat rw [hg _ _ _ _ (by first | exact hl | (simp only [List.length_set]; exact hl)) (by decide)]
    simp only [Nat.reduceEqDiff, reduceIte]
    try rfl

/-- The memory where the raised top's word stands apart, the area a region. -/
theorem raised_cells {x : KArgs (KView.withEnv W) Handle} (g : G (KView.withEnv W)) (hl : g.ws.length = 2048) (hst : hs.stk g.xi = { hs.stk x.x with top := areaAt hs x + 16384#64 }) (hr : Room hs x) :
    (KCells (KView.withEnv W) x.S x.B g.xi ∗ (areaAt hs x ↦₆₄* g.ws)) ⊢
      (hs.kRest x.S x.B g.xi ∗ ((x.S + 680#64) ↦₆₄ (areaAt hs x + 16384#64)) ∗ ((x.S + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
        memRegion (areaAt hs x) ((hs.stk x.x).lim.toNat - (areaAt hs x).toNat)) := by
  have h1 := ConLecheX86.F2.Prove.F7.ProjField.words_region (areaAt hs x) g.ws
  rw [hl] at h1
  have h2 := XStk.region_raise (k := hs.stk x.x) (n := 16384) hr
  dsimp only [XStk.raise] at h2
  rw [hs.kcells_eq, hst, h2]
  simp only [XStk.cells]
  refine entails_trans (sepConj_mono_right h1) ?_
  xent

end ConLecheX86.F2.Prove.F7.MaskTop
