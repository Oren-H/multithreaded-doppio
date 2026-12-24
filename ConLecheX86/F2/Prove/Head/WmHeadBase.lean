import ConLecheX86.F2.Prove.Head.WmHeadC
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.RangeCK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.Infer.BindLoop
import ConLecheX86.F2.Prove.F7.Infer.ClosedVals
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH RangeA)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind (FvN FvOK)

namespace ConLecheX86.F2.Prove.Head.WmHead

section

variable [XHost] {W : KView} {n : Nat} {y : KArgs (KView.withEnv W) HA} {t : MachineData} {b : BitVec 64} {g g' : HG W} {s s' : MachineData}

/-- What a region takes from `Core`. -/
structure Facts (n : Nat) (y : KArgs (KView.withEnv W) HA) (t : MachineData) (b : BitVec 64) (g : HG W) (s : MachineData) : Prop where
  h15 : s.regs.r15.toBitVec = y.B
  h14 : s.regs.r14.toBitVec = y.S
  acc : KAcc (KView.withEnv W) y.S y.B g.x
  al : s.regs.rsp.toBitVec.toNat % 16 = 0
  top : b.toNat + 136 = t.regs.rsp.toBitVec.toNat
  low : y.lo.toNat + 130936 ≤ s.regs.rsp.toBitVec.toNat
  area : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
  fr : WrOK b 136
  bw : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length)
  rank : g.φ ≤ n
  ftop : g.φ ≤ fuelTop

theorem Core.facts (h : Core n y t b g s) : Facts n y t b g s := by
  have hsp := h.rsp
  have hfr := h.fr
  have hn : hNeed = 131072 := rfl
  have hneed := h.ent.need
  have hal := h.ent.al
  have hT := t.regs.rsp.toBitVec.isLt
  have hb : b.toNat + 136 = t.regs.rsp.toBitVec.toNat := by
    rw [hfr]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hacc := h.ent.acc.of_geom h.geom
  have h15 : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.ent.h15
  refine ⟨h15, by rw [h.r14]; exact h.ent.h14, hacc, by rw [hsp]; lia, hb, by rw [hsp]; lia, ?_, ?_, by rw [h15]; exact hacc.1.2.1, Nat.le_trans h.fuel h.ent.rank, Nat.le_trans h.fuel h.ent.top⟩
  · have h1 := h.ent.area.below (n := 144) (by lia)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp, hfr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rwa [e] at h1
  · refine h.ent.area.2.2.within ?_
    simp only [BitVec.toNat_sub]; lia

/-- **`Core` behind a step** that lets the state grow and moves none of its registers. -/
theorem Core.move (h : Core n y t b g s) (hrep : KRep (KView.withEnv W) y.fe g'.x g'.σ) (hg : KGeom (KView.withEnv W) g.x g'.x) (hx : ExtC g.σ.store g'.σ.store)
    (hφ : g'.φ ≤ g.φ) (hp : KPadsKept g.σ.store g'.σ.store g.x.img g'.x.img) (hl : g'.L16.length = 4 ∧ g'.L32.length = 4 ∧ g'.L48.length = 8)
    (hr : s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbp = s.regs.rbp ∧ s'.df = false ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15) : Core n y t b g' s' where
  ent := h.ent
  rsp := by rw [hr.1]; exact h.rsp
  rbp := by rw [hr.2.1]; exact h.rbp
  fr := h.fr
  df := hr.2.2.1
  r14 := by rw [hr.2.2.2.1]; exact h.r14
  r15 := by rw [hr.2.2.2.2]; exact h.r15
  rep := hrep
  geom := h.geom.trans hg
  ext := h.ext.trans hx
  fuel := Nat.le_trans hφ h.fuel
  pads := KPadsKept.transC h.ext hx h.pads hp
  l16 := hl.1
  l32 := hl.2.1
  l48 := hl.2.2

/-- `Core` where only registers and the frame's words move. -/
theorem Core.regs (h : Core n y t b g s) (e : g'.σ = g.σ ∧ g'.x = g.x ∧ g'.φ = g.φ) (hl : g'.L16.length = 4 ∧ g'.L32.length = 4 ∧ g'.L48.length = 8)
    (hr : s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbp = s.regs.rbp ∧ s'.df = false ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15) : Core n y t b g' s' := by
  obtain ⟨e1, e2, e3⟩ := e
  refine h.move (by rw [e1, e2]; exact h.rep) (by rw [e2]; exact KGeom.refl _) (by rw [e1]; exact ExtC.refl _) (by rw [e3]; exact Nat.le_refl _)
    (by rw [e1, e2]; exact KPadsKept.of_eq _ _ _) hl hr

variable {R : Handle} {ts vs : List Handle}

/-- **`Binds` behind a step** that leaves the nest's places and lets the store grow. -/
theorem Binds.move (h : Binds y g R ts vs) (hk : ConLecheX86.Prove.F11.Strict.Kept (y.a.d + vs.length) g.σ g'.σ) (hx : g.σ.store.Ext g'.σ.store)
    (e16 : g'.L16 = g.L16) (e32 : g'.L32 = g.L32) : Binds y g' R ts vs where
  liveR := h.liveR.ext hx
  tlen := h.tlen
  le4 := h.le4
  tw := by rw [e16]; exact h.tw
  vw := by rw [e32]; exact h.vw
  tlive := fun a ha => (h.tlive a ha).ext hx
  vlive := fun a ha => (h.vlive a ha).ext hx
  nest := h.nest.keep hk (Nat.le_refl _) hx
  ctx0 := fun e => hx.ctx.trans (h.ctx0 e)

/-- The depth under the open binders does not wrap: a binder was opened at each of them, so they are small (`openH`). -/
theorem Binds.depth (h : Binds y g R ts vs) (hd : y.a.d < 2 ^ 64) : y.a.d + vs.length < 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos vs.length with h0 | h0
  · lia
  · have := h.nest.nest.bnd h0; lia

omit [XHost] in
/-- The first `k` units of an array, and the rest. -/
theorem split32 (a : BitVec 64) (L : List (BitVec 32)) (k : Nat) (hk : k ≤ L.length) :
    X86WP.Heap.pointsToWords32 a L = (X86WP.Heap.pointsToWords32 a (L.take k) ∗ X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * k)) (L.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k L]
  rw [WordList.words32_append, List.length_take, Nat.min_eq_left hk]

omit [XHost] in
/-- One unit written behind the first `i`. -/
theorem take_set {L : List (BitVec 32)} {i : Nat} (h : i < L.length) (x : BitVec 32) : (L.set i x).take (i + 1) = L.take i ++ [x] := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt h), List.getElem?_set, List.getElem?_take]
  rcases Nat.lt_trichotomy j i with hj | rfl | hj
  · rw [ite_eq_left (by lia), ite_eq_right (by lia), ite_eq_left hj, ite_eq_left hj]
  · rw [ite_eq_left (by lia), ite_eq_left rfl, ite_eq_left h, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self]; rfl
  · rw [ite_eq_right (by lia), ite_eq_right (by lia), List.getElem?_eq_none (by simp only [List.length_singleton]; lia)]

omit [XHost] in
/-- A range's cells, by their first byte. -/
theorem range_xcells {e : Handle} {top a : BitVec 64} {cs : List (BitVec 32)} {d : Nat} (h : top = a + BitVec.ofNat 64 (4 * cs.length)) :
    RangeA.xcells ⟨e, top, cs, d⟩ = X86WP.Heap.pointsToWords32 a cs := by
  delta RangeA.xcells
  dsimp only
  rw [h, BitVec.add_sub_cancel, ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Loop.words32_heap]

/-- The place of a unit of an array in the frame: `c(%rbp,%r13,4)`. -/
theorem idx_at {a r : BitVec 64} {c i : Nat} (hr : r.toNat = i) (hi : i < 2 ^ 32) :
    (a + r * 4#64 + BitVec.ofNat 64 c - (a + BitVec.ofNat 64 c)).toNat / 4 = i := by
  have e : a + r * 4#64 + BitVec.ofNat 64 c - (a + BitVec.ofNat 64 c) = r * 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_mul, hr, BitVec.toNat_ofNat]; lia

/-- A live term in its unit. -/
theorem w32 {r : BitVec 64} {v : Nat} (h : r.toNat = v) (hv : v < 2 ^ 32) : BitVec.setWidth 32 r = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]

/-- The memory under a judgement, said otherwise. -/
theorem wp_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := ConLecheX86.F2.Prove.F7.Infer.Body.Bind.bwpS_ent he h

/-- A cut's memory, the arena apart, `B` in `r15`. -/
theorem hmem_eq {R : SepProp} {ra : Int64} : HMem y R ra t b g =
    ((X86WP.Heap.pointsToWords32 y.B g.x.img.us ∗ ConLecheX86.F2.Prove.F7.Infer.Body.Bind.BRest (KView.withEnv W) y.S y.B g.x) ∗ KnotWords y.S y.lim g.φ y.e ∗
      memRegion y.lo (b.toNat - y.lo.toNat) ∗ Loc b y.a.d g ∗ Saved ra t ∗ R) := by
  unfold HMem
  rw [ConLecheX86.F2.Prove.F7.Infer.Body.Bind.bKCells_eq]

end

end ConLecheX86.F2.Prove.Head.WmHead
