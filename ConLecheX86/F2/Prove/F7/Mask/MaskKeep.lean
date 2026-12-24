import ConLecheX86.F2.Prove.F7.Mask.MaskCuts
import ConLecheX86.F2.Prove.Head.CountsC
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

open ConLecheX86.F2.Prove.F7.Mask (YBelow walkM walkC walkNeed WA RowOK maskC)

/-! ## The numbers -/

/-- `orq %r12, %rcx`: the number of the open arguments beside the row. -/
theorem or_count {c m : Nat} (hc : c < 2 ^ 27) (hm : m ≤ 16) : BitVec.ofNat 64 c ||| BitVec.ofNat 64 (m * 2 ^ 27) = BitVec.ofNat 64 (c + m * 2 ^ 27) := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.shiftLeft_add_eq_or_of_lt hc m
  rw [Nat.shiftLeft_eq] at h
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m * 2 ^ 27 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c + m * 2 ^ 27 < 2 ^ 64 by omega), Nat.or_comm, ← h, Nat.add_comm]

/-- `shlq $32, %rcx; orq %rbx, %rcx`: the word that is put. -/
theorem or_key {y W : Nat} {r : BitVec 64} (hy : y < 2 ^ 32) (hr : r.toNat = W) (hW : W < 2 ^ 32) : BitVec.ofNat 64 y <<< 32 ||| r = BitVec.ofNat 64 (y * 2 ^ 32 + W) := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.shiftLeft_add_eq_or_of_lt hW y
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hr, Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show y <<< 32 < 2 ^ 64 by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (show y * 2 ^ 32 + W < 2 ^ 64 by omega), ← h, Nat.shiftLeft_eq]

/-- `testl $1024`: the bit of a node that stays only in this declaration. -/
theorem bit10 {w : BitVec 32} : w &&& 1024#32 = 0#32 ↔ w.toNat / 1024 % 2 = 0 := by
  rw [show (1024#32 : BitVec 32) = BitVec.twoPow 32 10 by decide, BitVec.and_twoPow, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : w.toNat / 2 ^ 10 % 2 = 1
  · rw [ite_eq_left (decide_eq_true h)]
    exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h (by rw [show (2 ^ 10 : Nat) = 1024 from rfl, h1]; decide)⟩
  · rw [ite_eq_right (by simpa using h)]
    exact ⟨fun _ => by have := Nat.mod_lt (w.toNat / 1024) (show 2 > 0 by decide); rw [show (2 ^ 10 : Nat) = 1024 from rfl] at h; omega, fun _ => rfl⟩

/-- The bit is the model's. -/
theorem bit_res {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) {r : BitVec 64} (hr : r.toNat = h) {c : Bool}
    (hc : (img.us.getD r.toNat 0#32 &&& 1024#32 == 0#32) = c) : st.resBit h = c := by
  have h1 := ConLecheX86.F2.Prove.Kept.nres_eq_resV hok hl
  unfold ConLecheX86.F2.Prove.Kept.nres at h1
  rw [hr] at hc
  cases c with
  | true =>
    rw [bit10.mp (beq_iff_eq.mp hc)] at h1
    cases hb : st.resBit h
    · rw [hb] at h1; exact absurd h1 (by decide)
    · rfl
  | false =>
    have h2 : ¬ (img.us.getD h 0#32).toNat / 1024 % 2 = 0 := fun h3 => by
      rw [beq_eq_false_iff_ne] at hc; exact hc (bit10.mpr h3)
    rw [show (img.us.getD h 0#32).toNat / 1024 % 2 = 1 by omega] at h1
    cases hb : st.resBit h
    · rfl
    · rw [hb] at h1; exact absurd h1 (by decide)

/-! ## The memory -/

/-- A table with the word `j` written: that word apart, the others as they were. -/
theorem words_put (a : BitVec 64) (vs : List (BitVec 64)) (j : Nat) (hj : j < vs.length) (v : BitVec 64) :
    (a ↦₆₄* vs.set j v) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ v) ∗ ((a ↦₆₄* vs.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* vs.drop (j + 1))) := by
  rw [ConLecheX86.F2.Prove.Head.words64_cell a (vs.set j v) j (by rw [List.length_set]; exact hj), List.getD_eq_getElem?_getD, List.getElem?_set_self hj,
    List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)]
  rfl

variable [XHost] {W : KView} (hs : W.Stk)

/-- **The area given back**: with the top's word written, the image is the one with the old top. -/
theorem area_back {x : KArgs (KView.withEnv W) Handle} {g : G (KView.withEnv W)} (hr : Room hs x) (hl : g.ws.length = 2048)
    (hst : hs.stk g.xi = { hs.stk x.x with top := areaAt hs x + 16384#64 }) :
    (hs.kRest x.S x.B g.xi ∗ ((x.S + 680#64) ↦₆₄ areaAt hs x) ∗ ((x.S + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
      memRegion (areaAt hs x + 16384#64) ((hs.stk x.x).lim.toNat - (areaAt hs x + 16384#64).toNat) ∗ (areaAt hs x ↦₆₄* g.ws)) ⊢
      KCells (KView.withEnv W) x.S x.B (hs.setTop g.xi (areaAt hs x)) := by
  have h1 : (areaAt hs x ↦₆₄* g.ws) ⊢ memRegion (areaAt hs x) 16384 := by
    have := ConLecheX86.F2.Prove.F7.ProjField.words_region (areaAt hs x) g.ws
    rwa [hl] at this
  rw [hs.kcells_raised, hst]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right h1)))) ?_
  show _ ⊢ hs.kRest x.S x.B g.xi ∗ ((x.S + 680#64) ↦₆₄ areaAt hs x) ∗ ((x.S + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
    memRegion (hs.stk x.x).top ((hs.stk x.x).lim.toNat - (hs.stk x.x).top.toNat)
  have hlt := (hs.stk x.x).lim.isLt
  have hr' : (areaAt hs x).toNat + 16384 ≤ (hs.stk x.x).lim.toNat := hr
  have e1 : (areaAt hs x + 16384#64).toNat = (areaAt hs x).toNat + 16384 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : memRegion (hs.stk x.x).top ((hs.stk x.x).lim.toNat - (hs.stk x.x).top.toNat) = memRegion (areaAt hs x) 16384 ∗
      memRegion (areaAt hs x + 16384#64) ((hs.stk x.x).lim.toNat - (areaAt hs x + 16384#64).toNat) := by
    rw [e1, ← memRegion_split (areaAt hs x) 16384 _ (by omega)]
    exact congrArg (memRegion (areaAt hs x)) (by show (hs.stk x.x).lim.toNat - (areaAt hs x).toNat = _; omega)
  rw [e2]
  xent

/-- The table's word for the call, apart from the image's other cells. -/
theorem cell_open {S B : BitVec 64} {z : KImg (KView.withEnv W)} {j : Nat} (hj : j < (hs.masks z).length) :
    KCells (KView.withEnv W) S B z = ((maskAt S + BitVec.ofNat 64 (8 * j)) ↦₆₄ (hs.masks z).getD j 0#64) ∗
      (hs.kRestM S B z ∗ ((maskAt S ↦₆₄* (hs.masks z).take j) ∗ ((maskAt S + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* (hs.masks z).drop (j + 1)))) := by
  rw [hs.kcells_mask, ConLecheX86.F2.Prove.Head.words64_cell _ _ j hj]
  exact sepConj_left_comm _ _ _

/-- The image with the word written. -/
theorem cell_close {S B : BitVec 64} {z : KImg (KView.withEnv W)} {j : Nat} (hj : j < (hs.masks z).length) (v : BitVec 64) :
    KCells (KView.withEnv W) S B (hs.setMasks z ((hs.masks z).set j v)) = ((maskAt S + BitVec.ofNat 64 (8 * j)) ↦₆₄ v) ∗
      (hs.kRestM S B z ∗ ((maskAt S ↦₆₄* (hs.masks z).take j) ∗ ((maskAt S + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* (hs.masks z).drop (j + 1)))) := by
  rw [hs.kcells_mask, hs.kRestM_setMasks, hs.masks_setMasks, words_put _ _ j hj]
  exact sepConj_left_comm _ _ _

/-! ## What is answered -/

/-- The image that stands before the return: the old top; the word written where the term may be kept. -/
def keptImg (x : KArgs (KView.withEnv W) Handle) (m : Nat) (g : G (KView.withEnv W)) (y : Nat) : KImg (KView.withEnv W) :=
  if g.σ.store.resBit x.a then hs.setMasks (hs.setTop g.xi (areaAt hs x)) ((hs.masks (hs.setTop g.xi (areaAt hs x))).set (maskIx x.a m) (BitVec.ofNat 64 (y * 2 ^ 32 + x.a)))
  else hs.setTop g.xi (areaAt hs x)

/-- **The answer** behind a walk that does not wait. -/
theorem kept_done {nk m : Nat} {x : KArgs (KView.withEnv W) Handle} {t : MachineData} (hS : Stat nk m x t) {g : G (KView.withEnv W)} {b : Bool} {w : MW} (h : Walked hs m x g b w)
    (hq : (!b && w.wait) = false) :
    Done m x ⟨maskPut (roomed g.σ (g.σ.hm.room + maskArea)) x.a m (yOf b w m), keptImg hs x m g (yOf b w m), g.φ, g.ws⟩ (yOf b w m) := by
  obtain ⟨hy, hy27, hbel⟩ := yOf_ok hS.m16 h.row
  obtain ⟨hrep, hgeo, hst⟩ := lowered hs hS.rep h
  have hW : x.a < 2 ^ 32 := hS.live.lt32 hS.rep.1.wf
  have hr0 : ¬ x.σ.hm.room < maskArea := by
    have h1 := hs.krep_room hS.rep
    have h2 := h.room
    unfold Room at h2
    rw [h1]
    show ¬ (hs.stk x.x).lim.toNat - (areaAt hs x).toNat < maskArea
    unfold maskArea; omega
  have hrun := m_walk (fe := x.fe) h.miss h.closed hr0 h.run hq
  obtain ⟨hmk, hml, hmb⟩ := hs.krep_masks hrep
  obtain ⟨-, hrb⟩ := put_word (y := yOf b w m) (W := x.a) (m := m) hy hW hy27 hbel
  unfold maskPut keptImg at *
  by_cases hb : g.σ.store.resBit x.a = true
  · have hb' : (roomed g.σ (g.σ.hm.room + maskArea)).store.resBit x.a = true := hb
    rw [ite_eq_left hb'] at hrun ⊢
    rw [ite_eq_left hb]
    have hl : ((hs.masks (hs.setTop g.xi (areaAt hs x))).set (maskIx x.a m) (BitVec.ofNat 64 (yOf b w m * 2 ^ 32 + x.a))).length =
        (hs.masks (hs.setTop g.xi (areaAt hs x))).length := List.length_set ..
    have hrep2 := hs.krep_setMasks hrep hl (ConLecheX86.Hand.Kept.FrXs.rowBelow_set hmb _ hrb)
    have hg2 : KGeom (KView.withEnv W) (hs.setTop g.xi (areaAt hs x)) (hs.setMasks (hs.setTop g.xi (areaAt hs x))
        ((hs.masks (hs.setTop g.xi (areaAt hs x))).set (maskIx x.a m) (BitVec.ofNat 64 (yOf b w m * 2 ^ 32 + x.a)))) := by
      obtain ⟨q1, q2, q3, q4, -⟩ := KGeom.refl (V := KView.withEnv W) (hs.setTop g.xi (areaAt hs x))
      exact ⟨q1, q2, q3, q4, hs.geomM_set hl⟩
    rw [← hmk] at hl hg2 ⊢
    rw [← hmk] at hrep2
    exact ⟨hrun, hy, hbel, hrep2, hgeo.trans hg2, h.ext, h.fuel, h.pads⟩
  · have hb' : ¬ (roomed g.σ (g.σ.hm.room + maskArea)).store.resBit x.a = true := hb
    rw [ite_eq_right hb'] at hrun ⊢
    rw [ite_eq_right hb]
    exact ⟨hrun, hy, hbel, hrep, hgeo, h.ext, h.fuel, h.pads⟩

section Regions

variable {nk M : Nat} {k : Nat} (hk : XInfixAt code k) (x : KArgs (KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData) (hS : Stat nk M x t)
include hk hS

set_option maxHeartbeats 4000000 in
/-- **The number is the answer; it is put where the term may be kept.** -/
theorem r_keep (g : G (KView.withEnv W)) (b : Bool) (w : MW) :
    (cuts hs M x R ra t).Region ((maskC (KView.withEnv W) nk M).Outcome 0 x R ra t) (.keep g b w) := by
  xenter hk
  obtain ⟨⟨hrsp, hdf, hkept, hr14, hr15⟩, ⟨hbp, hbx, h12, h13⟩, hW, hq, hcx⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hr14]; exact hS.h14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hr15]; exact hS.h15
  have hW32 : x.a < 2 ^ 32 := hS.live.lt32 hS.rep.1.wf
  have hD := kept_done hs hS hW hq
  obtain ⟨hrep, hgeo, hst⟩ := lowered hs hS.rep hW
  obtain ⟨-, hml, -⟩ := hs.krep_masks hrep
  obtain ⟨-, hml0, -⟩ := hs.krep_masks hS.rep
  have hix : maskIx x.a M < 32768 := (mask_place (rs := BitVec.ofNat 64 M) (rd := BitVec.ofNat 64 x.a) (by have := hS.m16; rw [BitVec.toNat_ofNat]; omega)
    (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hW32 (by decide))) hW32 hS.m16).2
  have hj : maskIx x.a M < (hs.masks (hs.setTop g.xi (areaAt hs x))).length := by rw [hml]; exact hix
  obtain ⟨y, hy⟩ : ∃ y, y = yOf b w M := ⟨_, rfl⟩
  have hylt := (yOf_ok hS.m16 hW.row).1
  rw [← hy] at hD hylt
  have hcy : s.regs.rcx.toBitVec ||| s.regs.r12.toBitVec = BitVec.ofNat 64 y := by
    rw [hcx, h12, or_count (low_lt hS.m16 hW.row) hS.m16, hy]; rfl
  have hky : BitVec.ofNat 64 y <<< 32 ||| s.regs.rbx.toBitVec = BitVec.ofNat 64 (y * 2 ^ 32 + x.a) := or_key hylt hbx hW32
  have hok := hW.rep.1
  have hlive : LiveE g.σ.store x.a := hS.live.ext hW.ext
  have hrow : x.a < g.xi.img.us.length := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
    have := viewE_span hok hv
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simp only [Handle] at this ⊢; omega)
  have hi0 : s.regs.rbx.toBitVec.toNat < g.xi.img.us.length := by rw [hbx]; exact hrow
  have hcp : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hacc : KAcc (KView.withEnv W) x.S x.B (hs.setTop g.xi (areaAt hs x)) := hS.acc.of_geom hgeo
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hS.acc.1.1
  obtain ⟨-, hwt⟩ := hs.kacc_setMasks (S := x.S) (B := x.B) (x := x.x) (ws := hs.masks x.x) rfl hS.acc
  rw [hml0] at hwt
  have hrc : WrOK s.regs.r13.toBitVec 8 := by
    rw [h13]
    refine hwt.within ?_
    unfold cellAt
    generalize maskAt x.S = a
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    clear hwt
    omega
  have hbit : ∀ {c : Bool}, (g.xi.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 &&& 1024#32 == 0#32) = c → g.σ.store.resBit x.a = c := fun h => bit_res hok hlive hbx h
  have hlim : (hs.stk g.xi).lim = (hs.stk x.x).lim := by rw [hst]
  have htop : (hs.stk g.xi).top = areaAt hs x + 16384#64 := by rw [hst]
  obtain ⟨F0, hF0⟩ : ∃ F0 : SepProp, F0 = (((((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8)) ∗ KnotWords x.S x.lim g.φ x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) := ⟨_, rfl⟩
  have hin : MemF x R ra t g (areaAt hs x ↦₆₄* g.ws) s.regs.rsp.toBitVec ⊢ (hs.kRest x.S x.B g.xi ∗ ((x.S + 680#64) ↦₆₄ (areaAt hs x + 16384#64)) ∗ ((x.S + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
      memRegion (areaAt hs x + 16384#64) ((hs.stk x.x).lim.toNat - (areaAt hs x + 16384#64).toNat) ∗ (areaAt hs x ↦₆₄* g.ws)) ∗ F0 := by
    subst hF0
    unfold MemF
    rw [hs.kcells_eq, XStk.cells, hlim, htop]
    xent
  have hout : ∀ {z : KImg (KView.withEnv W)} {σ' : RState}, KCells (KView.withEnv W) x.S x.B z ∗ F0 ⊢ MemF x R ra t ⟨σ', z, g.φ, g.ws⟩ emp s.regs.rsp.toBitVec := by
    intro z σ'
    subst hF0
    unfold MemF
    xent
  obtain ⟨G1, hG1⟩ : ∃ G1 : SepProp, G1 = (hs.kRestM x.S x.B (hs.setTop g.xi (areaAt hs x)) ∗ ((maskAt x.S ↦₆₄* (hs.masks (hs.setTop g.xi (areaAt hs x))).take (maskIx x.a M)) ∗
      ((maskAt x.S + BitVec.ofNat 64 (8 * maskIx x.a M) + 8#64) ↦₆₄* (hs.masks (hs.setTop g.xi (areaAt hs x))).drop (maskIx x.a M + 1)))) := ⟨_, rfl⟩
  have hop : KCells (KView.withEnv W) x.S x.B (hs.setTop g.xi (areaAt hs x)) =
      (s.regs.r13.toBitVec ↦₆₄ (hs.masks (hs.setTop g.xi (areaAt hs x))).getD (maskIx x.a M) 0#64) ∗ G1 := by
    rw [h13, hG1]; exact cell_open hs hj
  have hcl : ∀ v, KCells (KView.withEnv W) x.S x.B (hs.setMasks (hs.setTop g.xi (areaAt hs x)) ((hs.masks (hs.setTop g.xi (areaAt hs x))).set (maskIx x.a M) v)) =
      (s.regs.r13.toBitVec ↦₆₄ v) ∗ G1 := by
    intro v
    rw [h13, hG1]; exact cell_close hs hj v
  obtain ⟨old, hold⟩ : ∃ old, old = (hs.masks (hs.setTop g.xi (areaAt hs x))).getD (maskIx x.a M) 0#64 := ⟨_, rfl⟩
  rw [← hold] at hop
  clear hG1 hold
  refine wpS_conseq (fun m h => Satisfies.mono hin h) ?_
  have hba := area_back hs hW.room hW.len hst
  simp only [KView.Stk.kRest, StoreCells2] at hba ⊢
  rw [← hbp] at hba
  rw [← h14, ← h15] at hba ⊢
  rw [← hbp]
  have hba' := sepConj_mono_left (Q := F0) hba
  xstep 6
  ·
    rename_i hz
    have hr := hbit hz
    have hki : keptImg hs x M g y = hs.setTop g.xi (areaAt hs x) := by unfold keptImg; rw [ite_eq_right (by rw [hr]; exact Bool.false_ne_true)]
    xcut (.out ⟨maskPut (roomed g.σ (g.σ.hm.room + maskArea)) x.a M y, keptImg hs x M g y, g.φ, g.ws⟩ y)
    · refine ⟨⟨hrsp, (by first | rfl | exact hdf), hkept, hr14, hr15⟩, hD, ?_⟩
      show (s.regs.rcx.toBitVec ||| s.regs.r12.toBitVec).toNat = y
      rw [hcy, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hylt (by decide))
    · show m ⊨ MemF x R ra t _ emp s.regs.rsp.toBitVec
      rw [hki]
      refine Satisfies.mono hout ?_
      rw [← h14, ← h15, ← hbp]
      refine Satisfies.mono hba' ?_
      xsep hm
  rename_i hz
  have hr := hbit (beq_iff_eq.mpr hz)
  have hki : keptImg hs x M g y = hs.setMasks (hs.setTop g.xi (areaAt hs x)) ((hs.masks (hs.setTop g.xi (areaAt hs x))).set (maskIx x.a M) (BitVec.ofNat 64 (y * 2 ^ 32 + x.a))) := by
    unfold keptImg; rw [ite_eq_left hr]
  rw [hcy]
  refine wpS_conseq (M' := Satisfies ((s.regs.r13.toBitVec ↦₆₄ old) ∗ (G1 ∗ F0))) (fun m h => ?_) ?_
  · rw [← sepConj_assoc, ← hop, ← h14, ← h15, ← hbp]
    refine Satisfies.mono hba' ?_
    xsep h
  clear hba hba' hop hin
  xrun hk
  rw [hky]
  xcut (.out ⟨maskPut (roomed g.σ (g.σ.hm.room + maskArea)) x.a M y, keptImg hs x M g y, g.φ, g.ws⟩ y)
  · refine ⟨⟨hrsp, (by first | rfl | exact hdf), hkept, hr14, hr15⟩, hD, ?_⟩
    show (BitVec.ofNat 64 y).toNat = y
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hylt (by decide))
  · show m ⊨ MemF x R ra t _ emp s.regs.rsp.toBitVec
    rw [hki]
    refine Satisfies.mono hout ?_
    rw [hcl]
    xsep hm

end Regions

end ConLecheX86.F2.Prove.F7.MaskTop
