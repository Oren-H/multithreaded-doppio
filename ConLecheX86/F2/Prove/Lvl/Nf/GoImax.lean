import ConLecheX86.F2.Prove.Lvl.Nf.Put

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf.Imax

/-! ## The memory: the pool, and the rest -/

/-- What stands beside the pool: `r` is the base of the locals, `F` the frame. -/
def Rst (F r : BitVec 64) (x : GoA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (L : SepProp) (f : Fr) : SepProp :=
  L ∗ ((F + 304#64) ↦₆₄ (F + 241056#64)) ∗ ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ memRegion lo (r.toNat - lo.toNat) ∗
    X86WP.Heap.pointsToWords32 x.B x.us ∗ (F ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ Tab F f.bits f.tab ∗ ((F + 288#64) ↦₃₂ f.left) ∗ ((F + 292#64) ↦₃₂ f.dep) ∗ ((F + 296#64) ↦₃₂ f.np) ∗ R

theorem shuf (a b l m u z q tb lf dp np w r : SepProp) : a ∗ b ∗ l ∗ m ∗ u ∗ ((z ∗ q) ∗ tb ∗ lf ∗ dp ∗ np ∗ w) ∗ r = w ∗ (l ∗ q ∗ a ∗ b ∗ m ∗ u ∗ z ∗ tb ∗ lf ∗ dp ∗ np ∗ r) := by ac_rfl

theorem BM_eq (x : GoA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (L : SepProp) (f : Fr) :
    BM x lo R ra t L f = ((x.F + 33096#64) ↦₆₄* f.W) ∗ Rst x.F (bas t) x lo R ra t L f := by
  unfold BM FrM Limits Rst
  rw [shuf]

theorem shLim (w l q r : SepProp) : w ∗ (l ∗ q ∗ r) = q ∗ (w ∗ l ∗ r) := by ac_rfl
theorem sh0 (w c l r : SepProp) : w ∗ ((c ∗ l) ∗ r) = c ∗ (w ∗ l ∗ r) := by ac_rfl
theorem sh1 (w c0 c1 l r : SepProp) : w ∗ ((c0 ∗ c1 ∗ l) ∗ r) = c1 ∗ (w ∗ c0 ∗ l ∗ r) := by ac_rfl

theorem sh2 (w c0 c1 c2 l r : SepProp) : w ∗ ((c0 ∗ c1 ∗ c2 ∗ l) ∗ r) = c2 ∗ (w ∗ c0 ∗ c1 ∗ l ∗ r) := by ac_rfl
theorem sh3 (w c0 c1 c2 c3 l r : SepProp) : w ∗ ((c0 ∗ c1 ∗ c2 ∗ c3 ∗ l) ∗ r) = c3 ∗ (w ∗ c0 ∗ c1 ∗ c2 ∗ l ∗ r) := by ac_rfl
theorem sh4 (w c0 c1 c2 c3 c4 l r : SepProp) : w ∗ ((c0 ∗ c1 ∗ c2 ∗ c3 ∗ c4 ∗ l) ∗ r) = c4 ∗ (w ∗ c0 ∗ c1 ∗ c2 ∗ c3 ∗ l ∗ r) := by ac_rfl
theorem sh5 (w c0 c1 c2 c3 c4 c5 l r : SepProp) : w ∗ ((c0 ∗ c1 ∗ c2 ∗ c3 ∗ c4 ∗ c5 ∗ l) ∗ r) = c5 ∗ (w ∗ c0 ∗ c1 ∗ c2 ∗ c3 ∗ c4 ∗ l ∗ r) := by ac_rfl
theorem sh6 (w c0 c1 c2 c3 c4 c5 c6 l r : SepProp) : w ∗ ((c0 ∗ c1 ∗ c2 ∗ c3 ∗ c4 ∗ c5 ∗ c6 ∗ l) ∗ r) = c6 ∗ (w ∗ c0 ∗ c1 ∗ c2 ∗ c3 ∗ c4 ∗ c5 ∗ l ∗ r) := by ac_rfl

/-- A cell written. -/
theorem wr_cell {P P' F : SepProp} {a v old : BitVec 64} (h : P = (a ↦₆₄ old) ∗ F) (h' : P' = (a ↦₆₄ v) ∗ F) : MemWr (Satisfies P) a .W64 v (Satisfies P') := by
  rw [h']; exact MemWr.of_pts64 (Entails.of_eq h)

/-- A cell read. -/
theorem rd_cell {P F : SepProp} {a v : BitVec 64} (h : P = (a ↦₆₄ v) ∗ F) : MemRd (Satisfies P) a .W64 v := MemRd.of_pts64 (Entails.of_eq h)

/-- The locals, nothing said of them. -/
theorem im_any (r c0 c1 a0 a1 de cu re : BitVec 64) : imL r c0 c1 a0 a1 de cu re ⊢ anyL r := by
  have e : anyL r = memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗
      memRegion (r + 48#64) 8 ∗ memRegion (r + 56#64) 8 := by
    have st : ∀ o n, n ≤ 64 → memRegion (r + BitVec.ofNat 64 o) (8 + n) = memRegion (r + BitVec.ofNat 64 o) 8 ∗ memRegion (r + BitVec.ofNat 64 (o + 8)) n := fun o n h => by
      rw [memRegion_split (r + BitVec.ofNat 64 o) 8 n (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have z : r = r + BitVec.ofNat 64 0 := (BitVec.add_zero r).symm
    unfold anyL
    rw [show memRegion r 64 = memRegion (r + BitVec.ofNat 64 0) 64 by rw [← z], st 0 56 (by decide), st 8 48 (by decide), st 16 40 (by decide), st 24 32 (by decide), st 32 24 (by decide),
      st 40 16 (by decide), st 48 8 (by decide), ← z]
  rw [e]; unfold imL
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)))))))

/-- The load of the limit. -/
theorem rd_lim {F r : BitVec 64} {x : GoA} {lo : BitVec 64} {R : SepProp} {ra : Int64} {t : MachineData} {L : SepProp} {f : Fr} {W : List (BitVec 64)} {a : BitVec 64} (ha : a = F + 304#64) :
    MemRd (Satisfies (((F + 33096#64) ↦₆₄* W) ∗ Rst F r x lo R ra t L f)) a .W64 (F + 241056#64) := by
  subst ha; exact MemRd.of_pts64 (Entails.of_eq (shLim ..))

/-- The limit is the last piece's address. -/
theorem lim_at (F : BitVec 64) : F + 241056#64 = At (F + 33096#64) 5199 := by unfold At; rw [BitVec.add_assoc]; rfl

/-- The test for one more place. -/
theorem lim_ult {F : BitVec 64} (hF : F.toNat + 241096 < 2 ^ 64) {i : Nat} (hi : i ≤ 5200) : (F + 241056#64).ult (At (F + 33096#64) i) = decide (5199 < i) := by
  have hP : (F + 33096#64).toNat = F.toNat + 33096 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [lim_at]; unfold BitVec.ult
  rw [At_toNat (by omega) (by omega), At_toNat (by omega) hi]
  exact decide_eq_decide.mpr (by omega)

/-! ## The locals of an `imax`, cell by cell -/

/-- What stands beside the pool: `de` the end of the conditions, `cu` the cursor, `re` the result's first piece. -/
def Im (x : GoA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (f : Fr) (c a : Nat × Nat) (de cu re : BitVec 64) : SepProp :=
  Rst x.F (bas t) x lo R ra t (imL (bas t) (At (x.F + 33096#64) c.1) (At (x.F + 33096#64) c.2) (At (x.F + 33096#64) a.1) (At (x.F + 33096#64) a.2) de cu re) f

/-- The same without the stack area, the limit and the frame's zero words. -/
def ImG (x : GoA) (R : SepProp) (ra : Int64) (t : MachineData) (f : Fr) (c a : Nat × Nat) (de cu re : BitVec 64) : SepProp :=
  imL (bas t) (At (x.F + 33096#64) c.1) (At (x.F + 33096#64) c.2) (At (x.F + 33096#64) a.1) (At (x.F + 33096#64) a.2) de cu re ∗ ((bas t + 72#64) ↦₆₄ ra.toBitVec) ∗
    ((bas t + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ Tab x.F f.bits f.tab ∗ ((x.F + 288#64) ↦₃₂ f.left) ∗ ((x.F + 292#64) ↦₃₂ f.dep) ∗
    ((x.F + 296#64) ↦₃₂ f.np) ∗ R

theorem shA (w l q a b m u z tb lf dp np r : SepProp) : w ∗ (l ∗ q ∗ a ∗ b ∗ m ∗ u ∗ z ∗ tb ∗ lf ∗ dp ∗ np ∗ r) = m ∗ (((z ∗ q) ∗ w) ∗ (l ∗ a ∗ b ∗ u ∗ tb ∗ lf ∗ dp ∗ np ∗ r)) := by ac_rfl
theorem shB (z w g : SepProp) : (z ∗ w) ∗ g = w ∗ (z ∗ g) := by ac_rfl

section
variable {x : GoA} {lo : BitVec 64} {R : SepProp} {ra : Int64} {t : MachineData} {f : Fr} {c a : Nat × Nat} {de cu re : BitVec 64} {W : List (BitVec 64)}

theorem im_BM : BM x lo R ra t (imL (bas t) (At (x.F + 33096#64) c.1) (At (x.F + 33096#64) c.2) (At (x.F + 33096#64) a.1) (At (x.F + 33096#64) a.2) de cu re) { f with W := W } =
    ((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re := BM_eq ..

/-- The stack area and what `lvl_nf_add` is lent, apart. -/
theorem im_add : ((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re =
    memRegion lo ((bas t).toNat - lo.toNat) ∗ ((Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* W)) ∗ ImG x R ra t f c a de cu re) := by
  unfold Im Rst Limits ImG; rw [shA]

/-- The stack area and what `lvl_nf_ins` is lent, apart. -/
theorem im_ins : ((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re =
    memRegion lo ((bas t).toNat - lo.toNat) ∗ (((x.F + 33096#64) ↦₆₄* W) ∗ (Limits x.F ∗ ImG x R ra t f c a de cu re)) := by
  rw [im_add, shB]

variable {s : MachineData} (hsp : s.regs.rsp.toBitVec = bas t)

theorem im_lim (hbp : s.regs.rbp.toBitVec = x.F) : MemRd (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) (s.regs.rbp.toBitVec + 304#64) .W64 (x.F + 241056#64) := rd_lim (by rw [hbp])

include hsp in
theorem im_c0 : MemRd (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) s.regs.rsp.toBitVec .W64 (At (x.F + 33096#64) c.1) := by rw [hsp]; exact rd_cell (sh0 ..)
include hsp in
theorem im_c1 : MemRd (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) (s.regs.rsp.toBitVec + 8#64) .W64 (At (x.F + 33096#64) c.2) := by rw [hsp]; exact rd_cell (sh1 ..)
include hsp in
theorem im_a0 : MemRd (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) (s.regs.rsp.toBitVec + 16#64) .W64 (At (x.F + 33096#64) a.1) := by rw [hsp]; exact rd_cell (sh2 ..)
include hsp in
theorem im_a1 : MemRd (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) (s.regs.rsp.toBitVec + 24#64) .W64 (At (x.F + 33096#64) a.2) := by rw [hsp]; exact rd_cell (sh3 ..)
include hsp in
theorem im_de : MemRd (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) (s.regs.rsp.toBitVec + 32#64) .W64 de := by rw [hsp]; exact rd_cell (sh4 ..)
include hsp in
theorem im_cu : MemRd (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) (s.regs.rsp.toBitVec + 40#64) .W64 cu := by rw [hsp]; exact rd_cell (sh5 ..)
include hsp in
theorem im_re : MemRd (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) (s.regs.rsp.toBitVec + 48#64) .W64 re := by rw [hsp]; exact rd_cell (sh6 ..)
include hsp in
theorem im_wde (v : BitVec 64) : MemWr (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) (s.regs.rsp.toBitVec + 32#64) .W64 v
    (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a v cu re)) := by rw [hsp]; exact wr_cell (sh4 ..) (sh4 ..)
include hsp in
theorem im_wcu (v : BitVec 64) : MemWr (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) (s.regs.rsp.toBitVec + 40#64) .W64 v
    (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de v re)) := by rw [hsp]; exact wr_cell (sh5 ..) (sh5 ..)
include hsp in
theorem im_wre (v : BitVec 64) : MemWr (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu re)) (s.regs.rsp.toBitVec + 48#64) .W64 v
    (Satisfies (((x.F + 33096#64) ↦₆₄* W) ∗ Im x lo R ra t f c a de cu v)) := by rw [hsp]; exact wr_cell (sh6 ..) (sh6 ..)

end

/-- A list that is not at its end: the next piece, and the rest. -/
theorem slice_head {st : Store} {f : Fr} {d : Nat} {σ : St} (h : StOK st f d σ) {i e : Nat} (hi : i < e) (he : e ≤ σ.pool.length) : σ.slice i e = pcAt f.W i :: σ.slice (i + 1) e := by
  rw [slice_pcs h (by omega) he, slice_pcs h (by omega) he, show e - i = (e - (i + 1)) + 1 by omega, pcs_succ]

/-- The conditions from the `m`th on. -/
theorem drop_head {W : List (BitVec 64)} {s m : Nat} {D : List Piece} (h : pcs W s D.length = D) (hm : m < D.length) : D.drop m = pcAt W (s + m) :: D.drop (m + 1) := by
  rw [List.drop_eq_getElem_cons hm]
  congr 1
  have h1 := pcs_getElem? W (f := s) hm
  rw [h, List.getElem?_eq_getElem hm] at h1
  exact Option.some.inj h1

variable [XHost]

theorem stk {x : GoA} {d : Nat} {lo : BitVec 64} {t : MachineData} (h : Env x d lo t) : WrOK (bas t) 80 :=
  (h.area.guard (slack := 72) (by have := h.room; omega)).2

theorem area {x : GoA} {d : Nat} {lo : BitVec 64} {t : MachineData} (h : Env x d lo t) : StackArea lo (bas t - 8#64) ∧ lo.toNat + (80 * d + 72) ≤ (bas t).toNat := by
  have h1 := h.room
  have h2 := bas_toNat h1
  refine ⟨?_, by omega⟩
  rw [show bas t - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 80 by unfold bas; bv_omega]
  exact h.area.below (by omega)

theorem pool_ok {x : GoA} {d : Nat} {lo : BitVec 64} {t : MachineData} (h : Env x d lo t) {W : List (BitVec 64)} (hl : W.length = 26000) : PoolOK (x.F + 33096#64) W := by
  have h1 := h.fr.top
  have h2 : (x.F + 33096#64).toNat = x.F.toNat + 33096 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨hl, by omega, by omega, h.fr.wr.sub 33096 208000 (by decide)⟩

omit [XHost] in
theorem live {x : GoA} {d : Nat} {t : MachineData} {f : Fr} {σ : St} {p p' b b' : Nat} {s s' : MachineData} {W' : List (BitVec 64)} (h : Live x d t f σ p b s)
    (hw : SameBelow (5 * σ.pool.length) f.W W') (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.rbp = s.regs.rbp) (h3 : s'.regs.r15 = s.regs.r15) (h4 : s'.regs.r14 = s.regs.r14)
    (h5 : s'.df = false) (h6 : s'.regs.rbx = s.regs.rbx) (h7 : s'.regs.r12.toBitVec = At (x.F + 33096#64) p') (h8 : s'.regs.r13.toBitVec.toNat = b') (h9 : b' ≤ 4194304) :
    Live x d t { f with W := W' } σ p' b' s' :=
  { sp := by rw [h1]; exact h.sp, rbp := h2.trans h.rbp, r15 := h3.trans h.r15, r14 := h4.trans h.r14, df := h5, rbx := by rw [h6]; exact h.rbx, r12 := h7, r13 := h8, ble := h9,
    st := h.st.write hw, ok := h.ok, new := h.new }

seal At

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
theorem r_iCopy (f : Fr) (σ : St) (rc a : Nat × Nat) (D : List Piece) (j b : Nat) (cu : BitVec 64) : Goal x d lo R ra t (.iCopy f σ rc a D j b cu) := by
  xenter hk
  obtain ⟨hE, hL, hT, hj, hD, hp, hax, hcx, hDW, hCW, hrun⟩ := hpre
  have hsp := hL.sp
  have hbp : s.regs.rbp.toBitVec = x.F := by rw [hL.rbp]; exact hE.rbp
  have hws := stk hE
  have hlen := hL.st.wlen
  have hPO := pool_ok hE hlen
  have hfw := hE.fr.wr
  have hfr := RdOK.of_wr hfw
  have hrds := RdOK.of_wr hws
  have hroom := hL.st.room
  have hcin := hT.cin
  simp only [cutMem]
  rw [BM_eq]
  have hl := rd_lim (F := x.F) (r := bas t) (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (W := f.W) (a := s.regs.rbp.toBitVec + 304#64) (by rw [hbp])
    (L := imL (bas t) (At (x.F + 33096#64) rc.1) (At (x.F + 33096#64) rc.2) (At (x.F + 33096#64) a.1) (At (x.F + 33096#64) a.2)
      (At (x.F + 33096#64) (σ.pool.length + D.length)) cu (At (x.F + 33096#64) (σ.pool.length + D.length)))
  have h8 : MemRd (Satisfies (((x.F + 33096#64) ↦₆₄* f.W) ∗ Rst x.F (bas t) x lo R ra t (imL (bas t) (At (x.F + 33096#64) rc.1) (At (x.F + 33096#64) rc.2) (At (x.F + 33096#64) a.1)
      (At (x.F + 33096#64) a.2) (At (x.F + 33096#64) (σ.pool.length + D.length)) cu (At (x.F + 33096#64) (σ.pool.length + D.length))) f)) (s.regs.rsp.toBitVec + 8#64) .W64
      (At (x.F + 33096#64) rc.2) := by
    rw [hsp]; exact MemRd.of_pts64 (Entails.of_eq (sh1 ..))
  rw [← hbp] at hfr
  rw [← hsp] at hrds
  by_cases hfull : σ.pool.length + D.length + j < 5200
  · have hlim : (x.F + 241056#64).ult s.regs.rcx.toBitVec = false := by
      rw [hcx, lim_ult hE.fr.top (by omega)]; exact decide_eq_false (by omega)
    by_cases hend : rc.1 + j < rc.2
    · have hne : s.regs.rax.toBitVec ≠ At (x.F + 33096#64) rc.2 := fun h => by
        rw [hax, At_inj hPO.top (by omega) (by omega)] at h; omega
      obtain ⟨W1, W2, W3, W4, ⟨r0, w0⟩, ⟨r1, w1⟩, ⟨r2, w2⟩, ⟨r3, w3⟩, r4, w4⟩ := put_steps (W := f.W) (F := Rst x.F (bas t) x lo R ra t
        (imL (bas t) (At (x.F + 33096#64) rc.1) (At (x.F + 33096#64) rc.2) (At (x.F + 33096#64) a.1) (At (x.F + 33096#64) a.2)
          (At (x.F + 33096#64) (σ.pool.length + D.length)) cu (At (x.F + 33096#64) (σ.pool.length + D.length))) f) hax hcx (by omega) (by omega) (by omega) (by omega)
      have w4 := w4 (f.W.getD (5 * (rc.1 + j) + 4) 0#64)
      have hra := piece_rd (n := 5200) (RdOK.of_wr hPO.wr) hax (by omega)
      have hwc := piece_wr (n := 5200) hPO.wr hcx (by omega)
      generalize hQ : Rst x.F (bas t) x lo R ra t _ f = Q at *
      xrun hk
      · rename_i ha
        rw [hlim] at ha; exact absurd ha (by decide)
      · have hj5 : j < 5200 := by omega
        have hsb : SameBelow (5 * (σ.pool.length + D.length + j)) f.W (putv f.W (rc.1 + j) (σ.pool.length + D.length + j) (f.W.getD (5 * (rc.1 + j) + 4) 0#64)) :=
          put5_below _ _ _ _ _ _ (Nat.le_refl _)
        have hs0 : SameBelow (5 * σ.pool.length) f.W (putv f.W (rc.1 + j) (σ.pool.length + D.length + j) (f.W.getD (5 * (rc.1 + j) + 4) 0#64)) := ⟨hsb.1, fun i hi => hsb.2 i (by omega)⟩
        xcut (.iCopy { f with W := putv f.W (rc.1 + j) (σ.pool.length + D.length + j) (f.W.getD (5 * (rc.1 + j) + 4) 0#64) } σ rc a D (j + 1) b cu)
        · refine ⟨hE, live hL hs0 rfl rfl rfl rfl hL.df rfl hL.r12 hL.r13 hL.ble, hT, by omega, hD, by omega,
            ?_, ?_, ?_, ?_, hrun⟩
          · show s.regs.rax.toBitVec + 40#64 = _
            rw [hax, At_succ]; rfl
          · show s.regs.rcx.toBitVec + 40#64 = _
            rw [hcx, At_succ]; rfl
          · rw [hsb.pcs (by omega)]; exact hDW
          · show pcs (putv f.W (rc.1 + j) (σ.pool.length + D.length + j) _) (σ.pool.length + D.length) (j + 1) = pcs (putv f.W (rc.1 + j) (σ.pool.length + D.length + j) _) rc.1 (j + 1)
            rw [hsb.pcs (f := rc.1) (m := j + 1) (by omega), pcs_last f.W rc.1 j]
            unfold putv
            rw [pcs_put5, hCW]
            congr 2
            exact pcAt_copy (by omega)
        · show _ ⊨ BM x lo R ra t _ { f with W := putv f.W (rc.1 + j) (σ.pool.length + D.length + j) (f.W.getD (5 * (rc.1 + j) + 4) 0#64) }
          rw [BM_eq]
          show _ ⊨ _ ∗ Rst x.F (bas t) x lo R ra t _ f
          rw [hQ]; exact hm
        · show 20000 + (5200 - (j + 1)) < 20000 + (5200 - j)
          omega
    ·
      have hje : j = rc.2 - rc.1 := by omega
      have heq : s.regs.rax.toBitVec = At (x.F + 33096#64) rc.2 := by rw [hax]; congr 1; omega
      have w40 : ∀ v, MemWr (Satisfies (((x.F + 33096#64) ↦₆₄* f.W) ∗ Rst x.F (bas t) x lo R ra t (imL (bas t) (At (x.F + 33096#64) rc.1) (At (x.F + 33096#64) rc.2) (At (x.F + 33096#64) a.1)
          (At (x.F + 33096#64) a.2) (At (x.F + 33096#64) (σ.pool.length + D.length)) cu (At (x.F + 33096#64) (σ.pool.length + D.length))) f)) (s.regs.rsp.toBitVec + 40#64) .W64 v
          (Satisfies (((x.F + 33096#64) ↦₆₄* f.W) ∗ Rst x.F (bas t) x lo R ra t (imL (bas t) (At (x.F + 33096#64) rc.1) (At (x.F + 33096#64) rc.2) (At (x.F + 33096#64) a.1)
          (At (x.F + 33096#64) a.2) (At (x.F + 33096#64) (σ.pool.length + D.length)) v (At (x.F + 33096#64) (σ.pool.length + D.length))) f)) := fun v => by
        rw [hsp]; exact wr_cell (sh5 ..) (sh5 ..)
      have w40 := w40 s.regs.rcx.toBitVec
      rw [← hsp] at hws
      have hsl := slice_pcs hL.st (Nat.le_of_lt hT.c) hcin
      rw [← hje] at hsl
      have hsll : (σ.slice rc.1 rc.2).length = j := by rw [hsl, pcs_length]
      generalize hQ : Rst x.F (bas t) x lo R ra t (imL (bas t) (At (x.F + 33096#64) rc.1) (At (x.F + 33096#64) rc.2) (At (x.F + 33096#64) a.1)
          (At (x.F + 33096#64) a.2) (At (x.F + 33096#64) (σ.pool.length + D.length)) cu (At (x.F + 33096#64) (σ.pool.length + D.length))) f = Q at hl h8 w40 ⊢
      generalize hQ' : Rst x.F (bas t) x lo R ra t (imL (bas t) (At (x.F + 33096#64) rc.1) (At (x.F + 33096#64) rc.2) (At (x.F + 33096#64) a.1)
          (At (x.F + 33096#64) a.2) (At (x.F + 33096#64) (σ.pool.length + D.length)) s.regs.rcx.toBitVec (At (x.F + 33096#64) (σ.pool.length + D.length))) f = Q' at w40
      xrun hk
      · rename_i ha
        rw [hlim] at ha; exact absurd ha (by decide)
      · xcut (.iEach f σ rc a D (σ.slice rc.1 rc.2) 0 b)
        · have hD0 : 0 < D.length := List.length_pos_iff.2 hD
          refine ⟨hE, live hL (SameBelow.refl _ _) rfl rfl rfl rfl hL.df rfl hL.r12 hL.r13 hL.ble, hT, hD0, by rw [hsll]; exact hfull, hDW, by rw [hsll, hCW, hsl], ?_⟩
          rw [hrun, kConds, ite_eq_left (by rw [hsll]; exact hfull), List.drop_zero]
        · show _ ⊨ BM x lo R ra t _ f
          rw [BM_eq, hsll, ← hcx, hQ']; exact hm
        · show 10000 + (D.length - 0) < 20000 + (5200 - j)
          omega
  ·
    have hlim : (x.F + 241056#64).ult s.regs.rcx.toBitVec = true := by
      rw [hcx, lim_ult hE.fr.top (by omega)]; exact decide_eq_true (by omega)
    have hsl := slice_length (σ := σ) (f := rc.1) hcin
    xstep 5
    · xcut (.fail f)
      · refine ⟨hE, ⟨hL.sp, hL.rbp, hL.r15, hL.r14, hL.df⟩, hL.st.lens, ?_⟩
        have hno : ¬ σ.pool.length + D.length + (σ.slice rc.1 rc.2).length < 5200 := by omega
        rw [hrun, kConds, ite_eq_right hno]
      · show _ ⊨ BM x lo R ra t (anyL (bas t)) f
        rw [← BM_eq] at hm
        exact Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (im_any _ _ _ _ _ _ _ _)))) hm
      · show 0 < 20000 + (5200 - j)
        omega
    all_goals
      have ha : (x.F + 241056#64).ult s.regs.rcx.toBitVec = false := by assumption
      rw [hlim] at ha; exact absurd ha (by decide)

set_option maxHeartbeats 4000000 in
theorem r_iCond (hins : insC.Meets (Kraken.Labels.label! "lvl_nf_ins")) (f : Fr) (σ : St) (rc a : Nat × Nat) (acc : List Piece) (j b : Nat) (re : BitVec 64) :
    Goal x d lo R ra t (.iCond f σ rc a acc j b re) := by
  xenter hk
  obtain ⟨hE, hL, hT, hj, hne0, hp, hAW, hrun⟩ := hpre
  have hsp := hL.sp
  have hbp : s.regs.rbp.toBitVec = x.F := by rw [hL.rbp]; exact hE.rbp
  have hws := stk hE
  have hlen := hL.st.wlen
  have hPO := pool_ok hE hlen
  have hfr := RdOK.of_wr hE.fr.wr
  have hrds := RdOK.of_wr hws
  have hroom := hL.st.room
  have hcin := hT.cin
  obtain ⟨har, hab⟩ := area hE
  rw [← hbp] at hfr
  rw [← hsp] at hrds hws har
  simp only [cutMem]
  rw [show f = { f with W := f.W } from rfl, im_BM]
  have hde := im_de (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + acc.length)) (cu := At (x.F + 33096#64) (rc.1 + j))
    (re := re) (W := f.W) hsp
  have hl := im_lim (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + acc.length)) (cu := At (x.F + 33096#64) (rc.1 + j))
    (re := re) (W := f.W) hbp
  have hcu := im_cu (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + acc.length)) (cu := At (x.F + 33096#64) (rc.1 + j))
    (re := re) (W := f.W) hsp
  have hc1 := im_c1 (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + acc.length)) (cu := At (x.F + 33096#64) (rc.1 + j))
    (re := re) (W := f.W) hsp
  by_cases hfull : σ.pool.length + acc.length < 5200
  · have hlim : (x.F + 241056#64).ult (At (x.F + 33096#64) (σ.pool.length + acc.length)) = false := by
      rw [lim_ult hE.fr.top (by omega)]; exact decide_eq_false (by omega)
    by_cases hend : rc.1 + j < rc.2
    · have hne : At (x.F + 33096#64) (rc.1 + j) ≠ At (x.F + 33096#64) rc.2 := fun h => by
        rw [At_inj hPO.top (by omega) (by omega)] at h; omega
      obtain ⟨W1, W2, W3, W4, ⟨r0, w0⟩, ⟨r1, w1⟩, ⟨r2, w2⟩, ⟨r3, w3⟩, r4, w4⟩ := put_steps (W := f.W) (B := x.F + 33096#64) (i := rc.1 + j) (j := σ.pool.length + acc.length)
        (F := Im x lo R ra t f rc a (At (x.F + 33096#64) (σ.pool.length + acc.length)) (At (x.F + 33096#64) (rc.1 + j)) re) rfl rfl (by omega) (by omega) (by omega) (by omega)
      have w4 := w4 0#64
      have hW5 := pcAt_cond (W := f.W) (i := rc.1 + j) (e := σ.pool.length + acc.length) (by omega)
      have hsb : SameBelow (5 * (σ.pool.length + acc.length)) f.W (putv f.W (rc.1 + j) (σ.pool.length + acc.length) 0#64) := put5_below _ _ _ _ _ _ (Nat.le_refl _)
      generalize putv f.W (rc.1 + j) (σ.pool.length + acc.length) 0#64 = W5 at w4 hW5 hsb
      have hra := piece_rd (n := 5200) (RdOK.of_wr hPO.wr) (rfl : At (x.F + 33096#64) (rc.1 + j) = _) (by omega)
      have hwc := piece_wr (n := 5200) hPO.wr (rfl : At (x.F + 33096#64) (σ.pool.length + acc.length) = _) (by omega)
      have hcu5 := im_cu (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + acc.length)) (cu := At (x.F + 33096#64) (rc.1 + j))
        (re := re) (W := W5) hsp
      have hwcu := im_wcu (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + acc.length)) (cu := At (x.F + 33096#64) (rc.1 + j))
        (re := re) (W := W5) hsp (At (x.F + 33096#64) (rc.1 + j) + 40#64)
      have hhd := slice_head hL.st hend hcin
      have hins5 : pcs W5 σ.pool.length acc.length = acc := by rw [hsb.pcs (Nat.le_refl _)]; exact hAW
      have hl5 : W5.length = 26000 := by rw [hsb.1]; exact hlen
      xstep 18
      · rename_i ha
        rw [hlim] at ha; exact absurd ha (by decide)
      · rename_i ha
        exact absurd ha hne
      · refine wpS_callP hins ⟨x.F + 33096#64, W5, σ.pool.length, acc.length, b⟩ lo (F := Limits x.F ∗ ImG x R ra t f rc a (At (x.F + 33096#64) (σ.pool.length + acc.length))
          (At (x.F + 33096#64) (rc.1 + j) + 40#64) re) ?_ hL.df har ?_ ?_ ?_
        · show _ ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ _
          rw [hsp, im_ins]; exact entails_refl _
        · show lo.toNat + 8 + 8 ≤ s.regs.rsp.toBitVec.toNat
          rw [hsp]; omega
        · exact ⟨pool_ok hE hl5, hL.r12, rfl, hfull, hL.r13⟩
        · intro W6 s' hres
          obtain ⟨g12, gsb, hres⟩ := hres
          dsimp only at gsb hres
          rw [hins5, hW5] at hres
          have g12 : s'.regs.r12 = s.regs.r12 := g12
          have hres : match ins acc (pcAt f.W (rc.1 + j)).cond b with
            | none => s'.regs.rax.toBitVec = 0#64
            | some (M, b') => s'.regs.rax.toBitVec = At (x.F + 33096#64) (σ.pool.length + M.length) ∧ s'.regs.r13.toBitVec.toNat = b' ∧ M.length ≤ acc.length + 1 ∧
                pcs W6 σ.pool.length M.length = M := hres
          have hs5 : SameBelow (5 * σ.pool.length) f.W W5 := ⟨hsb.1, fun i hi => hsb.2 i (by omega)⟩
          have hs6 : SameBelow (5 * σ.pool.length) f.W W6 := hs5.trans gsb (Nat.le_refl _)
          have e : memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (((x.F + 33096#64) ↦₆₄* W6) ∗ (Limits x.F ∗ ImG x R ra t f rc a (At (x.F + 33096#64) (σ.pool.length + acc.length))
              (At (x.F + 33096#64) (rc.1 + j) + 40#64) re)) = ((x.F + 33096#64) ↦₆₄* W6) ∗ Im x lo R ra t f rc a (At (x.F + 33096#64) (σ.pool.length + acc.length))
              (At (x.F + 33096#64) (rc.1 + j) + 40#64) re := by rw [hsp, im_ins]
          show wpS _ _ _ _ (Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (((x.F + 33096#64) ↦₆₄* W6) ∗ (Limits x.F ∗ ImG x R ra t f rc a
            (At (x.F + 33096#64) (σ.pool.length + acc.length)) (At (x.F + 33096#64) (rc.1 + j) + 40#64) re))))
          rw [e]
          have hwde := im_wde (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + acc.length))
            (cu := At (x.F + 33096#64) (rc.1 + j) + 40#64) (re := re) (W := W6) hsp s'.regs.rax.toBitVec
          unfold afterP
          cases hi : ins acc (pcAt f.W (rc.1 + j)).cond b with
          | none =>
            rw [hi] at hres
            have hres : s'.regs.rax.toBitVec = 0#64 := hres
            xrun hk
            xcut (.fail { f with W := W6 })
            · refine ⟨hE, ⟨hL.sp, hL.rbp, hL.r15, hL.r14, rfl⟩, (hL.st.write hs6).lens, ?_⟩
              rw [hrun, hhd, conds_cons hfull, hi]
              rfl
            · show _ ⊨ BM x lo R ra t (anyL (bas t)) { f with W := W6 }
              rw [← im_BM] at hm
              exact Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (im_any _ _ _ _ _ _ _ _)))) hm
            · show 0 < 30000 + (5200 - j)
              omega
          | some q =>
            obtain ⟨M, b'⟩ := q
            rw [hi] at hres
            obtain ⟨g0, g13, gl, gM⟩ := hres
            have hne0' : s'.regs.rax.toBitVec ≠ 0#64 := by rw [g0]; exact At_ne_zero hPO.pos hPO.top (by omega)
            obtain ⟨k1, k2, k3, -⟩ := ins_ok hi
            xrun hk
            xcut (.iCond { f with W := W6 } σ rc a M (j + 1) b' re)
            · refine ⟨hE, live hL hs6 rfl rfl rfl rfl rfl rfl (by show s'.regs.r12.toBitVec = _; rw [g12]; exact hL.r12) g13 (Nat.le_trans k3 hL.ble), hT, by omega, Or.inl k1, by omega, gM, ?_⟩
              rw [hrun, hhd, conds_cons hfull, hi]
              rfl
            · show _ ⊨ BM x lo R ra t _ { f with W := W6 }
              rw [im_BM, ← g0, show rc.1 + (j + 1) = rc.1 + j + 1 from rfl, ← At_succ]; exact hm
            · show 30000 + (5200 - (j + 1)) < 30000 + (5200 - j)
              omega
    ·
      have hje : rc.1 + j = rc.2 := by omega
      have hw := im_wre (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + acc.length)) (cu := At (x.F + 33096#64) (rc.1 + j))
        (re := re) (W := f.W) hsp (At (x.F + 33096#64) (σ.pool.length + acc.length))
      have hc0 := im_c0 (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + acc.length)) (cu := At (x.F + 33096#64) (rc.1 + j))
        (re := At (x.F + 33096#64) (σ.pool.length + acc.length)) (W := f.W) hsp
      have heq : At (x.F + 33096#64) (rc.1 + j) = At (x.F + 33096#64) rc.2 := by rw [hje]
      xrun hk
      · rename_i ha
        rw [hlim] at ha; exact absurd ha (by decide)
      · xcut (.iCopy f σ rc a acc 0 b (At (x.F + 33096#64) (rc.1 + j)))
        · refine ⟨hE, live hL (SameBelow.refl _ _) rfl rfl rfl rfl hL.df rfl hL.r12 hL.r13 hL.ble, hT, by omega, hne0.resolve_right hend, by omega, rfl, rfl, hAW, rfl, ?_⟩
          rw [hrun, hje, slice_nil, conds_nil, ite_eq_left hfull]
        · show _ ⊨ BM x lo R ra t _ { f with W := f.W }
          rw [im_BM]; exact hm
        · show 20000 + (5200 - 0) < 30000 + (5200 - j)
          omega
  ·
    have hlim : (x.F + 241056#64).ult (At (x.F + 33096#64) (σ.pool.length + acc.length)) = true := by
      rw [lim_ult hE.fr.top (by omega)]; exact decide_eq_true (by omega)
    xstep 7
    · xcut (.fail f)
      · refine ⟨hE, ⟨hL.sp, hL.rbp, hL.r15, hL.r14, hL.df⟩, hL.st.lens, ?_⟩
        rw [hrun, conds_full hfull, kConds]
      · show _ ⊨ BM x lo R ra t (anyL (bas t)) { f with W := f.W }
        rw [← im_BM] at hm
        exact Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (im_any _ _ _ _ _ _ _ _)))) hm
      · show 0 < 30000 + (5200 - j)
        omega
    all_goals
      have ha : (x.F + 241056#64).ult (At (x.F + 33096#64) (σ.pool.length + acc.length)) = false := by assumption
      rw [hlim] at ha; exact absurd ha (by decide)

set_option maxHeartbeats 4000000 in
theorem r_iEach (hadd : addC.Meets (Kraken.Labels.label! "lvl_nf_add")) (f : Fr) (σ : St) (rc a : Nat × Nat) (D acc : List Piece) (i b : Nat) :
    Goal x d lo R ra t (.iEach f σ rc a D acc i b) := by
  xenter hk
  obtain ⟨hE, hL, hT, hi, hp, hDW, hAW, hrun⟩ := hpre
  have hsp := hL.sp
  have hbp : s.regs.rbp.toBitVec = x.F := by rw [hL.rbp]; exact hE.rbp
  have hws := stk hE
  have hlen := hL.st.wlen
  have hPO := pool_ok hE hlen
  have hrds := RdOK.of_wr hws
  have hain := hT.ain
  obtain ⟨har, hab⟩ := area hE
  rw [← hsp] at hrds hws har
  simp only [cutMem]
  rw [show f = { f with W := f.W } from rfl, im_BM]
  have hre := im_re (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + D.length))
    (cu := At (x.F + 33096#64) (σ.pool.length + D.length + acc.length)) (re := At (x.F + 33096#64) (σ.pool.length + D.length)) (W := f.W) hsp
  have hcu := im_cu (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + D.length))
    (cu := At (x.F + 33096#64) (σ.pool.length + D.length + acc.length)) (re := At (x.F + 33096#64) (σ.pool.length + D.length)) (W := f.W) hsp
  have ha0 := im_a0 (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + D.length))
    (cu := At (x.F + 33096#64) (σ.pool.length + D.length + acc.length)) (re := At (x.F + 33096#64) (σ.pool.length + D.length)) (W := f.W) hsp
  have ha1 := im_a1 (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + D.length))
    (cu := At (x.F + 33096#64) (σ.pool.length + D.length + acc.length)) (re := At (x.F + 33096#64) (σ.pool.length + D.length)) (W := f.W) hsp
  have hdr := drop_head hDW hi
  have hsl := slice_pcs hL.st hT.a hain
  xstep 6
  refine wpS_callP hadd ⟨x.F, f.W, σ.pool.length + D.length, acc.length, a.1, a.2, some (σ.pool.length + i), b⟩ lo (F := ImG x R ra t f rc a (At (x.F + 33096#64) (σ.pool.length + D.length))
    (At (x.F + 33096#64) (σ.pool.length + D.length + acc.length)) (At (x.F + 33096#64) (σ.pool.length + D.length))) ?_ hL.df har ?_ ?_ ?_
  · show _ ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ _
    rw [hsp, im_add]; exact entails_refl _
  · show lo.toNat + 56 + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hsp]; omega
  · exact ⟨hE.fr, hlen, hbp, rfl, rfl, rfl, rfl, hL.r12, by dsimp only; omega, hT.a, by dsimp only; omega, fun j hj => by cases hj; dsimp only; omega, hL.r13⟩
  · intro W6 s' hres
    obtain ⟨g12, gsb, hres⟩ := hres
    have g12 : s'.regs.r12 = s.regs.r12 := g12
    have gsb : SameBelow (5 * (σ.pool.length + D.length)) f.W W6 := gsb
    have hres : match addL (σ.pool.length + D.length) (pcAt f.W (σ.pool.length + i)) (pcs f.W (σ.pool.length + D.length) acc.length) (pcs f.W a.1 (a.2 - a.1)) b with
      | none => s'.regs.rax.toBitVec = 0#64
      | some (M, b') => s'.regs.rax.toBitVec = At (x.F + 33096#64) (σ.pool.length + D.length + M.length) ∧ s'.regs.r13.toBitVec.toNat = b' ∧ σ.pool.length + D.length + M.length < 5200 ∧
          pcs W6 (σ.pool.length + D.length) M.length = M := hres
    rw [hAW, ← hsl] at hres
    have hs6 : SameBelow (5 * σ.pool.length) f.W W6 := ⟨gsb.1, fun i hi => gsb.2 i (by omega)⟩
    have hDW6 : pcs W6 σ.pool.length D.length = D := by rw [gsb.pcs (Nat.le_refl _)]; exact hDW
    have e : memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* W6)) ∗ ImG x R ra t f rc a (At (x.F + 33096#64) (σ.pool.length + D.length))
        (At (x.F + 33096#64) (σ.pool.length + D.length + acc.length)) (At (x.F + 33096#64) (σ.pool.length + D.length))) = ((x.F + 33096#64) ↦₆₄* W6) ∗
        Im x lo R ra t f rc a (At (x.F + 33096#64) (σ.pool.length + D.length)) (At (x.F + 33096#64) (σ.pool.length + D.length + acc.length)) (At (x.F + 33096#64) (σ.pool.length + D.length)) := by
      rw [hsp, im_add]
    show wpS _ _ _ _ (Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* W6)) ∗ ImG x R ra t f rc a
      (At (x.F + 33096#64) (σ.pool.length + D.length)) (At (x.F + 33096#64) (σ.pool.length + D.length + acc.length)) (At (x.F + 33096#64) (σ.pool.length + D.length)))))
    rw [e]
    have hwcu := im_wcu (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + D.length))
      (cu := At (x.F + 33096#64) (σ.pool.length + D.length + acc.length)) (re := At (x.F + 33096#64) (σ.pool.length + D.length)) (W := W6) hsp s'.regs.rax.toBitVec
    have hde := im_de (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + D.length))
      (cu := s'.regs.rax.toBitVec) (re := At (x.F + 33096#64) (σ.pool.length + D.length)) (W := W6) hsp
    have hre6 := im_re (x := x) (lo := lo) (R := R) (ra := ra) (t := t) (f := f) (c := rc) (a := a) (de := At (x.F + 33096#64) (σ.pool.length + D.length))
      (cu := s'.regs.rax.toBitVec) (re := At (x.F + 33096#64) (σ.pool.length + D.length)) (W := W6) hsp
    unfold afterP
    cases ha : addL (σ.pool.length + D.length) (pcAt f.W (σ.pool.length + i)) acc (σ.slice a.1 a.2) b with
    | none =>
      rw [ha] at hres
      have hres : s'.regs.rax.toBitVec = 0#64 := hres
      xrun hk
      xcut (.fail { f with W := W6 })
      · refine ⟨hE, ⟨hL.sp, hL.rbp, hL.r15, hL.r14, rfl⟩, (hL.st.write hs6).lens, ?_⟩
        rw [hrun, hdr, each_cons, ha]
        rfl
      · show _ ⊨ BM x lo R ra t (anyL (bas t)) { f with W := W6 }
        rw [← im_BM] at hm
        exact Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (im_any _ _ _ _ _ _ _ _)))) hm
      · show 0 < 10000 + (D.length - i)
        omega
    | some q =>
      obtain ⟨M, b'⟩ := q
      rw [ha] at hres
      obtain ⟨g0, g13, gl, gM⟩ := hres
      have hne0' : s'.regs.rax.toBitVec ≠ 0#64 := by rw [g0]; exact At_ne_zero hPO.pos hPO.top (by omega)
      have hb' := (addL_ok ha (by rw [← hAW]; exact fit_pcs _ _ _) (by rw [hsl]; exact fit_pcs _ _ _)).2.1
      have h12 : s'.regs.r12.toBitVec + 40#64 = At (x.F + 33096#64) (σ.pool.length + (i + 1)) := by rw [g12, hL.r12, At_succ]; rfl
      have hq : s'.regs.r12.toBitVec + 40#64 = At (x.F + 33096#64) (σ.pool.length + D.length) ↔ i + 1 = D.length := by
        rw [h12, At_inj hPO.top (by omega) (by omega)]; omega
      xrun hk
      ·
        rename_i hc
        have hlt : i + 1 < D.length := by
          have : ¬ i + 1 = D.length := fun h => by rw [hq.mpr h] at hc; simp at hc
          omega
        xcut (.iEach { f with W := W6 } σ rc a D M (i + 1) b')
        · refine ⟨hE, live hL hs6 rfl rfl rfl rfl rfl rfl h12 g13 (Nat.le_trans hb' hL.ble), hT, hlt, gl, hDW6, gM, ?_⟩
          rw [hrun, hdr, each_cons, ha]
        · show _ ⊨ BM x lo R ra t _ { f with W := W6 }
          rw [im_BM, ← g0]; exact hm
        · show 10000 + (D.length - (i + 1)) < 10000 + (D.length - i)
          omega
      ·
        rename_i hc
        have hi1 : i + 1 = D.length := hq.mp hc
        have hN : pcs W6 σ.pool.length (D ++ M).length = D ++ M := by rw [List.length_append, pcs_append, hDW6, gM]
        have hNl : σ.pool.length + (D ++ M).length ≤ 5200 := by rw [List.length_append]; omega
        have hfit : ∀ p ∈ D ++ M, p.Fit := by rw [← hN]; exact fit_pcs _ _ _
        have hpl : (σ.pool ++ (D ++ M)).length = σ.pool.length + D.length + M.length := by rw [List.length_append, List.length_append]; omega
        xcut (.keep { f with W := W6 } { σ with pool := σ.pool ++ (D ++ M), b := b' } (σ.pool.length + D.length, σ.pool.length + D.length + M.length))
        · refine ⟨hE, ⟨⟨hL.sp, hL.rbp, hL.r15, hL.r14, rfl⟩, hL.rbx, ?_, g13, Nat.le_trans hb' hL.ble, ?_, Nf.Ok.grow hL.ok hfit hNl (Nat.le_trans hb' hL.ble), hL.new⟩, Nat.le_add_right _ _,
            ?_, ⟨rfl, g0⟩, ?_⟩
          · show s'.regs.rax.toBitVec = At (x.F + 33096#64) (σ.pool ++ (D ++ M)).length
            rw [hpl]; exact g0
          · exact (hL.st.write hs6).grow hN hNl b'
          · show σ.pool.length + D.length + M.length ≤ (σ.pool ++ (D ++ M)).length
            rw [hpl]; exact Nat.le_refl _
          · rw [hrun, hdr, each_cons, ha, hi1, List.drop_length]
            show kEach x.l σ D (each _ _ M [] b') = _
            rw [each, kEach, List.append_assoc]
        · show _ ⊨ BM x lo R ra t (anyL (bas t)) { f with W := W6 }
          rw [← im_BM] at hm
          exact Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (im_any _ _ _ _ _ _ _ _)))) hm
        · show 5000 < 10000 + (D.length - i)
          omega

end
end ConLecheX86.F2.Prove.Lvl.Nf.Imax
