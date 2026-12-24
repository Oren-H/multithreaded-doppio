import ConLecheX86.F2.Prove.F7.LitMajor
import ConLecheX86.F2.Prove.F7.LitMajorCode2
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.Nat.MulFour
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Store.BigPlace (limb0)
open ConLecheX86.F2.Prove.Nat.View (limbsAt limbsAt_take limbsAt_of_u64At arena_limbs arena_put putUs putUs_length unit_addr)
open ConLecheX86.F2.Prove.Nat.Mul (set4 words_four words_four_set)
open ConLecheX86.WordArrays (words_splitB)

namespace ConLecheX86.F2.Prove.F7.LitMajor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## Numbers and lists -/

theorem inv_copy {L D : List (BitVec 64)} {i : Nat} (hi : i < L.length) (hd : D.length = i) (h : limbVal D + 1 = limbVal (L.take i)) :
    limbVal (D ++ [L.getD i 0#64]) + 1 = limbVal (L.take (i + 1)) := by
  have h1 := inv_step' (b := 0#64) hi hd (by decide) (by rw [h]; simp)
  rw [BitVec.sub_zero] at h1
  rw [h1]; simp

theorem take_set4 {ws : List (BitVec 64)} {n : Nat} (h : n + 4 ≤ ws.length) (a b c d : BitVec 64) :
    (set4 ws n a b c d).take (n + 4) = (((ws.take n ++ [a]) ++ [b]) ++ [c]) ++ [d] := by
  unfold set4
  rw [show n + 4 = (n + 3) + 1 from rfl, take_set_succ _ (by simp only [List.length_set]; omega), show n + 3 = (n + 2) + 1 from rfl, take_set_succ _ (by simp only [List.length_set]; omega),
    show n + 2 = (n + 1) + 1 from rfl, take_set_succ _ (by simp only [List.length_set]; omega), take_set_succ _ (by omega)]

theorem inv_copy4 {L D : List (BitVec 64)} {i : Nat} (hi : i + 4 ≤ L.length) (hd : D.length = i) (h : limbVal D + 1 = limbVal (L.take i)) :
    limbVal ((((D ++ [L.getD i 0#64]) ++ [L.getD (i + 1) 0#64]) ++ [L.getD (i + 2) 0#64]) ++ [L.getD (i + 3) 0#64]) + 1 = limbVal (L.take (i + 4)) :=
  inv_copy (by omega) (by simp [hd]) (inv_copy (by omega) (by simp [hd]) (inv_copy (by omega) (by simp [hd]) (inv_copy (by omega) hd h)))

/-- **The borrow ends before the words do.** -/
theorem borrow_ends {D : List (BitVec 64)} {v k : Nat} (h1 : 1 ≤ v) (hd : D.length = k) (h : limbVal D + 1 = limbVal ((limbList k v).take k) + 2 ^ (64 * k))
    (hv : limbVal (limbList k v) = v) : False := by
  rw [List.take_of_length_le (by rw [limbList_length]; exact Nat.le_refl _), hv] at h
  have := limbVal_lt D
  rw [hd] at this
  omega

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The memory of the loops -/

/-- The view's cells beside the arena. -/
def KRest (x : KArgs V HD) (x' : KImg V) : SepProp :=
  ((x.S + 72#64) ↦₆₄ BitVec.ofNat 64 x'.img.top) ∗ ((x.S + 80#64) ↦₆₄ BitVec.ofNat 64 x'.img.limit) ∗ ((x.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x'.img.limit - 3)) ∗
    ConLecheX86.Prove.Store.HotCellsApp2 x.S x'.img.tapp ∗ ConLecheX86.Prove.Store.HotCellsLam2 x.S x'.img.tlam ∗ ConLecheX86.Prove.Store.HotCellsPi2 x.S x'.img.tpi ∗ V.T.cells x.S x'.tv ∗ V.envCells x.S x.B x'.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x'.hs ∗ V.keptCells x.S x.B x'.kept

omit [XHost] in
theorem kcells_us (x : KArgs V HD) (x' : KImg V) : KCells V x.S x.B x' = ((X86WP.Heap.pointsToWords32 x.B x'.img.us) ∗ KRest V x x') := by
  simp only [KCells, StoreCells2, KRest, sepConj_assoc]

variable {V} in
omit [XHost] in
/-- The literal's limbs in a list of units that holds them. -/
theorem limbs_at {g : LG V} {x : KArgs V HD} (hL : ∀ j, j < limbs g.v → u64At g.x.img.us (x.a.i + 10 + 2 * j) = (limbList (limbs g.v) g.v).getD j 0#64) :
    limbsAt g.x.img.us (x.a.i + 10) (limbs g.v) = limbList (limbs g.v) g.v := by
  have h := limbsAt_of_u64At (us := g.x.img.us) (L := limbList (limbs g.v) g.v) (a := x.a.i + 10) (by intro j hj; rw [limbList_length] at hj; exact hL j hj)
  rw [limbList_length] at h; exact h

omit [XHost] in
theorem ac_stack (A L C K W M D P F : SepProp) : (((A ∗ L ∗ C) ∗ K) ∗ W ∗ M ∗ D ∗ P ∗ F) = (L ∗ D ∗ A ∗ C ∗ K ∗ W ∗ M ∗ P ∗ F) := by ac_rfl

omit [XHost] in
theorem ac_place (A L C D E K W M F : SepProp) : ((((A ∗ L ∗ C) ∗ D ∗ E) ∗ K) ∗ W ∗ M ∗ F) = (L ∗ D ∗ A ∗ C ∗ E ∗ K ∗ W ∗ M ∗ F) := by ac_rfl

omit [XHost] in
/-- **The loops' memory: the literal's limbs, the words, a frame**, for any words of the same number. -/
theorem lmem_split {x : KArgs V HD} {R : SepProp} {ra : Int64} {t : MachineData} {g : LG V} {d sp bp : BitVec 64} (hd : Dst V x g d sp bp)
    (htop : @LE.le Nat _ (x.a.i + 10 + 2 * limbs g.v) g.x.img.top) (hcap : g.x.img.top ≤ g.x.img.us.length)
    (hL : limbsAt g.x.img.us (x.a.i + 10) (limbs g.v) = limbList (limbs g.v) g.v) :
    ∃ Fr : SepProp, ∀ buf' : List (BitVec 64), buf'.length = limbs g.v →
      LMem V x R ra t { g with buf := buf' } sp bp = (((x.B + BitVec.ofNat 64 (4 * (x.a.i + 10))) ↦₆₄* limbList (limbs g.v) g.v) ∗ (d ↦₆₄* buf') ∗ Fr) := by
  obtain ⟨σ', x', φ', v, pl, buf0⟩ := g
  dsimp only at htop hcap hL ⊢
  cases pl with
  | false =>
    obtain ⟨rfl, -, -⟩ := hd
    refine ⟨?Fr, fun buf' _ => ?_⟩
    · exact (X86WP.Heap.pointsToWords32 x.B (x'.img.us.take (x.a.i + 10))) ∗
        (X86WP.Heap.pointsToWords32 (x.B + BitVec.ofNat 64 (4 * (x.a.i + 10)) + BitVec.ofNat 64 (8 * limbs v)) (x'.img.us.drop (x.a.i + 10 + 2 * limbs v))) ∗ KRest V x x' ∗
        (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ') ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
        memRegion x.lo (d.toNat - x.lo.toNat) ∗ memRegion (d + BitVec.ofNat 64 (8 * limbs v)) (16 * ((8 * limbs v + 15) / 16) - 8 * limbs v) ∗ FrW t ra bp R
    · show (KCells V x.S x.B x' ∗ _ ∗ _ ∗ (d ↦₆₄* buf') ∗ _ ∗ _) = _
      rw [kcells_us, arena_limbs x.B x'.img.us (x.a.i + 10) (limbs v) (by omega), hL]
      exact ac_stack _ _ _ _ _ _ _ _ _
  | true =>
    obtain ⟨hd, hroom, rfl⟩ := hd
    dsimp only at hd hroom
    have h0 : x'.img.top ≤ limb0 x'.img := top_le_limb0 _
    refine ⟨?Fr2, fun buf' hb => ?_⟩
    · exact (X86WP.Heap.pointsToWords32 x.B ((x'.img.us.take (limb0 x'.img)).take (x.a.i + 10))) ∗
        (X86WP.Heap.pointsToWords32 (x.B + BitVec.ofNat 64 (4 * (x.a.i + 10)) + BitVec.ofNat 64 (8 * limbs v)) ((x'.img.us.take (limb0 x'.img)).drop (x.a.i + 10 + 2 * limbs v))) ∗
        (X86WP.Heap.pointsToWords32 (x.B + BitVec.ofNat 64 (4 * limb0 x'.img) + BitVec.ofNat 64 (8 * limbs v)) (x'.img.us.drop (limb0 x'.img + 2 * limbs v))) ∗ KRest V x x' ∗
        (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ') ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
        memRegion x.lo (sp.toNat - x.lo.toNat) ∗ FrW t ra sp R
    · show (KCells V x.S x.B (x'.putAt buf') ∗ _ ∗ _ ∗ _) = _
      rw [kcells_us]
      show (((X86WP.Heap.pointsToWords32 x.B (putUs x'.img.us (limb0 x'.img) buf')) ∗ KRest V x x') ∗ _ ∗ _ ∗ _) = _
      rw [arena_put x.B x'.img.us (limb0 x'.img) buf' (by rw [hb]; exact hroom), hb,
        arena_limbs x.B (x'.img.us.take (limb0 x'.img)) (x.a.i + 10) (limbs v) (by rw [List.length_take]; omega), limbsAt_take (by omega), hL, hd, unit_addr]
      exact ac_place _ _ _ _ _ _ _ _ _

/-! ## The access facts -/

variable {V K} in
/-- The words at `rsi` may be written. -/
theorem dst_wr {n : Nat} {x : KArgs V HD} {t s : MachineData} {g : LG V} (h : LR V n x t g s) : WrOK s.regs.rsi.toBitVec (8 * limbs g.v) := by
  obtain ⟨⟨hbp, -, -⟩, ⟨-, ⟨-, -, -, -, -, hlim, hacc, harea, hge, -⟩, -, hbig, -, hrep, hG, -, -, -, htop, -⟩, -, hd, -⟩ := h
  obtain ⟨σ', x', φ', v, pl, buf⟩ := g
  dsimp only at *
  have hT := t.regs.rsp.toBitVec.isLt
  have hsl : cStackSlack = 331776 := rfl
  have hbpn : s.regs.rbp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  cases pl with
  | false =>
    obtain ⟨hd, hsp, hls⟩ := hd
    dsimp only at hd hsp hls
    rw [hd]
    refine WrOK.within harea.2.2 ?_
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub]
    omega
  | true =>
    obtain ⟨hd, hroom, -⟩ := hd
    dsimp only at hd hroom
    have hP := (hacc.of_geom hG).1.wr
    have hfl := hrep.1.floor
    have htl := top_le_limb0 x'.img
    have hlenB : x'.img.us.length ≤ 2 ^ 32 := by rw [hrep.1.arena.len]; exact hrep.1.wf2.cap_le
    refine hP.off ?_ ?_ hlenB <;> rw [hd, unit_addr, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat] <;> omega

variable {V K} in
/-- The literal's limbs may be read. -/
theorem src_rd {n : Nat} {x : KArgs V HD} {t s : MachineData} {g : LG V} (h : LR V n x t g s) :
    RdOK (x.B + BitVec.ofNat 64 (4 * (x.a.i + 10))) (8 * limbs g.v) := by
  obtain ⟨-, ⟨-, ⟨-, -, -, -, -, -, hacc, -, -, -⟩, -, -, -, hrep, hG, -, -, -, htop, -⟩, -, -, -⟩ := h
  have hB : RdOK x.B (4 * g.x.img.us.length) := (hacc.of_geom hG).1.2.1
  have hlen := hrep.1.arena.len
  have h1 := hrep.1.wf2.top_le
  have h2 := hrep.1.wf2.cap_le
  refine RdOK.within hB ?_
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

variable {V K} in
/-- Another state and other words, the loops' registers the same. -/
theorem LR.keep {n : Nat} {x : KArgs V HD} {t s s' : MachineData} {g : LG V} (h : LR V n x t g s) {buf' : List (BitVec 64)} (hb : buf'.length = limbs g.v)
    (a : s'.df = s.df) (b : Kept s s') (c : s'.regs.r13 = s.regs.r13) (d : s'.regs.r14 = s.regs.r14) (e : s'.regs.r15 = s.regs.r15) (f : s'.regs.rbp = s.regs.rbp)
    (i : s'.regs.rdx = s.regs.rdx) (j : s'.regs.rsi = s.regs.rsi) (l : s'.regs.rsp = s.regs.rsp) (o : s'.regs.rbx = s.regs.rbx) (p : s'.regs.r12 = s.regs.r12) : LR V n x t { g with buf := buf' } s' := by
  obtain ⟨⟨h1, h6, h7⟩, ⟨⟨f1, f2, f3, f4, f5⟩, h2⟩, h3, h4, -⟩ := h
  refine ⟨⟨(congrArg _ f).trans h1, by rw [o]; exact h6, by rw [p]; exact h7⟩, ⟨⟨a.trans f1, ⟨b.1.trans f2.1, b.2.1.trans f2.2.1, b.2.2.1.trans f2.2.2.1, b.2.2.2.trans f2.2.2.2⟩, c.trans f3, d.trans f4, e.trans f5⟩, h2⟩,
    (congrArg _ i).trans h3, ?_, hb⟩
  rw [j, l, f]; exact h4

omit [XHost] in
theorem reg_at {a j : BitVec 64} {i : Nat} (hj : j.toNat = i) : a + BitVec.ofNat 64 (8 * i) = a + j * 8#64 := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

/-! ## The loops -/

variable {V K} in
/-- What the loops' regions start from. -/
theorem loop_facts {n : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s : MachineData} {g : LG V} (h : LR V n x t g s)
    (hdi : s.regs.rdi.toBitVec = x.B + BitVec.ofNat 64 (4 * (x.a.i + 10))) :
    2 ≤ limbs g.v ∧ limbs g.v < 2 ^ 32 ∧ s.regs.rdx.toBitVec.toNat = limbs g.v ∧ limbVal (limbList (limbs g.v) g.v) = g.v ∧ 1 ≤ g.v ∧ (limbList (limbs g.v) g.v).length = limbs g.v ∧
      ∃ Fr : SepProp, ∀ buf' : List (BitVec 64), buf'.length = limbs g.v →
        LMem V x R ra t { g with buf := buf' } s.regs.rsp.toBitVec s.regs.rbp.toBitVec =
          ((s.regs.rdi.toBitVec ↦₆₄* limbList (limbs g.v) g.v) ∗ (s.regs.rsi.toBitVec ↦₆₄* buf') ∗ Fr) := by
  obtain ⟨-, ⟨-, -, -, hbig, -, hrep, -, -, -, -, htop, hL⟩, hdx, hd, -⟩ := h
  have h1 := hrep.1.wf2.top_le
  have h2 := hrep.1.wf2.cap_le
  have hlen := hrep.1.arena.len
  have hit := hrep.1.top
  have hk32 : limbs g.v < 2 ^ 32 := by omega
  refine ⟨(limbs_big hbig).1, hk32, by rw [hdx, BitVec.toNat_ofNat]; omega, limbList_big hbig, by omega, limbList_length _ _, ?_⟩
  rw [hdi]
  exact lmem_split V hd (by omega) (by omega) (limbs_at hL)

variable {V} in
omit [XHost] in
theorem inv_borrow {g : LG V} {i : Nat} {L : List (BitVec 64)} (hLd : limbList (limbs g.v) g.v = L) (hik : i < limbs g.v) (hb : g.buf.length = limbs g.v) (h : Inv g i 1) :
    Inv { g with buf := g.buf.set i (L.getD i 0#64 - 1#64) } (i + 1) (if (L.getD i 0#64).toNat < 1 then 1 else 0) := by
  subst hLd
  unfold Inv at h ⊢
  show limbVal ((g.buf.set i _).take (i + 1)) + 1 = _
  rw [take_set_succ _ (by omega)]
  exact inv_step' (b := 1#64) (by rw [limbList_length]; exact hik) (by rw [List.length_take]; omega) (by decide) h

variable {V} in
omit [XHost] in
/-- With a borrow left, the words are not at their end. -/
theorem borrow_lt {g : LG V} {i : Nat} (hbig : 2 ^ 64 ≤ g.v) (hik : i ≤ limbs g.v) (hb : g.buf.length = limbs g.v) (h : Inv g i 1) : i < limbs g.v := by
  rcases Nat.lt_or_ge i (limbs g.v) with h1 | h1
  · exact h1
  · obtain rfl : i = limbs g.v := Nat.le_antisymm hik h1
    unfold Inv at h
    rw [List.take_of_length_le (Nat.le_of_eq hb), Nat.one_mul] at h
    exact (borrow_ends (by omega) hb h (limbList_big hbig)).elim

omit [XHost] in
/-- `subq $1, %rax` borrows when the limb is 0. -/
theorem ult_one {w : BitVec 64} : BitVec.ult w 1#64 = true ↔ w.toNat < 1 := by simp [BitVec.ult]

set_option maxHeartbeats 4000000 in
theorem r_borrow {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG V) (i : Nat) :
    (cuts V K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t) (.borrow g i) := by
  xenter hk
  obtain ⟨hLR, hdi, hcx, hik, hinv⟩ := hpre
  obtain ⟨-, hk32, hdxn, -, -, hLl, Fr, hFr⟩ := loop_facts (R := R) (ra := ra) hLR hdi
  have hbl := hLR.2.2.2.2
  have hwr : WrOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := by
    rw [← reg_at hcx]; exact (dst_wr hLR).sub (8 * i) 8 (by omega)
  have hrd : RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := by
    rw [← reg_at hcx, hdi]; exact (src_rd hLR).sub (8 * i) 8 (by omega)
  obtain ⟨L, hLd⟩ : ∃ L, limbList (limbs g.v) g.v = L := ⟨_, rfl⟩
  rw [hLd] at hLl hFr
  have h0 : LMem V x R ra t g s.regs.rsp.toBitVec s.regs.rbp.toBitVec = _ := hFr g.buf hbl
  have hLi : s.regs.rcx.toBitVec.toNat < L.length := by omega
  have hbi : s.regs.rcx.toBitVec.toNat < g.buf.length := by omega
  rw [h0, words_splitB _ s.regs.rcx.toBitVec _ hLi, words_splitB _ s.regs.rcx.toBitVec g.buf hbi]
  clear h0
  have hc1 : (s.regs.rcx.toBitVec + 1#64).toNat = i + 1 := by rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; omega
  have hc5 : (s.regs.rcx.toBitVec + 5#64).toNat = i + 1 + 4 := by rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; omega
  have hl' : (g.buf.set i (L.getD i 0#64 - 1#64)).length = limbs g.v := by rw [List.length_set]; exact hbl
  xrun hk
  ·
    rename_i hc
    have h1 := inv_borrow hLd hik hbl hinv
    rw [hcx] at hc
    rw [ite_eq_left (ult_one.1 hc)] at h1
    xcut (.borrow { g with buf := g.buf.set i (L.getD i 0#64 - 1#64) } (i + 1))
    · exact ⟨LR.keep hLR hl' rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hdi, hc1, borrow_lt (g := { g with buf := g.buf.set i (L.getD i 0#64 - 1#64) }) hLR.2.1.2.2.2.1 hik hl' h1, h1⟩
    · show _ ⊨ LMem V x R ra t { g with buf := g.buf.set i (L.getD i 0#64 - 1#64) } s.regs.rsp.toBitVec s.regs.rbp.toBitVec
      rw [hFr _ hl', words_splitB _ s.regs.rcx.toBitVec _ hLi, ← hcx, words_set_split _ s.regs.rcx.toBitVec g.buf hbi]
      xsep hm
    · show 2 * (limbs g.v - (i + 1)) + 2 < 2 * (limbs g.v - i) + 2
      omega
  ·
    rename_i hc hc2
    have h1 := inv_borrow hLd hik hbl hinv
    rw [hcx] at hc
    rw [ite_eq_right (fun h => by rw [ult_one.2 h] at hc; exact Bool.noConfusion hc)] at h1
    xcut (.rest { g with buf := g.buf.set i (L.getD i 0#64 - 1#64) } (i + 1))
    · exact ⟨LR.keep hLR hl' rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hdi, hc1, hik, h1⟩
    · show _ ⊨ LMem V x R ra t { g with buf := g.buf.set i (L.getD i 0#64 - 1#64) } s.regs.rsp.toBitVec s.regs.rbp.toBitVec
      rw [hFr _ hl', words_splitB _ s.regs.rcx.toBitVec _ hLi, ← hcx, words_set_split _ s.regs.rcx.toBitVec g.buf hbi]
      xsep hm
    · show 2 * (limbs g.v - (i + 1)) + 2 < 2 * (limbs g.v - i) + 2
      omega
  ·
    rename_i hc hc2
    have h1 := inv_borrow hLd hik hbl hinv
    rw [hcx] at hc
    rw [ite_eq_right (fun h => by rw [ult_one.2 h] at hc; exact Bool.noConfusion hc)] at h1
    have h4 : i + 1 + 4 ≤ limbs g.v := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hc2
      rw [hc5, hdxn] at hc2; exact hc2
    xcut (.four { g with buf := g.buf.set i (L.getD i 0#64 - 1#64) } (i + 1))
    · exact ⟨LR.keep hLR hl' rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hdi, hc1, hc5, h4, h1⟩
    · show _ ⊨ LMem V x R ra t { g with buf := g.buf.set i (L.getD i 0#64 - 1#64) } s.regs.rsp.toBitVec s.regs.rbp.toBitVec
      rw [hFr _ hl', words_splitB _ s.regs.rcx.toBitVec _ hLi, ← hcx, words_set_split _ s.regs.rcx.toBitVec g.buf hbi]
      xsep hm
    · show 2 * (limbs g.v - (i + 1)) + 2 < 2 * (limbs g.v - i) + 2
      omega

variable {V} in
omit [XHost] in
theorem inv_rest {g : LG V} {i : Nat} {L : List (BitVec 64)} (hLd : limbList (limbs g.v) g.v = L) (hik : i < limbs g.v) (hb : g.buf.length = limbs g.v) (h : Inv g i 0) :
    Inv { g with buf := g.buf.set i (L.getD i 0#64) } (i + 1) 0 := by
  subst hLd
  unfold Inv at h ⊢
  rw [Nat.zero_mul, Nat.add_zero] at h ⊢
  show limbVal ((g.buf.set i _).take (i + 1)) + 1 = _
  rw [take_set_succ _ (by omega)]
  exact inv_copy (by rw [limbList_length]; exact hik) (by rw [List.length_take]; omega) h

variable {V} in
omit [XHost] in
theorem inv_four {g : LG V} {i : Nat} {L : List (BitVec 64)} (hLd : limbList (limbs g.v) g.v = L) (hik : i + 4 ≤ limbs g.v) (hb : g.buf.length = limbs g.v) (h : Inv g i 0) :
    Inv { g with buf := set4 g.buf i (L.getD i 0#64) (L.getD (i + 1) 0#64) (L.getD (i + 2) 0#64) (L.getD (i + 3) 0#64) } (i + 4) 0 := by
  subst hLd
  unfold Inv at h ⊢
  rw [Nat.zero_mul, Nat.add_zero] at h ⊢
  show limbVal ((set4 g.buf i _ _ _ _).take (i + 4)) + 1 = _
  rw [take_set4 (by omega)]
  exact inv_copy4 (by rw [limbList_length]; exact hik) (by rw [List.length_take]; omega) h

set_option maxHeartbeats 4000000 in
theorem r_rest {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG V) (i : Nat) :
    (cuts V K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t) (.rest g i) := by
  xenter hk
  obtain ⟨hLR, hdi, hcx, hik, hinv⟩ := hpre
  obtain ⟨-, hk32, hdxn, -, -, hLl, Fr, hFr⟩ := loop_facts (R := R) (ra := ra) hLR hdi
  have hbl := hLR.2.2.2.2
  rcases Nat.lt_or_ge i (limbs g.v) with hlt | hge
  · have hwr : WrOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := by
      rw [← reg_at hcx]; exact (dst_wr hLR).sub (8 * i) 8 (by omega)
    have hrd : RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := by
      rw [← reg_at hcx, hdi]; exact (src_rd hLR).sub (8 * i) 8 (by omega)
    obtain ⟨L, hLd⟩ : ∃ L, limbList (limbs g.v) g.v = L := ⟨_, rfl⟩
    rw [hLd] at hLl hFr
    have h0 : LMem V x R ra t g s.regs.rsp.toBitVec s.regs.rbp.toBitVec = _ := hFr g.buf hbl
    have hLi : s.regs.rcx.toBitVec.toNat < L.length := by omega
    have hbi : s.regs.rcx.toBitVec.toNat < g.buf.length := by omega
    rw [h0, words_splitB _ s.regs.rcx.toBitVec _ hLi, words_splitB _ s.regs.rcx.toBitVec g.buf hbi]
    clear h0
    have hc1 : (s.regs.rcx.toBitVec + 1#64).toNat = i + 1 := by rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; omega
    have hl' : (g.buf.set i (L.getD i 0#64)).length = limbs g.v := by rw [List.length_set]; exact hbl
    have hne : (s.regs.rcx.toBitVec == s.regs.rdx.toBitVec) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have := congrArg BitVec.toNat e
      omega
    xrun hk
    xcut (.rest { g with buf := g.buf.set i (L.getD i 0#64) } (i + 1))
    · exact ⟨LR.keep hLR hl' rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hdi, hc1, hlt, inv_rest hLd hlt hbl hinv⟩
    · show _ ⊨ LMem V x R ra t { g with buf := g.buf.set i (L.getD i 0#64) } s.regs.rsp.toBitVec s.regs.rbp.toBitVec
      rw [hFr _ hl', words_splitB _ s.regs.rcx.toBitVec _ hLi, ← hcx, words_set_split _ s.regs.rcx.toBitVec g.buf hbi]
      xsep hm
    · show 2 * (limbs g.v - (i + 1)) + 2 < 2 * (limbs g.v - i) + 2
      omega
  · have hie : i = limbs g.v := Nat.le_antisymm hik hge
    have he : s.regs.rcx.toBitVec = s.regs.rdx.toBitVec := BitVec.eq_of_toNat_eq (by rw [hcx, hdxn, hie])
    xrun hk
    xcut (.done g)
    · refine ⟨LR.keep (buf' := g.buf) hLR hbl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
      have h := hinv
      unfold Inv at h
      rw [hie, List.take_of_length_le (Nat.le_of_eq hbl), List.take_of_length_le (Nat.le_of_eq hLl), Nat.zero_mul, Nat.add_zero, limbList_big hLR.2.1.2.2.2.1] at h
      omega
    · exact hm
    · show 1 < 2 * (limbs g.v - i) + 2
      omega

set_option maxHeartbeats 4000000 in
theorem r_four {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG V) (i : Nat) :
    (cuts V K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t) (.four g i) := by
  xenter hk
  obtain ⟨hLR, hdi, hcx, h8, hik, hinv⟩ := hpre
  obtain ⟨-, hk32, hdxn, -, -, hLl, Fr, hFr⟩ := loop_facts (R := R) (ra := ra) hLR hdi
  have hbl := hLR.2.2.2.2
  have hW : ∀ c : Nat, c < 4 → WrOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 8#64 + BitVec.ofNat 64 (8 * c)) 8 := by
    intro c hc
    rw [← reg_at hcx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact (dst_wr hLR).sub (8 * i + 8 * c) 8 (by omega)
  have hR : ∀ c : Nat, c < 4 → RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + BitVec.ofNat 64 (8 * c)) 8 := by
    intro c hc
    rw [← reg_at hcx, hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact (src_rd hLR).sub (8 * i + 8 * c) 8 (by omega)
  have hw0 : WrOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := by have := hW 0 (by decide); simpa using this
  have hw1 : WrOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64) 8 := hW 1 (by decide)
  have hw2 : WrOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64) 8 := hW 2 (by decide)
  have hw3 : WrOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 24#64) 8 := hW 3 (by decide)
  have hr0 : RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := by have := hR 0 (by decide); simpa using this
  have hr1 : RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64) 8 := hR 1 (by decide)
  have hr2 : RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64) 8 := hR 2 (by decide)
  have hr3 : RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 24#64) 8 := hR 3 (by decide)
  clear hW hR
  obtain ⟨L, hLd⟩ : ∃ L, limbList (limbs g.v) g.v = L := ⟨_, rfl⟩
  rw [hLd] at hLl hFr
  have h0 : LMem V x R ra t g s.regs.rsp.toBitVec s.regs.rbp.toBitVec = _ := hFr g.buf hbl
  have eL := words_four s.regs.rdi.toBitVec s.regs.rdi.toBitVec s.regs.rcx.toBitVec L 0 (by simp) (by omega)
  have eB := words_four s.regs.rsi.toBitVec s.regs.rsi.toBitVec s.regs.rcx.toBitVec g.buf 0 (by simp) (by omega)
  have eS := words_four_set s.regs.rsi.toBitVec s.regs.rsi.toBitVec s.regs.rcx.toBitVec g.buf 0 (by simp) (by omega)
    (L.getD i 0#64) (L.getD (i + 1) 0#64) (L.getD (i + 2) 0#64) (L.getD (i + 3) 0#64)
  rw [Nat.zero_add, hcx] at eL eB eS
  rw [h0, eL, eB]
  clear h0 eB
  have hc4 : (s.regs.r8.toBitVec + 4#64).toNat = i + 4 + 4 := by rw [BitVec.toNat_add, h8]; simp only [BitVec.toNat_ofNat]; omega
  have hl' : (set4 g.buf i (L.getD i 0#64) (L.getD (i + 1) 0#64) (L.getD (i + 2) 0#64) (L.getD (i + 3) 0#64)).length = limbs g.v := by
    simp only [set4, List.length_set]; exact hbl
  xrun hk
  ·
    rename_i hc
    have h4 : i + 4 + 4 ≤ limbs g.v := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hc
      rw [hc4, hdxn] at hc; exact hc
    xcut (.four { g with buf := set4 g.buf i (L.getD i 0#64) (L.getD (i + 1) 0#64) (L.getD (i + 2) 0#64) (L.getD (i + 3) 0#64) } (i + 4))
    · exact ⟨LR.keep hLR hl' rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hdi, h8, hc4, h4, inv_four hLd hik hbl hinv⟩
    · show _ ⊨ LMem V x R ra t { g with buf := set4 g.buf i (L.getD i 0#64) (L.getD (i + 1) 0#64) (L.getD (i + 2) 0#64) (L.getD (i + 3) 0#64) } s.regs.rsp.toBitVec s.regs.rbp.toBitVec
      rw [hFr _ hl', eL, ← eS]
      xsep hm
    · show 2 * (limbs g.v - (i + 4)) + 2 < 2 * (limbs g.v - i) + 2
      omega
  ·
    xcut (.rest { g with buf := set4 g.buf i (L.getD i 0#64) (L.getD (i + 1) 0#64) (L.getD (i + 2) 0#64) (L.getD (i + 3) 0#64) } (i + 4))
    · exact ⟨LR.keep hLR hl' rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hdi, h8, hik, inv_four hLd hik hbl hinv⟩
    · show _ ⊨ LMem V x R ra t { g with buf := set4 g.buf i (L.getD i 0#64) (L.getD (i + 1) 0#64) (L.getD (i + 2) 0#64) (L.getD (i + 3) 0#64) } s.regs.rsp.toBitVec s.regs.rbp.toBitVec
      rw [hFr _ hl', eL, ← eS]
      xsep hm
    · show 2 * (limbs g.v - (i + 4)) + 2 < 2 * (limbs g.v - i) + 2
      omega

end Region

end ConLecheX86.F2.Prove.F7.LitMajor
