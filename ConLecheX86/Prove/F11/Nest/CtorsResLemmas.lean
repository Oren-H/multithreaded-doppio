import ConLecheX86.Prove.F11.Leaf.CloseTele
import ConLecheX86.Prove.F11.WalkArena

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F11.Nest.CtorsResL

open ConLecheX86.Prove.F11.Leaf.CloseTele (region_words32 words32_region)

/-- **The size the text computes** (`leaq 15(,%rax,4), %rcx; andq $-16, %rcx`), at a count `n` with `4 n + 15` in
range. -/
theorem size_bv (x : BitVec 64) (n : Nat) (hx : x.toNat = n) (hn : 4 * n + 15 < 2 ^ 64) :
    (x * 4#64 + 15#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (16 * ((4 * n + 15) / 16)) := by
  apply BitVec.eq_of_toNat_eq
  have h4 : (x * 4#64 + 15#64).toNat = 4 * n + 15 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hx]; lia
  rw [ConLecheX86.Prove.F11.and_m16_toNat', h4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]

/-- **The buffer carved** from the top of the stack area below `r`: `4 n` bytes for the `n` cells, the pad up to `c`,
the rest of the area. -/
theorem carve4 {lo r : BitVec 64} {n c : Nat} (hc : 4 * n ≤ c) (h : lo.toNat + c ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) ⊢
      memRegion (r - BitVec.ofNat 64 c) (4 * n) ∗
        memRegion (r - BitVec.ofNat 64 c + BitVec.ofNat 64 (4 * n)) (c - 4 * n) ∗
        memRegion lo ((r - BitVec.ofNat 64 c).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := c) h]
  have e1 : r.toNat - c - lo.toNat = (r - BitVec.ofNat 64 c).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1]
  have e2 := memRegion_split (r - BitVec.ofNat 64 c) (4 * n) (c - 4 * n) (by lia)
  rw [show 4 * n + (c - 4 * n) = c by lia] at e2
  rw [e2, sepConj_assoc]
  exact entails_refl _

/-- **The buffer given back** to the stack area: the `n` written cells, the pad, the rest of the area. -/
theorem uncarve4 {lo r : BitVec 64} {n c : Nat} {ws : List (BitVec 32)} (hc : 4 * n ≤ c)
    (h : lo.toNat + c ≤ r.toNat) (hl : ws.length = n) :
    X86WP.Heap.pointsToWords32 (r - BitVec.ofNat 64 c) ws ∗
        memRegion (r - BitVec.ofNat 64 c + BitVec.ofNat 64 (4 * n)) (c - 4 * n) ∗
        memRegion lo ((r - BitVec.ofNat 64 c).toNat - lo.toNat) ⊢
      memRegion lo (r.toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := c) h]
  have e1 : r.toNat - c - lo.toNat = (r - BitVec.ofNat 64 c).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1]
  have e2 := memRegion_split (r - BitVec.ofNat 64 c) (4 * n) (c - 4 * n) (by lia)
  rw [show 4 * n + (c - 4 * n) = c by lia] at e2
  rw [e2, sepConj_assoc]
  refine sepConj_mono_left ?_
  have := words32_region (r - BitVec.ofNat 64 c) ws (by lia)
  rwa [hl] at this

/-- **The buffer's two tests** (`movq %rsp, %rax; subq 56(%r14), %rax; jb cl_exhausted; cmpq %rcx, %rax;
jb cl_exhausted`), neither taken: the buffer of `c` bytes below `r` stays at or above the limit, as numbers. -/
theorem stack_tests {r lim c : BitVec 64} (h1 : r.ult lim = false) (h2 : (r - lim).ult c = false) :
    lim.toNat + c.toNat ≤ r.toNat ∧ (r - c).toNat = r.toNat - c.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
  have hsub : (r - lim).toNat = r.toNat - lim.toNat := by
    simp only [BitVec.toNat_sub]; have := lim.isLt; lia
  have hle : lim.toNat + c.toNat ≤ r.toNat := by lia
  refine ⟨hle, ?_⟩
  simp only [BitVec.toNat_sub]; have := c.isLt; have := r.isLt; lia

/-- The buffer's size as a register value, as a number. -/
theorem ofNat_toNat_small {c : Nat} (hc : c < 2 ^ 64) : (BitVec.ofNat 64 c).toNat = c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-! ## Carving the buffer in a WP goal -/

/-- **Carving the buffer in a WP goal** (`ib_close_tele`'s `wpS_carve` with `n` cells and the size `cn` a
parameter): the stack area `[lo, r)` of the memory becomes `4 n` bytes at `r - c`, the pad, and the rest of the
area. `spine_fill` takes the `4 n` bytes as its `memRegion` (`spineFillG`'s `inc`). -/
theorem wpS_carve4 [XHost] {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {lo r c : BitVec 64} {n cn : Nat}
    (hc4 : 4 * n ≤ cn) (h : lo.toNat + cn ≤ r.toNat) (hc : c = BitVec.ofNat 64 cn)
    (hP : P ⊢ memRegion lo (r.toNat - lo.toNat) ∗ F)
    (hw : X86WP.wpS p Q E s (SepProp.Satisfies ((memRegion (r - c) (4 * n) ∗
        memRegion (r - c + BitVec.ofNat 64 (4 * n)) (cn - 4 * n) ∗
        memRegion lo ((r - c).toNat - lo.toNat)) ∗ F))) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  subst hc
  exact ConLecheX86.Prove.F11.Leaf.CloseTele.wpS_ent (entails_trans hP (sepConj_mono_left (carve4 hc4 h))) hw

/-! ## Words read at an index -/

theorem words32_cellB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length)
    (hb : 4 * vs.length < 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a vs = ((a + j * 4#64) ↦₃₂ vs.getD j.toNat 0#32) ∗
      (X86WP.Heap.pointsToWords32 a (vs.take j.toNat) ∗
        X86WP.Heap.pointsToWords32 (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1))) := by
  have e : BitVec.ofNat 64 (4 * j.toNat) = j * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  rw [X86WP.Heap.WordList.words32_cell a vs j.toNat hj, e]

/-- The `j`-th u32 of a list of handles below `2 ^ 32`, zero-extended: the handle. -/
theorem cell_handle (hs : List Nat) (j : Nat) (hj : j < hs.length) (h32 : ∀ h ∈ hs, h < 2 ^ 32) :
    (BitVec.setWidth 64 ((hs.map (BitVec.ofNat 32)).getD j 0#32)).toNat = hs[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  simp only [Option.map_some, Option.getD_some, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := h32 _ (List.getElem_mem hj)
  lia

theorem cw_at01 (C : BitVec 64) (cw : List (BitVec 64)) (h : cw.length = 11) :
    (C ↦₆₄ᵣ* cw) = (C ↦₆₄ᵣ cw.getD 0 0#64) ∗ ((C + 8#64) ↦₆₄ᵣ cw.getD 1 0#64) ∗
      ((C + 16#64) ↦₆₄ᵣ* cw.drop 2) := by
  match cw, h with
  | c0 :: c1 :: rest, _ =>
    rw [pointsToWords64RO_cons, pointsToWords64RO_cons, show C + 8#64 + 8#64 = C + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    rfl

theorem fw_at012 (F : BitVec 64) (fw : List (BitVec 64)) (h : fw.length = 11) :
    (F ↦₆₄* fw) = (F ↦₆₄ fw.getD 0 0#64) ∗ ((F + 8#64) ↦₆₄ fw.getD 1 0#64) ∗
      ((F + 16#64) ↦₆₄ fw.getD 2 0#64) ∗ ((F + 24#64) ↦₆₄* fw.drop 3) := by
  match fw, h with
  | c0 :: c1 :: c2 :: rest, _ =>
    rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons,
      show F + 8#64 + 8#64 = F + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show F + 16#64 + 8#64 = F + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    rfl

/-! ## A read-only handle list's facts -/

/-- **A read-only handle list holds u32 handles** (`HsRO`'s pure part): every handle is below `2 ^ 32`, and the list
may be read. -/
theorem hsRO_facts [XHost] {m : DataMem} {L : BitVec 64} {hs : List Nat} {F : SepProp}
    (hm : m ⊨ ConLecheX86.Prove.F11.HsRO L hs ∗ F) : (∀ h ∈ hs, h < 2 ^ 32) ∧ RdOK L (4 * hs.length) := by
  unfold ConLecheX86.Prove.F11.HsRO at hm
  rw [sepExists_sepConj] at hm
  obtain ⟨hh, ⟨vs, hvs⟩, hk⟩ := hm
  dsimp only at hvs
  rw [sepConj_assoc, pure_sepConj] at hvs
  obtain ⟨⟨hmap, hrd⟩, -⟩ := hvs
  refine ⟨?_, ?_⟩
  · intro h hh'
    rw [← hmap] at hh'
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hh'
    exact v.isLt
  · have := congrArg List.length hmap
    rw [List.length_map] at this
    rw [← this]; exact hrd

/-- The handles of a u32 list made from handles below `2 ^ 32`. -/
theorem hs_cells {hs : List Nat} (h : ∀ x ∈ hs, x < 2 ^ 32) :
    ConLecheX86.Prove.F11.IbList.hs (hs.map (BitVec.ofNat 32)) = hs := by
  induction hs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ConLecheX86.Prove.F11.IbList.hs] at ih ⊢
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (h x List.mem_cons_self)]

section AnyM

variable {σ : Type} [ConLecheX86.Model.Ind.IndCtx σ]

end AnyM

end ConLecheX86.Prove.F11.Nest.CtorsResL
