import ConLecheX86.Prove.F7.Infer.ProjBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.Infer.Body.Proj

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

/-! ## u32 cells from stack bytes -/

theorem pt_bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem pt_memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := pt_bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-- `4 n` bytes are `n` u32 cells of some values. -/
theorem pt_region_words32 : ∀ (k : Nat) (a : BitVec 64), 4 * k ≤ 2 ^ 64 →
    memRegion a (4 * k) ⊢ ∃∗ vs : List (BitVec 32), ⌜vs.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a vs
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (Entails.pure_right rfl (Entails.refl _))
  | k + 1, a, hk => by
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega), pt_memRegion_four,
      sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => ?_
    refine entails_trans (sepConj_mono_right (pt_region_words32 k _ (by omega))) ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun vs => ?_
    refine Entails.sepExists_right (v :: vs) ?_
    rw [sepConj_left_comm]
    refine Entails.pure_left fun hl => Entails.pure_right (by simp [hl]) ?_
    exact Entails.refl _

/-- `n` u32 cells are `4 n` bytes. -/
theorem pt_words32_region : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by rw [List.length_nil, Nat.mul_zero, memRegion_zero]; exact Entails.refl _
  | v :: vs, a, hk => by
    rw [List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp at hk; omega), pt_memRegion_four]
    exact sepConj_mono (Entails.sepExists_intro (P := fun v => a ↦₃₂ v) v)
      (pt_words32_region vs _ (by simp at hk; omega))

theorem pt_words32_heap (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, ConLecheX86.Prove.Store.pointsToWords32_nil]
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]

/-- `andq $-16` on a number below `2^64`: rounded down to a multiple of 16. -/
theorem pt_land_mask16 {m : Nat} (hm : m < 2 ^ 64) : m &&& 18446744073709551600 = m / 16 * 16 := by
  have hc : (18446744073709551600 : Nat) = (2 ^ 60 - 1) <<< 4 := by decide
  have hr : m / 16 * 16 = (m >>> 4) <<< 4 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hc, hr]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ j
  · have e : 4 + (j - 4) = j := by omega
    rw [e]
    by_cases h64 : j < 64
    · simp [h4, show j - 4 < 60 by omega]
    · have : m.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h4]

/-- The buffer size the text computes: `leaq 19(,%r9,4), %rcx; andq $-16, %rcx`. -/
theorem pt_mask_eq (x : BitVec 64) {k : Nat} (hx : x.toNat = k) (hk : k < 2 ^ 32) :
    (x * 4#64 + 19#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 ((4 * k + 19) / 16 * 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have : (x * 4#64 + 19#64).toNat = 4 * k + 19 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hx]; omega
  rw [this, show (18446744073709551600#64).toNat = 18446744073709551600 from rfl, pt_land_mask16 (by omega),
    BitVec.toNat_ofNat]
  omega

/-- The knot's words with the limit cell in the open (the room check reads it). -/
theorem pt_knotWords_eq (S lim : BitVec 64) (φ : Nat) (e : Bool) :
    KnotWords S lim φ e = ((S + 56#64) ↦₆₄ lim) ∗ (FuelCell S φ ∗ TowerCell S e) := rfl

/-- An owned region is its first `i` bytes beside the rest, at the address `b` the rest starts at. -/
theorem pt_mr_cons (a b : BitVec 64) (i n : Nat) (hab : b.toNat = a.toNat + i) (hn : i ≤ n)
    (htop : a.toNat + n ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion b (n - i) := by
  have := memRegion_split a i (n - i) (by omega)
  rw [show i + (n - i) = n by omega] at this
  rw [this]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem pt_sub_toNat {a : BitVec 64} {w : Nat} (h : w ≤ a.toNat) : (a - BitVec.ofNat 64 w).toNat = a.toNat - w := by
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem pt_area_in [XHost] {lo r q : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ q.toNat)
    (h2 : q.toNat ≤ r.toNat) : StackArea lo q := by
  obtain ⟨_, hr, hw⟩ := h
  refine ⟨h1, by omega, hw.within ?_⟩
  have := q.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]; omega

/-! ## The arm's buffer: `nk` cells for `spine_fill`, the cell `buf[nk]`, the rest -/

/-- The `nd` bytes at `sp` as the `4 nk` bytes of the spine's cells, the cell at `sp + 4 r` (`r = nk`) and the
rest. -/
theorem pt_buf_split (sp r : BitVec 64) {nd k : Nat} (hr : r.toNat = k) (hk : 4 * k + 4 ≤ nd)
    (htop : sp.toNat + nd < 2 ^ 64) :
    memRegion sp nd = memRegion sp (4 * k) ∗ (memRegion (sp + r * 4#64) 4 ∗
      memRegion (sp + r * 4#64 + 4#64) (nd - 4 * k - 4)) := by
  have t1 : (sp + r * 4#64).toNat = sp.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]; omega
  have t2 : (sp + r * 4#64 + 4#64).toNat = (sp + r * 4#64).toNat + 4 := by
    rw [BitVec.toNat_add, t1, BitVec.toNat_ofNat]; omega
  rw [pt_mr_cons sp (sp + r * 4#64) (4 * k) nd t1 (by omega) (by omega),
    pt_mr_cons (sp + r * 4#64) (sp + r * 4#64 + 4#64) 4 (nd - 4 * k) t2 (by omega) (by omega)]

/-- The `nk` cells `spine_fill` wrote and the cell `buf[nk]`, as `inst_rev_range_m`'s range `cs` below
`top = sp + 4 r + 4`. -/
theorem pt_range_cells (sp r : BitVec 64) (L : List (BitVec 32)) (w : BitVec 32) (hr : r.toNat = L.length) :
    X86WP.Heap.pointsToWords32 sp L ∗ ((sp + r * 4#64) ↦₃₂ w) =
      ConLecheX86.Prove.Store.pointsToWords32 (sp + r * 4#64 + 4#64 - BitVec.ofNat 64 (4 * (L ++ [w]).length))
        (L ++ [w]) := by
  have e1 : sp + r * 4#64 + 4#64 - BitVec.ofNat 64 (4 * (L ++ [w]).length) = sp := by
    apply BitVec.eq_of_toNat_eq
    simp only [List.length_append, List.length_singleton, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, hr]
    omega
  have e2 : sp + BitVec.ofNat 64 (4 * L.length) = sp + r * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
    omega
  rw [e1, ← pt_words32_heap, WordList.words32_append, X86WP.Heap.pointsToWords32_cons,
    X86WP.Heap.pointsToWords32_nil, sepConj_emp, e2]

/-- The same cells back in the buffer's form. -/
theorem pt_range_back (sp r : BitVec 64) (L : List (BitVec 32)) (w : BitVec 32) (hr : r.toNat = L.length) :
    ConLecheX86.Prove.Store.pointsToWords32 (sp + r * 4#64 + 4#64 - BitVec.ofNat 64 (4 * (L ++ [w]).length))
        (L ++ [w]) = X86WP.Heap.pointsToWords32 sp (L ++ [w]) := by
  have e1 : sp + r * 4#64 + 4#64 - BitVec.ofNat 64 (4 * (L ++ [w]).length) = sp := by
    apply BitVec.eq_of_toNat_eq
    simp only [List.length_append, List.length_singleton, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, hr]
    omega
  rw [e1, ← pt_words32_heap]

/-- The range cells of the shared form are the `nk` cells `spine_fill` wrote and the cell `buf[nk] = pe`. -/
theorem pt_xcells (b : Handle) (sp r : BitVec 64) (args : List Handle) (pe : Handle) (hr : r.toNat = args.length) :
    RangeA.xcells ⟨b, sp + r * 4#64 + 4#64, (args ++ [pe]).map (BitVec.ofNat 32), 0⟩ =
      X86WP.Heap.pointsToWords32 sp (args.map (BitVec.ofNat 32)) ∗ ((sp + r * 4#64) ↦₃₂ BitVec.ofNat 32 pe) := by
  delta RangeA.xcells
  dsimp only
  rw [List.map_append, List.map_cons, List.map_nil]
  exact (pt_range_cells sp r _ _ (by rw [List.length_map]; exact hr)).symm

/-- The buffer given back: the stack area below `sp`, the `nk` cells and the cell `buf[nk]` at `sp`, and the rest
are the stack area below `sp + nd`. -/
theorem pt_buf_free {lo sp r : BitVec 64} {nd k : Nat} (L : List (BitVec 32)) (w : BitVec 32) (hL : L.length = k)
    (hr : r.toNat = k) (hk : 4 * k + 4 ≤ nd) (hlo : lo.toNat ≤ sp.toNat) (htop : sp.toNat + nd < 2 ^ 64) :
    memRegion lo (sp.toNat - lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 sp L ∗ ((sp + r * 4#64) ↦₃₂ w)) ∗
        memRegion (sp + r * 4#64 + 4#64) (nd - 4 * k - 4)) ⊢
      memRegion lo (sp.toNat + nd - lo.toNat) := by
  have hr' : r.toNat = L.length := hr.trans hL.symm
  rw [(pt_range_cells sp r L w hr').trans (pt_range_back sp r L w hr')]
  have t1 : (sp + r * 4#64 + 4#64).toNat = sp.toNat + 4 * (k + 1) := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]; omega
  rw [pt_mr_cons lo sp (sp.toNat - lo.toNat) (sp.toNat + nd - lo.toNat) (by omega) (by omega) (by omega),
    show sp.toNat + nd - lo.toNat - (sp.toNat - lo.toNat) = nd by omega,
    pt_mr_cons sp (sp + r * 4#64 + 4#64) (4 * (k + 1)) nd t1 (by omega) (by omega),
    show nd - 4 * (k + 1) = nd - 4 * k - 4 by omega]
  refine sepConj_mono_right (sepConj_mono_left ?_)
  have hl : (L ++ [w]).length = k + 1 := by simp [hL]
  rw [← hl]
  exact pt_words32_region (L ++ [w]) sp (by rw [hl]; omega)

/-! ## Opening the buffer's bytes as cells -/

/-- Opening `4 k` bytes as `k` u32 cells of some values. -/
theorem pt_wpS_open_words [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {F : SepProp} {a : BitVec 64} {k : Nat} (hk : 4 * k ≤ 2 ^ 64)
    (h : ∀ old : List (BitVec 32), old.length = k →
      wpS p Q E s (SepProp.Satisfies (X86WP.Heap.pointsToWords32 a old ∗ F))) :
    wpS p Q E s (SepProp.Satisfies (memRegion a (4 * k) ∗ F)) := by
  intro m hm
  have hm1 : m ⊨ emp ∗ ((∃∗ vs : List (BitVec 32), ⌜vs.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a vs) ∗ F) := by
    rw [emp_sepConj]
    exact SepProp.Satisfies.mono (sepConj_mono_left (pt_region_words32 k a hk)) hm
  obtain ⟨old, hl, hm2⟩ := sat_open1 hm1
  rw [emp_sepConj] at hm2
  exact h old hl m hm2

/-- Opening 4 bytes as one u32 cell of some value. -/
theorem pt_wpS_open_cell [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {F : SepProp} {a : BitVec 64}
    (h : ∀ v : BitVec 32, wpS p Q E s (SepProp.Satisfies ((a ↦₃₂ v) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies (memRegion a 4 ∗ F)) := by
  refine pt_wpS_open_words (k := 1) (by decide) fun old hold => ?_
  match old, hold with
  | [v], _ =>
    rw [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
    exact h v

/-! ## `inst_rev_range_m`'s model over the whole range -/

theorem pt_map_toNat_ofNat32 {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    (vs.map (BitVec.ofNat 32)).map BitVec.toNat = vs := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id vs]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (h32 a ha)

theorem pt_dec_of_live {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

theorem pt_dec_of_live32 {st : Store} (hwf : st.WF) {vs : List Handle} (hl : ∀ a ∈ vs, LiveE st a)
    (h32 : ∀ a ∈ vs, a < 2 ^ 32) : ∀ v ∈ vs.map (BitVec.ofNat 32), (st.decodeE v.toNat).isSome := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
  exact pt_dec_of_live hwf (hl a ha)

section Ptype

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Ptype

end ConLecheX86.Prove.F7.Infer.Body.Proj
