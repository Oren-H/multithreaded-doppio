import ConLecheX86.Prove.F11.G4.P0bCuts
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F9.Words32RO

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P0bCuts

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0b

set_option linter.unusedSectionVars false

variable (T : TierI)

/-! ## The model -/

/-- `closeLamsGo` = the domains from `k`, the body at `k + |bs|`, the lams. -/
theorem closeLamsGo_eq (i : Nat) (bs : List Handle) (body : Handle) : ∀ k,
    @closeLamsGo RState T.I i k bs body = (do
      let ds ← domsGo T i k bs
      let b ← @abstractRangeFast RState T.I coreWalkFuel body i (k + bs.length) 0
      lamsFold T ds b) := by
  induction bs with
  | nil => intro k; simp [closeLamsGo, domsGo, lamsFold]
  | cons d bs ih =>
    intro k
    simp only [closeLamsGo, domsGo, lamsFold, ih (k + 1), bind_assoc, pure_bind, List.length_cons]
    rw [show k + 1 + bs.length = k + (bs.length + 1) by omega]

theorem domsGo_length (i : Nat) : ∀ (k : Nat) (bs : List Handle) (v : List Handle) (σ σ' : RState),
    domsGo T i k bs σ = .ok (v, σ') → v.length = bs.length
  | _, [], v, σ, σ', h => by
    simp only [domsGo] at h
    cases h; rfl
  | k, b :: bs, v, σ, σ', h => by
    simp only [domsGo, bind, StateT.bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      obtain ⟨d, σ1⟩ := p
      dsimp only at h
      split at h
      · cases h
      · rename_i q hq
        obtain ⟨ds, σ2⟩ := q
        cases h
        simp [domsGo_length i (k + 1) bs ds σ1 σ2 hq]

variable [XHost]

/-- The model's rest at `dom` with no domain made: the whole model. -/
theorem domRest_zero (a : IArgs T ClA) : domRest T a 0 [] = clM T a := by
  simp only [domRest, clM, closeLams, closeLamsGo_eq, List.drop_zero, List.nil_append, Nat.zero_add]

/-- The rest at `dom` after the domain `k` (`d = abs bs[k] i k 0`). -/
theorem domRest_step (a : IArgs T ClA) (k : Nat) (ds : List Handle) (hk : k < a.a.bs.length)
    {σ σ1 : RState} {d : Handle}
    (hd : @abstractRangeFast RState T.I coreWalkFuel (a.a.bs[k]) a.a.i k 0 σ = .ok (d, σ1)) :
    domRest T a k ds σ = domRest T a (k + 1) (ds ++ [d]) σ1 := by
  simp only [domRest]
  rw [List.drop_eq_getElem_cons hk]
  simp only [domsGo, bind_assoc, pure_bind]
  simp only [bind, StateT.bind, Except.bind, hd]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- `domRest_step` with the domain as `getD` (the ghost of the call). -/
theorem domRest_step' (a : IArgs T ClA) (k : Nat) (ds : List Handle) (hk : k < a.a.bs.length)
    {σ σ1 : RState} {d : Handle}
    (hd : @abstractRangeFast RState T.I coreWalkFuel (a.a.bs.getD k 0) a.a.i k 0 σ = .ok (d, σ1)) :
    domRest T a k ds σ = domRest T a (k + 1) (ds ++ [d]) σ1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hd
  exact domRest_step T a k ds hk hd

/-- The rest at `dom` with all domains made: the body, then the lams. -/
theorem domRest_done (a : IArgs T ClA) (ds : List Handle) :
    domRest T a a.a.bs.length ds = (do
      let b ← @abstractRangeFast RState T.I coreWalkFuel a.a.body a.a.i a.a.bs.length 0
      lamsFold T ds b) := by
  simp only [domRest, List.drop_length, domsGo, pure_bind, List.append_nil]

/-- `lamsFold` of `xs ++ [d]`: the lam of `d` first, then the rest. -/
theorem lamsFold_snoc (xs : List Handle) (d acc : Handle) :
    lamsFold T (xs ++ [d]) acc = (do
      let a' ← @internE RState T.I (.lam d acc)
      lamsFold T xs a') := by
  induction xs with
  | nil => simp [lamsFold]
  | cons x xs ih => simp only [List.cons_append, lamsFold, ih, bind_assoc]

/-- The rest at `lams` with `k + 1` lams left, one lam on. -/
theorem lamsFold_take_succ (ds : List Handle) (k : Nat) (hk : k < ds.length) (acc : Handle) {σ σ1 : RState}
    {r : Handle} (hr : @internE RState T.I (.lam (ds[k]) acc) σ = .ok (r, σ1)) :
    lamsFold T (ds.take (k + 1)) acc σ = lamsFold T (ds.take k) r σ1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, lamsFold_snoc]
  simp only [bind, StateT.bind, Except.bind, hr]

/-! ## D's bytes -/

theorem region4_word (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  intro h hh
  obtain ⟨bs, hb⟩ := hh
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨hl, hp⟩ := hb
  match bs, hl with
  | [b0, b1, b2, b3], _ =>
    refine ⟨b3 ++ b2 ++ b1 ++ b0, ?_⟩
    show (a ↦₃₂ (b3 ++ b2 ++ b1 ++ b0)).holds h
    rw [← pointsToBytes4_eq_pointsTo32]
    exact hp

/-- `4 n` owned bytes are `n` u32 cells. -/
theorem region_words32 (n : Nat) : ∀ (a : BitVec 64), 4 * n ≤ 2 ^ 64 →
    memRegion a (4 * n) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = n⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a ws := by
  induction n with
  | zero =>
    intro a _
    rw [Nat.mul_zero, memRegion_zero]
    intro h hh
    refine ⟨[], ?_⟩
    show (⌜([] : List (BitVec 32)).length = 0⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a []).holds h
    rw [pure_sepConj]
    exact ⟨rfl, hh⟩
  | succ n ih =>
    intro a hn
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, memRegion_split _ _ _ (by omega)]
    intro h hh
    obtain ⟨h1, h2, hd, hu, h1v, h2v⟩ := hh
    obtain ⟨v, hv⟩ := region4_word a h1 h1v
    obtain ⟨ws, hw⟩ := ih (a + BitVec.ofNat 64 4) (by omega) h2 h2v
    dsimp only at hw
    rw [pure_sepConj] at hw
    refine ⟨v :: ws, ?_⟩
    show (⌜(v :: ws).length = n + 1⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a (v :: ws)).holds h
    rw [pure_sepConj, Store.pointsToWords32_cons]
    refine ⟨by simp [hw.1], h1, h2, hd, hu, hv, hw.2⟩

/-- `n` u32 cells are `4 n` owned bytes. -/
theorem words32_region (A : BitVec 64) (hs : List (BitVec 32)) (hb : 4 * hs.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 A hs ⊢ memRegion A (4 * hs.length) := by
  induction hs generalizing A with
  | nil => rw [Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [Store.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; omega)]
    refine sepConj_mono ?_ (ih _ (by simp only [List.length_cons] at hb; omega))
    have := pointsToBytes_memRegion A [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]
    rw [← pointsTo32_eq] at this
    exact this

/-- `4 n` owned bytes are `n` u32 cells, as an equation. -/
theorem region_eq_words32 (a : BitVec 64) (n : Nat) (hn : 4 * n ≤ 2 ^ 64) :
    memRegion a (4 * n) = ∃∗ ws : List (BitVec 32), ⌜ws.length = n⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a ws := by
  ext h
  constructor
  · exact region_words32 n a hn h
  · rintro ⟨ws, hw⟩
    dsimp only at hw
    rw [pure_sepConj] at hw
    have := words32_region a ws (by rw [hw.1]; exact hn) h hw.2
    rwa [hw.1] at this

/-- `ib_alloc (4 n)`'s bytes: `n` u32 cells and the padding up to `round8 (4 n)`. -/
theorem alloc_words (a : BitVec 64) (n : Nat) (hn : round8 (4 * n) ≤ 2 ^ 64) :
    memRegion a (round8 (4 * n)) = ∃∗ ws : List (BitVec 32), ⌜ws.length = n⌝ ∗
      (ConLecheX86.Prove.Store.pointsToWords32 a ws ∗
        memRegion (a + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n)) := by
  have h4 : 4 * n ≤ round8 (4 * n) := by unfold round8; omega
  rw [show round8 (4 * n) = 4 * n + (round8 (4 * n) - 4 * n) by omega, memRegion_split _ _ _ (by omega),
    region_eq_words32 a n (by omega), sepExists_sepConj]
  rw [show 4 * n + (round8 (4 * n) - 4 * n) - 4 * n = round8 (4 * n) - 4 * n by omega]
  congr 1; funext ws; rw [sepConj_assoc]

/-- A 32-bit load inside a read-only list of 32-bit cells (the twin of `Store.MemRd.of_words32_in`). -/
@[xside] theorem MemRd.of_words32RO_in {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {off : Nat}
    (h : P ⊢ (ConLecheX86.Prove.F9.pointsToWords32RO a vs) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 4 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD (off / 4) 0#32) := by
  have hea : ea = a + BitVec.ofNat 64 (off / 4) * 4#64 := by
    rw [ConLecheX86.Prove.F9.ofNat_mul4, X86WP.eq_add_of_toNat hk]; congr 2; omega
  rw [hea]
  rw [ConLecheX86.Prove.F9.words32RO_split a vs _ hoff, sepConj_assoc, sepConj_assoc, sepConj_left_comm] at h
  exact MemRd.of_pts32RO h

/-- A read-only list of handles at its cells: the cells are the only ones standing for `hs` (`BitVec.toNat` is
injective), the read access is a fact. -/
theorem hsRO_eq_of {L : BitVec 64} {hs : List Handle} {vs : List (BitVec 32)} (hv : vs.map BitVec.toNat = hs)
    (hr : RdOK L (4 * vs.length)) : HsRO L hs = ConLecheX86.Prove.F9.pointsToWords32RO L vs := by
  ext h
  simp only [HsRO]
  constructor
  · rintro ⟨vs', hw⟩
    dsimp only at hw
    rw [pure_sepConj] at hw
    obtain ⟨⟨hv', _⟩, hp⟩ := hw
    have e : vs' = vs := (List.map_inj_right (fun a b h => BitVec.eq_of_toNat_eq h)).mp (hv'.trans hv.symm)
    subst e; exact hp
  · intro hp
    refine ⟨vs, ?_⟩
    dsimp only
    rw [pure_sepConj]; exact ⟨⟨hv, hr⟩, hp⟩

/-- A load the proof states itself, given to the stepper as an assumption. -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

/-- A 32-bit load of cell `j` of a read-only list of 32-bit cells. -/
theorem rd32RO_at {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat}
    (h : P ⊢ (ConLecheX86.Prove.F9.pointsToWords32RO a vs) ∗ F) (hk : (ea - a).toNat = 4 * j) (hj : j < vs.length) :
    MemRd (Satisfies P) ea .W32 (vs.getD j 0#32) := by
  have := MemRd.of_words32RO_in h hk (by omega) (by omega : 4 * j / 4 < vs.length)
  rwa [show 4 * j / 4 = j by omega] at this

/-- A 32-bit load of cell `j` of an owned list of 32-bit cells. -/
theorem rd32_at {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat}
    (h : P ⊢ (ConLecheX86.Prove.Store.pointsToWords32 a vs) ∗ F) (hk : (ea - a).toNat = 4 * j) (hj : j < vs.length) :
    MemRd (Satisfies P) ea .W32 (vs.getD j 0#32) := by
  have := Store.MemRd.of_words32_in h hk (by omega) (by omega : 4 * j / 4 < vs.length)
  rwa [show 4 * j / 4 = j by omega] at this

/-- `ib_close_lams`' blocks, spelled out. -/
abbrev clCode : Program := P0bCode.c0 ++ P0bCode.c1 ++ P0bCode.c2 ++ P0bCode.c3 ++ P0bCode.c4

theorem clCode_of {k : Nat} (hk : XInfixAt P0bCode.code k) : XInfixAt (clCode) k :=
  infix_append_left (b := P0bCode.gcode) hk

theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h]
  have hs : ∀ (b : BitVec 64) (k : Nat), k + 8 ≤ 2 ^ 64 → memRegion b (8 + k) = memRegion b 8 ∗
      memRegion (b + BitVec.ofNat 64 8) k := fun b k hk => memRegion_split b 8 k (by omega)
  rw [show (56 : Nat) = 8 + 48 from rfl, hs _ 48 (by decide), show (48 : Nat) = 8 + 40 from rfl, hs _ 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, hs _ 32 (by decide), show (32 : Nat) = 8 + 24 from rfl, hs _ 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, hs _ 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, hs _ 8 (by decide)]
  have e0 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e1 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by bv_omega
  have e2 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by bv_omega
  have e3 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by bv_omega
  have e4 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have e5 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e6 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e7 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  simp only [sepConj_assoc]

/-! ## Opening the memory assertion inside a block -/

/-- An existential of the memory assertion, opened (the assertion first brought to `∃∗ x, X x`). -/
theorem wpS_sat_ex {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

/-- A pure fact of the memory assertion, taken out (the assertion first brought to `⌜φ⌝ ∗ P'`). -/
theorem wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- A give-up's memory: the frame `R` beside anything (after `F7.Whnf.end_any`). -/
theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]

/-- The room after an allocation of `n` bytes (`n ≤ lim - top`, a multiple of 8). -/
theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; omega
  · have := h.le2; omega
  · have := h.al_top; omega

end ConLecheX86.Prove.F11.G4.P0bCuts
