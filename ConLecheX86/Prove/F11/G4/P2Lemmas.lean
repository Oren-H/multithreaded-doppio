import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P2

open ConLecheX86.Prove.F11

/-! ## The frame of seven words below the return address -/

theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h]
  have hs : ∀ (b : BitVec 64) (k : Nat), k + 8 ≤ 2 ^ 64 → memRegion b (8 + k) = memRegion b 8 ∗
      memRegion (b + BitVec.ofNat 64 8) k := fun b k hk => memRegion_split b 8 k (by lia)
  rw [show (56 : Nat) = 8 + 48 from rfl, hs _ 48 (by decide), show (48 : Nat) = 8 + 40 from rfl, hs _ 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, hs _ 32 (by decide), show (32 : Nat) = 8 + 24 from rfl, hs _ 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, hs _ 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, hs _ 8 (by decide)]
  have e0 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e1 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  simp only [sepConj_assoc]

/-! ## Opening the memory assertion inside a block -/

section
variable [XHost]

theorem wpS_sat_ex {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

theorem wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- The memory assertion weakened by an entailment (new). -/
theorem wpS_sat_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  exact h m (SepProp.Satisfies.mono he hm)

end

theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_r15' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r15 = s.regs.r15 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- The room after an allocation of `n` bytes (`n ≤ lim - top`, a multiple of 8). -/
theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; lia
  · have := h.le2; lia
  · have := h.al_top; lia

/-! ## u32 cells and regions -/

theorem pts32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem words32_memRegion : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; lia)]
    exact SepProp.sepConj_mono (pts32_memRegion a v)
      (words32_memRegion vs (a + 4#64) (by simp only [List.length_cons] at h; lia))

/-- Every 4-byte list is the little-endian bytes of one 32-bit word (as `bytesW_W64_surj`). -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- A 4-byte region is one u32 cell, contents any (as `memRegion_eight`). -/
theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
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

/-- A region of `4 n` bytes is `n` u32 cells, contents any. -/
theorem memRegion_words32 : ∀ (n : Nat) (a : BitVec 64), 4 * n ≤ 2 ^ 64 →
    memRegion a (4 * n) ⊢ ∃∗ old : List (BitVec 32), ⌜old.length = n⌝ ∗ X86WP.Heap.pointsToWords32 a old
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    refine SepProp.entails_trans ?_ (sepExists_intro [])
    rw [X86WP.Heap.pointsToWords32_nil, sepConj_emp]
    exact Entails.pure_right_only rfl (SepProp.entails_refl _)
  | n + 1, a, h => by
    rw [show 4 * (n + 1) = 4 + 4 * n by lia, memRegion_split a 4 (4 * n) (by lia), memRegion_four]
    refine SepProp.entails_trans (sepConj_mono_right (memRegion_words32 n (a + BitVec.ofNat 64 4) (by lia))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun old => ?_
    refine SepProp.entails_trans ?_ (sepExists_intro (v :: old))
    rw [X86WP.Heap.pointsToWords32_cons, sepConj_pure_left_comm]
    refine Entails.pure_left fun hl => Entails.pure_right (by simp [hl]) ?_
    exact SepProp.entails_refl _

/-! ## The TMAJ of class `t` out of an MS -/

theorem addr_succ (A : BitVec 64) (c k : Nat) :
    A + BitVec.ofNat 64 c + BitVec.ofNat 64 (c * k) = A + BitVec.ofNat 64 (c * (k + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; rw [Nat.mul_succ, Nat.add_comm]

theorem msRO_append [XHost] (a : BitVec 64) (l1 l2 : List TargetMajor) :
    msRO a (l1 ++ l2) = msRO a l1 ∗ msRO (a + BitVec.ofNat 64 (64 * l1.length)) l2 := by
  induction l1 generalizing a with
  | nil => simp [msRO, emp_sepConj]
  | cons M l1 ih =>
    simp only [List.cons_append, msRO, List.length_cons, ih, sepConj_assoc]
    rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, addr_succ]

/-- The MS opened at class `t`: the TMAJs before it, its TMAJ at `a + 64 t`, the ones after. -/
theorem msRO_at [XHost] (a : BitVec 64) (ms : List TargetMajor) (t : Nat) (ht : t < ms.length) :
    msRO a ms = msRO a (ms.take t) ∗ (TmajRO (a + BitVec.ofNat 64 (64 * t)) ms[t] ∗
      msRO (a + BitVec.ofNat 64 (64 * t) + 64#64) (ms.drop (t + 1))) := by
  conv => lhs; rw [← List.take_append_drop t ms, List.drop_eq_getElem_cons ht]
  rw [msRO_append, List.length_take, Nat.min_eq_left (by lia)]
  rfl

/-! ## A spine's arguments: live, and at most the handle -/

open ConLecheX86.Prove.F5.Spine (numArgsS_app numArgsS_other appArgsAccS_app appArgsAccS_other app_kids)

theorem numArgsS_le {st : Store} : ∀ (N : Nat) {h : Handle} {n k : Nat}, h < N →
    Red.numArgsS st h n = some k → k ≤ n + h
  | 0, _, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, n, k, hh, hk => by
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hna : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hna
        by_cases hf : f < h
        · rw [numArgsS_app hv hf] at hk
          have := numArgsS_le N (h := f) (by simp only [Handle] at *; lia) hk
          simp only [Handle] at *; lia
        · rw [Red.numArgsS, hv] at hk; simp [hf] at hk
      · have hna' : ∀ f a, v ≠ .app f a := fun f a he => hna ⟨f, a, he⟩
        rw [numArgsS_other hv hna'] at hk; cases hk; simp only [Handle] at *; lia

theorem appArgsAccS_live {st : Store} (hwf : st.WF) : ∀ (N : Nat) {h : Handle} {acc r : List Handle}, h < N →
    (∀ a ∈ acc, LiveE st a) → Red.appArgsAccS st h acc = some r → ∀ a ∈ r, LiveE st a
  | 0, _, _, _, hh, _, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, acc, r, hh, hacc, hr => by
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hr; cases hr
    | some v =>
      by_cases hna : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hna
        obtain ⟨hf, -, -, ha⟩ := app_kids hwf hv
        rw [appArgsAccS_app hv hf] at hr
        refine appArgsAccS_live hwf N (h := f) (by simp only [Handle] at *; lia) ?_ hr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hacc x hx
      · have hna' : ∀ f a, v ≠ .app f a := fun f a he => hna ⟨f, a, he⟩
        rw [appArgsAccS_other hv hna'] at hr; cases hr; exact hacc

theorem LiveE.pos {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveE st h) : 1 ≤ h := by
  obtain ⟨v, hv⟩ := hl.node
  exact (handle_bounds hwf hv).1

theorem drop_min {α : Type} (l : List α) (n : Nat) : l.drop n = l.drop (min n l.length) := by
  rcases Nat.le_total n l.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_eq_nil_of_le h, List.drop_length]

/-! ## The model's steps of `ClassGen.ihParts` -/

/-- The class's count of parameter-like leading arguments, as `ClassGen.ihParts` reads it (none: 0). -/
def nPcAt (g : ClassGen) (t : Nat) : Nat := match g.cls[t]? with | some m => m.nPc | none => 0

section Model
variable (T : TierI)

end Model

/-! ## Regions of the room -/

theorem mr_as {a b : BitVec 64} {n : Nat} (h : b.toNat = a.toNat + n) :
    memRegion a n = memRegion a (b.toNat - a.toNat) := by
  rw [show b.toNat - a.toNat = n by lia]

theorem bv_of_toNat {a b : BitVec 64} {n : Nat} (h : b.toNat = a.toNat + n) : b = a + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem words64_3_memRegion (a w0 w1 w2 : BitVec 64) :
    (a ↦₆₄* [w0, w1, w2]) ⊢ memRegion a 24 := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [show (24 : Nat) = 8 + 16 from rfl, memRegion_split a 8 16 (by lia),
    memRegion_split (a + BitVec.ofNat 64 8) 8 8 (by lia)]
  have e1 : a + BitVec.ofNat 64 8 = a + 8#64 := rfl
  have e2 : a + 8#64 + BitVec.ofNat 64 8 = a + 8#64 + 8#64 := rfl
  rw [e2, e1]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))

theorem hsOut_memRegion [XHost] (L : BitVec 64) (hs : List Handle) (h : 4 * hs.length ≤ 2 ^ 64) :
    P1.HsOut L hs ⊢ memRegion L (4 * hs.length) := by
  rw [P1.hsOut_eq]
  refine Entails.pure_left fun _ => ?_
  have := words32_memRegion (P1.u32l hs) L (by simpa [P1.u32l] using h)
  simpa [P1.u32l] using this

theorem hsOut_of [XHost] {L : BitVec 64} {hs : List Handle} (hlt : ∀ x ∈ hs, x < 2 ^ 32)
    (hrd : RdOK L (4 * hs.length)) :
    X86WP.Heap.pointsToWords32 L (hs.map (BitVec.ofNat 32)) ⊢ P1.HsOut L hs := by
  rw [P1.hsOut_eq]
  exact Entails.pure_right ⟨hlt, hrd⟩ (SepProp.entails_refl _)

theorem toNat_add_of {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt h]

theorem rd_in [XHost] {rt ea : BitVec 64} {L n : Nat} (hacc : WrOK rt L) (h1 : rt.toNat ≤ ea.toNat)
    (h2 : ea.toNat + n ≤ rt.toNat + L) : RdOK ea n :=
  RdOK.within_wr hacc (by rw [BitVec.toNat_sub]; have := ea.isLt; have := rt.isLt; lia)

/-- **The IHP made**: the list of fvars `ib_open_pis` left at `xsA` in `[rt, rt1)`, the spine's arguments at `rt1`
(the room's top after `ib_open_pis`), the padding to the next 8 bytes, and the three IHP words at `I` (the
second allocation), give `IhpOwn` over `[rt, I + 24)` with the arguments after the first `m`. -/
theorem ih_out [XHost] {rt rt1 xsA I w1 w2 : BitVec 64} {fvs args : List Handle} {k m L : Nat}
    (hx1 : rt.toNat ≤ xsA.toNat) (hx2 : xsA.toNat + 4 * fvs.length ≤ rt1.toNat)
    (hI : I.toNat = rt1.toNat + round8 (4 * k)) (hI24 : I.toNat + 24 < 2 ^ 64)
    (hk : args.length = k) (hm : m ≤ k)
    (hw1 : w1.toNat = rt1.toNat + 4 * m) (hw2 : w2.toNat = k - m)
    (hfv : ∀ f ∈ fvs, f < 2 ^ 32) (har : ∀ a ∈ args, a < 2 ^ 32)
    (hacc : WrOK rt L) (hL : I.toNat + 24 ≤ rt.toNat + L) :
    (memRegion rt (xsA.toNat - rt.toNat) ∗ IbList xsA (fvs.map (BitVec.ofNat 32)) ∗
      memRegion (xsA + BitVec.ofNat 64 (4 * fvs.length)) (rt1.toNat - (xsA.toNat + 4 * fvs.length))) ∗
      X86WP.Heap.pointsToWords32 rt1 (args.map (BitVec.ofNat 32)) ∗
      memRegion (rt1 + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k) ∗
      (I ↦₆₄* [xsA, w1, w2]) ⊢
    IhpOwn rt (I + 24#64) I fvs (args.drop m) := by
  have hr8 : 4 * k ≤ round8 (4 * k) ∧ round8 (4 * k) < 4 * k + 8 := by unfold round8; lia
  have hE : (I + 24#64).toNat = I.toNat + 24 := toNat_add_of (n := 24) hI24
  have hX2 : (xsA + BitVec.ofNat 64 (4 * fvs.length)).toNat = xsA.toNat + 4 * fvs.length :=
    toNat_add_of (by lia)
  have hP : (rt1 + BitVec.ofNat 64 (4 * k)).toNat = rt1.toNat + 4 * k := toNat_add_of (by lia)
  have hdl : (args.drop m).length = k - m := by rw [List.length_drop, hk]
  have htl : ((args.take m).map (BitVec.ofNat 32)).length = m := by
    rw [List.length_map, List.length_take, hk, Nat.min_eq_left hm]
  have hsplit : X86WP.Heap.pointsToWords32 rt1 (args.map (BitVec.ofNat 32)) =
      X86WP.Heap.pointsToWords32 rt1 ((args.take m).map (BitVec.ofNat 32)) ∗
        X86WP.Heap.pointsToWords32 (rt1 + BitVec.ofNat 64 (4 * m)) ((args.drop m).map (BitVec.ofNat 32)) := by
    conv => lhs; rw [← List.take_append_drop m args, List.map_append]
    rw [X86WP.Heap.WordList.words32_append, htl]
  have ew1 : w1 = rt1 + BitVec.ofNat 64 (4 * m) := bv_of_toNat hw1
  have hdrop : ∀ a ∈ args.drop m, a < 2 ^ 32 := fun a ha => har a (List.mem_of_mem_drop ha)
  have hxo := hsOut_of hfv (rd_in (n := 4 * fvs.length) hacc hx1 (by lia))
  have hio := hsOut_of (L := rt1 + BitVec.ofNat 64 (4 * m)) hdrop
    (rd_in (n := 4 * (args.drop m).length) hacc (by rw [← ew1]; lia) (by rw [← ew1, hdl]; lia))
  unfold IhpOwn RoomHas IhpAt
  refine entails_trans ?_ (sepExists_intro [xsA, w1, w2])
  have g0 : [xsA, w1, w2].getD 0 0#64 = xsA := rfl
  have g1 : [xsA, w1, w2].getD 1 0#64 = w1 := rfl
  simp only [ihpXs, ihpIdx, g0, g1]
  refine Entails.pure_right ⟨⟨rfl, ?_⟩, rd_in hacc (by lia) (by lia), ⟨by lia, by lia⟩,
    ⟨hx1, by lia⟩, ⟨by lia, by rw [hdl]; lia⟩⟩ ?_
  · show w2.toNat = _; rw [hw2, hdl]
  refine entails_trans ?_ (sepExists_intro (memRegion rt (xsA.toNat - rt.toNat) ∗
    memRegion (xsA + BitVec.ofNat 64 (4 * fvs.length)) (rt1.toNat - (xsA.toNat + 4 * fvs.length)) ∗
    X86WP.Heap.pointsToWords32 rt1 ((args.take m).map (BitVec.ofNat 32)) ∗
    memRegion (rt1 + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k)))
  refine Entails.pure_right ?_ ?_
  ·
    refine entails_trans (sepConj_mono (sepConj_mono (words64_3_memRegion I xsA w1 w2)
      (sepConj_mono (hsOut_memRegion xsA fvs (by lia)) (hsOut_memRegion w1 (args.drop m) (by rw [hdl]; lia))))
      (sepConj_mono (entails_refl _) (sepConj_mono (entails_refl _)
        (sepConj_mono (words32_memRegion _ rt1 (by rw [htl]; lia)) (entails_refl _))))) ?_
    rw [htl, hdl,
      mr_as (a := I) (b := I + 24#64) (n := 24) (by lia),
      mr_as (a := xsA) (b := xsA + BitVec.ofNat 64 (4 * fvs.length)) (n := 4 * fvs.length) (by lia),
      mr_as (a := w1) (b := rt1 + BitVec.ofNat 64 (4 * k)) (n := 4 * (k - m)) (by lia),
      mr_as (a := rt1) (b := w1) (n := 4 * m) (by lia),
      show rt1.toNat - (xsA.toNat + 4 * fvs.length) =
        rt1.toNat - (xsA + BitVec.ofNat 64 (4 * fvs.length)).toNat by rw [hX2],
      mr_as (a := rt1 + BitVec.ofNat 64 (4 * k)) (b := I) (n := round8 (4 * k) - 4 * k) (by lia)]
    rw [← junk_join (a := rt) (b := I) (c := I + 24#64) (by lia) (by lia),
      ← junk_join (a := rt) (b := rt1 + BitVec.ofNat 64 (4 * k)) (c := I) (by lia) (by lia),
      ← junk_join (a := rt) (b := w1) (c := rt1 + BitVec.ofNat 64 (4 * k)) (by lia) (by lia),
      ← junk_join (a := rt) (b := rt1) (c := w1) (by lia) (by lia),
      ← junk_join (a := rt) (b := xsA + BitVec.ofNat 64 (4 * fvs.length)) (c := rt1) (by lia) (by lia),
      ← junk_join (a := rt) (b := xsA) (c := xsA + BitVec.ofNat 64 (4 * fvs.length)) hx1 (by lia)]
    exact Entails.of_eq (by ac_rfl)
  ·
    simp only [IbList]
    rw [hsplit, ← ew1]
    rw [← ew1] at hio
    have key := sepConj_mono hxo (sepConj_mono hio (entails_refl (memRegion rt (xsA.toNat - rt.toNat) ∗
      memRegion (xsA + BitVec.ofNat 64 (4 * fvs.length)) (rt1.toNat - (xsA.toNat + 4 * fvs.length)) ∗
      X86WP.Heap.pointsToWords32 rt1 ((args.take m).map (BitVec.ofNat 32)) ∗
      memRegion (rt1 + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k) ∗ (I ↦₆₄* [xsA, w1, w2]))))
    exact entails_trans (Entails.of_eq (by ac_rfl)) (entails_trans key (Entails.of_eq (by ac_rfl)))

end ConLecheX86.Prove.F11.G4.P2
