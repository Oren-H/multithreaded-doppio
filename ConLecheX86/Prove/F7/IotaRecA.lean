import ConLecheX86.Prove.F7.IotaRecBase
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.F7.KSpine

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Red ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7.IotaRecA

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaRec

/-! ## The frame's memory -/

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem to_any {A F : SepProp} {m : Mem 64} (h : m ⊨ A ∗ F) : m ⊨ anyHeap ∗ F :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h

theorem to_any2 {A B F : SepProp} {m : Mem 64} (h : m ⊨ A ∗ (B ∗ F)) : m ⊨ anyHeap ∗ F := by
  rw [← sepConj_assoc] at h; exact to_any h

/-- A word list as its first `o` words and the rest. -/
theorem words_at_drop (a : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (ho : o ≤ ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take o) ∗ ((a + BitVec.ofNat 64 (8 * o)) ↦₆₄* ws.drop o) := by
  conv => lhs; rw [← List.take_append_drop o ws]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left ho]

/-- A heap of a separating conjunction has the cell its left part has. -/
theorem phys_left {P Q : SepProp} {h : Heap} {a : BitVec 64} {c : HeapCell} (hh : (P ∗ Q).holds h)
    (hP : ∀ h', P.holds h' → h'.phys a = some c) : h.phys a = some c := by
  obtain ⟨h1, h2, -, rfl, hp, -⟩ := hh
  show (h1.phys a).or (h2.phys a) = some c
  rw [hP h1 hp]; rfl

/-- A 64-bit cell owns its first byte (read-write). -/
theorem phys_cell {a v : BitVec 64} {h : Heap} (hh : (a ↦₆₄ v).holds h) :
    h.phys (a + 0#64) = some (.rw (v.extractLsb' 0 8)) := by
  unfold pointsTo64 at hh
  refine phys_left hh (fun h' hp => ?_)
  rw [show h' = Heap.singleton (a + 0#64) (v.extractLsb' 0 8) from hp]
  simp [Heap.singleton]

/-- Two read-write cells of one address are not separate. -/
theorem no_two_cells {a v w : BitVec 64} {P Q R : SepProp} {h : Heap}
    (hh : (((a ↦₆₄ v) ∗ P) ∗ (((a ↦₆₄ w) ∗ Q) ∗ R)).holds h) : False := by
  obtain ⟨h1, h2, hd, -, hp, hq⟩ := hh
  have e1 := phys_left hp (fun h' hc => phys_cell hc)
  have e2 := phys_left hq (fun h' hq' => phys_left hq' (fun h'' hc => phys_cell hc))
  rcases hd.1 (a + 0#64) with h0 | h0 | ⟨b', h0, -⟩
  · rw [e1] at h0; cases h0
  · rw [e2] at h0; cases h0
  · rw [e1] at h0; cases h0

/-! ## Words and values in the stepper's forms -/

theorem getD_drop0 (ws : List (BitVec 64)) (o i : Nat) : (ws.drop o).getD i 0#64 = ws.getD (o + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem zx_lo (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = ConLecheX86.Prove.Store.fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]; omega

theorem zx_hi (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = ConLecheX86.Prove.Store.fld w 32 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ConLecheX86.Prove.Store.fld]; omega

theorem fld32_lt (w : BitVec 64) (lo : Nat) : ConLecheX86.Prove.Store.fld w lo 32 < 2 ^ 32 := by unfold ConLecheX86.Prove.Store.fld; omega

/-- `testl $256, 0(%rdi)`: bit 8 of the word. -/
theorem and256 (w : BitVec 64) : (BitVec.setWidth 32 w &&& 256#32).toNat = ConLecheX86.Prove.Store.fld w 8 1 * 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [X86WP.Heap.land_shifted_mask _ 1 8 (by decide)]
  simp only [X86WP.Heap.fld, ConLecheX86.Prove.Store.fld]
  omega

theorem bit8_ne0 {w : BitVec 64} {v : Bool} (hv : BitIs w 8 v)
    (h : (BitVec.setWidth 32 w &&& 256#32 == 0#32) = false) : v = true := by
  unfold BitIs at hv
  have e := and256 w
  cases v
  · exfalso
    have : BitVec.setWidth 32 w &&& 256#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [e, hv]; rfl
    rw [this] at h; simp at h
  · rfl

theorem bit8_eq0 {w : BitVec 64} {v : Bool} (hv : BitIs w 8 v)
    (h : (BitVec.setWidth 32 w &&& 256#32 == 0#32) = true) : v = false := by
  unfold BitIs at hv
  have e := and256 w
  rw [show BitVec.setWidth 32 w &&& 256#32 = 0#32 by simpa using h, hv] at e
  cases v
  · rfl
  · simp at e

/-- `xorl %eax, %eax; testl $256, 0(%rdi); setne %al`: the bit as a number. -/
theorem setne_isK {w : BitVec 64} {v : Bool} (hv : BitIs w 8 v) :
    ((0#64).replaceLow (BitVec.ofNat 8 (!(BitVec.setWidth 32 w &&& 256#32 == 0#32)).toNat)).toNat = v.toNat := by
  cases h : (BitVec.setWidth 32 w &&& 256#32 == 0#32)
  · rw [bit8_ne0 hv h]; rfl
  · rw [bit8_eq0 hv h]; rfl

/-- `leaq 4(%rsi,%rax,8)` with `rax` = the high half of a word: the address of a counted list's elements. -/
theorem ks_addr (base w : BitVec 64) :
    base + BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) * 8#64 + 4#64 =
      base + BitVec.ofNat 64 (4 * (2 * ConLecheX86.Prove.Store.fld w 32 32 + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have h1 := zx_hi w
  have h2 := fld32_lt w 32
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h1]; omega

theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

/-- The frame is writable. -/
theorem frame_wr [XHost] {lo r b : BitVec 64} (ha : StackArea lo r) (hb : b.toNat + 248 = r.toNat)
    (hl : lo.toNat ≤ b.toNat) : WrOK b 256 := by
  obtain ⟨_, h2, hw⟩ := ha
  refine hw.within ?_
  have := b.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]
  omega

theorem forall_kids2 {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hty, hbb, live_of_decode (by rw [ht]; rfl), live_of_decode (by rw [hb]; rfl)⟩

/-- A callee's give-up: the caller's frame is dropped into `anyHeap`, `R` stays. -/
theorem any_drop {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

/-! ## Reads the proof states itself, the CREC areas -/

theorem any_here {X B : SepProp} : X ∗ B ⊢ X ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

theorem any_skip {A B X : SepProp} (h : B ⊢ X ∗ anyHeap) : A ∗ B ⊢ X ∗ anyHeap := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc, sepConj_comm A X, sepConj_assoc]
  exact any_here

theorem any_last {X : SepProp} : X ⊢ X ∗ anyHeap := by
  have h := sepConj_mono_right (P := X) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

theorem any_chain {P Q A : SepProp} (h1 : P ⊢ Q ∗ anyHeap) (h2 : Q ⊢ A ∗ anyHeap) : P ⊢ A ∗ anyHeap := by
  refine SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) ?_)
  rw [sepConj_assoc]
  exact any_here

/-! ## The cuts -/

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

end Region

end ConLecheX86.Prove.F7.IotaRecA
