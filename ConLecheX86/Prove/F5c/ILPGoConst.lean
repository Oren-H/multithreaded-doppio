import ConLecheX86.Prove.F5c.ILPGoFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Prove.F5c.ILPGo.Const

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo

/-! ## The frame from the arm's stack pointer -/

theorem fr_addr {r t : BitVec 64} (h : r = t - BitVec.ofNat 64 56) :
    t = r + 56#64 ∧ t - 8#64 = r + 48#64 ∧ t - 16#64 = r + 40#64 ∧ t - 24#64 = r + 32#64 ∧
      t - 32#64 = r + 24#64 ∧ t - 40#64 = r + 16#64 ∧ t - 48#64 = r + 8#64 ∧ t - 56#64 = r := by
  subst h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

variable [XHost]

omit [XHost] in
theorem limitCell_eq (S lim : BitVec 64) : LimitCell S lim = ((S + 56#64) ↦₆₄ lim) := rfl

/-! ## Model facts -/

omit [XHost] in
/-- A name handle that decodes is below `2^32`. -/
theorem name_lt32 {st : Store} (hwf : st.WF) {n : Handle} (h : (st.decodeN n).isSome) : n < 2 ^ 32 := by
  obtain ⟨nm, hn⟩ := Option.isSome_iff_exists.mp h
  have hi := ConLecheX86.Link.decodeN_inv hn
  have hv : ∃ w, st.viewN? n = some w := by
    cases nm with
    | anonymous => exact ⟨_, hi⟩
    | str p x => obtain ⟨a, b, ha, -⟩ := hi; exact ⟨_, ha⟩
    | num p k => obtain ⟨a, ha, -⟩ := hi; exact ⟨_, ha⟩
  obtain ⟨w, hw⟩ := hv
  exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewN hw)).2

omit [XHost] in
/-- The name and the level list of a `const` node decode. -/
theorem const_kids {st : Store} (hwf : st.WF) {h n vs : Handle} (hv : st.viewE? h = some (.const n vs)) :
    (st.decodeN n).isSome ∧ (st.decodeLs vs).isSome := by
  have := decodeE_isSome_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at this
  exact opt2_isSome_left this

omit [XHost] in
theorem ofNat_toNat_of_lt {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 64 n).toNat = n := by
  simp only [BitVec.toNat_ofNat]; lia

/-! ## The level buffer: a region of `4 k` bytes as `k` cells of 32 bits -/

omit [XHost] in
/-- Every 4-byte list is the little-endian bytes of one 32-bit word. -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

omit [XHost] in
theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_exists_bytes a 4 (by decide)]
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

omit [XHost] in
/-- **A region of `4 k` bytes holds `k` cells of 32 bits** (of some values). -/
theorem region_w32 (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ cs : List (BitVec 32), ⌜cs.length = k⌝ ∗ (ConLecheX86.Prove.Store.pointsToWords32 a cs) := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    refine entails_trans ?_
      (sepExists_intro (P := fun cs : List (BitVec 32) => ⌜cs.length = 0⌝ ∗ (ConLecheX86.Prove.Store.pointsToWords32 a cs)) [])
    show emp ⊢ ⌜([] : List (BitVec 32)).length = 0⌝ ∗ (ConLecheX86.Prove.Store.pointsToWords32 a [])
    rw [pure_sepConj_of_true (show ([] : List (BitVec 32)).length = 0 from rfl), ConLecheX86.Prove.Store.pointsToWords32_nil]; exact entails_refl _
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia), memRegion_four,
      sepExists_sepConj]
    refine sepExists_elim (fun v => ?_)
    refine entails_trans (sepConj_mono_right (ih _ (by lia))) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim (fun cs => ?_)
    rw [sepConj_pure_left_comm]
    refine pure_elim (fun hl => ?_)
    refine entails_trans ?_
      (sepExists_intro (P := fun cs : List (BitVec 32) => ⌜cs.length = k + 1⌝ ∗ (ConLecheX86.Prove.Store.pointsToWords32 a cs)) (v :: cs))
    show _ ⊢ ⌜(v :: cs).length = k + 1⌝ ∗ (ConLecheX86.Prove.Store.pointsToWords32 a (v :: cs))
    rw [pure_sepConj_of_true (show (v :: cs).length = k + 1 by simp [hl]), ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact entails_refl _

omit [XHost] in
theorem sat_ex {α : Type} {P : α → SepProp} {m : Mem 64} (h : m ⊨ ∃∗ a, P a) : ∃ a, m ⊨ P a := by
  obtain ⟨hh, ⟨a, ha⟩, hk⟩ := h; exact ⟨a, hh, ha, hk⟩

omit [XHost] in
theorem sat_pure {φ : Prop} {P : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hp, hk⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, hh, hp.2, hk⟩

omit [XHost] in
/-- **The buffer carved at an exit**: a region `memRegion b n` of the memory (`n = 4 k`) as `k` cells of some
values. -/
theorem exitS_carve {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {P F : SepProp}
    {b : BitVec 64} {n k : Nat} (hP : P ⊢ memRegion b n ∗ F) (hn : n = 4 * k) (hk : 4 * k ≤ 2 ^ 64)
    (h : ∀ cs : List (BitVec 32), cs.length = k → ExitS E a s (Satisfies ((ConLecheX86.Prove.Store.pointsToWords32 b cs) ∗ F))) :
    ExitS E a s (Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  rw [hn] at h1
  have h2 := Satisfies.mono (sepConj_mono_left (region_w32 b k hk)) h1
  rw [sepExists_sepConj] at h2
  obtain ⟨cs, h3⟩ := sat_ex h2
  rw [sepConj_assoc] at h3
  obtain ⟨hl, h4⟩ := sat_pure h3
  exact h cs hl m h4

omit [XHost] in
/-- A give-up: the region's frame `R` out of the memory. -/
theorem drop_of {P R X : SepProp} {m : Mem 64} (h : P ⊢ R ∗ X) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (entails_trans h (entails_trans (Entails.of_eq (sepConj_comm _ _))
    (sepConj_mono_left (entails_anyHeap _)))) hm

/-! ## The loop: the list's elements, the buffer's cells, the made list -/

omit [XHost] in
/-- The elements of a level list that decodes decode. -/
theorem ls_elem_dec {st : Store} {h : Handle} {hs : List Handle} (hv : st.viewLs? h = some hs)
    (hd : (st.decodeLs h).isSome) : ∀ u ∈ hs, (st.decodeL u).isSome := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨hs', hv', -, hdl⟩ := ConLecheX86.Link.decodeLs_inv hL
  rw [hv] at hv'
  cases hv'
  have := ConLecheX86.Link.decodeLList_isSome st hs
  rw [hdl] at this
  intro u hu
  exact List.all_eq_true.mp this.symm u hu

omit [XHost] in
theorem isSomeL_ext {st st' : Store} (hx : Ext st st') {u : Handle} (hs : (st.decodeL u).isSome) :
    (st'.decodeL u).isSome := by
  cases hd : st.decodeL u with
  | none => rw [hd] at hs; cases hs
  | some X => rw [ConLecheX86.Link.decodeL_ext hx hd]; rfl

omit [XHost] in
theorem take_set_succ {α : Type} (l : List α) (i : Nat) (v : α) (hi : i < l.length) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  rw [List.take_succ, List.take_set_of_le (Nat.le_refl i), List.getElem?_set_self hi]; rfl

omit [XHost] in
/-- The cells of the buffer as a region again. -/
theorem w32_region (a : BitVec 64) (cs : List (BitVec 32)) (h : 4 * cs.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a cs ⊢ memRegion a (4 * cs.length) := by
  induction cs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero];
           exact entails_refl _
  | cons v cs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons,
      show 4 * (cs.length + 1) = 4 + 4 * cs.length by lia,
      memRegion_split a 4 (4 * cs.length) (by simp at h; lia), memRegion_four]
    refine sepConj_mono (sepExists_intro (P := fun v : BitVec 32 => a ↦₃₂ v) v) ?_
    exact ih _ (by simp at h; lia)

omit [XHost] in
theorem buf_split (a : BitVec 64) (cs : List (BitVec 32)) (i : Nat) :
    ConLecheX86.Prove.Store.pointsToWords32 a cs = ConLecheX86.Prove.Store.pointsToWords32 a (cs.take i) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * (cs.take i).length)) (cs.drop i) := by
  conv => lhs; rw [← List.take_append_drop i cs]
  exact ConLecheX86.Prove.Store.pointsToWords32_append _ _ _

omit [XHost] in
theorem ce_rdi' (s : MachineData) (a : Int64) : (callEntry s a).regs.rdi = s.regs.rdi := rfl

omit [XHost] in
/-- The two parts of the buffer (the list given to `st_mk_llist`, the rest) as the region again. -/
theorem buf_merge {P F : SepProp} {m : Mem 64} {a : BitVec 64} {cs : List (BitVec 32)} {i : Nat}
    (hP : P ⊢ (ConLecheX86.Prove.Store.pointsToWords32 a (cs.take i) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * (cs.take i).length)) (cs.drop i)) ∗ F)
    (hl : 4 * cs.length ≤ 2 ^ 64) (hm : m ⊨ P) : m ⊨ memRegion a (4 * cs.length) ∗ F := by
  refine Satisfies.mono (entails_trans hP (sepConj_mono_left ?_)) hm
  rw [← buf_split a cs i]
  exact w32_region a cs hl

theorem wpS_rd_intro {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hrd : X86WP.MemRd (Satisfies P) a w v)
    (h : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hrd

end ConLecheX86.Prove.F5c.ILPGo.Const

namespace ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.Prove.F5c ILPGo.Const

variable [XHost]

end ConLecheX86.Prove.F5c.ILPGo
