import ConLecheX86.F2.Prove.F7.Infer.GuardOpened
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.CtxK
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.Prove.F7.Infer

namespace Rows

theorem rowCells_nil (p : BitVec 64) : RowCells p [] = emp := rfl

theorem rowCells_cons (p : BitVec 64) (h : H) (rs : List H) :
    RowCells p (h :: rs) = memRegion p 8 ∗ ((p + 8#64) ↦₃₂ BitVec.ofNat 32 h) ∗
      memRegion (p + 12#64) 4 ∗ RowCells (p + 16#64) rs := rfl

theorem rowCells_append (p : BitVec 64) (l1 l2 : List H) :
    RowCells p (l1 ++ l2) = RowCells p l1 ∗ RowCells (p + BitVec.ofNat 64 (16 * l1.length)) l2 := by
  induction l1 generalizing p with
  | nil =>
    have e : p + BitVec.ofNat 64 (16 * ([] : List H).length) = p := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [List.nil_append, rowCells_nil, emp_sepConj, e]
  | cons hd l1 ih =>
    have e : p + 16#64 + BitVec.ofNat 64 (16 * l1.length) =
        p + BitVec.ofNat 64 (16 * (hd :: l1).length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]
      lia
    rw [List.cons_append, rowCells_cons, rowCells_cons, ih, e]
    simp only [sepConj_assoc]

theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

/-- The rows' cells are bytes. -/
theorem rowCells_region (p : BitVec 64) (rows : List H) (hl : 16 * rows.length ≤ 2 ^ 64) :
    RowCells p rows ⊢ memRegion p (16 * rows.length) := by
  induction rows generalizing p with
  | nil => rw [rowCells_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact SepProp.entails_refl _
  | cons hd rs ih =>
    have hl' : 16 * rs.length ≤ 2 ^ 64 := by simp only [List.length_cons] at hl; lia
    rw [rowCells_cons]
    have e1 : 16 * (hd :: rs).length = 8 + (4 + (4 + 16 * rs.length)) := by
      simp only [List.length_cons]; lia
    have hl2 : 8 + (4 + (4 + 16 * rs.length)) ≤ 2 ^ 64 := by rw [← e1]; exact hl
    rw [e1, memRegion_split p 8 _ (by lia), memRegion_split _ 4 _ (by lia), memRegion_split _ 4 _ (by lia)]
    have a1 : p + BitVec.ofNat 64 8 = p + 8#64 := rfl
    have a2 : p + 8#64 + BitVec.ofNat 64 4 = p + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have a3 : p + 12#64 + BitVec.ofNat 64 4 = p + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [a1, a2, a3]
    exact sepConj_mono (SepProp.entails_refl _) (sepConj_mono (pts32_region _ _)
      (sepConj_mono (SepProp.entails_refl _) (ih _ hl')))

/-- Row `r` apart, at the address `a` of its first byte. -/
theorem rowCells_at (p : BitVec 64) (rows : List H) {r : Nat} (hr : r < rows.length) (a : BitVec 64)
    (ha : p + BitVec.ofNat 64 (16 * r) = a) :
    RowCells p rows = (memRegion a 8 ∗ ((a + 8#64) ↦₃₂ BitVec.ofNat 32 rows[r]) ∗
      memRegion (a + 12#64) 4) ∗ (RowCells p (rows.take r) ∗ RowCells (a + 16#64) (rows.drop (r + 1))) := by
  conv => lhs; rw [← List.take_append_drop r rows]
  rw [rowCells_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hr), ha,
    List.drop_eq_getElem_cons hr, rowCells_cons]
  simp only [sepConj_assoc, sepConj_left_comm (RowCells p (List.take r rows))]

/-! ## Reads of a live expression node -/

theorem handleR_eq : Handle = Nat := rfl

theorem vE_entry {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v :=
  node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)

theorem vE_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : h + 3 ≤ img.us.length := by
  obtain ⟨-, -, -, hle, -⟩ := live_facts2 hok hv
  have hu : 3 ≤ (Node.e v).units := by
    unfold Node.units; split
    · lia
    · have := two_le_words (Node.e v); lia
  simp only [handleR_eq] at hle ⊢
  lia

/-- The tag byte of a live node's header unit. -/
theorem vE_tag8 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e v) := by
  obtain ⟨ent, he, hn⟩ := vE_entry hv
  have := (hok.arena.node h ent he).1.tag
  rw [hn] at this
  have h1 := tag32u img.us h
  rw [this, BitVec.toNat_setWidth] at h1
  have := (BitVec.setWidth 8 (img.us.getD h 0#32)).isLt
  lia

/-- A sort node's level: unit `h + 2`. -/
theorem vE_sort {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h u : Handle}
    (hv : st.viewE? h = some (.sort u)) :
    (st.decodeL u).isSome ∧ u < 2 ^ 32 ∧ (img.us.getD (h + 2) 0#32).toNat = u := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  have hl : (st.decodeL u).isSome := by simpa using hd
  have hu : u < 2 ^ 32 := by
    obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.mp hl
    have hinv := ConLecheX86.Link.decodeL_inv hlv
    have hw : ∃ w, st.viewL? u = some w := by
      cases lv with
      | zero => exact ⟨_, hinv⟩
      | succ _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, hv⟩
      | max _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, hv⟩
      | imax _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, hv⟩
      | param _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, hv⟩
    obtain ⟨w, hw⟩ := hw
    exact (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewL hw)).2
  refine ⟨hl, hu, ?_⟩
  obtain ⟨ent, he, hn⟩ := vE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hn] at hf
  have hf' : u64At img.us (h + 2) = pack u 0 := hf
  exact unit_nat (u64At_pack hf' hu (by decide)).1 hu

/-- Every heap of `P` owns the byte `a` read-write. -/
def OwnsAt (a : BitVec 64) (P : SepProp) : Prop := ∀ h, P.holds h → ∃ b, h.phys a = some (.rw b)

theorem OwnsAt.left {a : BitVec 64} {P Q : SepProp} (hp : OwnsAt a P) : OwnsAt a (P ∗ Q) := by
  rintro h ⟨h1, h2, -, rfl, hp1, -⟩
  obtain ⟨b, hb⟩ := hp h1 hp1
  exact ⟨b, by show (h1.phys a).or (h2.phys a) = _; rw [hb]; rfl⟩

theorem OwnsAt.right {a : BitVec 64} {P Q : SepProp} (hq : OwnsAt a Q) : OwnsAt a (P ∗ Q) := by
  rintro h ⟨h1, h2, hd, rfl, -, hq2⟩
  obtain ⟨b, hb⟩ := hq h2 hq2
  refine ⟨b, ?_⟩
  show (h1.phys a).or (h2.phys a) = _
  rcases hd.1 a with h0 | h0 | ⟨c, -, h0⟩
  · rw [h0, hb]; rfl
  · rw [hb] at h0; cases h0
  · rw [hb] at h0; cases h0

theorem OwnsAt.disj {a : BitVec 64} {P Q : SepProp} (hp : OwnsAt a P) (hq : OwnsAt a Q) {m : Mem 64}
    (hm : m ⊨ P ∗ Q) : False := by
  obtain ⟨h, ⟨h1, h2, hd, -, hp1, hq2⟩, -⟩ := hm
  obtain ⟨b1, e1⟩ := hp h1 hp1
  obtain ⟨b2, e2⟩ := hq h2 hq2
  rcases hd.1 a with h0 | h0 | ⟨c, h0, -⟩
  · rw [e1] at h0; cases h0
  · rw [e2] at h0; cases h0
  · rw [e1] at h0; cases h0

theorem ownsAt_pts64 (a v : BitVec 64) : OwnsAt a (a ↦₆₄ v) := by
  rintro h ⟨h1, h2, -, rfl, hp1, -⟩
  have e : h1 = Heap.singleton (a + 0#64) (v.extractLsb' 0 8) := hp1
  subst e
  refine ⟨v.extractLsb' 0 8, ?_⟩
  show ((if a = a + 0#64 then some (HeapCell.rw (v.extractLsb' 0 8)) else none).or (h2.phys a)) = _
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) : a = a + 0#64))]; rfl

theorem ownsAt_region {base a : BitVec 64} {len : Nat} (hin : (a - base).toNat < len) :
    OwnsAt a (memRegion base len) := by
  rintro h ⟨f, hf⟩
  have e : h = regionHeap base len f := hf
  subst e
  exact ⟨f a, show (if InRegion base len a then some (HeapCell.rw (f a)) else none) = _ from ite_eq_left_of_eq_true _ _ (eq_true (show InRegion base len a from hin))⟩

/-- **No wrap**: in a memory holding a cell at `r` and, apart from it, the stack area `[lo, b)` with
`lo ≤ r`, the area ends at or below `r`. -/
theorem area_below {m : Mem 64} {r v lo b : BitVec 64} {X Y A B R : SepProp}
    (hm : m ⊨ ((r ↦₆₄ v) ∗ X) ∗ (Y ∗ ((A ∗ B ∗ memRegion lo (b.toNat - lo.toNat)) ∗ R)))
    (hlo : lo.toNat ≤ r.toNat) : b.toNat ≤ r.toNat := by
  refine Nat.le_of_not_lt fun hlt => OwnsAt.disj (OwnsAt.left (ownsAt_pts64 r v))
    (OwnsAt.right (OwnsAt.left (OwnsAt.right (OwnsAt.right (ownsAt_region ?_))))) hm
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hlo)]
  lia

/-! ## The buffer -/

/-- The buffer's base (`rsp` and `rbp` from the cut `infer_guard__gcheck` on): `t.rsp - 88 - gZ`. -/
def bp (t : MachineData) (nP i : Nat) : BitVec 64 := t.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 (gZ nP i)

theorem bp_def (t : MachineData) (nP i : Nat) :
    bp t nP i = t.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 (gZ nP i) := rfl

theorem gZ_eq (nP i : Nat) : gZ nP i = (4 * nP + 15) / 16 * 16 + 16 * i + 80 := rfl

/-- The buffer at `b`: the size, the counter's word (`w8` at `b + 8`), the row count, the field index, `nP`, the
guard sort's handle, the depth `dw`, 8 spare bytes, the rows, the rest. -/
def Buf (b : BitVec 64) (nP i g dw : Nat) (w8 : BitVec 64 → SepProp) (rows : List H) : SepProp :=
  (b ↦₆₄ BitVec.ofNat 64 (gZ nP i)) ∗ w8 (b + 8#64) ∗ ((b + 16#64) ↦₆₄ BitVec.ofNat 64 rows.length) ∗
    ((b + 24#64) ↦₆₄ BitVec.ofNat 64 i) ∗ ((b + 32#64) ↦₆₄ BitVec.ofNat 64 nP) ∗
    ((b + 40#64) ↦₆₄ BitVec.ofNat 64 g) ∗ ((b + 48#64) ↦₆₄ BitVec.ofNat 64 dw) ∗ memRegion (b + 56#64) 8 ∗ RowCells (b + 64#64) rows ∗
    memRegion (b + BitVec.ofNat 64 (64 + 16 * rows.length)) (gZ nP i - 64 - 16 * rows.length)

/-- The frame of `infer_body`'s form, relative to `b = t.rsp - 88`. -/
theorem bframe_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 88#64) :
    Body.BFrame ra t = ((b + 88#64) ↦₆₄ ra.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((b + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 56 := by
  have e1 : b + 88#64 - 8#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 88#64 - 16#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 88#64 - 24#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 88#64 - 32#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 88#64 - 88#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 88#64) 56 = _
  rw [hb, e1, e2, e3, e4, e5]

/-- An end's memory: the callee's or the function's cells absorbed. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- Two adjacent stretches make one. -/
theorem reg_cat {P Q : SepProp} {a a' : BitVec 64} {n m : Nat} (hP : P ⊢ memRegion a n)
    (hQ : Q ⊢ memRegion a' m) (ha : a + BitVec.ofNat 64 n = a') (h : n + m ≤ 2 ^ 64) :
    P ∗ Q ⊢ memRegion a (n + m) := by
  rw [memRegion_split a n m h, ha]; exact sepConj_mono hP hQ

/-- The buffer is a stretch of `gZ` bytes. -/
theorem buf_region {b : BitVec 64} {nP i g dw : Nat} {w8 : BitVec 64 → SepProp} {rows : List H}
    (hw : w8 (b + 8#64) ⊢ memRegion (b + 8#64) 8) (hZ : 64 + 16 * rows.length ≤ gZ nP i)
    (hb : b.toNat + gZ nP i < 2 ^ 64) : Buf b nP i g dw w8 rows ⊢ memRegion b (gZ nP i) := by
  have e : gZ nP i = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (16 * rows.length +
      (gZ nP i - 64 - 16 * rows.length))))))))) := by lia
  have hb' := b.isLt
  rw [e]
  refine reg_cat (pointsTo64_memRegion _ _) (reg_cat hw (reg_cat (pointsTo64_memRegion _ _)
    (reg_cat (pointsTo64_memRegion _ _) (reg_cat (pointsTo64_memRegion _ _) (reg_cat (pointsTo64_memRegion _ _)
    (reg_cat (pointsTo64_memRegion _ _) (reg_cat (entails_refl _) (reg_cat (rowCells_region _ _ (by lia)) (entails_refl _) ?_ (by lia))
      ?_ (by lia)) ?_ (by lia)) ?_ (by lia)) ?_ (by lia)) ?_ (by lia)) ?_ (by lia)) ?_ (by lia)) rfl (by lia)
  all_goals (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)

/-- The memory given back at the return: the stack area below `sp`, the buffer at `sp` and the frame above it
make the stack area below `b + 88`. -/
theorem ret_full {lo sp bb : BitVec 64} {nP i g dw : Nat} {w8 : BitVec 64 → SepProp} {rows : List H}
    {v1 v2 v3 v4 : BitVec 64} (hsb : bb = sp) (hw : w8 (bb + 8#64) ⊢ memRegion (bb + 8#64) 8)
    (hZ : 64 + 16 * rows.length ≤ gZ nP i) (hlo : lo.toNat ≤ sp.toNat)
    (hb : sp.toNat + gZ nP i + 88 < 2 ^ 64) :
    memRegion lo (sp.toNat - lo.toNat) ∗ (Buf bb nP i g dw w8 rows ∗ (memRegion (BitVec.ofNat 64 (gZ nP i) + sp) 56 ∗
      (((BitVec.ofNat 64 (gZ nP i) + sp + 56#64) ↦₆₄ v1) ∗ (((BitVec.ofNat 64 (gZ nP i) + sp + 64#64) ↦₆₄ v2) ∗
      (((BitVec.ofNat 64 (gZ nP i) + sp + 72#64) ↦₆₄ v3) ∗ ((BitVec.ofNat 64 (gZ nP i) + sp + 80#64) ↦₆₄ v4))))))
    ⊢ memRegion lo ((BitVec.ofNat 64 (gZ nP i) + sp + 88#64).toNat - lo.toNat) := by
  subst hsb
  have hgz : gZ nP i < 2 ^ 64 := by lia
  have ht : (BitVec.ofNat 64 (gZ nP i) + bb + 88#64).toNat - lo.toNat =
      (bb.toNat - lo.toNat) + (gZ nP i + (56 + (8 + (8 + (8 + 8))))) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [ht]
  refine reg_cat (entails_refl _) (reg_cat (buf_region hw hZ (by lia)) (reg_cat (entails_refl _)
    (reg_cat (pointsTo64_memRegion _ _) (reg_cat (pointsTo64_memRegion _ _) (reg_cat (pointsTo64_memRegion _ _)
      (pointsTo64_memRegion _ _) ?_ (by lia)) ?_ (by lia)) ?_ (by lia)) ?_ (by lia)) ?_ (by lia))
      ?_ (by lia)
  all_goals first
    | rfl
    | (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> lia)

section Machine
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The memory from the cut on: the frame of `infer_body`'s form, the buffer at `b`, the reduction state's cells
at the image `xc` and fuel `φc`, the stack area below `top`, the caller's frame. -/
def GMem (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W)
    (rows : List H) (dw : Nat) (b : BitVec 64) (w8 : BitVec 64 → SepProp) (xc : KImg (KView.withEnv W)) (φc : Nat)
    (top : BitVec 64) : SepProp :=
  Body.BFrame ra t ∗ (Buf b o.nP y.a.i o.g dw w8 rows ∗ ((KCells (KView.withEnv W) y.S y.B xc ∗
    KnotWords y.S y.lim φc y.e ∗ memRegion y.lo (top.toNat - y.lo.toNat)) ∗ R))

/-- The cuts of this part. -/
inductive Cut where
  | check
  /-- the loop head: `r` rows passed, the model state, the image, the fuel -/
  | loop (r : Nat) (σc : RState) (xc : KImg (KView.withEnv W)) (φc : Nat)

/-- What holds at the loop head besides the memory. -/
def LoopPre (n : Nat) (y : KArgs (KView.withEnv W) GArg) (t : MachineData) (o : GOpen W) (rows : List H)
    (r : Nat) (σc : RState) (xc : KImg (KView.withEnv W)) (φc : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = bp t o.nP y.a.i ∧ s.regs.rbp.toBitVec = bp t o.nP y.a.i ∧
    s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
    y.lim.toNat ≤ (bp t o.nP y.a.i).toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧ y.a.i < 2 ^ 32 ∧ y.a.D < 2 ^ 29 ∧ o.nP < 2 ^ 32 ∧
    rows.length ≤ y.a.i + 1 ∧ r ≤ rows.length ∧
    RunsTo (checkProjGuardHF2 (K y.fe n y.e) y.fe y.a.D (y.a.tb.entryH y.a.i) y.a.us y.σ) y.σ.store.ctx
      (askK (K y.fe n y.e) o.gs y.a.D o.nP y.a.i (rows.drop r)) σc ∧
    (∀ h ∈ rows, LiveE σc.store h) ∧ o.g < 2 ^ 32 ∧
    σc.store.decodeL o.g = some o.gs ∧ Level.zeronessOf o.gs ≠ .never ∧
    KRep (KView.withEnv W) y.fe xc σc ∧ KGeom (KView.withEnv W) y.x xc ∧ Grown y.σ.store σc ∧
    φc ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img ∧ KAcc (KView.withEnv W) y.S y.B y.x ∧
    (bp t o.nP y.a.i).toNat + gZ o.nP y.a.i + 88 = t.regs.rsp.toBitVec.toNat

def cuts (n : Nat) (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W)
    (rows : List H) : Cuts (Cut W) where
  lab
    | .check => "infer_guard__gcheck"
    | .loop .. => "infer_guard__gcloop"
  pre
    | .check => fun s => RowsPre W K n y t o rows s ∧
        (bp t o.nP y.a.i).toNat + gZ o.nP y.a.i + 88 = t.regs.rsp.toBitVec.toNat
    | .loop r σc xc φc => LoopPre W K n y t o rows r σc xc φc
  mem
    | .check => fun _ => SepProp.Satisfies (GMem W y R ra t o rows y.a.D (bp t o.nP y.a.i) (fun a => memRegion a 8) o.x
        o.φ (bp t o.nP y.a.i))
    | .loop r _ xc φc => fun _ => SepProp.Satisfies (GMem W y R ra t o rows (y.a.D + o.nP + y.a.i) (bp t o.nP y.a.i)
        (fun a => a ↦₆₄ BitVec.ofNat 64 r) xc φc (bp t o.nP y.a.i))
  meas
    | .check => fun _ => rows.length + 1
    | .loop r .. => fun _ => rows.length - r

omit [XHost] in
theorem gZ_lt {nP i : Nat} (hnP : nP < 2 ^ 32) (hi : i < 2 ^ 32) : gZ nP i < 2 ^ 40 := by
  rw [gZ_eq]; lia

/-- The buffer and the frame above it are writable (from the stack area of the entry). -/
theorem buf_wr {lo r b : BitVec 64} {g : Nat} (ha : StackArea lo r) (hlo : lo.toNat ≤ b.toNat)
    (hnw : b.toNat + g + 88 = r.toNat) : WrOK b (g + 96) :=
  ha.2.2.within (by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hlo)]; lia)

theorem r_check {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (y : KArgs (KView.withEnv W) GArg)
    (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W) (rows : List H) :
    (cuts W K n y R ra t o rows).Region ((guardC2 W K n).Outcome 0 y R ra t) .check := by
  xenter hk
  obtain ⟨⟨hsp, hbp, -, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hn, htop, hi32, hD, -, hnP32, hlen, hM,
    hlive, hg32, hdg, hnv, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hnw⟩ := hpre
  have hbp' : s.regs.rbp.toBitVec = bp t o.nP y.a.i := hbp
  have hsp' : s.regs.rsp.toBitVec = bp t o.nP y.a.i := hsp
  have hgz : 64 + 16 * rows.length ≤ gZ o.nP y.a.i := by rw [gZ_eq]; lia
  have hgl := gZ_lt hnP32 hi32
  have hlim' : y.lim.toNat ≤ (bp t o.nP y.a.i).toNat := hlim
  have hbw : WrOK s.regs.rbp.toBitVec (gZ o.nP y.a.i + 96) := by
    rw [hbp']; exact buf_wr harea (by unfold cStackSlack at hlo; lia) hnw
  rw [show GMem W y R ra t o rows y.a.D (bp t o.nP y.a.i) (fun a => memRegion a 8) o.x o.φ (bp t o.nP y.a.i) =
    GMem W y R ra t o rows y.a.D s.regs.rbp.toBitVec (fun a => memRegion a 8) o.x o.φ s.regs.rsp.toBitVec by
    rw [hbp', hsp']]
  simp only [GMem, Buf]
  xrun hk
  xcut (.loop 0 o.σ o.x o.φ)
  · exact ⟨hsp', hbp', hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim', hn, htop, hi32, hD, hnP32, hlen,
      Nat.zero_le _, hM, hlive, hg32, hdg, hnv, hrep, hgeo, hext, hφ, hext_pk, hacc, hnw⟩
  · rw [← hbp']
    simp only [GMem, Buf]
    rw [show s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat by rw [hbp', hsp'],
      show BitVec.ofNat 64 (y.a.D + o.nP + y.a.i) = BitVec.ofNat 64 y.a.i + BitVec.ofNat 64 o.nP + BitVec.ofNat 64 y.a.D by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia]
    xsep hm
  · lia

set_option maxHeartbeats 2000000 in
theorem r_loop {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (hK : KnotMeets (KView.withEnv W) K n) (hCF : CtxFree (KView.withEnv W))
    (hzww : Lvl.Zww.zwwC.Meets 0 (Kraken.Labels.label! "lvl_zero_where_zero"))
    (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W)
    (rows : List H) (r : Nat) (σc : RState) (xc : KImg (KView.withEnv W)) (φc : Nat) :
    (cuts W K n y R ra t o rows).Region ((guardC2 W K n).Outcome 0 y R ra t) (.loop r σc xc φc) := by
  xenter hk
  obtain ⟨hsp, hbp, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hn, htop, hi32, hD, hnP32, hlen, hr, hM,
    hlive, hg32, hdg, hnv, hrep, hgeo, hext, hφ, hext_pk, hacc, hnw⟩ := hpre
  have hgz : 64 + 16 * rows.length ≤ gZ o.nP y.a.i := by rw [gZ_eq]; lia
  have hgl := gZ_lt hnP32 hi32
  have hbw : WrOK s.regs.rbp.toBitVec (gZ o.nP y.a.i + 96) := by
    rw [hbp]; exact buf_wr harea (by unfold cStackSlack at hlo; lia) hnw
  rw [← hbp]
  simp only [GMem, Buf]
  rw [show s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat by rw [hbp, hsp]]
  by_cases hrl : r < rows.length
  · have hsh : BitVec.ofNat 64 r <<< 4 = BitVec.ofNat 64 (16 * r) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia
    have ha : s.regs.rbp.toBitVec + 64#64 + BitVec.ofNat 64 (16 * r) =
        s.regs.rbp.toBitVec + (BitVec.ofNat 64 r <<< 4) + 64#64 := by rw [hsh]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have ha8 : s.regs.rbp.toBitVec + (BitVec.ofNat 64 r <<< 4) + 64#64 + 8#64 =
        s.regs.rbp.toBitVec + (BitVec.ofNat 64 r <<< 4) + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hoff : ∀ c : Nat, c < 16 → s.regs.rbp.toBitVec + (BitVec.ofNat 64 r <<< 4) + BitVec.ofNat 64 (64 + c) -
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (16 * r + 64 + c) := by
      intro c _; rw [hsh]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := s.regs.rbp.toBitVec.isLt; lia
    have hrd72 : RdOK (s.regs.rbp.toBitVec + (BitVec.ofNat 64 r <<< 4) + 72#64) 4 := by
      refine RdOK.within_wr hbw ?_
      rw [hoff 8 (by lia)]; simp only [BitVec.toNat_ofNat]; lia
    rw [rowCells_at _ rows hrl _ ha, ha8]
    xstep 3
    refine wpS_jcc (ht := ?jt) (hf := ?jf)
    case jt =>
      intro hc; exfalso
      simp [X86WP.Cond.ae_sub, BitVec.ult, BitVec.toNat_ofNat] at hc; lia
    intro _
    xrun hk
    have hlv := hlive rows[r] (List.getElem_mem hrl)
    have hdom32 : rows[r] < 2 ^ 32 := hlv.lt32 hrep.1.wf
    have hdi : (BitVec.setWidth 64 (BitVec.ofNat 32 rows[r])).toNat = rows[r] := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdom32,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hdom32 (by decide))]
    have hdx : (BitVec.ofNat 64 (y.a.D + o.nP + y.a.i)).toNat = y.a.D + o.nP + y.a.i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have htl := t.regs.rsp.toBitVec.isLt
    have hgz16 : gZ o.nP y.a.i % 16 = 0 := by rw [gZ_eq]; lia
    have hspN : s.regs.rsp.toBitVec.toNat + gZ o.nP y.a.i + 88 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hnw
    have hlo' : y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat := by
      rw [hsp]; exact Nat.le_trans hlo hlim
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := gZ o.nP y.a.i + 96) (by unfold cStackSlack at hlo'; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (gZ o.nP y.a.i + 96) = s.regs.rsp.toBitVec - 8#64 by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia] at this
    have hneed' : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo'; lia
    xcallK2 hK.infer with (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, (⟨rows[r], true, (y.a.D + o.nP + y.a.i)⟩ : HFD)⟩ :
      KArgs (KView.withEnv W) HFD) (frame := F1)
    case hmem => simp only [KAt]; xent
    case h14 => exact (congrArg UInt64.toBitVec h14).trans hS
    case h15 => exact (congrArg UInt64.toBitVec h15).trans hB
    case hregs => exact ⟨hdi, rfl, hdx, hlv⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hn
    case htop => exact Nat.le_trans hφ htop
    case hlo => exact hlo
    case hneed => exact hneed'
    case hacc => exact hacc.of_geom hgeo
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [guardC2_outcome]
      exact rmC.out_end_of (KView.withEnv W) hg' h14 h15 hkept (end_any hm' (by xent))
    case hret =>
    intro s1 ti σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt]
    have hi1 : (K y.fe n y.e).inferIO (y.a.D + o.nP + y.a.i) rows[r] σc = .ok (ti, σ1) := hm1
    have hG1 : KGeom (KView.withEnv W) y.x x1 := (KGeom.trans hgeo hgeo1 : _)
    have hX1 : Grown y.σ.store σ1 := hext.step hext1
    have hX1_pk := pads_step hext hext1 hext_pk hext1_pk
    have hΦ1 : φ1 ≤ y.φ := Nat.le_trans hφ1 hφ
    have hrax1 : s1.regs.rax.toBitVec.toNat = ti := hres1.1
    have hti : LiveE σ1.store ti := hres1.2
    have hti32 : ti < 2 ^ 32 := hti.lt32 hrep1.1.wf
    xrun hk
    xcallK2 hK.whnf with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, (⟨ti, (y.a.D + o.nP + y.a.i)⟩ : HD)⟩ :
      KArgs (KView.withEnv W) HD) (frame := F2)
    case hmem => simp only [KAt]; xent
    case h14 => exact (congrArg UInt64.toBitVec h14).trans hS
    case h15 => exact (congrArg UInt64.toBitVec h15).trans hB
    case hregs => exact ⟨zx32 hrax1 hti32, hdx, hti⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hn
    case htop => exact Nat.le_trans hΦ1 htop
    case hlo => exact hlo
    case hneed => exact hneed'
    case hacc => exact hacc.of_geom hG1
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [guardC2_outcome]
      exact rmC.out_end_of (KView.withEnv W) hg' h14 h15 hkept (end_any hm' (by xent))
    case hret =>
    intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, KCells, StoreCells2]
    have hw2 : (K y.fe n y.e).whnf (y.a.D + o.nP + y.a.i) ti σ1 = .ok (w, σ2) := hm2
    have hG2 : KGeom (KView.withEnv W) y.x x2 := hG1.trans hgeo2
    have hX2 : Grown y.σ.store σ2 := hX1.step hext2
    have hX2_pk := pads_step hX1 hext2 hX1_pk hext2_pk
    have hΦ2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hΦ1
    obtain ⟨nv, hve⟩ := Option.isSome_iff_exists.mp hres2.2
    have hw3 := vE_span hrep2.1 hve
    have h15' : s.regs.r15.toBitVec = y.B := (congrArg UInt64.toBitVec h15).trans hB
    have h14' : s.regs.r14.toBitVec = y.S := (congrArg UInt64.toBitVec h14).trans hS
    have hacc2 := hacc.of_geom hG2
    have hBw : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15']; exact hacc2.1.2.1
    have hrax2 : s2.regs.rax.toBitVec.toNat = w := hres2.1
    have hw32 : w < 2 ^ 32 := hres2.2.lt32 hrep2.1.wf
    simp only [handleR_eq] at hw3 hw32 hrax2
    rw [← h15']
    xrun hk
    case ht =>
      xend
      rw [guardC2_outcome]
      exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15
        (by first | rfl | exact hdf) hkept (end_any hm (by xent))
    rename_i htag
    rw [hrax2] at htag
    have hte : tagOf (.e nv) = 3 := by
      rw [← vE_tag8 hrep2.1 hve]
      have := congrArg BitVec.toNat htag
      rw [BitVec.toNat_setWidth] at this
      have hl8 := (BitVec.setWidth 8 (x2.img.us.getD w 0#32)).isLt
      simp only [BitVec.toNat_ofNat] at this
      lia
    obtain ⟨u, rfl⟩ : ∃ u, nv = .sort u := by
      cases nv <;> first | exact ⟨_, rfl⟩ | exact absurd hte (of_decide_eq_true rfl)
    obtain ⟨hdu0, hu32, hsu⟩ := vE_sort hrep2.1 hve
    obtain ⟨uL, hdu⟩ := Option.isSome_iff_exists.mp hdu0
    have hX02 : σc.store.Ext σ2.store := hext1.trans hext2
    have hdg2 : σ2.store.decodeL o.g = some o.gs := ConLecheX86.Link.decodeL_ext hX02 hdg
    have hlo32 : y.lo.toNat + 262160 ≤ y.lim.toNat := by unfold cStackSlack at hlo; lia
    have hsr8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo'; lia
    rw [ConLecheX86.Prove.Lvl.Zeroness.split8 (r := s.regs.rsp.toBitVec) hsr8]
    xcallHe hzww with (⟨y.S, s.regs.r15.toBitVec, σ2.store, x2.img.us, y.lo, y.lim, o.g, o.gs, u, uL⟩ :
      Lvl.Zww.Args) (frame := F3)
    case hd => decide
    case hmem =>
      delta Lvl.Zww.zwwC Lvl.Zww.Cells
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact hal'
    case hdf => first | rfl | exact hdf
    case hargs =>
      refine ⟨h14', rfl, ?_, ?_, ⟨hrep2.1.wf2, hrep2.1.arena, hdg2, hdu, hlo32⟩, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 o.g))).toNat % 2 ^ 32 = o.g
        have hg64 : o.g < 2 ^ 64 := by simp only [handleR_eq] at hg32 ⊢; lia
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg64,
          Nat.mod_eq_of_lt hg32, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hg32 (by decide)), Nat.mod_eq_of_lt hg32]
      · show (BitVec.setWidth 64 (x2.img.us.getD (s2.regs.rax.toBitVec.toNat + 2) 0#32)).toNat % 2 ^ 32 = u
        rw [hrax2, BitVec.toNat_setWidth, hsu]
        simp only [handleR_eq] at hu32 ⊢; lia
      · show y.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo'; lia
    case hacc =>
      delta Lvl.Zww.zwwC
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      refine ⟨hBw, RdOK.within_wr hacc2.1.1 ?_, harea'⟩
      rw [show y.S + 56#64 - y.S = 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact harea'.guard (slack := 0) (by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo'; lia)
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl ?_)
      rw [guardC2_outcome]
      exact rmC.out_end_of (KView.withEnv W) hends h14 h15 hkept (end_any hm' (by xent))
    case hret =>
    intro s3 hres3
    simp only [afterCall, MachineData.noMem] at hres3
    delta Lvl.Zww.zwwC Lvl.Zww.Cells
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    xrun hk
    case ht =>
      xend
      rw [guardC2_outcome]
      exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15
        (by first | rfl | exact hdf) hkept (end_any hm (by xent))
    rename_i hnz
    rw [hres3] at hnz
    have hz : Level.zeroWhereZero o.gs uL = true := by
      cases hzv : Level.zeroWhereZero o.gs uL
      · change (BitVec.setWidth 32 (BitVec.ofNat 64 (Level.zeroWhereZero o.gs uL).toNat) == 0#32) = false at hnz
        rw [hzv] at hnz
        exact absurd hnz (by decide)
      · rfl
    have hM' : RunsTo (checkProjGuardHF2 (K y.fe n y.e) y.fe y.a.D (y.a.tb.entryH y.a.i) y.a.us y.σ) y.σ.store.ctx
        (askK (K y.fe n y.e) o.gs y.a.D o.nP y.a.i (rows.drop (r + 1))) σ2 := by
      refine hM.step ?_ hX02
      rw [List.drop_eq_getElem_cons hrl]; exact checkRows_pass hi1 hw2 hve hdu hz
    xcut (.loop (r + 1) σ2 x2 φ2)
    · exact ⟨hsp, hbp, (by first | exact hdf | rfl), hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hn, htop,
        hi32, hD, hnP32, hlen, hrl, hM', fun p hp => (hlive p hp).ext hX02, hg32, hdg2, hnv,
        hrep2, hG2, hX2, hΦ2, hX2_pk, hacc, hnw⟩
    · rw [← hbp]
      simp only [GMem, Buf, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [show s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat by rw [hbp, hsp],
        rowCells_at _ rows hrl _ ha, ha8,
        show s.regs.rbp.toBitVec + (BitVec.ofNat 64 r <<< 4) + 64#64 + 12#64 =
          s.regs.rbp.toBitVec + (BitVec.ofNat 64 r <<< 4) + 76#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rbp.toBitVec + (BitVec.ofNat 64 r <<< 4) + 64#64 + 16#64 =
          s.regs.rbp.toBitVec + (BitVec.ofNat 64 r <<< 4) + 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        ← h15', ConLecheX86.Prove.Lvl.Zeroness.split8 hsr8,
        show BitVec.ofNat 64 (r + 1) = BitVec.ofNat 64 r + 1#64 by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia]
      xsep hm
    · lia
  · have hrE : r = rows.length := by lia
    subst hrE
    have htl := t.regs.rsp.toBitVec.isLt
    have ht : t.regs.rsp.toBitVec = BitVec.ofNat 64 (gZ o.nP y.a.i) + s.regs.rsp.toBitVec + 88#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [← hnw, hsp]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hfw : WrOK (BitVec.ofNat 64 (gZ o.nP y.a.i) + s.regs.rsp.toBitVec) 96 := by
      refine hbw.within ?_
      rw [← hsp] at hbp
      rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt; lia
    rw [bframe_rel ht]
    xstep 3
    refine wpS_jcc (ht := ?nt) (hf := ?nf)
    case nf => intro hc; exact absurd hc (by simp [X86WP.Cond.ae_sub, BitVec.ult])
    intro _
    xrun hk
    xend
    rw [guardC2_outcome]
    have hrl' : rows.length - rows.length = 0 := Nat.sub_self _
    refine rmC.out_ret (KView.withEnv W) () (putCtx σc y.σ.store.ctx) xc φc ?_ (by first | rfl | exact hdf)
      ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hM.done (by rw [List.drop_length]; rfl) (Store.Ext.refl _), trivial, hCF.rep _ hrep, hgeo, hext, hφ, hext_pk⟩ ?_
    · show BitVec.ofNat 64 (gZ o.nP y.a.i) + s.regs.rsp.toBitVec + 96#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells (KView.withEnv W) y.S y.B xc ∗
          KnotWords y.S y.lim φc y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)
      have hlosp : y.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by
        rw [hsp]; unfold cStackSlack at hlo; lia
      have hb88 : s.regs.rsp.toBitVec.toNat + gZ o.nP y.a.i + 88 < 2 ^ 64 := by rw [hsp]; lia
      rw [ht]
      refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec) (sepConj_mono_left
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (ret_full (lo := y.lo) (sp := s.regs.rsp.toBitVec) (bb := s.regs.rbp.toBitVec) (nP := o.nP) (i := y.a.i)
            (g := o.g) (dw := y.a.D + o.nP + y.a.i) (w8 := fun a => a ↦₆₄ BitVec.ofNat 64 rows.length) (rows := rows)
            (v1 := t.regs.r13.toBitVec) (v2 := t.regs.r12.toBitVec) (v3 := t.regs.rbp.toBitVec)
            (v4 := t.regs.rbx.toBitVec) (by rw [hbp, hsp]) (pointsTo64_memRegion _ _) hgz hlosp hb88)))))) ?_
      simp only [Buf]
      xsep hm

/-- **From `infer_guard__gcheck`, every run reaches `infer_guard`'s outcome** (PART ROWS of the guard). The buffer
does not wrap below the entry's `rsp`: the return cell at `t.rsp` and the stack area below the buffer are disjoint
(`area_below`), so `bp + gZ + 88 = t.rsp`. -/
theorem rows_runs {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (hK : KnotMeets (KView.withEnv W) K n) (hCF : CtxFree (KView.withEnv W))
    (hzww : Lvl.Zww.zwwC.Meets 0 (Kraken.Labels.label! "lvl_zero_where_zero"))
    (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) : RowsGoal W K n y R ra t := by
  intro o rows s hpre m hm
  have hm' : m ⊨ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ _) ∗ (_ ∗ ((_ ∗ _ ∗
      memRegion y.lo ((bp t o.nP y.a.i).toNat - y.lo.toNat)) ∗ R)) := hm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, harea, -, -, -, -, hi32, -, -, hnP32, -⟩ := id hpre
  have hb := area_below hm' harea.1
  have hgl := gZ_lt hnP32 hi32
  have htl := t.regs.rsp.toBitVec.isLt
  have hnw : (bp t o.nP y.a.i).toNat + gZ o.nP y.a.i + 88 = t.regs.rsp.toBitVec.toNat := by
    rw [bp_def] at hb ⊢
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hb ⊢
    lia
  refine (cuts W K n y R ra t o rows).runs_label (post := (guardC2 W K n).Outcome 0 y R ra t) ?_ .check rfl
    ⟨hpre, hnw⟩ hm
  intro i
  cases i with
  | check => exact r_check W K hk n y R ra t o rows
  | loop r σc xc φc => exact r_loop W K hk n hK hCF hzww y R ra t o rows r σc xc φc

end Machine

end Rows

end ConLecheX86.F2.Prove.F7.Infer.Guard
