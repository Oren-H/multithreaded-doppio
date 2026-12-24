import ConLecheX86.F2.Models.Moved
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F5.Wscoped2RArms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE)

namespace ConLecheX86.F2.Prove.F7.Moved

/-! ## The model at a node's own fuel -/

/-- The walk over `e`. -/
def wk (st : Store) (y e x n : Nat) : MqW := st.mqWalk y (e + 1) e x n

/-- One walk behind another. -/
def andW (r : MqW) (k : Nat → Nat → MqW) : MqW := if r.ok then k r.x r.left else r

section Model

variable {st : Store} {y e x n : Nat}

/-- The children of a node with a view. -/
theorem kids {v : NodeE} (hwf : st.WF) (hv : st.viewE? e = some v) :
    match v with
    | .app a b | .lam a b | .forallE a b => (a < e ∧ LiveE st a) ∧ (b < e ∧ LiveE st b)
    | .letE a b c => (a < e ∧ LiveE st a) ∧ (b < e ∧ LiveE st b) ∧ (c < e ∧ LiveE st c)
    | .proj _ _ a => a < e ∧ LiveE st a
    | .fvar _ a => a < e ∧ LiveE st a
    | _ => True := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  have lv : ∀ {c : Nat}, (st.decodeE c).isSome → LiveE st c := fun h => by
    obtain ⟨w, hw⟩ := ConLecheX86.Prove.F5.Wscoped.viewE_of_dE h
    show (st.viewE? _).isSome = true
    rw [hw]; rfl
  cases v with
  | app a b => obtain ⟨h1, h2, h3, h4⟩ := ConLecheX86.Prove.F5.Wscoped.kids_app hd hv; exact ⟨⟨h1, lv h3⟩, h2, lv h4⟩
  | lam a b => obtain ⟨h1, h2, h3, h4⟩ := ConLecheX86.Prove.F5.Wscoped.kids_lam hd hv; exact ⟨⟨h1, lv h3⟩, h2, lv h4⟩
  | forallE a b => obtain ⟨h1, h2, h3, h4⟩ := ConLecheX86.Prove.F5.Wscoped.kids_pi hd hv; exact ⟨⟨h1, lv h3⟩, h2, lv h4⟩
  | letE a b c => obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ConLecheX86.Prove.F5.Wscoped.kids_let hd hv; exact ⟨⟨h1, lv h4⟩, ⟨h2, lv h5⟩, h3, lv h6⟩
  | proj s i a => obtain ⟨-, h2, h3⟩ := ConLecheX86.Prove.F5.Wscoped.kids_proj hd hv; exact ⟨h2, lv h3⟩
  | fvar i a => obtain ⟨h1, h2⟩ := ConLecheX86.Prove.F5.Wscoped.kids_fvar hd hv; exact ⟨h1, lv h2⟩
  | bvar _ | sort _ | const _ _ | natLit _ | strLit _ => trivial

/-- More fuel than the node needs changes nothing. -/
theorem wk_fuel (hwf : st.WF) : ∀ (e f x n : Nat), LiveE st e → e < f → st.mqWalk y f e x n = wk st y e x n := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro f x n hl hf
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by lia⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have hk := kids hwf hv
  have go : ∀ c x n, c < e → LiveE st c → st.mqWalk y f c x n = st.mqWalk y e c x n := fun c x n hc hlc =>
    (ih c hc f x n hlc (by lia)).trans (ih c hc e x n hlc hc).symm
  unfold wk
  cases n with
  | zero => rw [Store.mqWalk, Store.mqWalk]
  | succ n =>
    rw [Store.mqWalk, Store.mqWalk]
    split
    · rfl
    simp only [hv]
    cases v with
    | app a b => obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk; simp only [go _ _ _ h3 h4, go _ _ _ h1 h2]
    | lam a b => obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk; simp only [go _ _ _ h3 h4, go _ _ _ h1 h2]
    | forallE a b => obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk; simp only [go _ _ _ h3 h4, go _ _ _ h1 h2]
    | letE a b c => obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hk; simp only [go _ _ _ h3 h4, go _ _ _ h1 h2, go _ _ _ h5 h6]
    | proj s i a => obtain ⟨h1, h2⟩ := hk; simp only [go _ _ _ h1 h2]
    | fvar i a => rfl
    | bvar _ | sort _ | const _ _ | natLit _ | strLit _ => rfl

theorem wk_off (h : st.hasFV e = false) : wk st y e x n = ⟨true, x, n⟩ := by
  unfold wk; cases n <;> rw [Store.mqWalk, ite_eq_left h]

theorem wk_zero (h : st.hasFV e = true) : wk st y e x 0 = ⟨false, x, 0⟩ := by
  unfold wk; rw [Store.mqWalk, ite_eq_right (by rw [h]; decide)]

theorem wk_two (hwf : st.WF) {v : NodeE} {a b : Nat} (h : st.hasFV e = true) (hv : st.viewE? e = some v) (hab : v = .app b a ∨ v = .lam a b ∨ v = .forallE a b) :
    wk st y e x (n + 1) = andW (wk st y a x n) (wk st y b) ∧ a < e ∧ b < e ∧ LiveE st a ∧ LiveE st b := by
  have hk := kids hwf hv
  unfold wk
  rw [Store.mqWalk, ite_eq_right (by rw [h]; decide)]
  rcases hab with rfl | rfl | rfl
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
    refine ⟨?_, h3, h1, h4, h2⟩
    simp only [hv, wk_fuel hwf _ _ _ _ h4 h3, wk_fuel hwf _ _ _ _ h2 h1]; rfl
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
    refine ⟨?_, h1, h3, h2, h4⟩
    simp only [hv, wk_fuel hwf _ _ _ _ h4 h3, wk_fuel hwf _ _ _ _ h2 h1]; rfl
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
    refine ⟨?_, h1, h3, h2, h4⟩
    simp only [hv, wk_fuel hwf _ _ _ _ h4 h3, wk_fuel hwf _ _ _ _ h2 h1]; rfl

theorem wk_let (hwf : st.WF) {a b c : Nat} (h : st.hasFV e = true) (hv : st.viewE? e = some (.letE a b c)) :
    wk st y e x (n + 1) = andW (wk st y a x n) fun x n => andW (wk st y b x n) (wk st y c) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := kids hwf hv
  unfold wk
  rw [Store.mqWalk, ite_eq_right (by rw [h]; decide)]
  simp only [hv, wk_fuel hwf _ _ _ _ h4 h3, wk_fuel hwf _ _ _ _ h2 h1, wk_fuel hwf _ _ _ _ h6 h5]
  rfl

theorem wk_proj (hwf : st.WF) {s i a : Nat} (h : st.hasFV e = true) (hv : st.viewE? e = some (.proj s i a)) : wk st y e x (n + 1) = wk st y a x n := by
  obtain ⟨h1, h2⟩ := kids hwf hv
  unfold wk
  rw [Store.mqWalk, ite_eq_right (by rw [h]; decide)]
  simp only [hv, wk_fuel hwf _ _ _ _ h2 h1]
  rfl

theorem wk_fvar {i a : Nat} (h : st.hasFV e = true) (hv : st.viewE? e = some (.fvar i a)) :
    wk st y e x (n + 1) = if e = y ∨ st.hasFV a = true ∨ i < nameBase then ⟨false, x, n⟩ else if i < mqName then ⟨true, x, n⟩
      else if x = 0 ∨ x = e then ⟨true, e, n⟩ else ⟨false, x, n⟩ := by
  unfold wk
  rw [Store.mqWalk, ite_eq_right (by rw [h]; decide)]
  simp only [hv]

/-- What is left is no more than there was, and the variable met is a handle. -/
theorem wk_le (hwf : st.WF) : ∀ (e x n : Nat), LiveE st e → x < 2 ^ 32 → (wk st y e x n).left ≤ n ∧ (wk st y e x n).x < 2 ^ 32 := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro x n hl hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have he : e < 2 ^ 32 := ConLecheX86.Prove.F5.Wscoped.dE_lt32 hwf (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hk := kids hwf hv
  have two : ∀ {r : MqW} {k : Nat → Nat → MqW} {n : Nat}, (r.left ≤ n ∧ r.x < 2 ^ 32) → (∀ x m, x < 2 ^ 32 → (k x m).left ≤ m ∧ (k x m).x < 2 ^ 32) →
      (andW r k).left ≤ n ∧ (andW r k).x < 2 ^ 32 := by
    intro r k n h1 h2
    unfold andW
    split
    · exact ⟨Nat.le_trans (h2 _ _ h1.2).1 h1.1, (h2 _ _ h1.2).2⟩
    · exact h1
  cases hf : st.hasFV e with
  | false => rw [wk_off hf]; exact ⟨Nat.le_refl _, hx⟩
  | true =>
  cases n with
  | zero => rw [wk_zero hf]; exact ⟨Nat.le_refl _, hx⟩
  | succ n =>
  have up : ∀ {r : MqW}, r.left ≤ n ∧ r.x < 2 ^ 32 → r.left ≤ n + 1 ∧ r.x < 2 ^ 32 := fun h => ⟨Nat.le_succ_of_le h.1, h.2⟩
  cases v with
  | app a b =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
    rw [(wk_two hwf hf hv (.inl rfl)).1]; exact up (two (ih _ h3 _ _ h4 hx) fun x m hx => ih _ h1 _ _ h2 hx)
  | lam a b =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
    rw [(wk_two hwf hf hv (.inr (.inl rfl))).1]; exact up (two (ih _ h1 _ _ h2 hx) fun x m hx => ih _ h3 _ _ h4 hx)
  | forallE a b =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
    rw [(wk_two hwf hf hv (.inr (.inr rfl))).1]; exact up (two (ih _ h1 _ _ h2 hx) fun x m hx => ih _ h3 _ _ h4 hx)
  | letE a b c =>
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hk
    rw [wk_let hwf hf hv]; exact up (two (ih _ h1 _ _ h2 hx) fun x m hx => two (ih _ h3 _ _ h4 hx) fun x m hx => ih _ h5 _ _ h6 hx)
  | proj s i a => obtain ⟨h1, h2⟩ := hk; rw [wk_proj hwf hf hv]; exact up (ih _ h1 _ _ h2 hx)
  | fvar i a =>
    rw [wk_fvar hf hv]
    repeat' split
    all_goals exact ⟨Nat.le_succ n, by assumption⟩
  | bvar _ | sort _ | const _ _ | natLit _ | strLit _ =>
    unfold wk
    rw [Store.mqWalk, ite_eq_right (by rw [hf]; decide)]
    simp only [hv]
    exact ⟨Nat.le_succ n, hx⟩

end Model

variable [XHost]

/-- The state behind the walk: `rax`, `rdi`, `r8`, `r9` and the flags anew. -/
def mqOut (t : MachineData) (ax di r8 r9 : BitVec 64) (fl : StatusFlags) : MachineData :=
  { t with regs := { t.regs with rax := ⟨ax⟩, rdi := ⟨di⟩, r8 := ⟨r8⟩, r9 := ⟨r9⟩ }, status := fl }

/-- What the registers say behind the walk whose model answers `w`. -/
structure WRes (w : MqW) (ax r8 r9 : BitVec 64) : Prop where
  ans : ax.toNat = if w.ok = true then 0 else 1
  fine : w.ok = true → r8.toNat = w.x ∧ r9.toNat = w.left
  ended : w.ok = false → (if r9.msb = true then 0 else r9.toNat) = w.left

/-- The cells: the return address, the stack that `n` nodes may take, the arena. -/
def WMem (t : MachineData) (ra : Int64) (img : StoreImg2) (n : Nat) (F : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (16 * n)) (16 * n) ∗ (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec img.us ∗ F))

/-- **`mq_walk`**, for the nodes below `N`: from its entry with the return address `ra` on the stack, to `ra` with the model's answer; the memory as it was. -/
def WalkRuns (N : Nat) (entry : Int64) : Prop :=
  ∀ (st : Store) (img : StoreImg2) (y e x n : Nat) (t : MachineData) (ra : Int64) (F : SepProp) (T : MachineState → Prop),
    StoreImgOK2 st img → LiveE st e → e < N → t.regs.rdi.toBitVec.toNat = e → t.regs.rsi.toBitVec.toNat = y → t.regs.r8.toBitVec.toNat = x → t.regs.r9.toBitVec.toNat = n →
    y < 2 ^ 32 → x < 2 ^ 32 → n ≤ 2 ^ 20 → 16 * n ≤ t.regs.rsp.toBitVec.toNat →
    RdOK t.regs.r15.toBitVec (4 * img.us.length) → RdOK t.regs.rsp.toBitVec 8 → WrOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 (16 * n)) (16 * n) →
    t.dmem ⊨ WMem t ra img n F →
    (∀ (ax di r8 r9 : BitVec 64) (fl : StatusFlags) (m : DataMem), WRes (wk st y e x n) ax r8 r9 → m ⊨ WMem t ra img n F →
      T ⟨{ (mqOut t ax di r8 r9 fl) with regs := { (mqOut t ax di r8 r9 fl).regs with rsp := ⟨t.regs.rsp.toBitVec + 8#64⟩ }, dmem := m }, ra⟩) →
    Eventually (step1C Host.exe) T ⟨t, entry⟩

/-- **The call of `mq_walk`**, at any alignment of the stack pointer: `16 n + 8` bytes below `rsp`, the arena among the cells. -/
theorem wpS_walk {N : Nat} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {st : Store}
    {img : StoreImg2} {y e x n : Nat} (hw : WalkRuns N (Kraken.Labels.label! "mq_walk"))
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "mq_walk" : Int64).toBitVec)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (16 * n)) (16 * n) ∗
      (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F)))
    (hok : StoreImgOK2 st img) (hl : LiveE st e) (he : e < N) (hdi : s.regs.rdi.toBitVec.toNat = e) (hsi : s.regs.rsi.toBitVec.toNat = y) (h8 : s.regs.r8.toBitVec.toNat = x)
    (h9 : s.regs.r9.toBitVec.toNat = n) (hy : y < 2 ^ 32) (hx : x < 2 ^ 32) (hn : n ≤ 2 ^ 20) (hsp : 16 * n + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hrd : RdOK s.regs.r15.toBitVec (4 * img.us.length)) (hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8) (hwn : WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (16 * n)) (16 * n))
    (hret : ∀ (ax di r8 r9 : BitVec 64) (fl : StatusFlags), WRes (wk st y e x n) ax r8 r9 →
      wpS rest Q E (mqOut s ax di r8 r9 fl) (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (16 * n)) (16 * n) ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F))))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  intro m hm
  apply Program.wpC_cons
  intro k hk
  have hown := sat_split_region (by decide) (SepProp.Satisfies.mono hmem hm)
  have hstep := call_step (p := [Kraken.Directive.instr (.regular aw .W64 (.call tgt))]) (i := 0) hk rfl (s := { s with dmem := m }) (htgt m hm _) hown hw8
    (post := fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data) ?_
  · simpa using hstep
  rw [Int64.ofBitVec_toBitVec]
  obtain ⟨bs, hbs, hb⟩ := Kraken.Stack.Owned.elim hown
  have hcell := sat_join_retCell (Mem.storeInt_sep _ 8 bs _ _ ⟨hb, hbs⟩ (Host.addrOf (k + 0 + 1)).toBitVec.toInt)
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := s.regs.rsp.toBitVec.isLt; lia
  refine hw st img y e x n (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))) (Host.addrOf (k + 0 + 1)) F _ hok hl he hdi hsi h8 h9 hy hx hn ?_ hrd (RdOK.of_wr hw8) hwn hcell ?_
  · show 16 * n ≤ (s.regs.rsp.toBitVec - 8#64).toNat
    rw [hs8]; lia
  intro ax di r8 r9 fl m' hax hm'
  refine Or.inl ⟨rfl, ?_⟩
  have h1 := hret ax di r8 r9 fl hax m' (SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm')
  have e : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  show Program.wpC rest Q E { (mqOut s ax di r8 r9 fl) with regs := { (mqOut s ax di r8 r9 fl).regs with rsp := ⟨s.regs.rsp.toBitVec - 8#64 + 8#64⟩ }, dmem := m' }
  rw [e]
  exact h1

end ConLecheX86.F2.Prove.F7.Moved
