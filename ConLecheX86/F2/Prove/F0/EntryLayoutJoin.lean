import ConLecheX86.F2.Prove.F0.EntryLayoutJoinRunS
import ConLecheX86.F2.Prove.F0.EntryLayoutJoinRunT
import ConLecheX86.F2.Prove.F0.EntryLayoutJoinArena

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb xOf logOf cellsAt hotLimit Args clamp_eq cellsAt_perm cellsAt_append)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgPairM lgT2M lgT1M limOf)
open ConLecheX86.F2.Prove.F0.LayoutCapM
open ConLecheX86.F2.Prove.F0.LayoutJoinM

namespace ConLecheX86.F2.Prove.F0.LayoutJoin

/-! ## 1. The contract's list in the text's order -/

theorem lk_cons_self (o : Nat) (v : BitVec 64) (t : List (Nat × BitVec 64)) : lk ((o, v) :: t) o = v := by
  simp [lk, List.lookup]

theorem lk_cons_ne {o o' : Nat} (v : BitVec 64) (t : List (Nat × BitVec 64)) (h : o' ≠ o) :
    lk ((o, v) :: t) o' = lk t o' := by
  have : (o' == o) = false := beq_false_of_ne h
  simp [lk, List.lookup, this]

/-- With no repeated offset, a list is its offsets with their values. -/
theorem map_lk : ∀ (l : List (Nat × BitVec 64)), (l.map Prod.fst).Nodup →
    (l.map Prod.fst).map (fun o => (o, lk l o)) = l
  | [], _ => rfl
  | (o, v) :: t, h => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨hn, ht⟩ := h
    rw [List.map_cons, List.map_cons, lk_cons_self]
    congr 1
    conv => rhs; rw [← map_lk t ht]
    apply List.map_congr_left
    intro o' ho'
    rw [lk_cons_ne v t (fun e => hn (by subst e; exact ho'))]

/-- **The order of the cells is free**: the contract's list as the text stores it. -/
theorem cellsAt_reorder (S : BitVec 64) (l : List (Nat × BitVec 64)) (os : List Nat)
    (hp : (l.map Prod.fst).Perm os) (hn : (l.map Prod.fst).Nodup) :
    cellsAt S l = cellsAt S (wsT os l) := by
  conv => lhs; rw [← map_lk l hn]
  exact cellsAt_perm S (hp.map _)

theorem oldAt_reorder (S : BitVec 64) (old : Nat → BitVec 64) {os os' : List Nat} (hp : os.Perm os') :
    cellsAt S (os.map fun o => (o, old o)) = cellsAt S (os'.map fun o => (o, old o)) :=
  cellsAt_perm S (hp.map _)

theorem ofL_full {L : Nat} (h : W_END ≤ L) : ofL L = full := if_pos h

theorem ofL_small {L : Nat} (h : L < W_END) : ofL L = small L := if_neg (by lia)

theorem writesJoinB_F {W : BitVec 64} {inl L : Nat} (h : W_END ≤ L) :
    writesBaseB (ofL L) W inl L = lF W inl := by
  simp only [writesBaseB, writesCapM, ofL_full h, if_pos h]
  rfl

theorem writesJoinB_S {W : BitVec 64} {inl L : Nat} (h : L < W_END) :
    writesBaseB (ofL L) W inl L = lS W inl L := by
  have h' : ¬ W_END ≤ L := by lia
  simp only [writesBaseB, writesCapM, ofL_small h, if_neg h']
  rfl

theorem cellsF (S W : BitVec 64) (inl L : Nat) (h : W_END ≤ L) :
    cellsAt S (writesBaseB (ofL L) W inl L) = cellsAt S (wsT offsF (lF W inl)) := by
  rw [writesJoinB_F h]
  exact cellsAt_reorder S _ _ (by rw [lF_offs]; exact offsJ_permF) (by rw [lF_offs]; exact offsJ_nodup)

theorem cellsS (S W : BitVec 64) (inl L : Nat) (h : L < W_END) :
    cellsAt S (writesBaseB (ofL L) W inl L) = cellsAt S (wsT offsSm (lS W inl L)) := by
  rw [writesJoinB_S h]
  exact cellsAt_reorder S _ _ (by rw [lS_offs]; exact offsJ_permS) (by rw [lS_offs]; exact offsJ_nodup)

/-- The arena cell of the contract on the full path. -/
theorem b1Cell_full {x : Args2} (h : W_END ≤ x.L) (v : BitVec 32) :
    b1Cell x v = u32At (at' x.W W_ARENA) OFF_B1 v := by
  unfold b1Cell
  rw [if_pos (Nat.le_trans (by decide) h), ofL_full h]
  rfl

/-- The arena cell of the contract on the small path. -/
theorem b1Cell_small {x : Args2} (h1 : W_SMALL_MIN ≤ x.L) (h2 : x.L < W_END) (v : BitVec 32) :
    b1Cell x v = u32At (at' x.W W_ARENA_SM) OFF_B1 v := by
  unfold b1Cell
  rw [if_pos h1, ofL_small h2]
  rfl

/-! ## 2. The memory along a path -/

theorem cellsAt_nilJ (S : BitVec 64) : cellsAt S [] = emp := rfl

/-- The state block after the first `b` stores of the order `os` (values `ws`): those words stored, the others
old; beside `G`. -/
def lmemL (S : BitVec 64) (ws : List (Nat × BitVec 64)) (os : List Nat) (old : Nat → BitVec 64) (b : Nat)
    (G : SepProp) : SepProp :=
  cellsAt S (ws.take b) ∗ (cellsAt S ((os.drop b).map fun o => (o, old o)) ∗ G)

theorem lmemL_split (S : BitVec 64) (ws : List (Nat × BitVec 64)) (os : List Nat) (old : Nat → BitVec 64)
    (a n : Nat) (G : SepProp) :
    lmemL S ws os old a G = cellsAt S (((os.drop a).take n).map fun o => (o, old o)) ∗
      (cellsAt S (ws.take a) ∗ (cellsAt S ((os.drop (a + n)).map fun o => (o, old o)) ∗ G)) := by
  unfold lmemL
  conv => lhs; rw [← List.take_append_drop n (os.drop a)]
  rw [List.map_append, cellsAt_append, List.drop_drop]
  ac_rfl

theorem lmemL_join (S : BitVec 64) (ws : List (Nat × BitVec 64)) (os : List Nat) (old : Nat → BitVec 64)
    (a n : Nat) (G : SepProp) :
    cellsAt S ((ws.drop a).take n) ∗
      (cellsAt S (ws.take a) ∗ (cellsAt S ((os.drop (a + n)).map fun o => (o, old o)) ∗ G)) =
    lmemL S ws os old (a + n) G := by
  unfold lmemL
  rw [List.take_add, cellsAt_append]
  ac_rfl

theorem lmemL_0 (S : BitVec 64) (ws : List (Nat × BitVec 64)) (os : List Nat) (old : Nat → BitVec 64)
    (G : SepProp) : lmemL S ws os old 0 G = cellsAt S (os.map fun o => (o, old o)) ∗ G := by
  unfold lmemL
  rw [List.take_zero, List.drop_zero, cellsAt_nilJ, emp_sepConj]

theorem lmemL_all (S : BitVec 64) (ws : List (Nat × BitVec 64)) (os : List Nat) (old : Nat → BitVec 64)
    (N : Nat) (hw : ws.length = N) (ho : os.length = N) (G : SepProp) :
    lmemL S ws os old N G = cellsAt S ws ∗ G := by
  unfold lmemL
  rw [List.take_of_length_le (Nat.le_of_eq hw), List.drop_of_length_le (Nat.le_of_eq ho), List.map_nil,
    cellsAt_nilJ, emp_sepConj]

/-- **The small path before its last chunk**: the word 4048 is still old, the id maps' word is the maps' size; the rest of the table beside them. -/
theorem lmemL_last (S W : BitVec 64) (inl L : Nat) (old : Nat → BitVec 64) (G : SepProp) :
    lmemL S (wsT offsSm (lSv (nb (smIdmap L)) W inl L)) offsSm old 131 G =
      cellsAt S (olS 131 1 old) ∗ (((S + 1072#64) ↦₆₄ nb (smIdmap L)) ∗ (cellsAt S (slRest (lSv 0#64 W inl L)) ∗ G)) := by
  have e1 := congrFun (congrFun (congrFun (congrFun slRest_fn (nb (smIdmap L))) W) inl) L
  have e2 := congrFun (congrFun (congrFun (congrFun slSv_cap_fn (nb (smIdmap L))) W) inl) L
  rw [← e1]
  unfold lmemL slRest
  generalize wsT offsSm (lSv (nb (smIdmap L)) W inl L) = ws at e2 ⊢
  rw [show (131 : Nat) = 2 + (1 + 128) from rfl, List.take_add, List.take_add, List.drop_drop, e2, cellsAt_append, cellsAt_append, cellsAt_append]
  have e3 : ((offsSm.drop (2 + (1 + 128))).map fun o => (o, old o)) = olS 131 1 old := by rw [olS_sW]; rfl
  rw [e3]
  show (_ ∗ ((((S + 1072#64) ↦₆₄ nb (smIdmap L)) ∗ emp) ∗ _)) ∗ _ = _
  rw [sepConj_emp]
  ac_rfl

/-- **The table behind the last chunk is the contract's.** -/
theorem table_last (S W : BitVec 64) (inl L : Nat) (D G : SepProp) :
    cellsAt S [(ConLecheX86.Hand.Prove.F0.XlimWord.S_XMLIM, nb (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (small L) inl))] ∗
      (((S + 1072#64) ↦₆₄ nb (ConLecheX86.Hand.Prove.F0.XlimWord.capM (small L) inl)) ∗ (D ∗ (cellsAt S (slRest (lSv 0#64 W inl L)) ∗ G))) =
      cellsAt S (wsT offsSm (lS W inl L)) ∗ (D ∗ G) := by
  have e0 := congrFun (congrFun (congrFun lS_lSv_fn W) inl) L
  have e1 := congrFun (congrFun (congrFun (congrFun slRest_fn (nb (ConLecheX86.Hand.Prove.F0.XlimWord.capM (small L) inl))) W) inl) L
  have e2 := congrFun (congrFun (congrFun (congrFun slSv_cap_fn (nb (ConLecheX86.Hand.Prove.F0.XlimWord.capM (small L) inl))) W) inl) L
  have e4 := congrFun (congrFun (congrFun (congrFun slSv_last_fn (nb (ConLecheX86.Hand.Prove.F0.XlimWord.capM (small L) inl))) W) inl) L
  rw [← e1, e0]
  have hl : (wsT offsSm (lSv (nb (ConLecheX86.Hand.Prove.F0.XlimWord.capM (small L) inl)) W inl L)).length = 132 := by rw [wsT, List.length_map, offsSm_length]
  unfold slRest
  generalize wsT offsSm (lSv (nb (ConLecheX86.Hand.Prove.F0.XlimWord.capM (small L) inl)) W inl L) = ws at e2 e4 hl ⊢
  conv => rhs; rw [← List.take_of_length_le (Nat.le_of_eq hl), show (132 : Nat) = 2 + (1 + (128 + 1)) from rfl, List.take_add, List.take_add, List.take_add, List.drop_drop, List.drop_drop, e2, e4,
    cellsAt_append, cellsAt_append, cellsAt_append]
  rw [cellsAt_append]
  show _ = (_ ∗ ((((S + 1072#64) ↦₆₄ nb (ConLecheX86.Hand.Prove.F0.XlimWord.capM (small L) inl)) ∗ emp) ∗ _)) ∗ _
  rw [sepConj_emp]
  ac_rfl

theorem wsT_length (os : List Nat) (l : List (Nat × BitVec 64)) : (wsT os l).length = os.length := by
  simp [wsT]

/-- The file's length out of the words that the text reads, in front of the rest (variables only). -/
theorem pull_len (A B C p q r d a b c R : SepProp) :
    A ∗ (B ∗ (C ∗ (p ∗ (q ∗ (r ∗ (d ∗ ((a ∗ (b ∗ c)) ∗ R))))))) = A ∗ (B ∗ (b ∗ (C ∗ (p ∗ (q ∗ (r ∗ (d ∗ ((a ∗ c) ∗ R)))))))) := by ac_rfl

/-! ## 3. What the end gives back, the invariant, the junctions -/

/-- What the end gives back, as at `s0`: the saved registers, `rsp`, DF, `Kept`. -/
def Base (s0 s : MachineData) : Prop :=
  s.regs.rbx = s0.regs.rbx ∧ s.regs.rbp = s0.regs.rbp ∧ s.regs.r12 = s0.regs.r12 ∧ s.regs.r13 = s0.regs.r13 ∧
    s.regs.r14 = s0.regs.r14 ∧ s.regs.r15 = s0.regs.r15 ∧ s.regs.rsp = s0.regs.rsp ∧ s.df = s0.df ∧ Kept s0 s

theorem Base.of_keeps {a b : MachineData} (h : Keeps a b) : Base a b := by
  obtain ⟨-, -, e14, e15, ebx, ebp, e12, e13, esp, edf, hk⟩ := h
  exact ⟨ebx, ebp, e12, e13, e14, e15, esp, edf, hk⟩

theorem Base.trans {a b c : MachineData} (h1 : Base a b) (h2 : Base b c) : Base a c := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, k1, k2, k3, k4⟩ := h1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, l1, l2, l3, l4⟩ := h2
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7,
    f8.trans e8, l1.trans k1, l2.trans k2, l3.trans k3, l4.trans k4⟩

/-- `Base` at the end of a prologue (a record that writes `rax rcx r10 r11` and the flags). -/
theorem base_pro (s : MachineData) {rax rcx rdx rsi rdi r8 r9 r10 r11 : UInt64} {zm : RegZmms}
    {st : StatusFlags} {dm : DataMem} :
    Base s { regs := { rax := rax, rbx := s.regs.rbx, rcx := rcx, rdx := rdx, rsi := rsi, rdi := rdi,
                       rsp := s.regs.rsp, rbp := s.regs.rbp, r8 := r8, r9 := r9, r10 := r10, r11 := r11,
                       r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
             zmms := zm, status := st, df := s.df, dmem := dm } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem keeps_refl (s : MachineData) : Keeps s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def Inv [XHost] (x : Args) (S : BitVec 64) (s0 s : MachineData) : Prop :=
  s.regs.r14.toBitVec = S ∧ WrOK s.regs.r14.toBitVec 4096 ∧ s.regs.r10.toBitVec = x.W ∧
    s.regs.r11.toBitVec = nb (xOf x.inl) ∧ Keeps s0 s

variable [XHost]

theorem Inv.keeps {x : Args} {S : BitVec 64} {s0 s s' : MachineData} (hi : Inv x S s0 s) (hk : Keeps s s') :
    Inv x S s0 s' := by
  obtain ⟨h14, hw, h10, h11, hk0⟩ := hi
  have hk1 := hk0.trans hk
  obtain ⟨e10, e11, e14, -⟩ := hk
  refine ⟨?_, ?_, ?_, ?_, hk1⟩
  · rw [e14]; exact h14
  · rw [e14]; exact hw
  · rw [e10]; exact h10
  · rw [e11]; exact h11

/-- **A junction**: a chunk theorem for the store words `a ..< a + n` of the order `os`, run inside `lmemL`. -/
theorem jstepL {a n : Nat} {p rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {ws : List (Nat × BitVec 64)} {os : List Nat} {x : Args} {S : BitVec 64} {G : SepProp} {s0 s : MachineData}
    (hrun : ∀ (F : SepProp) (s : MachineData), WrOK s.regs.r14.toBitVec 4096 → s.regs.r10.toBitVec = x.W →
      s.regs.r11.toBitVec = nb (xOf x.inl) →
      (∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec ((ws.drop a).take n) ∗ F).Satisfies) →
      wpS (p ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (((os.drop a).take n).map fun o => (o, x.old o)) ∗ F).Satisfies)
    (hi : Inv x S s0 s)
    (h : ∀ s', Inv x S s0 s' → wpS rest Q E s' (lmemL S ws os x.old (a + n) G).Satisfies) :
    wpS (p ++ rest) Q E s (lmemL S ws os x.old a G).Satisfies := by
  obtain ⟨h14, hw, h10, h11, hk0⟩ := hi
  rw [lmemL_split S ws os x.old a n G, ← h14]
  refine hrun _ s hw h10 h11 (fun s' hk => ?_)
  rw [h14, lmemL_join]
  exact h s' (Inv.keeps ⟨h14, hw, h10, h11, hk0⟩ hk)

/-- A junction for a chunk that also writes one u32 cell (`C0 S` before, `C1 S` after), kept at the head of the
frame. -/
theorem jstepC {a n : Nat} {p rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {ws : List (Nat × BitVec 64)} {os : List Nat} {x : Args} {S : BitVec 64} {G : SepProp} {s0 s : MachineData}
    {C0 C1 : BitVec 64 → SepProp}
    (hrun : ∀ (F : SepProp) (s : MachineData), WrOK s.regs.r14.toBitVec 4096 → s.regs.r10.toBitVec = x.W →
      s.regs.r11.toBitVec = nb (xOf x.inl) →
      (∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec ((ws.drop a).take n) ∗
        (C1 s.regs.r14.toBitVec ∗ F)).Satisfies) →
      wpS (p ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (((os.drop a).take n).map fun o => (o, x.old o)) ∗
        (C0 s.regs.r14.toBitVec ∗ F)).Satisfies)
    (hi : Inv x S s0 s)
    (h : ∀ s', Inv x S s0 s' → wpS rest Q E s' (lmemL S ws os x.old (a + n) (C1 S ∗ G)).Satisfies) :
    wpS (p ++ rest) Q E s (lmemL S ws os x.old a (C0 S ∗ G)).Satisfies := by
  obtain ⟨h14, hw, h10, h11, hk0⟩ := hi
  have e1 : lmemL S ws os x.old a (C0 S ∗ G) =
      cellsAt S (((os.drop a).take n).map fun o => (o, x.old o)) ∗ (C0 S ∗
        (cellsAt S (ws.take a) ∗ (cellsAt S ((os.drop (a + n)).map fun o => (o, x.old o)) ∗ G))) := by
    rw [lmemL_split S ws os x.old a n]; ac_rfl
  rw [e1, ← h14]
  refine hrun _ s hw h10 h11 (fun s' hk => ?_)
  rw [h14]
  have e2 : cellsAt S ((ws.drop a).take n) ∗ (C1 S ∗
      (cellsAt S (ws.take a) ∗ (cellsAt S ((os.drop (a + n)).map fun o => (o, x.old o)) ∗ G))) =
      lmemL S ws os x.old (a + n) (C1 S ∗ G) := by
    rw [← lmemL_join]; ac_rfl
  rw [e2]
  exact h s' (Inv.keeps ⟨h14, hw, h10, h11, hk0⟩ hk)

/-- A junction for the arena chunk: it also reads `rax = L`, which holds only at its start, and writes one u32
cell at the head of the frame. -/
theorem jstepAC {a n : Nat} {p rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {ws : List (Nat × BitVec 64)} {os : List Nat} {x : Args} {S : BitVec 64} {G : SepProp} {s0 s : MachineData}
    {C0 C1 : BitVec 64 → SepProp}
    (hrun : ∀ (F : SepProp) (s : MachineData), WrOK s.regs.r14.toBitVec 4096 → s.regs.r10.toBitVec = x.W →
      s.regs.r11.toBitVec = nb (xOf x.inl) → s.regs.rax.toBitVec = nb x.L →
      (∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec ((ws.drop a).take n) ∗
        (C1 s.regs.r14.toBitVec ∗ F)).Satisfies) →
      wpS (p ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (((os.drop a).take n).map fun o => (o, x.old o)) ∗
        (C0 s.regs.r14.toBitVec ∗ F)).Satisfies)
    (hi : Inv x S s0 s) (hax : s.regs.rax.toBitVec = nb x.L)
    (h : ∀ s', Inv x S s0 s' → wpS rest Q E s' (lmemL S ws os x.old (a + n) (C1 S ∗ G)).Satisfies) :
    wpS (p ++ rest) Q E s (lmemL S ws os x.old a (C0 S ∗ G)).Satisfies := by
  obtain ⟨h14, hw, h10, h11, hk0⟩ := hi
  have e1 : lmemL S ws os x.old a (C0 S ∗ G) =
      cellsAt S (((os.drop a).take n).map fun o => (o, x.old o)) ∗ (C0 S ∗
        (cellsAt S (ws.take a) ∗ (cellsAt S ((os.drop (a + n)).map fun o => (o, x.old o)) ∗ G))) := by
    rw [lmemL_split S ws os x.old a n]; ac_rfl
  rw [e1, ← h14]
  refine hrun _ s hw h10 h11 hax (fun s' hk => ?_)
  rw [h14]
  have e2 : cellsAt S ((ws.drop a).take n) ∗ (C1 S ∗
      (cellsAt S (ws.take a) ∗ (cellsAt S ((os.drop (a + n)).map fun o => (o, x.old o)) ∗ G))) =
      lmemL S ws os x.old (a + n) (C1 S ∗ G) := by
    rw [← lmemL_join]; ac_rfl
  rw [e2]
  exact h s' (Inv.keeps ⟨h14, hw, h10, h11, hk0⟩ hk)

/-! ## 4. The two regions -/

inductive Cut | entry | small

omit [XHost] in
/-- The words the prologue reads, as cells at numeral offsets. -/
theorem readCells_num (S : BitVec 64) (x : Args) :
    readCells S x = (((S + 512#64) ↦₆₄ x.W) ∗ ((S + 520#64) ↦₆₄ nb x.inl) ∗ ((S + 1208#64) ↦₆₄ nb x.L)) := rfl

set_option maxHeartbeats 1600000 in
theorem entryLayoutJoinC_pre (x : Args2) (t : MachineData) :
    entryLayoutBaseC.pre x t = (readCells t.regs.r14.toBitVec x.toArgs ∗
      cellsAt t.regs.r14.toBitVec (offsBaseB.map fun o => (o, x.old o)) ∗
      u32At t.regs.r14.toBitVec S_OVL_GEN ((x.old S_OVL_GEN).setWidth 32) ∗
      satC t.regs.r14.toBitVec ((x.old S_HSAT).setWidth 32) (x.old S_WN_D1) ∗
      b1Cell x x.oldB1) := by
  show (_ ∗ cellsAt _ (((writesBaseB _ _ _ _ ++ stepWords).map Prod.fst).map _) ∗ _ ∗ _ ∗ _) = _
  rw [List.map_append, List.map_append, cellsAt_append]
  show (_ ∗ (cellsAt _ (offsBaseB.map _) ∗ cellsAt _ [(S_WN_D1, x.old S_WN_D1)]) ∗ _ ∗ _ ∗ _) = _
  unfold satC
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem entryLayoutJoinC_post (x : Args2) (t s : MachineData) :
    entryLayoutBaseC.post x t s = (readCells t.regs.r14.toBitVec x.toArgs ∗
      cellsAt t.regs.r14.toBitVec (writesBaseB (ofL x.L) x.W x.inl x.L) ∗
      u32At t.regs.r14.toBitVec S_OVL_GEN (BitVec.ofNat 32 1) ∗
      satC t.regs.r14.toBitVec (BitVec.ofNat 32 HEIGHT_FIELD) ConLecheX86.Hand.Kept.wnStep ∗
      b1Cell x 0#32) := by
  show (_ ∗ cellsAt _ (writesBaseB _ _ _ _ ++ stepWords) ∗ _ ∗ _ ∗ _) = _
  rw [cellsAt_append]
  unfold satC stepWords
  generalize cellsAt t.regs.r14.toBitVec (writesBaseB (ofL x.L) x.W x.inl x.L) = A
  ac_rfl

def cuts (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "entry_layout" | .small => "entry_layout__small"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        entryLayoutBaseC.args x s ∧ entryLayoutBaseC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .small => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        entryLayoutBaseC.args x s ∧ entryLayoutBaseC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
        s.regs.r10.toBitVec = x.W ∧ s.regs.r11.toBitVec = nb x.inl ∧ s.regs.rax.toBitVec = nb x.L ∧ x.L < W_END
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (entryLayoutBaseC.pre x t.noMem ∗ R))
    | .small => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (entryLayoutBaseC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 1
    | .small => fun _ => 0

omit [XHost] in
theorem kept_tr {a c : MachineData} (h1 h2 : Kept a c) (b : MachineData := a) : Kept a c := by
  obtain ⟨k1, k2, k3, k4⟩ := h1
  obtain ⟨l1, l2, l3, l4⟩ := h2
  exact ⟨l1.trans k1, l2.trans k2, l3.trans k3, l4.trans k4⟩

omit [XHost] in
theorem ult_lt {L c : Nat} (hL : L < 2 ^ 64) (hc : c < 2 ^ 64) (h : (nb L).ult (BitVec.ofNat 64 c) = true) :
    L < c := by
  have h' : (BitVec.ofNat 64 L).toNat < (BitVec.ofNat 64 c).toNat := of_decide_eq_true h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hc] at h'
  exact h'

omit [XHost] in
theorem ult_ge {L c : Nat} (hL : L < 2 ^ 64) (hc : c < 2 ^ 64) (h : (nb L).ult (BitVec.ofNat 64 c) = false) :
    c ≤ L := by
  have h' : ¬ (BitVec.ofNat 64 L).toNat < (BitVec.ofNat 64 c).toNat := of_decide_eq_false h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hc] at h'
  exact Nat.le_of_not_lt h'

/-- The way out at `cl_leave`, `rsp` as at the call. -/
theorem mk_exh {x : Args2} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hL : x.L < W_SMALL_MIN) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    entryLayoutBaseC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_leave"⟩ := by
  refine Or.inr ⟨⟨⟨rfl, h14, h15, hdf, hkept⟩, hL, hsp⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return: what the contract's outcome asks, from the registers and the memory. -/
theorem mk_ret {x : Args2} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : W_SMALL_MIN ≤ x.L)
    (hm : st.dmem ⊨ cellsAt t.regs.r14.toBitVec (writesBaseB (ofL x.L) x.W x.inl x.L) ∗
      (u32At t.regs.r14.toBitVec S_OVL_GEN (BitVec.ofNat 32 1) ∗
        (satC t.regs.r14.toBitVec (BitVec.ofNat 32 HEIGHT_FIELD) ConLecheX86.Hand.Kept.wnStep ∗ (b1Cell x 0#32 ∗
          ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (readCells t.regs.r14.toBitVec x.toArgs ∗ R)))))) :
    entryLayoutBaseC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [entryLayoutJoinC_post, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  show st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
    (readCells t.regs.r14.toBitVec x.toArgs ∗ (cellsAt t.regs.r14.toBitVec (writesBaseB (ofL x.L) x.W x.inl x.L) ∗
      (u32At t.regs.r14.toBitVec S_OVL_GEN (BitVec.ofNat 32 1) ∗
        (satC t.regs.r14.toBitVec (BitVec.ofNat 32 HEIGHT_FIELD) ConLecheX86.Hand.Kept.wnStep ∗ b1Cell x 0#32)))) ∗ R
  exact SepProp.Satisfies.mono (Entails.trans (Entails.of_eq (by ac_rfl))
    (SepProp.sepConj_mono (pointsTo64_memRegion t.regs.rsp.toBitVec ra.toBitVec) (SepProp.entails_refl _))) hm

/-- From the end of a prologue to the chunks: `Inv`, `Base`, the old `rax`, and the memory as `lmemL _ _ _ _ 0`
in the path's store order `os` (a permutation of the contract's offsets). -/
theorem start {T : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {x : Args}
    {A B R : SepProp} {ws : List (Nat × BitVec 64)} {os : List Nat} (hos : offsJ.Perm os)
    (s : MachineData) {rax rcx rdx rsi rdi r8 r9 r10 r11 : UInt64} {zm : RegZmms} {st : StatusFlags}
    {dm : DataMem}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : r10.toBitVec = x.W) (h11 : r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s0, Inv x s.regs.r14.toBitVec s0 s0 → Base s s0 → s0.regs.rax = rax →
      wpS T Q E s0 (lmemL s.regs.r14.toBitVec ws os x.old 0 (B ∗ (A ∗ (readCells s.regs.r14.toBitVec x ∗ R)))).Satisfies) :
    wpS T Q E
      { regs := { rax := rax, rbx := s.regs.rbx, rcx := rcx, rdx := rdx, rsi := rsi, rdi := rdi,
                  rsp := s.regs.rsp, rbp := s.regs.rbp, r8 := r8, r9 := r9, r10 := r10, r11 := r11,
                  r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
        zmms := zm, status := st, df := s.df, dmem := dm }
      (A ∗ ((readCells s.regs.r14.toBitVec x ∗ cellsAt s.regs.r14.toBitVec (offsBaseB.map fun o => (o, x.old o)) ∗
        B) ∗ R)).Satisfies :=
  wpS_conseq (fun m hm => by
      rw [lmemL_0, ← oldAt_reorder _ _ hos, ← offsJoinB_lit]
      exact SepProp.Satisfies.mono (Entails.of_eq (by ac_rfl)) hm)
    (h _ ⟨rfl, hS, h10, h11, keeps_refl _⟩ (base_pro s) rfl)

theorem clamp_eq' {r : UInt64} {inl : Nat} (hr : r.toBitVec = nb inl) (h : inl < 2 ^ 64) :
    (if (140737488355328#64).ult r.toBitVec = true then 140737488355328#64 else r.toBitVec) = nb (xOf inl) := by
  rw [hr]; exact clamp_eq h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (entryLayoutBaseC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hinl, hL, h0⟩, hacc, hrs⟩ := hpre
  obtain ⟨hS, hB⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [entryLayoutJoinC_pre, readCells_num]
  rw [← h14]
  have hbF : XInfixAt tailF (k + preF.length) := by
    have h1 : XInfixAt (preF ++ (tailF ++ bS)) k := by rw [← List.append_assoc, ← bF_im]; exact hk
    exact infix_append_left (infix_append_right h1)
  have hlF : Kraken.Labels.label! "entry_layout__im0" = Host.addrOf (k + preF.length) := label_head hbF rfl
  change wpS ((⸨prog| entry_layout:⸩) ++ (cPJ ++ (c0 ++ (cA ++ (cL ++ (cI ++ (cG ++ (cX ++ (cT2 ++ (cT1 ++ (cR ++
    (cM ++ (cSJ ++ (cZ1 ++ (cZ2 ++ (cZ3 ++ (cN ++ cRet))))))))))))))))) _ _ _ _
  generalize hT : c0 ++ (cA ++ (cL ++ (cI ++ (cG ++ (cX ++ (cT2 ++ (cT1 ++ (cR ++ (cM ++ (cSJ ++ (cZ1 ++ (cZ2 ++
    (cZ3 ++ (cN ++ cRet)))))))))))))) = T
  simp only [cPJ, List.cons_append, List.nil_append]
  xstep
  ·
    have hult : (nb x.L).ult 283467841536#64 = true := by assumption
    xcut .small
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hinl, hL, h0⟩, ⟨hS, hB⟩, hrs, rfl, rfl, rfl,
        ult_lt hL (by decide) hult⟩
    · rw [entryLayoutJoinC_pre, readCells_num, ← h14]
      xsep hm
  · have hult : (nb x.L).ult 283467841536#64 = false := by assumption
    have hLe : W_END ≤ x.L := ult_ge hL (by decide) hult
    have hBF : WrOK (at' x.W W_ARENA + BitVec.ofNat 64 OFF_B1) 4 := by
      have := hB (Nat.le_trans (by decide) hLe)
      rw [ofL_full hLe] at this
      exact this
    subst hT
    rw [← readCells_num, h0]
    rw [b1Cell_full hLe, SepProp.sepConj_left_comm (u32At _ S_OVL_GEN _)]
    refine start (ws := wsT offsF (lF x.W x.inl)) offsJ_permF s hS rfl (clamp_eq hinl) (fun s0 hi0 hb0 _ => ?_)
    rw [SepProp.sepConj_assoc (satC _ _ _)]
    refine jstepL (a := 0) (n := 7) (fun F s h1 h2 h3 h => run_c0 x.toArgs F h1 h2 h3 h) hi0 (fun s1 hi1 => ?_)
    refine jstepC (a := 7) (n := 9) (C0 := fun S => satC S ((x.old S_HSAT).setWidth 32) 0#64)
      (C1 := fun S => satC S (BitVec.ofNat 32 HEIGHT_FIELD) ConLecheX86.Hand.Kept.wnStep)
      (fun F s h1 h2 h3 h => run_cA x.toArgs F _ h1 h2 h3 h) hi1 (fun s2 hi2 => ?_)
    refine jstepL (a := 16) (n := 8) (fun F s h1 h2 h3 h => run_cL x.toArgs F h1 h2 h3 h) hi2 (fun s3 hi3 => ?_)
    refine jstepL (a := 24) (n := 8) (fun F s h1 h2 h3 h => run_cI x.toArgs F h1 h2 h3 h) hi3 (fun s4 hi4 => ?_)
    refine jstepL (a := 32) (n := 6) (fun F s h1 h2 h3 h => run_cG x.toArgs F h1 h2 h3 h) hi4 (fun s5 hi5 => ?_)
    refine jstepL (a := 38) (n := 4) (fun F s h1 h2 h3 h => run_cX x.toArgs F h1 h2 h3 h) hi5 (fun s6 hi6 => ?_)
    refine jstepL (a := 42) (n := 4) (fun F s h1 h2 h3 h => run_cT2 x.toArgs F h1 h2 h3 h) hi6 (fun s7 hi7 => ?_)
    refine jstepL (a := 46) (n := 6) (fun F s h1 h2 h3 h => run_cT1 x.toArgs F h1 h2 h3 h) hi7 (fun s8 hi8 => ?_)
    refine jstepL (a := 52) (n := 5) (fun F s h1 h2 h3 h => run_cR x.toArgs F h1 h2 h3 h) hi8 (fun s9 hi9 => ?_)
    rw [SepProp.sepConj_assoc (u32At _ S_OVL_GEN _), SepProp.sepConj_left_comm (satC _ _ _)]
    refine jstepC (a := 57) (n := 4) (C0 := fun S => u32At S S_OVL_GEN ((x.old S_OVL_GEN).setWidth 32))
      (C1 := fun S => u32At S S_OVL_GEN (BitVec.ofNat 32 1))
      (fun F s h1 h2 h3 h => run_cM x.toArgs F _ h1 h2 h3 h) hi9 (fun s10 hi10 => ?_)
    refine jstepL (a := 61) (n := 15) (fun F s h1 h2 h3 h => run_cS x.toArgs F ?hgo h1 h2 h3 h) hi10
      (fun s11 hi11 => ?_)
    case hgo =>
      intro s' M' hw
      exact exit_goto_at hbF hlF (by rw [Nat.add_assoc, ← List.length_append, ← bF_im]) hw
    refine jstepL (a := 76) (n := 13) (fun F s h1 h2 h3 h => run_cZ1 x.toArgs F h1 h2 h3 h) hi11 (fun s12 hi12 => ?_)
    refine jstepL (a := 89) (n := 15) (fun F s h1 h2 h3 h => run_cZ2 x.toArgs F h1 h2 h3 h) hi12 (fun s13 hi13 => ?_)
    refine jstepL (a := 104) (n := 20) (fun F s h1 h2 h3 h => run_cZ3 x.toArgs F h1 h2 h3 h) hi13 (fun s14 hi14 => ?_)
    rw [SepProp.sepConj_left_comm (satC _ _ _), SepProp.sepConj_left_comm (u32At _ S_OVL_GEN _)]
    refine jstepC (a := 124) (n := 8) (C0 := fun _ => u32At (at' x.W W_ARENA) OFF_B1 x.oldB1)
      (C1 := fun _ => u32At (at' x.W W_ARENA) OFF_B1 0#32)
      (fun F s h1 h2 h3 h => run_cN x.toArgs F _ h1 h2 h3 hBF h) hi14 (fun s' hi' => ?_)
    rw [show (124 + 8 : Nat) = 132 from rfl,
      lmemL_all _ _ _ _ 132 (by rw [wsT_length, offsF_length]) offsF_length]
    obtain ⟨-, -, -, -, hk'⟩ := hi'
    obtain ⟨ebx, ebp, e12, e13, e14, e15, esp, edf, ek⟩ := hb0.trans (Base.of_keeps hk')
    rw [← esp]
    simp only [cRet]
    xstep
    · xend
      refine mk_ret (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [esp, hsp]) (edf.trans hdf)
        ⟨ebx.trans hbx, ebp.trans hbp, e12.trans h12, e13.trans h13, e14.trans h14, e15.trans h15⟩
        (kept_tr hkept ek) (Nat.le_trans (by decide) hLe) ?_
      rw [esp, hsp, h14] at hm
      rw [cellsF _ _ _ _ hLe, b1Cell_full hLe]
      xsep hm
    · show RdOK s'.regs.rsp.toBitVec 8
      rw [esp]; exact hrs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem r_small {k : Nat} (hk : XInfixAt code k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (entryLayoutBaseC.Outcome 0 x R ra t) .small := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hinl, hL, h0⟩, hacc, hrs, h10, h11, hax, hLt⟩ := hpre
  obtain ⟨hS, hB⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [entryLayoutJoinC_pre, readCells_num]
  rw [← h14]
  have hbS : XInfixAt tailS (k + bF.length + preS.length) := by
    have h1 : XInfixAt (bF ++ (preS ++ (tailS))) k := by rw [← bS_im]; exact hk
    exact infix_append_right (infix_append_right h1)
  have hlS : Kraken.Labels.label! "entry_layout__im1" = Host.addrOf (k + bF.length + preS.length) :=
    label_head hbS rfl
  change wpS ((⸨prog| entry_layout__small:⸩) ++ (sP ++ (sB ++ (s0 ++ (sA ++ (sL ++ (sI ++ (sG ++ (sX ++ (sT2 ++
    (sT1 ++ (sR ++ (sM ++ (sSJ ++ (sZ1 ++ (sZ2 ++ (sZ3 ++ (sW ++ sRet)))))))))))))))))) _ _ _ _
  generalize hT : sB ++ (s0 ++ (sA ++ (sL ++ (sI ++ (sG ++ (sX ++ (sT2 ++ (sT1 ++ (sR ++ (sM ++ (sSJ ++ (sZ1 ++
    (sZ2 ++ (sZ3 ++ (sW ++ sRet))))))))))))))) = T
  simp only [sP, List.cons_append, List.nil_append]
  xstep
  ·
    have hult : (nb x.L).ult 14159970304#64 = true := by rw [← hax]; assumption
    xend
    exact mk_exh hsp h14 h15 hdf hkept (ult_lt hL (by decide) hult) hm
  · have hult : (nb x.L).ult 14159970304#64 = false := by rw [← hax]; assumption
    have hGe : W_SMALL_MIN ≤ x.L := ult_ge hL (by decide) hult
    have hBS : WrOK (at' x.W W_ARENA_SM + BitVec.ofNat 64 OFF_B1) 4 := by
      have := hB hGe
      rw [ofL_small hLt] at this
      exact this
    subst hT
    rw [← readCells_num, h0]
    rw [b1Cell_small hGe hLt, SepProp.sepConj_comm (satC _ _ _),
      SepProp.sepConj_left_comm (u32At _ S_OVL_GEN _)]
    refine start (ws := wsT offsSm (lSv (nb (smIdmap x.L)) x.W x.inl x.L)) offsJ_permS s hS h10 (clamp_eq' h11 hinl)
      (fun s0 hi0 hb0 hax0 => ?_)
    rw [SepProp.sepConj_assoc (u32At (at' _ _) OFF_B1 _)]
    refine jstepAC (a := 0) (n := 10) (C0 := fun _ => u32At (at' x.W W_ARENA_SM) OFF_B1 x.oldB1)
      (C1 := fun _ => u32At (at' x.W W_ARENA_SM) OFF_B1 0#32)
      (fun F s h1 h2 h3 h4 h => run_sB x.toArgs F _ h1 h2 h3 h4 hGe hL hBS h) hi0
      (by rw [hax0]; exact hax) (fun s1 hi1 => ?_)
    refine jstepL (a := 10) (n := 6) (fun F s h1 h2 h3 h => run_s0 x.toArgs F h1 h2 h3 h) hi1 (fun s2 hi2 => ?_)
    rw [SepProp.sepConj_assoc (u32At _ S_OVL_GEN _), SepProp.sepConj_left_comm (u32At _ S_OVL_GEN _),
      SepProp.sepConj_left_comm (u32At (at' _ _) OFF_B1 _)]
    refine jstepC (a := 16) (n := 9) (C0 := fun S => satC S ((x.old S_HSAT).setWidth 32) 0#64)
      (C1 := fun S => satC S (BitVec.ofNat 32 HEIGHT_FIELD) ConLecheX86.Hand.Kept.wnStep)
      (fun F s h1 h2 h3 h => run_sA x.toArgs F _ h1 h2 h3 h) hi2 (fun s3 hi3 => ?_)
    refine jstepL (a := 25) (n := 8) (fun F s h1 h2 h3 h => run_sL x.toArgs F h1 h2 h3 h) hi3 (fun s4 hi4 => ?_)
    refine jstepL (a := 33) (n := 8) (fun F s h1 h2 h3 h => run_sI x.toArgs F h1 h2 h3 h) hi4 (fun s5 hi5 => ?_)
    refine jstepL (a := 41) (n := 6) (fun F s h1 h2 h3 h => run_sG x.toArgs F h1 h2 h3 h) hi5 (fun s6 hi6 => ?_)
    refine jstepL (a := 47) (n := 4) (fun F s h1 h2 h3 h => run_sX x.toArgs F h1 h2 h3 h) hi6 (fun s7 hi7 => ?_)
    refine jstepL (a := 51) (n := 4) (fun F s h1 h2 h3 h => run_sT2 x.toArgs F h1 h2 h3 h) hi7 (fun s8 hi8 => ?_)
    refine jstepL (a := 55) (n := 6) (fun F s h1 h2 h3 h => run_sT1 x.toArgs F h1 h2 h3 h) hi8 (fun s9 hi9 => ?_)
    refine jstepL (a := 61) (n := 5) (fun F s h1 h2 h3 h => run_sR x.toArgs F h1 h2 h3 h) hi9 (fun s10 hi10 => ?_)
    rw [SepProp.sepConj_left_comm (u32At (at' _ _) OFF_B1 _), SepProp.sepConj_left_comm (satC _ _ _)]
    refine jstepC (a := 66) (n := 4) (C0 := fun S => u32At S S_OVL_GEN ((x.old S_OVL_GEN).setWidth 32))
      (C1 := fun S => u32At S S_OVL_GEN (BitVec.ofNat 32 1))
      (fun F s h1 h2 h3 h => run_sM x.toArgs F _ h1 h2 h3 h) hi10 (fun s11 hi11 => ?_)
    refine jstepL (a := 70) (n := 15) (fun F s h1 h2 h3 h => run_sS x.toArgs F ?hgo h1 h2 h3 h) hi11
      (fun s12 hi12 => ?_)
    case hgo =>
      intro s' M' hw
      exact exit_goto_at hbS hlS (by rw [Nat.add_assoc (k + bF.length), ← List.length_append, ← bS_im]) hw
    refine jstepL (a := 85) (n := 14) (fun F s h1 h2 h3 h => run_sZ1 x.toArgs F h1 h2 h3 h) hi12 (fun s13 hi13 => ?_)
    refine jstepL (a := 99) (n := 17) (fun F s h1 h2 h3 h => run_sZ2 x.toArgs F h1 h2 h3 h) hi13 (fun s14 hi14 => ?_)
    refine jstepL (a := 116) (n := 15) (fun F s h1 h2 h3 h => run_sZ3 x.toArgs F h1 h2 h3 h) hi14 (fun s15 hi15 => ?_)
    rw [readCells_num]
    rw [lmemL_last]
    rw [pull_len]
    obtain ⟨h14', hS', h10', h11', hk15⟩ := hi15
    rw [← h14'] at hS ⊢
    refine run_sW x.toArgs _ hS' hinl (fun s' hks => ?_)
    have hi' := Inv.keeps (x := x.toArgs) (S := s.regs.r14.toBitVec) (s0 := s0) ⟨h14', hS', h10', h11', hk15⟩ hks
    rw [h14']
    rw [table_last]
    obtain ⟨-, -, -, -, hk'⟩ := hi'
    obtain ⟨ebx, ebp, e12, e13, e14, e15, esp, edf, ek⟩ := hb0.trans (Base.of_keeps hk')
    rw [← esp]
    simp only [sRet]
    xstep
    · xend
      refine mk_ret (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [esp, hsp]) (edf.trans hdf)
        ⟨ebx.trans hbx, ebp.trans hbp, e12.trans h12, e13.trans h13, e14.trans h14, e15.trans h15⟩
        (kept_tr hkept ek) hGe ?_
      rw [esp, hsp, h14] at hm
      rw [cellsS _ _ _ _ hLt, b1Cell_small hGe hLt, readCells_num]
      xsep hm
    · show RdOK s'.regs.rsp.toBitVec 8
      rw [esp]; exact hrs

/-- **The text's `entry_layout` meets its joined contract** on every host that holds its code, at every placement
`k`. -/
theorem entryLayoutJoin_meets_code {k : Nat} (hk : XInfixAt code k) :
    entryLayoutBaseC.Meets 0 (Kraken.Labels.label! "entry_layout") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t | .small => r_small hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F0.LayoutJoin
