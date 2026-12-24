import ConLecheX86.Prove.F1.PaIndResC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.PaIndRes

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

variable [XHost]

inductive Cut
  | entry
  | ty (k : Nat)
  | ct (k : Nat)
  | ctb (k : Nat)
  | ctn (k : Nat)
  | rc (k : Nat)
  | ru (k u : Nat)

/-- The counts of constructor `c` the code tests (`Done.cc`'s form). -/
def CtCounts (x : Args) (c : Nat) : Prop :=
  (x.iw (x.oc + 10 * c + 8)).toNat < 2 ^ 32 ∧ (x.iw (x.oc + 10 * c + 7)).toNat < 2 ^ 32 ∧
    ((x.iw (x.oc + 10 * c)).toNat.testBit 0 = true → (x.iw (x.oc + 10 * c + 1)).toNat < 2 ^ 32)

/-- INDBUF after `c` constructors and constructor `c`'s `induct` word (when present). -/
noncomputable def IWc (x : Args) (c : Nat) : List (BitVec 64) :=
  sel (rsN x) (rsE x) (fun j => nmask x x.tys.length c 0 j ∨
    (j = x.oc + 10 * c + 2 ∧ (x.iw (x.oc + 10 * c)).toNat.testBit 1 = true)) (emask x x.tys.length c 0) x.IW

/-- The frame at a loop cut, relative to its `rsp` `r` (the entry's `rsp` is `r + 24`): the return cell, the three
saved words, the call's return slot, the call's memory, the caller's frame. -/
def LoopMem (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) (IW LW RW : List (BitVec 64)) :
    SepProp :=
  ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    (r ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion (r - 8#64) 8 ∗
    (Cells x t.regs.r14.toBitVec t.regs.rdi.toBitVec IW LW RW ∗ R)

/-- The registers at every loop cut. -/
def Common (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.r12 = t.regs.rdi ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    ArgsOK x ∧ AccOK x t.regs.r14.toBitVec t.regs.rdi.toBitVec ∧ StackAt 32 t.regs.rsp.toBitVec ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

noncomputable def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pa_ind_res"
    | .ty _ => "pa_ind_res__ty"
    | .ct _ => "pa_ind_res__ct"
    | .ctb _ => "pa_ind_res__ctb"
    | .ctn _ => "pa_ind_res__ctn"
    | .rc _ => "pa_ind_res__rc"
    | .ru _ _ => "pa_ind_res__ru"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ ArgsOK x ∧
        AccOK x t.regs.r14.toBitVec t.regs.rdi.toBitVec ∧ StackAt 32 s.regs.rsp.toBitVec
    | .ty k => fun s => Common x t s ∧ k ≤ x.tys.length ∧ Done x k 0 0 0 0 ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * k)) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.tys.length - k)
    | .ct k => fun s => Common x t s ∧ k ≤ x.cts.length ∧ Done x x.tys.length k 0 0 0 ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * k)) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.cts.length - k) ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 x.m.cap ∧ s.regs.rsi.toBitVec = x.m.nm.base ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.m.cap ∧ s.regs.r9.toBitVec = x.m.ex.base
    | .ctb k => fun s => Common x t s ∧ k < x.cts.length ∧ Done x x.tys.length k 0 0 0 ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * k)) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.cts.length - k) ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 x.m.cap ∧ s.regs.rsi.toBitVec = x.m.nm.base ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.m.cap ∧ s.regs.r9.toBitVec = x.m.ex.base ∧
        (s.regs.rax.toBitVec >>> 32 = 0#64 → CtCounts x k)
    | .ctn k => fun s => Common x t s ∧ k < x.cts.length ∧ Done x x.tys.length k 0 0 0 ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * k)) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.cts.length - k) ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 x.m.cap ∧ s.regs.rsi.toBitVec = x.m.nm.base ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.m.cap ∧ s.regs.r9.toBitVec = x.m.ex.base ∧ CtCounts x k ∧
        ((x.iw (x.oc + 10 * k)).toNat.testBit 1 = true → Bnd x.m.nm.cells x.m.cap (x.iw (x.oc + 10 * k + 2)).toNat)
    | .rc k => fun s => Common x t s ∧ k ≤ x.rcs.length ∧ Done x x.tys.length x.cts.length k k 0 ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.or + 15 * k)) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.rcs.length - k)
    | .ru k u => fun s => Common x t s ∧ k < x.rcs.length ∧ u ≤ rcnt x k ∧
        Done x x.tys.length x.cts.length (k + 1) k u ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.or + 15 * k)) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.rcs.length - k) ∧
        s.regs.rdx.toBitVec = x.rb + BitVec.ofNat 64 (8 * (rbase x k + 4 * u)) ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 (rcnt x k - u) ∧
        s.regs.r10.toBitVec = BitVec.ofNat 64 x.m.cap ∧ s.regs.r11.toBitVec = x.m.nm.base ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.m.cap ∧ s.regs.r9.toBitVec = x.m.ex.base
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗ (iresC.pre x t.noMem ∗ R))
    | .ty k => fun s => Satisfies (LoopMem x R ra t s.regs.rsp.toBitVec (IWs x k 0 0) (LWs x k 0) x.RW)
    | .ct k => fun s => Satisfies (LoopMem x R ra t s.regs.rsp.toBitVec (IWs x x.tys.length k 0)
        (LWs x x.tys.length 0) x.RW)
    | .ctb k => fun s => Satisfies (LoopMem x R ra t s.regs.rsp.toBitVec (IWs x x.tys.length k 0)
        (LWs x x.tys.length 0) x.RW)
    | .ctn k => fun s => Satisfies (LoopMem x R ra t s.regs.rsp.toBitVec (IWc x k) (LWs x x.tys.length 0) x.RW)
    | .rc k => fun s => Satisfies (LoopMem x R ra t s.regs.rsp.toBitVec (IWs x x.tys.length x.cts.length k)
        (LWs x x.tys.length k) (RWs x k 0))
    | .ru k u => fun s => Satisfies (LoopMem x R ra t s.regs.rsp.toBitVec
        (IWs x x.tys.length x.cts.length (k + 1)) (LWs x x.tys.length (k + 1)) (RWs x k u))
  meas
    | .entry => fun _ => 2 * 2 ^ 64 * x.rcs.length + 4 * x.cts.length + x.tys.length + 10
    | .ty k => fun _ => 2 * 2 ^ 64 * x.rcs.length + 4 * x.cts.length + (x.tys.length - k) + 9
    | .ct k => fun _ => 2 * 2 ^ 64 * x.rcs.length + 4 * (x.cts.length - k) + 8
    | .ctb k => fun _ => 2 * 2 ^ 64 * x.rcs.length + 4 * (x.cts.length - k) + 7
    | .ctn k => fun _ => 2 * 2 ^ 64 * x.rcs.length + 4 * (x.cts.length - k) + 6
    | .rc k => fun _ => 2 * 2 ^ 64 * (x.rcs.length - k) + 1
    | .ru k u => fun _ => 2 * 2 ^ 64 * (x.rcs.length - k) - u

omit [XHost] in
theorem getD_win {L : List (BitVec 64)} {q n f : Nat} (hf : f < n) :
    ((L.drop q).take n).getD f 0#64 = L.getD (q + f) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hf, ite_true, List.getElem?_drop]

/-- The callee's stack at a call made 32 bytes below the entry (three pushes, `callq`). -/
theorem stk32 {r : BitVec 64} (h : StackAt 32 r) : StackAt 0 (r - 32#64) := by
  have e : r - 32#64 - BitVec.ofNat 64 0 = r - BitVec.ofNat 64 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨?_, ?_⟩ <;> rw [e]
  · exact h.1.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
  · exact h.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)

omit [XHost] in
/-- The call's alignment at a loop cut (a lemma of its own: `bv_omega` over the region's context is slow). -/
theorem al_call {a b : BitVec 64} (h : a = b - 24#64) (hb : b.toNat % 16 = 8) : a.toNat % 16 = 0 := by
  subst h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The call's return slot at a loop cut. -/
theorem slot_call {a b : BitVec 64} (h : a = b - 24#64) : a - 8 = b - 32#64 := by
  subst h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- An end's memory: everything but the caller's frame `R` (the last part) dropped into `anyHeap`. -/
theorem end_left {m : DataMem} {A R : SepProp} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem sat_pure {A B F C : SepProp} {φ : Prop} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-- A callee's post with a pure fact first, under a WP judgement: the stepping goes on with the fact. -/
theorem wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F C : SepProp} {φ : Prop}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure hm; h hφ m hm'

omit [XHost] in
theorem kept_trans {t s : MachineData} (h1 h2 : Kept t s) (c : MachineData := t) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit [XHost] in
/-- `pa_rlist`'s list on a window of a `sel` list whose positions miss the window: the window joins `M`. -/
theorem out_sel {x : Args} {M N : Nat → Prop} {b : BitVec 64} {a n : Nat} (hl : a + n ≤ x.LW.length)
    (hfree : ∀ j, win a n j → ¬ M j ∧ ¬ N j) :
    (⟨x.m, b, sel (rsN x) (rsE x) M N x.LW, a, n, x.p.names⟩ : WArgs).out =
      sel (rsN x) (rsE x) (fun j => M j ∨ win a n j) N x.LW := by
  dsimp only [WArgs.out, WArgs.rl, WArgs.ids]
  rw [show ∀ ids, PaRlist.rlOut ⟨x.m, ids, x.p.names⟩ = ids.map (rsN x) from fun _ => rfl,
    sel_window_eq hfree]
  exact sel_window hl

omit [XHost] in
/-- The bound facts `pa_rlist` returns, read on the original words. -/
theorem win_bound {f g : BitVec 64 → BitVec 64} {M N : Nat → Prop} {L : List (BitVec 64)} {a n : Nat} {B : Nat → Prop}
    (hfree : ∀ j, win a n j → ¬ M j ∧ ¬ N j)
    (h : ∀ i, i < n → B ((sel f g M N L).getD (a + i) 0#64).toNat) :
    ∀ j, win a n j → B (L.getD j 0#64).toNat := by
  intro j hj
  have h1 := h (j - a) (by unfold win at hj; lia)
  rw [show a + (j - a) = j by unfold win at hj; lia, sel_getD_none (hfree j hj).1 (hfree j hj).2] at h1
  exact h1

omit [XHost] in
theorem free_tA {x : Args} (L : Layout x) {k : Nat} (hk : k < x.tys.length) :
    ∀ j, win (LS.off x (.tA k)) (LS.len x (.tA k)) j → ¬ lmask x k 0 j ∧ ¬ False := fun j hj =>
  ⟨fun h => by
    have := (lmask_at L (Nat.le_of_lt hk) (Nat.zero_le _) (s := .tA k) (show k < x.tys.length from hk) hj).1 h
    exact Nat.lt_irrefl _ this, id⟩

omit [XHost] in
theorem free_tC {x : Args} (L : Layout x) {k : Nat} (hk : k < x.tys.length) :
    ∀ j, win (LS.off x (.tC k)) (LS.len x (.tC k)) j → ¬ (lmask x k 0 j ∨ win (LS.off x (.tA k))
      (LS.len x (.tA k)) j) ∧ ¬ False := fun j hj =>
  ⟨fun h => by
    rcases h with h | h
    · have := (lmask_at L (Nat.le_of_lt hk) (Nat.zero_le _) (s := .tC k) (show k < x.tys.length from hk) hj).1 h
      exact Nat.lt_irrefl _ this
    · exact L.lists (.tC k) (.tA k) (show k < x.tys.length from hk) (show k < x.tys.length from hk)
        (by simp) j hj h, id⟩

omit [XHost] in
theorem lws_succ_t (x : Args) (k : Nat) :
    sel (rsN x) (rsE x) (fun j => (lmask x k 0 j ∨ win (LS.off x (.tA k)) (LS.len x (.tA k)) j) ∨
      win (LS.off x (.tC k)) (LS.len x (.tC k)) j) (fun _ => False) x.LW = LWs x (k + 1) 0 :=
  sel_congr (fun j _ => (lmask_succ_t k 0 j).symm) (fun _ _ => Iff.rfl)

omit [XHost] in
theorem win_whole {α : Type} (L : List α) (q n : Nat) : L.take q ++ (L.drop q).take n ++ L.drop (q + n) = L := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

omit [XHost] in
theorem win_set {α : Type} (A W C : List α) (q i : Nat) (v : α) (hA : A.length = q) (hi : i < W.length) :
    A ++ W.set i v ++ C = (A ++ W ++ C).set (q + i) v := by
  rw [List.append_assoc, List.append_assoc, List.set_append_right _ _ (by lia), hA,
    show q + i - q = i by lia, List.set_append_left _ _ hi]

omit [XHost] in
theorem shr32_lt {a : BitVec 64} (h : a >>> 32 = 0#64) : a.toNat < 2 ^ 32 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
  have := a.isLt
  lia

omit [XHost] in
theorem shr32_or {a b : BitVec 64} (h : (a ||| b) >>> 32 = 0#64) : a >>> 32 = 0#64 ∧ b >>> 32 = 0#64 := by
  rw [BitVec.ushiftRight_or_distrib] at h
  exact BitVec.or_eq_zero_iff.1 h

omit [XHost] in
theorem dec_ofNat {n : Nat} (h : 0 < n) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem add_ofNat8 (b : BitVec 64) (a c e : Nat) (he : e = 8 * a + c) :
    b + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 c = b + BitVec.ofNat 64 e := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem iws_blk_ty {x : Args} (L : Layout x) {k : Nat} (hk : k < x.tys.length) :
    ((IWs x k 0 0).drop (x.o + 20 * k)).take 20 = (x.IW.drop (x.o + 20 * k)).take 20 := by
  refine sel_window_eq (fun j hj => ⟨fun h => ?_, fun h => ?_⟩)
  · have e : x.o + 20 * k + (j - (x.o + 20 * k)) = j := by unfold win at hj; lia
    have := (nmask_ty L hk (f := j - (x.o + 20 * k)) (by unfold win at hj; lia) (Nat.zero_le _)
      (Nat.zero_le _)).1 (by rw [e]; exact h)
    lia
  · have e : x.o + 20 * k + (j - (x.o + 20 * k)) = j := by unfold win at hj; lia
    have := (emask_ty L hk (f := j - (x.o + 20 * k)) (by unfold win at hj; lia) (Nat.zero_le _)
      (Nat.zero_le _)).1 (by rw [e]; exact h)
    lia

omit [XHost] in
/-- A TYPE block resolved: its name word by NAMEMAP, its type word by EXPRMAP. -/
theorem iws_step_ty {x : Args} (L : Layout x) {k : Nat} (hk : k < x.tys.length)
    (hlen : x.o + 20 * x.tys.length ≤ x.IW.length) :
    (IWs x k 0 0).take (x.o + 20 * k) ++ ((((x.IW.drop (x.o + 20 * k)).take 20).set 10
      (rsN x (x.IW.getD (x.o + 20 * k + 10) 0#64))).set 14 (rsE x (x.IW.getD (x.o + 20 * k + 14) 0#64))) ++
      (IWs x k 0 0).drop (x.o + 20 * k + 20) = IWs x (k + 1) 0 0 := by
  have hA : ((IWs x k 0 0).take (x.o + 20 * k)).length = x.o + 20 * k := by
    rw [List.length_take, IWs, sel_length]; lia
  have hW : (((IWs x k 0 0).drop (x.o + 20 * k)).take 20).length = 20 := by
    rw [List.length_take, List.length_drop, IWs, sel_length]; lia
  rw [← iws_blk_ty L hk, win_set _ _ _ _ 14 _ hA (by rw [List.length_set]; lia),
    win_set _ _ _ _ 10 _ hA (by lia), win_whole, IWs, IWs, sel_set_M,
    sel_set_N (fun h => by
      rcases h with h | h
      · have := (nmask_ty L hk (f := 14) (by lia) (Nat.zero_le _) (Nat.zero_le _)).1 h; lia
      · lia)]
  exact sel_congr (fun j _ => (nmask_succ_t k j).symm) (fun j _ => (emask_succ_t k j).symm)

omit [XHost] in
theorem iws_mem_ty {x : Args} (L : Layout x) {k : Nat} (hk : k < x.tys.length)
    (hlen : x.o + 20 * x.tys.length ≤ x.IW.length) :
    (x.ib ↦₆₄* IWs x (k + 1) 0 0) = ((x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * k))) ↦₆₄*
      ((((x.IW.drop (x.o + 20 * k)).take 20).set 10 (rsN x (x.IW.getD (x.o + 20 * k + 10) 0#64))).set 14
        (rsE x (x.IW.getD (x.o + 20 * k + 14) 0#64)))) ∗ holes x.ib (IWs x k 0 0) (x.o + 20 * k) 20 := by
  rw [← iws_step_ty L hk hlen, win_join _ _ _ _ _ (by rw [IWs, sel_length]; lia)
    (by simp only [List.length_set, List.length_take, List.length_drop]; lia)]

omit [XHost] in
theorem iws_blk_ct {x : Args} (L : Layout x) {k : Nat} (hk : k < x.cts.length) :
    ((IWs x x.tys.length k 0).drop (x.oc + 10 * k)).take 10 = (x.IW.drop (x.oc + 10 * k)).take 10 := by
  refine sel_window_eq (fun j hj => ⟨fun h => ?_, fun h => ?_⟩)
  · have e : x.oc + 10 * k + (j - (x.oc + 10 * k)) = j := by unfold win at hj; lia
    have := (nmask_ct L hk (f := j - (x.oc + 10 * k)) (by unfold win at hj; lia) (Nat.le_refl _)
      (Nat.zero_le _)).1 (by rw [e]; exact h)
    lia
  · have e : x.oc + 10 * k + (j - (x.oc + 10 * k)) = j := by unfold win at hj; lia
    have := (emask_ct L hk (f := j - (x.oc + 10 * k)) (by unfold win at hj; lia) (Nat.le_refl _)
      (Nat.zero_le _)).1 (by rw [e]; exact h)
    lia

omit [XHost] in
theorem b8_bit1 : ∀ v : BitVec 8, (v &&& 2#8 = 0#8) ↔ v.getLsbD 1 = false := by decide
omit [XHost] in
theorem b8_bit0 : ∀ v : BitVec 8, (v &&& 1#8 = 0#8) ↔ v.getLsbD 0 = false := by decide

omit [XHost] in
theorem byte_bit0 (w : BitVec 64) : (BitVec.setWidth 8 w &&& 1#8 = 0#8) ↔ w.toNat.testBit 0 = false := by
  rw [b8_bit0, BitVec.getLsbD_setWidth, BitVec.testBit_toNat]; simp

omit [XHost] in
theorem byte_bit1 (w : BitVec 64) : (BitVec.setWidth 8 w &&& 2#8 = 0#8) ↔ w.toNat.testBit 1 = false := by
  rw [b8_bit1, BitVec.getLsbD_setWidth, BitVec.testBit_toNat]; simp

omit [XHost] in
theorem iws_mem_ct0 {x : Args} (L : Layout x) {k : Nat} (hk : k < x.cts.length)
    (hq : x.oc + 10 * k + 10 ≤ (IWs x x.tys.length k 0).length) :
    (x.ib ↦₆₄* IWs x x.tys.length k 0) = ((x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * k))) ↦₆₄*
      (x.IW.drop (x.oc + 10 * k)).take 10) ∗ holes x.ib (IWs x x.tys.length k 0) (x.oc + 10 * k) 10 := by
  rw [win_split _ _ _ _ hq, iws_blk_ct L hk]

omit [XHost] in
theorem iwc_nobit {x : Args} {k : Nat} (hb : (x.iw (x.oc + 10 * k)).toNat.testBit 1 = false) :
    IWc x k = IWs x x.tys.length k 0 :=
  sel_congr (fun j _ => by rw [hb]; simp) (fun _ _ => Iff.rfl)

omit [XHost] in
theorem iwc_mem_bit {x : Args} (L : Layout x) {k : Nat} (hk : k < x.cts.length)
    (hq : x.oc + 10 * k + 10 ≤ (IWs x x.tys.length k 0).length)
    (hb : (x.iw (x.oc + 10 * k)).toNat.testBit 1 = true) :
    (x.ib ↦₆₄* IWc x k) = ((x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * k))) ↦₆₄*
      ((x.IW.drop (x.oc + 10 * k)).take 10).set 2 (rsN x (x.IW.getD (x.oc + 10 * k + 2) 0#64))) ∗
      holes x.ib (IWs x x.tys.length k 0) (x.oc + 10 * k) 10 := by
  have hA : ((IWs x x.tys.length k 0).take (x.oc + 10 * k)).length = x.oc + 10 * k := by
    rw [List.length_take]; lia
  have hW : (((IWs x x.tys.length k 0).drop (x.oc + 10 * k)).take 10).length = 10 := by
    rw [List.length_take, List.length_drop]; lia
  have e : IWc x k = (IWs x x.tys.length k 0).take (x.oc + 10 * k) ++
      ((x.IW.drop (x.oc + 10 * k)).take 10).set 2 (rsN x (x.IW.getD (x.oc + 10 * k + 2) 0#64)) ++
      (IWs x x.tys.length k 0).drop (x.oc + 10 * k + 10) := by
    rw [← iws_blk_ct L hk, win_set _ _ _ _ 2 _ hA (by lia), win_whole, IWs, sel_set_M]
    exact sel_congr (fun j _ => by rw [hb]; simp) (fun _ _ => Iff.rfl)
  have hW' : (((x.IW.drop (x.oc + 10 * k)).take 10).set 2 (rsN x (x.IW.getD (x.oc + 10 * k + 2) 0#64))).length =
      10 := by
    rw [IWs, sel_length] at hq; simp only [List.length_set, List.length_take, List.length_drop]; lia
  rw [e, win_join _ _ _ _ _ hq hW']

omit [XHost] in
theorem iws_mem_ctn {x : Args} (L : Layout x) {k : Nat} (hk : k < x.cts.length)
    (hq : x.oc + 10 * k + 10 ≤ x.IW.length) :
    (x.ib ↦₆₄* IWs x x.tys.length (k + 1) 0) = ((x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * k))) ↦₆₄*
      (((((IWc x k).drop (x.oc + 10 * k)).take 10).set 6 (rsN x (x.IW.getD (x.oc + 10 * k + 6) 0#64))).set 9
        (rsE x (x.IW.getD (x.oc + 10 * k + 9) 0#64)))) ∗ holes x.ib (IWc x k) (x.oc + 10 * k) 10 := by
  have hl : (IWc x k).length = x.IW.length := sel_length
  have hA : ((IWc x k).take (x.oc + 10 * k)).length = x.oc + 10 * k := by rw [List.length_take]; lia
  have hW : (((IWc x k).drop (x.oc + 10 * k)).take 10).length = 10 := by
    rw [List.length_take, List.length_drop]; lia
  have e : IWs x x.tys.length (k + 1) 0 = (IWc x k).take (x.oc + 10 * k) ++
      (((((IWc x k).drop (x.oc + 10 * k)).take 10).set 6 (rsN x (x.IW.getD (x.oc + 10 * k + 6) 0#64))).set 9
        (rsE x (x.IW.getD (x.oc + 10 * k + 9) 0#64))) ++ (IWc x k).drop (x.oc + 10 * k + 10) := by
    rw [win_set _ _ _ _ 9 _ hA (by rw [List.length_set]; lia), win_set _ _ _ _ 6 _ hA (by lia), win_whole,
      IWc, IWs, sel_set_M, sel_set_N (fun h => by
        rcases h with (h | ⟨h, -⟩) | h
        · have := (nmask_ct L hk (f := 9) (by lia) (Nat.le_refl _) (Nat.zero_le _)).1 h; lia
        · lia
        · lia)]
    refine sel_congr (fun j _ => ?_) (fun j _ => emask_succ_c _ k j)
    cases hb : (x.iw (x.oc + 10 * k)).toNat.testBit 1
    · rw [nmask_succ_c_nobit _ k j hb]; simp
    · rw [nmask_succ_c_bit _ k j hb]; simp
  rw [e, win_join _ _ _ _ _ (by lia) (by simp only [List.length_set, List.length_take, List.length_drop]; lia)]

end ConLecheX86.Prove.F1.PaIndRes
