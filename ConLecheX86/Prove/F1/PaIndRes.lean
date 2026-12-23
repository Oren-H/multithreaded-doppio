import ConLecheX86Text.Version14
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
        s.regs.rdx.toBitVec = BitVec.ofNat 64 x.m.nn ∧ s.regs.rsi.toBitVec = x.m.nm.base ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.m.ne ∧ s.regs.r9.toBitVec = x.m.ex.base
    | .ctb k => fun s => Common x t s ∧ k < x.cts.length ∧ Done x x.tys.length k 0 0 0 ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * k)) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.cts.length - k) ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 x.m.nn ∧ s.regs.rsi.toBitVec = x.m.nm.base ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.m.ne ∧ s.regs.r9.toBitVec = x.m.ex.base ∧
        (s.regs.rax.toBitVec >>> 32 = 0#64 → CtCounts x k)
    | .ctn k => fun s => Common x t s ∧ k < x.cts.length ∧ Done x x.tys.length k 0 0 0 ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * k)) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.cts.length - k) ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 x.m.nn ∧ s.regs.rsi.toBitVec = x.m.nm.base ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.m.ne ∧ s.regs.r9.toBitVec = x.m.ex.base ∧ CtCounts x k ∧
        ((x.iw (x.oc + 10 * k)).toNat.testBit 1 = true → (x.iw (x.oc + 10 * k + 2)).toNat < x.m.nn)
    | .rc k => fun s => Common x t s ∧ k ≤ x.rcs.length ∧ Done x x.tys.length x.cts.length k k 0 ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.or + 15 * k)) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.rcs.length - k)
    | .ru k u => fun s => Common x t s ∧ k < x.rcs.length ∧ u ≤ rcnt x k ∧
        Done x x.tys.length x.cts.length (k + 1) k u ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.or + 15 * k)) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.rcs.length - k) ∧
        s.regs.rdx.toBitVec = x.rb + BitVec.ofNat 64 (8 * (rbase x k + 4 * u)) ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 (rcnt x k - u) ∧
        s.regs.r10.toBitVec = BitVec.ofNat 64 x.m.nn ∧ s.regs.r11.toBitVec = x.m.nm.base ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.m.ne ∧ s.regs.r9.toBitVec = x.m.ex.base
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

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hal, hargs, hacc, hstk⟩ := hpre
  have hsw : WrOK (s.regs.rsp.toBitVec - 32#64) 40 := hstk.2
  have hLR : RdOK s.regs.rdi.toBitVec 96 := by rw [hdi]; exact hacc.2.2.2.1
  have hLRl : x.LR.length = 12 := hargs.1
  simp only [iresC, Cells, MachineData.noMem]
  rw [← h14, ← hdi]
  xrun hk
  xcut (.ty 0)
  · refine ⟨⟨?_, hdi, h13, h14, h15, hdf, hkept, hargs, hacc, ?_, ?_⟩, Nat.zero_le _, Done.zero, ?_, ?_⟩
    · show s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64
      rw [hsp]
    · rw [← hsp]; exact hstk
    · rw [← hsp]; exact hal
    · simpa using hargs.2.1
    · simpa using hargs.2.2.1
  · rw [IWs_zero, LWs_zero]
    simp only [LoopMem, Cells]
    have e1 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by bv_omega
    have e2 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have e3 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have e4 : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
    rw [e1, e2, e3, e4, ← hbx, ← hbp, ← h12, ← h14, ← hdi]
    xsep hm
  · omega

omit [XHost] in
theorem getD_win {L : List (BitVec 64)} {q n f : Nat} (hf : f < n) :
    ((L.drop q).take n).getD f 0#64 = L.getD (q + f) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hf, ite_true, List.getElem?_drop]

/-- The callee's stack at a call made 32 bytes below the entry (three pushes, `callq`). -/
theorem stk32 {r : BitVec 64} (h : StackAt 32 r) : StackAt 0 (r - 32#64) := by
  have e : r - 32#64 - BitVec.ofNat 64 0 = r - BitVec.ofNat 64 32 := by bv_omega
  refine ⟨?_, ?_⟩ <;> rw [e]
  · exact h.1.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  · exact h.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)

omit [XHost] in
/-- The call's alignment at a loop cut (a lemma of its own: `bv_omega` over the region's context is slow). -/
theorem al_call {a b : BitVec 64} (h : a = b - 24#64) (hb : b.toNat % 16 = 8) : a.toNat % 16 = 0 := by
  subst h; bv_omega

omit [XHost] in
/-- The call's return slot at a loop cut. -/
theorem slot_call {a b : BitVec 64} (h : a = b - 24#64) : a - 8 = b - 32#64 := by
  subst h; bv_omega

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
theorem win_bound {f g : BitVec 64 → BitVec 64} {M N : Nat → Prop} {L : List (BitVec 64)} {a n B : Nat}
    (hfree : ∀ j, win a n j → ¬ M j ∧ ¬ N j)
    (h : ∀ i, i < n → ((sel f g M N L).getD (a + i) 0#64).toNat < B) :
    ∀ j, win a n j → (L.getD j 0#64).toNat < B := by
  intro j hj
  have h1 := h (j - a) (by unfold win at hj; omega)
  rw [show a + (j - a) = j by unfold win at hj; omega, sel_getD_none (hfree j hj).1 (hfree j hj).2] at h1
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
  rw [List.append_assoc, List.append_assoc, List.set_append_right _ _ (by omega), hA,
    show q + i - q = i by omega, List.set_append_left _ _ hi]

omit [XHost] in
theorem shr32_lt {a : BitVec 64} (h : a >>> 32 = 0#64) : a.toNat < 2 ^ 32 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
  have := a.isLt
  omega

omit [XHost] in
theorem shr32_or {a b : BitVec 64} (h : (a ||| b) >>> 32 = 0#64) : a >>> 32 = 0#64 ∧ b >>> 32 = 0#64 := by
  rw [BitVec.ushiftRight_or_distrib] at h
  exact BitVec.or_eq_zero_iff.1 h

omit [XHost] in
theorem dec_ofNat {n : Nat} (h : 0 < n) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem add_ofNat8 (b : BitVec 64) (a c e : Nat) (he : e = 8 * a + c) :
    b + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 c = b + BitVec.ofNat 64 e := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem iws_blk_ty {x : Args} (L : Layout x) {k : Nat} (hk : k < x.tys.length) :
    ((IWs x k 0 0).drop (x.o + 20 * k)).take 20 = (x.IW.drop (x.o + 20 * k)).take 20 := by
  refine sel_window_eq (fun j hj => ⟨fun h => ?_, fun h => ?_⟩)
  · have e : x.o + 20 * k + (j - (x.o + 20 * k)) = j := by unfold win at hj; omega
    have := (nmask_ty L hk (f := j - (x.o + 20 * k)) (by unfold win at hj; omega) (Nat.zero_le _)
      (Nat.zero_le _)).1 (by rw [e]; exact h)
    omega
  · have e : x.o + 20 * k + (j - (x.o + 20 * k)) = j := by unfold win at hj; omega
    have := (emask_ty L hk (f := j - (x.o + 20 * k)) (by unfold win at hj; omega) (Nat.zero_le _)
      (Nat.zero_le _)).1 (by rw [e]; exact h)
    omega

omit [XHost] in
/-- A TYPE block resolved: its name word by NAMEMAP, its type word by EXPRMAP. -/
theorem iws_step_ty {x : Args} (L : Layout x) {k : Nat} (hk : k < x.tys.length)
    (hlen : x.o + 20 * x.tys.length ≤ x.IW.length) :
    (IWs x k 0 0).take (x.o + 20 * k) ++ ((((x.IW.drop (x.o + 20 * k)).take 20).set 10
      (rsN x (x.IW.getD (x.o + 20 * k + 10) 0#64))).set 14 (rsE x (x.IW.getD (x.o + 20 * k + 14) 0#64))) ++
      (IWs x k 0 0).drop (x.o + 20 * k + 20) = IWs x (k + 1) 0 0 := by
  have hA : ((IWs x k 0 0).take (x.o + 20 * k)).length = x.o + 20 * k := by
    rw [List.length_take, IWs, sel_length]; omega
  have hW : (((IWs x k 0 0).drop (x.o + 20 * k)).take 20).length = 20 := by
    rw [List.length_take, List.length_drop, IWs, sel_length]; omega
  rw [← iws_blk_ty L hk, win_set _ _ _ _ 14 _ hA (by rw [List.length_set]; omega),
    win_set _ _ _ _ 10 _ hA (by omega), win_whole, IWs, IWs, sel_set_M,
    sel_set_N (fun h => by
      rcases h with h | h
      · have := (nmask_ty L hk (f := 14) (by omega) (Nat.zero_le _) (Nat.zero_le _)).1 h; omega
      · omega)]
  exact sel_congr (fun j _ => (nmask_succ_t k j).symm) (fun j _ => (emask_succ_t k j).symm)

omit [XHost] in
theorem iws_mem_ty {x : Args} (L : Layout x) {k : Nat} (hk : k < x.tys.length)
    (hlen : x.o + 20 * x.tys.length ≤ x.IW.length) :
    (x.ib ↦₆₄* IWs x (k + 1) 0 0) = ((x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * k))) ↦₆₄*
      ((((x.IW.drop (x.o + 20 * k)).take 20).set 10 (rsN x (x.IW.getD (x.o + 20 * k + 10) 0#64))).set 14
        (rsE x (x.IW.getD (x.o + 20 * k + 14) 0#64)))) ∗ holes x.ib (IWs x k 0 0) (x.o + 20 * k) 20 := by
  rw [← iws_step_ty L hk hlen, win_join _ _ _ _ _ (by rw [IWs, sel_length]; omega)
    (by simp only [List.length_set, List.length_take, List.length_drop]; omega)]

set_option maxHeartbeats 4000000 in
theorem r_ty {k0 : Nat} (hk : XInfixAt code k0) (hrl : rlW.Meets 0 (Kraken.Labels.label! "pa_rlist"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (k : Nat) :
    (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.ty k) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkT, hD, hbx, hbp⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  rw [← h12] at hLR
  have hcl := hnm.len
  have hnn := hnm.le
  have hcle := hex.len
  have hnne := hex.le
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12]
  by_cases hkk : k = x.tys.length
  · subst hkk
    have hbp0 : s.regs.rbp.toBitVec = 0#64 := by rw [hbp, Nat.sub_self]
    xrun hk
    xcut (.ct 0)
    · exact ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, Nat.zero_le _, hD,
        by simpa using hL4, by simpa using hL5, rfl, rfl, rfl, rfl⟩
    · simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12]
      xsep hm
    · omega
  · have hkl : k < x.tys.length := by omega
    have hbp0 : s.regs.rbp.toBitVec ≠ 0#64 := by
      rw [hbp]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hT.1; omega)] at this
      simp at this; omega
    have hq : x.o + 20 * k + 20 ≤ (IWs x k 0 0).length := by rw [IWs, sel_length]; have := hT.1; omega
    rw [win_split x.ib (IWs x k 0 0) (x.o + 20 * k) 20 hq, ← hbx, iws_blk_ty hLay hkl]
    obtain ⟨blk, hblk⟩ : ∃ b, b = (x.IW.drop (x.o + 20 * k)).take 20 := ⟨_, rfl⟩
    rw [← hblk]
    have hbl : blk.length = 20 := by
      rw [hblk, List.length_take, List.length_drop]; have := hT.1; omega
    have hbR : WrOK s.regs.rbx.toBitVec 160 := by
      rw [hbx]; exact hIB.sub _ _ (by have := hT.1; omega)
    have hb : ∀ f, f < 20 → blk.getD f 0#64 = x.iw (x.o + 20 * k + f) := fun f hf => by
      rw [hblk]; exact getD_win hf
    have hl8 : 8 * x.LW.length < 2 ^ 64 := by omega
    have hTk := hT.2 k hkl
    obtain ⟨hcA, offA, hpA, hlA, -⟩ := hTk.all
    obtain ⟨hcC, offC, hpC, hlC, -⟩ := hTk.ctors
    have hpA' : x.iw (x.o + 20 * k + 1) = x.lb + BitVec.ofNat 64 (8 * offA) := hpA
    have hpC' : x.iw (x.o + 20 * k + 3) = x.lb + BitVec.ofNat 64 (8 * offC) := hpC
    have hcA' : (x.iw (x.o + 20 * k + 2)).toNat = x.tys[k].all.length := hcA
    have hcC' : (x.iw (x.o + 20 * k + 4)).toNat = x.tys[k].ctors.length := hcC
    have hoA : LS.off x (.tA k) = offA := by
      show x.offL (x.iw (x.o + 20 * k + 1)) = offA
      rw [hpA']; exact offL_eq hlA hl8
    have hoC : LS.off x (.tC k) = offC := by
      show x.offL (x.iw (x.o + 20 * k + 3)) = offC
      rw [hpC']; exact offL_eq hlC hl8
    have hnA : LS.len x (.tA k) = x.tys[k].all.length := hcA'
    have hnC : LS.len x (.tC k) = x.tys[k].ctors.length := hcC'
    xrun hk
    · xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, end_left hm⟩
    have hsh : (blk.getD 13 0#64 ||| blk.getD 11 0#64 ||| blk.getD 12 0#64) >>> 32 = 0#64 := by assumption
    xcallHe hrl with (⟨x.m, x.lb, LWs x k 0, LS.off x (.tA k), LS.len x (.tA k), x.p.names⟩ : WArgs)
      (frame := F)
    case hd => omega
    case hmem =>
      simp only [rlW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, IdCells]
      simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      exact al_call hsp hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, ?_, ?_, hnm, hcap, ?_⟩
      · show blk.getD 1 0#64 = x.lb + BitVec.ofNat 64 (8 * LS.off x (.tA k))
        rw [hb 1 (by omega), hoA, hpA']
      · show (blk.getD 2 0#64).toNat = LS.len x (.tA k)
        rw [hb 2 (by omega), hnA, hcA']
      · rw [LWs, sel_length, hoA, hnA]; exact hlA
      · show LS.len x (.tA k) < 2 ^ 32
        rw [hnA]; omega
    case hacc =>
      refine ⟨hS, hNM, ?_⟩
      show WrOK (x.lb + BitVec.ofNat 64 (8 * LS.off x (.tA k))) (8 * LS.len x (.tA k))
      rw [hoA, hnA]
      exact hLB.sub _ _ (by omega)
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      rw [slot_call hsp]
      exact stk32 hstk
    case hend =>
      intro ra' a' s' hends hm'
      simp only [← SepProp.sepConj_assoc] at hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
        kept_trans hkept hends.2.2.2.2⟩, end_left hm'⟩))
    case hret =>
      intro s' _
      simp only [rlW]
      refine wpS_pure (fun hφ => ?_)
      have hwA : LS.off x (.tA k) + LS.len x (.tA k) ≤ x.LW.length := by rw [hoA, hnA]; exact hlA
      have hwC : LS.off x (.tC k) + LS.len x (.tC k) ≤ x.LW.length := by rw [hoC, hnC]; exact hlC
      have hA := win_bound (free_tA hLay hkl) hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
        memRegion_zero, SepProp.emp_sepConj, IdCells]
      rw [LWs, out_sel hwA (free_tA hLay hkl)]
      xrun hk
      xcallHe hrl with (⟨x.m, x.lb, sel (rsN x) (rsE x)
        (fun j => lmask x k 0 j ∨ win (LS.off x (LS.tA k)) (LS.len x (LS.tA k)) j) (fun _ => False) x.LW,
        LS.off x (.tC k), LS.len x (.tC k), x.p.names⟩ : WArgs) (frame := F2)
      case hd => omega
      case hmem =>
        simp only [rlW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, IdCells]
        simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        exact al_call hsp hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, ?_, ?_, hnm, hcap, ?_⟩
        · show blk.getD 3 0#64 = x.lb + BitVec.ofNat 64 (8 * LS.off x (.tC k))
          rw [hb 3 (by omega), hoC, hpC']
        · show (blk.getD 4 0#64).toNat = LS.len x (.tC k)
          rw [hb 4 (by omega), hnC, hcC']
        · rw [sel_length]; exact hwC
        · show LS.len x (.tC k) < 2 ^ 32
          rw [hnC]; omega
      case hacc =>
        refine ⟨hS, hNM, ?_⟩
        show WrOK (x.lb + BitVec.ofNat 64 (8 * LS.off x (.tC k))) (8 * LS.len x (.tC k))
        rw [hoC, hnC]
        exact hLB.sub _ _ (by omega)
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8)
        rw [slot_call hsp]
        exact stk32 hstk
      case hend =>
        intro ra' a' s'' hends hm'
        simp only [← SepProp.sepConj_assoc] at hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
          kept_trans hkept (kept_trans ⟨rfl, rfl, rfl, rfl⟩ hends.2.2.2.2)⟩, end_left hm'⟩))
      case hret =>
        intro s'' _
        simp only [rlW]
        refine wpS_pure (fun hφ2 => ?_)
        have hCb := win_bound (free_tC hLay hkl) hφ2
        simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
          memRegion_zero, SepProp.emp_sepConj, IdCells]
        rw [out_sel hwC (free_tC hLay hkl), lws_succ_t]
        xrun hk
        · xend; simp only [← SepProp.sepConj_assoc] at hm
          exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, rfl, hkept⟩, end_left hm⟩
        have hn1 : (blk.getD 10 0#64).toNat < x.m.nn := by
          have h : (blk.getD 10 0#64).ult (BitVec.ofNat 64 x.m.nn) = true := by assumption
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
        have hi4 : ((blk.getD 10 0#64) * 4#64).toNat = 4 * (blk.getD 10 0#64).toNat := PaLps.mul4_toNat (by omega)
        xrun hk
        · xend; simp only [← SepProp.sepConj_assoc] at hm
          exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, rfl, hkept⟩, end_left hm⟩
        have hs14 : ∀ v, (blk.set 10 v).getD 14 0#64 = blk.getD 14 0#64 := fun v => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set]; simp
        rw [hs14]
        have hn2 : (blk.getD 14 0#64).toNat < x.m.ne := by
          have h : ((blk.set 10 (BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 10 0#64 * 4#64) / 4)
            0#32))).getD 14 0#64).ult (BitVec.ofNat 64 x.m.ne) = true := by assumption
          rw [hs14] at h
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
        have hi5 : ((blk.getD 14 0#64) * 4#64).toNat = 4 * (blk.getD 14 0#64).toNat := PaLps.mul4_toNat (by omega)
        xrun hk
        xcut (.ty (k + 1))
        · obtain ⟨h1312, h12'⟩ := shr32_or hsh
          obtain ⟨h13', h11'⟩ := shr32_or h1312
          refine ⟨⟨hsp, h12, h13, h14, h15, rfl, hkept, hargs, hacc, hstk, hal⟩, hkl,
            Done.sty hD hA hCb ?_ ?_ ?_, ?_, ?_⟩
          · rw [← hb 10 (by omega)]; exact hn1
          · rw [← hb 14 (by omega)]; exact hn2
          · rw [← hb 13 (by omega), ← hb 11 (by omega), ← hb 12 (by omega)]
            exact ⟨shr32_lt h13', shr32_lt h11', shr32_lt h12'⟩
          · rw [hbx]; exact add_ofNat8 _ _ _ _ (by omega)
          · rw [hbp, dec_ofNat (by omega) (by have := hT.1; omega)]; congr 1
        · have hv1 : BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 10 0#64 * 4#64) / 4) 0#32) =
              rsN x (x.IW.getD (x.o + 20 * k + 10) 0#64) := by
            rw [hi4, show 4 * (blk.getD 10 0#64).toNat / 4 = (blk.getD 10 0#64).toNat by omega, hb 10 (by omega)]
            rfl
          have hv2 : BitVec.setWidth 64 (x.m.ex.cells.getD (BitVec.toNat (blk.getD 14 0#64 * 4#64) / 4) 0#32) =
              rsE x (x.IW.getD (x.o + 20 * k + 14) 0#64) := by
            rw [hi5, show 4 * (blk.getD 14 0#64).toNat / 4 = (blk.getD 14 0#64).toNat by omega, hb 14 (by omega)]
            rfl
          rw [hv1, hv2, hblk] at hm
          simp only [LoopMem, Cells, IdCells]
          rw [← h14, ← h12, iws_mem_ty hLay hkl hT.1, ← hbx]
          xsep hm
        · omega

omit [XHost] in
theorem iws_blk_ct {x : Args} (L : Layout x) {k : Nat} (hk : k < x.cts.length) :
    ((IWs x x.tys.length k 0).drop (x.oc + 10 * k)).take 10 = (x.IW.drop (x.oc + 10 * k)).take 10 := by
  refine sel_window_eq (fun j hj => ⟨fun h => ?_, fun h => ?_⟩)
  · have e : x.oc + 10 * k + (j - (x.oc + 10 * k)) = j := by unfold win at hj; omega
    have := (nmask_ct L hk (f := j - (x.oc + 10 * k)) (by unfold win at hj; omega) (Nat.le_refl _)
      (Nat.zero_le _)).1 (by rw [e]; exact h)
    omega
  · have e : x.oc + 10 * k + (j - (x.oc + 10 * k)) = j := by unfold win at hj; omega
    have := (emask_ct L hk (f := j - (x.oc + 10 * k)) (by unfold win at hj; omega) (Nat.le_refl _)
      (Nat.zero_le _)).1 (by rw [e]; exact h)
    omega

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
    rw [List.length_take]; omega
  have hW : (((IWs x x.tys.length k 0).drop (x.oc + 10 * k)).take 10).length = 10 := by
    rw [List.length_take, List.length_drop]; omega
  have e : IWc x k = (IWs x x.tys.length k 0).take (x.oc + 10 * k) ++
      ((x.IW.drop (x.oc + 10 * k)).take 10).set 2 (rsN x (x.IW.getD (x.oc + 10 * k + 2) 0#64)) ++
      (IWs x x.tys.length k 0).drop (x.oc + 10 * k + 10) := by
    rw [← iws_blk_ct L hk, win_set _ _ _ _ 2 _ hA (by omega), win_whole, IWs, sel_set_M]
    exact sel_congr (fun j _ => by rw [hb]; simp) (fun _ _ => Iff.rfl)
  have hW' : (((x.IW.drop (x.oc + 10 * k)).take 10).set 2 (rsN x (x.IW.getD (x.oc + 10 * k + 2) 0#64))).length =
      10 := by
    rw [IWs, sel_length] at hq; simp only [List.length_set, List.length_take, List.length_drop]; omega
  rw [e, win_join _ _ _ _ _ hq hW']

omit [XHost] in
theorem iws_mem_ctn {x : Args} (L : Layout x) {k : Nat} (hk : k < x.cts.length)
    (hq : x.oc + 10 * k + 10 ≤ x.IW.length) :
    (x.ib ↦₆₄* IWs x x.tys.length (k + 1) 0) = ((x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * k))) ↦₆₄*
      (((((IWc x k).drop (x.oc + 10 * k)).take 10).set 6 (rsN x (x.IW.getD (x.oc + 10 * k + 6) 0#64))).set 9
        (rsE x (x.IW.getD (x.oc + 10 * k + 9) 0#64)))) ∗ holes x.ib (IWc x k) (x.oc + 10 * k) 10 := by
  have hl : (IWc x k).length = x.IW.length := sel_length
  have hA : ((IWc x k).take (x.oc + 10 * k)).length = x.oc + 10 * k := by rw [List.length_take]; omega
  have hW : (((IWc x k).drop (x.oc + 10 * k)).take 10).length = 10 := by
    rw [List.length_take, List.length_drop]; omega
  have e : IWs x x.tys.length (k + 1) 0 = (IWc x k).take (x.oc + 10 * k) ++
      (((((IWc x k).drop (x.oc + 10 * k)).take 10).set 6 (rsN x (x.IW.getD (x.oc + 10 * k + 6) 0#64))).set 9
        (rsE x (x.IW.getD (x.oc + 10 * k + 9) 0#64))) ++ (IWc x k).drop (x.oc + 10 * k + 10) := by
    rw [win_set _ _ _ _ 9 _ hA (by rw [List.length_set]; omega), win_set _ _ _ _ 6 _ hA (by omega), win_whole,
      IWc, IWs, sel_set_M, sel_set_N (fun h => by
        rcases h with (h | ⟨h, -⟩) | h
        · have := (nmask_ct L hk (f := 9) (by omega) (Nat.le_refl _) (Nat.zero_le _)).1 h; omega
        · omega
        · omega)]
    refine sel_congr (fun j _ => ?_) (fun j _ => emask_succ_c _ k j)
    cases hb : (x.iw (x.oc + 10 * k)).toNat.testBit 1
    · rw [nmask_succ_c_nobit _ k j hb]; simp
    · rw [nmask_succ_c_bit _ k j hb]; simp
  rw [e, win_join _ _ _ _ _ (by omega) (by simp only [List.length_set, List.length_take, List.length_drop]; omega)]

set_option maxHeartbeats 4000000 in
theorem r_ct {k0 : Nat} (hk : XInfixAt code k0) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (k : Nat) :
    (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.ct k) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkC, hD, hbx, hbp, hdx, hsi, hr8, hr9⟩ :=
    hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  rw [← h12] at hLR
  have hcl := hnm.len
  have hnn := hnm.le
  have hcle := hex.len
  have hnne := hex.le
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12]
  by_cases hkk : k = x.cts.length
  · subst hkk
    have hbp0 : s.regs.rbp.toBitVec = 0#64 := by rw [hbp, Nat.sub_self]
    xrun hk
    xcut (.rc 0)
    · exact ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, Nat.zero_le _, hD,
        by simpa using hL6, by simpa using hL7⟩
    · rw [RWs_zero]
      simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12]
      xsep hm
    · omega
  · have hkl : k < x.cts.length := by omega
    have hbp0 : s.regs.rbp.toBitVec ≠ 0#64 := by
      rw [hbp]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hC.1; omega)] at this
      simp at this; omega
    have hq : x.oc + 10 * k + 10 ≤ (IWs x x.tys.length k 0).length := by
      rw [IWs, sel_length]; have := hC.1; omega
    rw [win_split x.ib (IWs x x.tys.length k 0) (x.oc + 10 * k) 10 hq, ← hbx, iws_blk_ct hLay hkl]
    obtain ⟨blk, hblk⟩ : ∃ b, b = (x.IW.drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
    rw [← hblk]
    have hbl : blk.length = 10 := by
      rw [hblk, List.length_take, List.length_drop]; have := hC.1; omega
    have hbR : WrOK s.regs.rbx.toBitVec 80 := by
      rw [hbx]; exact hIB.sub _ _ (by have := hC.1; omega)
    have hb : ∀ f, f < 10 → blk.getD f 0#64 = x.iw (x.oc + 10 * k + f) := fun f hf => by
      rw [hblk]; exact getD_win hf
    have hb0' : blk.getD 0 0#64 = x.iw (x.oc + 10 * k) := hb 0 (by omega)
    xrun hk
    · have hz : BitVec.setWidth 8 (blk.getD 0 0#64) &&& 1#8 = 0#8 := by assumption
      have hz' := (byte_bit0 _).1 hz
      rw [hb0'] at hz'
      xcut (.ctb k)
      · refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi,
          hr8, hr9, fun hsh => ?_⟩
        obtain ⟨h8, h7⟩ := shr32_or hsh
        refine ⟨?_, ?_, fun h0 => ?_⟩
        · rw [← hb 8 (by omega)]; exact shr32_lt h8
        · rw [← hb 7 (by omega)]; exact shr32_lt h7
        · rw [hz'] at h0; exact absurd h0 (by decide)
      · simp only [LoopMem, Cells, IdCells]
        rw [← h14, ← h12, iws_mem_ct0 hLay hkl hq, ← hbx, ← hblk]
        xsep hm
      · omega
    · xcut (.ctb k)
      · refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi,
          hr8, hr9, fun hsh => ?_⟩
        obtain ⟨h87, h1⟩ := shr32_or hsh
        obtain ⟨h8, h7⟩ := shr32_or h87
        refine ⟨?_, ?_, fun _ => ?_⟩
        · rw [← hb 8 (by omega)]; exact shr32_lt h8
        · rw [← hb 7 (by omega)]; exact shr32_lt h7
        · rw [← hb 1 (by omega)]; exact shr32_lt h1
      · simp only [LoopMem, Cells, IdCells]
        rw [← h14, ← h12, iws_mem_ct0 hLay hkl hq, ← hbx, ← hblk]
        xsep hm
      · omega

set_option maxHeartbeats 4000000 in
theorem r_ctb {k0 : Nat} (hk : XInfixAt code k0) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (k : Nat) : (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.ctb k) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi, hr8, hr9,
    hcnt⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  rw [← hsi] at hNM
  have hcl := hnm.len
  have hnn := hnm.le
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12, ← hsi]
  have hq : x.oc + 10 * k + 10 ≤ (IWs x x.tys.length k 0).length := by
    rw [IWs, sel_length]; have := hC.1; omega
  rw [iws_mem_ct0 hLay hkl hq, ← hbx]
  obtain ⟨blk, hblk⟩ : ∃ b, b = (x.IW.drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
  rw [← hblk]
  have hbl : blk.length = 10 := by
    rw [hblk, List.length_take, List.length_drop]; have := hC.1; omega
  have hbR : WrOK s.regs.rbx.toBitVec 80 := by
    rw [hbx]; exact hIB.sub _ _ (by have := hC.1; omega)
  have hb : ∀ f, f < 10 → blk.getD f 0#64 = x.iw (x.oc + 10 * k + f) := fun f hf => by
    rw [hblk]; exact getD_win hf
  have hb0' : blk.getD 0 0#64 = x.iw (x.oc + 10 * k) := hb 0 (by omega)
  xrun hk
  · xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, end_left hm⟩
  · have hsh : s.regs.rax.toBitVec >>> 32 = 0#64 := by assumption
    have hz : BitVec.setWidth 8 (blk.getD 0 0#64) &&& 2#8 = 0#8 := by assumption
    have hbit : (x.iw (x.oc + 10 * k)).toNat.testBit 1 = false := by rw [← hb0']; exact (byte_bit1 _).1 hz
    xcut (.ctn k)
    · exact ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi,
        hr8, hr9, hcnt hsh, fun h => by rw [hbit] at h; exact absurd h (by decide)⟩
    · simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12, ← hsi, iwc_nobit hbit, iws_mem_ct0 hLay hkl hq, ← hbx, ← hblk]
      xsep hm
    · omega
  · xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
  · have hsh : s.regs.rax.toBitVec >>> 32 = 0#64 := by assumption
    have hz0 : (BitVec.setWidth 8 (blk.getD 0 0#64) &&& 2#8 == 0#8) = false := by assumption
    have hz : ¬ (BitVec.setWidth 8 (blk.getD 0 0#64) &&& 2#8 = 0#8) := by
      intro h; rw [h] at hz0; exact absurd hz0 (by decide)
    have hbit : (x.iw (x.oc + 10 * k)).toNat.testBit 1 = true := by
      rw [← hb0']
      cases h : (blk.getD 0 0#64).toNat.testBit 1
      · exact absurd ((byte_bit1 _).2 h) hz
      · rfl
    have hn0 : (blk.getD 2 0#64).toNat < x.m.nn := by
      have h : (blk.getD 2 0#64).ult s.regs.rdx.toBitVec = true := by assumption
      rw [hdx] at h
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
    have hi4 : ((blk.getD 2 0#64) * 4#64).toNat = 4 * (blk.getD 2 0#64).toNat := PaLps.mul4_toNat (by omega)
    xrun hk
    xcut (.ctn k)
    · exact ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi,
        hr8, hr9, hcnt hsh, fun _ => by rw [← hb 2 (by omega)]; exact hn0⟩
    · have hv0 : BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 2 0#64 * 4#64) / 4) 0#32) =
          rsN x (x.IW.getD (x.oc + 10 * k + 2) 0#64) := by
        rw [hi4, show 4 * (blk.getD 2 0#64).toNat / 4 = (blk.getD 2 0#64).toNat by omega, hb 2 (by omega)]
        rfl
      rw [hv0, hblk] at hm
      simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12, ← hsi, iwc_mem_bit hLay hkl hq hbit, ← hbx]
      xsep hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_ctn {k0 : Nat} (hk : XInfixAt code k0) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (k : Nat) : (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.ctn k) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hD, hbx, hbp, hdx, hsi, hr8, hr9,
    hcnt, hind⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  rw [← hsi] at hNM
  rw [← hr9] at hEX
  have hcl := hnm.len
  have hnn := hnm.le
  have hcle := hex.len
  have hnne := hex.le
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12, ← hsi, ← hr9]
  have hlen := hC.1
  have hq : x.oc + 10 * k + 10 ≤ (IWc x k).length := by rw [IWc, sel_length]; omega
  rw [win_split x.ib (IWc x k) (x.oc + 10 * k) 10 hq, ← hbx]
  obtain ⟨blk, hblk⟩ : ∃ b, b = ((IWc x k).drop (x.oc + 10 * k)).take 10 := ⟨_, rfl⟩
  rw [← hblk]
  have hbl : blk.length = 10 := by
    rw [hblk, List.length_take, List.length_drop, IWc, sel_length]; omega
  have hbR : WrOK s.regs.rbx.toBitVec 80 := by
    rw [hbx]; exact hIB.sub _ _ (by omega)
  have hb6 : blk.getD 6 0#64 = x.iw (x.oc + 10 * k + 6) := by
    rw [hblk, getD_win (n := 10) (f := 6) (by omega)]
    refine sel_getD_none (fun h => ?_) (fun h => ?_)
    · rcases h with h | ⟨h, -⟩
      · have := (nmask_ct hLay hkl (f := 6) (by omega) (Nat.le_refl _) (Nat.zero_le _)).1 h; omega
      · omega
    · have := (emask_ct hLay hkl (f := 6) (by omega) (Nat.le_refl _) (Nat.zero_le _)).1 h; omega
  have hb9 : blk.getD 9 0#64 = x.iw (x.oc + 10 * k + 9) := by
    rw [hblk, getD_win (n := 10) (f := 9) (by omega)]
    refine sel_getD_none (fun h => ?_) (fun h => ?_)
    · rcases h with h | ⟨h, -⟩
      · have := (nmask_ct hLay hkl (f := 9) (by omega) (Nat.le_refl _) (Nat.zero_le _)).1 h; omega
      · omega
    · have := (emask_ct hLay hkl (f := 9) (by omega) (Nat.le_refl _) (Nat.zero_le _)).1 h; omega
  xrun hk
  · xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
  have hn1 : (blk.getD 6 0#64).toNat < x.m.nn := by
    have h : (blk.getD 6 0#64).ult s.regs.rdx.toBitVec = true := by assumption
    rw [hdx] at h
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
  have hi4 : ((blk.getD 6 0#64) * 4#64).toNat = 4 * (blk.getD 6 0#64).toNat := PaLps.mul4_toNat (by omega)
  xrun hk
  · xend; simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
  have hs9 : ∀ v, (blk.set 6 v).getD 9 0#64 = blk.getD 9 0#64 := fun v => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]; simp
  rw [hs9]
  have hn2 : (blk.getD 9 0#64).toNat < x.m.ne := by
    have h : ((blk.set 6 (BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 6 0#64 * 4#64) / 4)
      0#32))).getD 9 0#64).ult s.regs.r8.toBitVec = true := by assumption
    rw [hs9, hr8] at h
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
  have hi5 : ((blk.getD 9 0#64) * 4#64).toNat = 4 * (blk.getD 9 0#64).toNat := PaLps.mul4_toNat (by omega)
  xrun hk
  xcut (.ct (k + 1))
  · refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl,
      Done.sct hD hind (by rw [← hb6]; exact hn1) (by rw [← hb9]; exact hn2) hcnt, ?_, ?_, hdx, hsi, hr8, hr9⟩
    · rw [hbx]; exact add_ofNat8 _ _ _ _ (by omega)
    · rw [hbp, dec_ofNat (by omega) (by omega)]; congr 1
  · have hv1 : BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 6 0#64 * 4#64) / 4) 0#32) =
        rsN x (x.IW.getD (x.oc + 10 * k + 6) 0#64) := by
      rw [hi4, show 4 * (blk.getD 6 0#64).toNat / 4 = (blk.getD 6 0#64).toNat by omega, hb6]
      rfl
    have hv2 : BitVec.setWidth 64 (x.m.ex.cells.getD (BitVec.toNat (blk.getD 9 0#64 * 4#64) / 4) 0#32) =
        rsE x (x.IW.getD (x.oc + 10 * k + 9) 0#64) := by
      rw [hi5, show 4 * (blk.getD 9 0#64).toNat / 4 = (blk.getD 9 0#64).toNat by omega, hb9]
      rfl
    rw [hv1, hv2, hblk] at hm
    simp only [LoopMem, Cells, IdCells]
    rw [← h14, ← h12, ← hsi, ← hr9, iws_mem_ctn hLay hkl (by omega), ← hbx]
    xsep hm
  · omega

omit [XHost] in
theorem iws_blk_rc {x : Args} (L : Layout x) {k : Nat} (hk : k < x.rcs.length) :
    ((IWs x x.tys.length x.cts.length k).drop (x.or + 15 * k)).take 15 = (x.IW.drop (x.or + 15 * k)).take 15 := by
  refine sel_window_eq (fun j hj => ⟨fun h => ?_, fun h => ?_⟩)
  · have e : x.or + 15 * k + (j - (x.or + 15 * k)) = j := by unfold win at hj; omega
    have := (nmask_rc L hk (f := j - (x.or + 15 * k)) (by unfold win at hj; omega) (Nat.le_refl _)
      (Nat.le_refl _)).1 (by rw [e]; exact h)
    omega
  · have e : x.or + 15 * k + (j - (x.or + 15 * k)) = j := by unfold win at hj; omega
    have := (emask_rc L hk (f := j - (x.or + 15 * k)) (by unfold win at hj; omega) (Nat.le_refl _)
      (Nat.le_refl _)).1 (by rw [e]; exact h)
    omega

omit [XHost] in
theorem iws_mem_rc {x : Args} (L : Layout x) {k : Nat} (hk : k < x.rcs.length)
    (hq : x.or + 15 * k + 15 ≤ x.IW.length) :
    (x.ib ↦₆₄* IWs x x.tys.length x.cts.length (k + 1)) = ((x.ib + BitVec.ofNat 64 (8 * (x.or + 15 * k))) ↦₆₄*
      ((((x.IW.drop (x.or + 15 * k)).take 15).set 7 (rsN x (x.IW.getD (x.or + 15 * k + 7) 0#64))).set 14
        (rsE x (x.IW.getD (x.or + 15 * k + 14) 0#64)))) ∗
      holes x.ib (IWs x x.tys.length x.cts.length k) (x.or + 15 * k) 15 := by
  have hl : (IWs x x.tys.length x.cts.length k).length = x.IW.length := sel_length
  have hA : ((IWs x x.tys.length x.cts.length k).take (x.or + 15 * k)).length = x.or + 15 * k := by
    rw [List.length_take]; omega
  have hW : (((IWs x x.tys.length x.cts.length k).drop (x.or + 15 * k)).take 15).length = 15 := by
    rw [List.length_take, List.length_drop]; omega
  have e : IWs x x.tys.length x.cts.length (k + 1) = (IWs x x.tys.length x.cts.length k).take (x.or + 15 * k) ++
      ((((x.IW.drop (x.or + 15 * k)).take 15).set 7 (rsN x (x.IW.getD (x.or + 15 * k + 7) 0#64))).set 14
        (rsE x (x.IW.getD (x.or + 15 * k + 14) 0#64))) ++
      (IWs x x.tys.length x.cts.length k).drop (x.or + 15 * k + 15) := by
    rw [← iws_blk_rc L hk, win_set _ _ _ _ 14 _ hA (by rw [List.length_set]; omega),
      win_set _ _ _ _ 7 _ hA (by omega), win_whole, IWs, IWs, sel_set_M, sel_set_N (fun h => by
        rcases h with h | h
        · have := (nmask_rc L hk (f := 14) (by omega) (Nat.le_refl _) (Nat.le_refl _)).1 h; omega
        · omega)]
    exact sel_congr (fun j _ => nmask_succ_r _ _ k j) (fun j _ => emask_succ_r _ _ k j)
  have hW' : ((((x.IW.drop (x.or + 15 * k)).take 15).set 7 (rsN x (x.IW.getD (x.or + 15 * k + 7) 0#64))).set 14
      (rsE x (x.IW.getD (x.or + 15 * k + 14) 0#64))).length = 15 := by
    simp only [List.length_set, List.length_take, List.length_drop]; omega
  rw [e, win_join _ _ _ _ _ (by omega) hW']

omit [XHost] in
theorem free_rA {x : Args} (L : Layout x) {k : Nat} (hk : k < x.rcs.length) :
    ∀ j, win (LS.off x (.rA k)) (LS.len x (.rA k)) j → ¬ lmask x x.tys.length k j ∧ ¬ False := fun j hj =>
  ⟨fun h => by
    have := (lmask_at L (Nat.le_refl _) (Nat.le_of_lt hk) (s := .rA k) (show k < x.rcs.length from hk) hj).1 h
    exact Nat.lt_irrefl _ this, id⟩

omit [XHost] in
theorem lws_succ_r (x : Args) (k : Nat) :
    sel (rsN x) (rsE x) (fun j => lmask x x.tys.length k j ∨ win (LS.off x (.rA k)) (LS.len x (.rA k)) j)
      (fun _ => False) x.LW = LWs x x.tys.length (k + 1) :=
  sel_congr (fun j _ => (lmask_succ_r _ k j).symm) (fun _ _ => Iff.rfl)

omit [XHost] in
/-- The three saved words and the call's return slot below the return cell are the reservation of 32 bytes. -/
theorem frame32 (r a b c : BitVec 64) :
    (memRegion (r - 32#64) 8 ∗ ((r - 24#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ ((r - 8#64) ↦₆₄ c)) ⊢
      memRegion (r - 32#64) 32 := by
  have e0 : memRegion (r - 32#64) 32 = memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 + BitVec.ofNat 64 8) 24 :=
    memRegion_split (r - 32#64) 8 24 (by decide)
  have e1 : memRegion (r - 24#64) 24 = memRegion (r - 24#64) 8 ∗ memRegion (r - 24#64 + BitVec.ofNat 64 8) 16 :=
    memRegion_split (r - 24#64) 8 16 (by decide)
  have e2 : memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 + BitVec.ofNat 64 8) 8 :=
    memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by bv_omega] at e0
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by bv_omega] at e1
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega] at e2
  rw [e0, e1, e2]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))

/-- A return of `pa_ind_res`: what the contract's outcome asks, from the views and the memory. -/
theorem ires_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : ResOK x)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 32 ∗
      (Cells x t.regs.r14.toBitVec t.regs.rdi.toBitVec (IWs x x.tys.length x.cts.length x.rcs.length)
        (LWs x x.tys.length x.rcs.length) (RWs x x.rcs.length 0) ∗ R)) :
    iresC.Outcome 32 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [iresC, MachineData.noMem]
  exact SepProp.pure_intro hres

set_option maxHeartbeats 4000000 in
theorem r_rc {k0 : Nat} (hk : XInfixAt code k0) (hrl : rlW.Meets 0 (Kraken.Labels.label! "pa_rlist"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (k : Nat) :
    (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.rc k) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkR, hD, hbx, hbp⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  have hcl := hnm.len
  have hnn := hnm.le
  have hcle := hex.len
  have hnne := hex.le
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12]
  by_cases hkk : k = x.rcs.length
  · subst hkk
    have hbp0 : s.regs.rbp.toBitVec = 0#64 := by rw [hbp, Nat.sub_self]
    have hl8 : 8 * x.LW.length < 2 ^ 64 := by omega
    have hsr : RdOK (s.regs.rsp.toBitVec - 8#64) 40 := by
      rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by bv_omega]
      exact hstk.1
    xrun hk
    xend
    refine ires_ret ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept (res_views hLay hD hT hC hR hU hnm hex hl8 hrw) ?_
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; bv_omega
    · simp only [Cells, IdCells]
      rw [← h14, ← h12]
      have e1 : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec := by rw [hsp]; bv_omega
      have e2 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hsp]; bv_omega
      have e3 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; bv_omega
      have e5 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [hsp]; bv_omega
      rw [e1, e2, e3, e5, hsp] at hm
      refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (frame32 t.regs.rsp.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec
          t.regs.rbx.toBitVec)))) hm
      xent
  · have hkl : k < x.rcs.length := by omega
    have hbp0 : s.regs.rbp.toBitVec ≠ 0#64 := by
      rw [hbp]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hR.1; omega)] at this
      simp at this; omega
    have hlen := hR.1
    have hq : x.or + 15 * k + 15 ≤ (IWs x x.tys.length x.cts.length k).length := by
      rw [IWs, sel_length]; omega
    rw [win_split x.ib (IWs x x.tys.length x.cts.length k) (x.or + 15 * k) 15 hq, ← hbx, iws_blk_rc hLay hkl]
    obtain ⟨blk, hblk⟩ : ∃ b, b = (x.IW.drop (x.or + 15 * k)).take 15 := ⟨_, rfl⟩
    rw [← hblk]
    have hbl : blk.length = 15 := by
      rw [hblk, List.length_take, List.length_drop]; omega
    have hbR : WrOK s.regs.rbx.toBitVec 120 := by
      rw [hbx]; exact hIB.sub _ _ (by omega)
    have hb : ∀ f, f < 15 → blk.getD f 0#64 = x.iw (x.or + 15 * k + f) := fun f hf => by
      rw [hblk]; exact getD_win hf
    have hl8 : 8 * x.LW.length < 2 ^ 64 := by omega
    have hRk := hR.2 k hkl
    obtain ⟨hcA, offA, hpA, hlA, -⟩ := hRk.all
    have hpA' : x.iw (x.or + 15 * k + 1) = x.lb + BitVec.ofNat 64 (8 * offA) := hpA
    have hcA' : (x.iw (x.or + 15 * k + 2)).toNat = x.rcs[k].all.length := hcA
    have hoA : LS.off x (.rA k) = offA := by
      show x.offL (x.iw (x.or + 15 * k + 1)) = offA
      rw [hpA']; exact offL_eq hlA hl8
    have hnA : LS.len x (.rA k) = x.rcs[k].all.length := hcA'
    obtain ⟨hcU, offU, hpU, hlU, -⟩ := hU k hkl
    have hpU' : x.iw (x.or + 15 * k + 12) = x.rb + BitVec.ofNat 64 (8 * offU) := hpU
    have hoU : rbase x k = offU := by
      show x.offR (x.iw (x.or + 15 * k + 12)) = offU
      rw [hpU']; exact offR_eq hlU hrw
    xrun hk
    · xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, end_left hm⟩
    have hsh : (blk.getD 11 0#64 ||| blk.getD 10 0#64 ||| blk.getD 9 0#64 ||| blk.getD 8 0#64) >>> 32 = 0#64 := by
      assumption
    xcallHe hrl with (⟨x.m, x.lb, LWs x x.tys.length k, LS.off x (.rA k), LS.len x (.rA k), x.p.names⟩ : WArgs)
      (frame := F)
    case hd => omega
    case hmem =>
      simp only [rlW, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, IdCells]
      simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      exact al_call hsp hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, ?_, ?_, hnm, hcap, ?_⟩
      · show blk.getD 1 0#64 = x.lb + BitVec.ofNat 64 (8 * LS.off x (.rA k))
        rw [hb 1 (by omega), hoA, hpA']
      · show (blk.getD 2 0#64).toNat = LS.len x (.rA k)
        rw [hb 2 (by omega), hnA, hcA']
      · rw [LWs, sel_length, hoA, hnA]; exact hlA
      · show LS.len x (.rA k) < 2 ^ 32
        rw [hnA]; omega
    case hacc =>
      refine ⟨hS, hNM, ?_⟩
      show WrOK (x.lb + BitVec.ofNat 64 (8 * LS.off x (.rA k))) (8 * LS.len x (.rA k))
      rw [hoA, hnA]
      exact hLB.sub _ _ (by omega)
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      rw [slot_call hsp]
      exact stk32 hstk
    case hend =>
      intro ra' a' s' hends hm'
      simp only [← SepProp.sepConj_assoc] at hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
        kept_trans hkept hends.2.2.2.2⟩, end_left hm'⟩))
    case hret =>
      intro s' _
      simp only [rlW]
      refine wpS_pure (fun hφ => ?_)
      have hwA : LS.off x (.rA k) + LS.len x (.rA k) ≤ x.LW.length := by rw [hoA, hnA]; exact hlA
      have hA := win_bound (free_rA hLay hkl) hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
        memRegion_zero, SepProp.emp_sepConj, IdCells]
      rw [LWs, out_sel hwA (free_rA hLay hkl), lws_succ_r]
      xrun hk
      · xend; simp only [← SepProp.sepConj_assoc] at hm
        exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, rfl, hkept⟩, end_left hm⟩
      have hn1 : (blk.getD 7 0#64).toNat < x.m.nn := by
        have h : (blk.getD 7 0#64).ult (BitVec.ofNat 64 x.m.nn) = true := by assumption
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
      have hi4 : ((blk.getD 7 0#64) * 4#64).toNat = 4 * (blk.getD 7 0#64).toNat := PaLps.mul4_toNat (by omega)
      xrun hk
      · xend; simp only [← SepProp.sepConj_assoc] at hm
        exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, rfl, hkept⟩, end_left hm⟩
      have hs14 : ∀ v, (blk.set 7 v).getD 14 0#64 = blk.getD 14 0#64 := fun v => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set]; simp
      rw [hs14]
      have hn2 : (blk.getD 14 0#64).toNat < x.m.ne := by
        have h : ((blk.set 7 (BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 7 0#64 * 4#64) / 4)
          0#32))).getD 14 0#64).ult (BitVec.ofNat 64 x.m.ne) = true := by assumption
        rw [hs14] at h
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
      have hi5 : ((blk.getD 14 0#64) * 4#64).toNat = 4 * (blk.getD 14 0#64).toNat := PaLps.mul4_toNat (by omega)
      xrun hk
      xcut (.ru k 0)
      · obtain ⟨h1110_9, h8'⟩ := shr32_or hsh
        obtain ⟨h1110, h9'⟩ := shr32_or h1110_9
        obtain ⟨h11', h10'⟩ := shr32_or h1110
        have hg : ∀ (L : List (BitVec 64)) (i j : Nat) (v : BitVec 64), i ≠ j →
            (L.set i v).getD j 0#64 = L.getD j 0#64 := fun L i j v h => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]
        have hrc64 : rcnt x k < 2 ^ 64 := (x.iw (x.or + 15 * k + 13)).isLt
        refine ⟨⟨hsp, h12, h13, h14, h15, rfl, hkept, hargs, hacc, hstk, hal⟩, hkl, Nat.zero_le _,
          Done.srh hD hA ?_ ?_ ?_, hbx, hbp, ?_, ?_, rfl, rfl, rfl, rfl⟩
        · rw [← hb 7 (by omega)]; exact hn1
        · rw [← hb 14 (by omega)]; exact hn2
        · rw [← hb 11 (by omega), ← hb 10 (by omega), ← hb 9 (by omega), ← hb 8 (by omega)]
          exact ⟨shr32_lt h11', shr32_lt h10', shr32_lt h9', shr32_lt h8'⟩
        · rw [hg _ 14 12 _ (by decide), hg _ 7 12 _ (by decide), hb 12 (by omega), hpU', hoU]
        · rw [hg _ 14 13 _ (by decide), hg _ 7 13 _ (by decide), hb 13 (by omega)]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.sub_zero, Nat.mod_eq_of_lt hrc64]
          rfl
      · have hv1 : BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 7 0#64 * 4#64) / 4) 0#32) =
            rsN x (x.IW.getD (x.or + 15 * k + 7) 0#64) := by
          rw [hi4, show 4 * (blk.getD 7 0#64).toNat / 4 = (blk.getD 7 0#64).toNat by omega, hb 7 (by omega)]
          rfl
        have hv2 : BitVec.setWidth 64 (x.m.ex.cells.getD (BitVec.toNat (blk.getD 14 0#64 * 4#64) / 4) 0#32) =
            rsE x (x.IW.getD (x.or + 15 * k + 14) 0#64) := by
          rw [hi5, show 4 * (blk.getD 14 0#64).toNat / 4 = (blk.getD 14 0#64).toNat by omega, hb 14 (by omega)]
          rfl
        rw [hv1, hv2, hblk] at hm
        simp only [LoopMem, Cells, IdCells]
        rw [← h14, ← h12, iws_mem_rc hLay hkl (by omega), ← hbx]
        xsep hm
      · omega

omit [XHost] in
theorem rws_blk {x : Args} (L : Layout x) {k u : Nat} (hk : k < x.rcs.length) (hu : u < rcnt x k) :
    ((RWs x k u).drop (rbase x k + 4 * u)).take 4 = (x.RW.drop (rbase x k + 4 * u)).take 4 := by
  refine sel_window_eq (fun j hj => ⟨fun h => ?_, fun h => ?_⟩)
  · have e : rbase x k + 4 * u + (j - (rbase x k + 4 * u)) = j := by unfold win at hj; omega
    have := (rnmask_at L hk hu (kr := k) (ku := u) (f := j - (rbase x k + 4 * u)) (by unfold win at hj; omega)).1
      (by rw [e]; exact h)
    unfold rdone at this; omega
  · have e : rbase x k + 4 * u + (j - (rbase x k + 4 * u)) = j := by unfold win at hj; omega
    have := (remask_at L hk hu (kr := k) (ku := u) (f := j - (rbase x k + 4 * u)) (by unfold win at hj; omega)).1
      (by rw [e]; exact h)
    unfold rdone at this; omega

omit [XHost] in
theorem rws_mem {x : Args} (L : Layout x) {k u : Nat} (hk : k < x.rcs.length) (hu : u < rcnt x k)
    (hlen : rbase x k + 4 * rcnt x k ≤ x.RW.length) :
    (x.rb ↦₆₄* RWs x k (u + 1)) = ((x.rb + BitVec.ofNat 64 (8 * (rbase x k + 4 * u))) ↦₆₄*
      ((((x.RW.drop (rbase x k + 4 * u)).take 4).set 1 (rsN x (x.RW.getD (rbase x k + 4 * u + 1) 0#64))).set 3
        (rsE x (x.RW.getD (rbase x k + 4 * u + 3) 0#64)))) ∗ holes x.rb (RWs x k u) (rbase x k + 4 * u) 4 := by
  have hl : (RWs x k u).length = x.RW.length := sel_length
  have hA : ((RWs x k u).take (rbase x k + 4 * u)).length = rbase x k + 4 * u := by rw [List.length_take]; omega
  have hW : (((RWs x k u).drop (rbase x k + 4 * u)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]; omega
  have e : RWs x k (u + 1) = (RWs x k u).take (rbase x k + 4 * u) ++
      ((((x.RW.drop (rbase x k + 4 * u)).take 4).set 1 (rsN x (x.RW.getD (rbase x k + 4 * u + 1) 0#64))).set 3
        (rsE x (x.RW.getD (rbase x k + 4 * u + 3) 0#64))) ++ (RWs x k u).drop (rbase x k + 4 * u + 4) := by
    rw [← rws_blk L hk hu, win_set _ _ _ _ 3 _ hA (by rw [List.length_set]; omega),
      win_set _ _ _ _ 1 _ hA (by omega), win_whole, RWs, RWs, sel_set_M, sel_set_N (fun h => by
        rcases h with h | h
        · exact absurd ((rnmask_at L hk hu (kr := k) (ku := u) (f := 3) (by omega)).1 h).2 (by decide)
        · omega)]
    exact sel_congr (fun j _ => rnmask_succ_u hk hu j) (fun j _ => remask_succ_u hk hu j)
  have hW' : ((((x.RW.drop (rbase x k + 4 * u)).take 4).set 1 (rsN x (x.RW.getD (rbase x k + 4 * u + 1) 0#64))).set 3
      (rsE x (x.RW.getD (rbase x k + 4 * u + 3) 0#64))).length = 4 := by
    simp only [List.length_set, List.length_take, List.length_drop]; omega
  rw [e, win_join _ _ _ _ _ (by omega) hW']

omit [XHost] in
theorem RWs_next (x : Args) (k : Nat) : RWs x (k + 1) 0 = RWs x k (rcnt x k) :=
  sel_congr (fun j _ => rnmask_next k j) (fun j _ => remask_next k j)

set_option maxHeartbeats 4000000 in
theorem r_ru {k0 : Nat} (hk : XInfixAt code k0) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (k u : Nat) : (cuts x R ra t).Region (iresC.Outcome 32 x R ra t) (.ru k u) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, huR, hD, hbx, hbp, hdx, hsi, h10,
    h11, hr8, hr9⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩ := hacc0
  rw [← h14] at hS
  rw [← h11] at hNM
  rw [← hr9] at hEX
  have hcl := hnm.len
  have hnn := hnm.le
  have hcle := hex.len
  have hnne := hex.le
  have hlen := hR.1
  obtain ⟨hcU, offU, hpU, hlU, -⟩ := hU k hkl
  have hpU' : x.iw (x.or + 15 * k + 12) = x.rb + BitVec.ofNat 64 (8 * offU) := hpU
  have hoU : rbase x k = offU := by
    show x.offR (x.iw (x.or + 15 * k + 12)) = offU
    rw [hpU']; exact offR_eq hlU hrw
  have hcU' : rcnt x k = x.rcs[k].rules.length := hcU
  have hlenR : rbase x k + 4 * rcnt x k ≤ x.RW.length := by rw [hoU, hcU']; exact hlU
  have hrc64 : rcnt x k < 2 ^ 64 := (x.iw (x.or + 15 * k + 13)).isLt
  simp only [LoopMem, Cells, IdCells]
  rw [← h14, ← h12, ← h11, ← hr9]
  by_cases huu : u = rcnt x k
  · subst huu
    have hsi0 : s.regs.rsi.toBitVec = 0#64 := by rw [hsi, Nat.sub_self]
    xrun hk
    xcut (.rc (k + 1))
    · refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, Done.snext hD, ?_, ?_⟩
      · rw [hbx]; exact add_ofNat8 _ _ _ _ (by omega)
      · rw [hbp, dec_ofNat (by omega) (by omega)]; congr 1
    · rw [RWs_next]
      simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12, ← h11, ← hr9]
      xsep hm
    · omega
  · have hul : u < rcnt x k := by omega
    have hsi0 : s.regs.rsi.toBitVec ≠ 0#64 := by
      rw [hsi]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    have hq : rbase x k + 4 * u + 4 ≤ (RWs x k u).length := by rw [RWs, sel_length]; omega
    rw [win_split x.rb (RWs x k u) (rbase x k + 4 * u) 4 hq, ← hdx, rws_blk hLay hkl hul]
    obtain ⟨blk, hblk⟩ : ∃ b, b = (x.RW.drop (rbase x k + 4 * u)).take 4 := ⟨_, rfl⟩
    rw [← hblk]
    have hbl : blk.length = 4 := by
      rw [hblk, List.length_take, List.length_drop]; omega
    have hbR : WrOK s.regs.rdx.toBitVec 32 := by
      rw [hdx]; exact hRB.sub _ _ (by omega)
    have hb : ∀ f, f < 4 → blk.getD f 0#64 = x.RW.getD (rbase x k + 4 * u + f) 0#64 := fun f hf => by
      rw [hblk]; exact getD_win hf
    xrun hk
    · xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, end_left hm⟩
    · xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
    have hsh : blk.getD 2 0#64 >>> 32 = 0#64 := by assumption
    have hn1 : (blk.getD 1 0#64).toNat < x.m.nn := by
      have h : (blk.getD 1 0#64).ult s.regs.r10.toBitVec = true := by assumption
      rw [h10] at h
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
    have hi4 : ((blk.getD 1 0#64) * 4#64).toNat = 4 * (blk.getD 1 0#64).toNat := PaLps.mul4_toNat (by omega)
    xrun hk
    · xend; simp only [← SepProp.sepConj_assoc] at hm
      exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_left hm⟩
    have hs3 : ∀ v, (blk.set 1 v).getD 3 0#64 = blk.getD 3 0#64 := fun v => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set]; simp
    rw [hs3]
    have hn2 : (blk.getD 3 0#64).toNat < x.m.ne := by
      have h : ((blk.set 1 (BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 1 0#64 * 4#64) / 4)
        0#32))).getD 3 0#64).ult s.regs.r8.toBitVec = true := by assumption
      rw [hs3, hr8] at h
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
    have hi5 : ((blk.getD 3 0#64) * 4#64).toNat = 4 * (blk.getD 3 0#64).toNat := PaLps.mul4_toNat (by omega)
    xrun hk
    xcut (.ru k (u + 1))
    · refine ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hargs, hacc, hstk, hal⟩, hkl, hul,
        Done.sru hD hkl hul (by rw [← hb 1 (by omega)]; exact hn1) (by rw [← hb 3 (by omega)]; exact hn2)
          (by rw [← hb 2 (by omega)]; exact shr32_lt hsh), hbx, hbp, ?_, ?_, h10, h11, hr8, hr9⟩
      · rw [hdx]; exact add_ofNat8 _ _ _ _ (by omega)
      · rw [hsi, dec_ofNat (by omega) (by omega)]; congr 1
    · have hv1 : BitVec.setWidth 64 (x.m.nm.cells.getD (BitVec.toNat (blk.getD 1 0#64 * 4#64) / 4) 0#32) =
          rsN x (x.RW.getD (rbase x k + 4 * u + 1) 0#64) := by
        rw [hi4, show 4 * (blk.getD 1 0#64).toNat / 4 = (blk.getD 1 0#64).toNat by omega, hb 1 (by omega)]
        rfl
      have hv2 : BitVec.setWidth 64 (x.m.ex.cells.getD (BitVec.toNat (blk.getD 3 0#64 * 4#64) / 4) 0#32) =
          rsE x (x.RW.getD (rbase x k + 4 * u + 3) 0#64) := by
        rw [hi5, show 4 * (blk.getD 3 0#64).toNat / 4 = (blk.getD 3 0#64).toNat by omega, hb 3 (by omega)]
        rfl
      rw [hv1, hv2, hblk] at hm
      simp only [LoopMem, Cells, IdCells]
      rw [← h14, ← h12, ← h11, ← hr9, rws_mem hLay hkl hul hlenR, ← hdx]
      xsep hm
    · omega

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pa_ind_res := by rfl

/-- **`pa_ind_res`, the code blocks.** Placed anywhere, with `pa_rlist` meeting its contract. -/
theorem pa_ind_res_meets_code {k : Nat} (hk : XInfixAt code k)
    (hrl : PaRlist.rlC.Meets 0 (Kraken.Labels.label! "pa_rlist")) :
    iresC.Meets 32 (Kraken.Labels.label! "pa_ind_res") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hW := rlW_meets hrl
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .ty j => r_ty hk hW x R ra t j
      | .ct j => r_ct hk x R ra t j
      | .ctb j => r_ctb hk x R ra t j
      | .ctn j => r_ctn hk x R ra t j
      | .rc j => r_rc hk hW x R ra t j
      | .ru j u => r_ru hk x R ra t j u)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hal, hargs, hacc, hstk⟩ hmem

/-- **`pa_ind_res`, the pinned text.** The code the reader reads from the pinned text of `pa_ind_res`, placed anywhere in any host program, meets `iresC`, when `pa_rlist` meets `rlC`. -/
theorem pa_ind_res_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_ind_res k)
    (hrl : PaRlist.rlC.Meets 0 (Kraken.Labels.label! "pa_rlist")) :
    iresC.Meets 32 (Kraken.Labels.label! "pa_ind_res") :=
  pa_ind_res_meets_code (code_eq_text ▸ hk) hrl

end ConLecheX86.Prove.F1.PaIndRes
