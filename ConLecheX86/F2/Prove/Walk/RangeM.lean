import ConLecheX86.F2.Prove.Walk.GoC
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Range
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.Range

/-- The ghost values of a call. -/
structure Args (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  As : Array Expr
  vs : List (BitVec 32)
  E : Expr
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64
  /-- `S_IR_TOP` and `S_IR_K` before the call (overwritten). -/
  top0 : BitVec 64
  k0 : BitVec 64
  c0 : BitVec 64

/-- The argument handles. -/
def Args.args {V : Tables2} (x : Args V) : Array Handle := (x.vs.map (fun v => v.toNat)).toArray

theorem Args.size_args {V : Tables2} (x : Args V) : x.args.size = x.vs.length := by
  simp [Args.args]

def Cells {V : Tables2} (s14 top : BitVec 64) (x : Args V) (tp kk : BitVec 64) (gen : BitVec 32)
    (ws : List (BitVec 64)) (c : BitVec 64) : SepProp :=
  (((s14 + 56#64) ↦₆₄ x.lim) ∗ ((s14 + 448#64) ↦₆₄ tp) ∗ ((s14 + 456#64) ↦₆₄ kk) ∗
    ((s14 + 532#64) ↦₃₂ gen) ∗ ((s14 + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ws) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs) ∗
  ((s14 + 3840#64) ↦₆₄ c)

variable [XHost]

/-- **The contract of `inst_rev_range_m`**, the makers' reservation `dm`, the reservation `dd`. -/
def rangeC (V : Tables2) (dm dd : Nat) : Contract (Args V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x x.top0 x.k0 x.gen x.ws x.c0
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ArgsDec x.st x.args x.As ∧
    t.regs.rdx.toBitVec.toNat = x.vs.length ∧ 4 * x.vs.length ≤ t.regs.rsi.toBitVec.toNat ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
    4816 + dm ≤ x.lim.toNat ∧ 32 ≤ dd ∧ 32 ≤ t.regs.rsp.toBitVec.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096 → t.regs.rsp.toBitVec.toNat + 4816 + dm ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ tp : BitVec 64, ∃∗ kk : BitVec 64,
    ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64,
    ⌜instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
        some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x tp kk gen' ws' c')
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧
    RdOK (t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length)

/-! ## The model's top level -/

omit [XHost] in
theorem range_zero {st : Store} {e : Handle} {args : Array Handle} {n d : Nat} (h : n = 0) :
    instRevRangeWF2 memoNever st e args 0 n d = some (e, st) := by
  subst h; simp [instRevRangeWF2]

omit [XHost] in
theorem range_cut {st : Store} {e : Handle} {args : Array Handle} {n d : Nat} (hc : lbrCut st e d = true) :
    instRevRangeWF2 memoNever st e args 0 n d = some (e, st) := by
  simp only [instRevRangeWF2, hc, if_true]; split <;> rfl

omit [XHost] in
theorem range_go {st st' : Store} {e r : Handle} {args : Array Handle} {n d : Nat} (hn : args.size = n)
    (h0 : n ≠ 0) (hc : lbrCut st e d = false) (hd : d < satLbr)
    (h : instRevGoF2 memoNever args n n e d { st := st } = some (r, { st := st' })) :
    instRevRangeWF2 memoNever st e args 0 n d = some (r, st') := by
  simp only [instRevRangeWF2, hn, Nat.min_self, Nat.sub_zero, h0, if_false, hc, Bool.false_eq_true, hd, if_true, h]

omit [XHost] in
/-- The cutoff at the cursor `d` (any `d`), read from the header unit's range field. -/
theorem lbrCut_fld {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle} {E : Expr}
    (hd : st.decodeE c = some E) (d : Nat) :
    lbrCut st c d = (decide ((img.us.getD c 0#32).toNat / 2 ^ 16 % 2 ^ 16 < satLbr) &&
      decide ((img.us.getD c 0#32).toNat / 2 ^ 16 % 2 ^ 16 ≤ d)) := by
  rw [lbrCut, ← hdr_lbr hok hd]; rfl

/-! ## Opening a callee's post; ends -/

omit [XHost] in
theorem sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem wpS_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := sat_openE hm; h a m hm'

omit [XHost] in
theorem sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem wpS_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure hm; h hφ m hm'

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- The callee's stack at a call 16 bytes below the entry. -/
theorem StackAt.call16 {d : Nat} {r : BitVec 64} (h : StackAt (d + 16) r) (hd : d + 16 < 2 ^ 64) :
    StackAt d (r - 16#64) := by
  have e : r - 16#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 16) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

omit [XHost] in
/-- The entry's grant `dd` below `r`: the word of the pushed `rbp`, the callee's return
slot, the callee's grant `dd - 16`. -/
theorem grant3 (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hdd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - 8#64) 8 ∗
        memRegion (r - 8#64 - 8#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)) := by
  rw [region_top_split (n := 8) (by lia) hdd]
  rw [region_top_split (r := r - BitVec.ofNat 64 8) (d := dd - 8) (n := 8) (by lia) (by lia)]
  rw [show dd - 8 - 8 = dd - 16 by lia]

omit [XHost] in
/-- The same grant seen from the call's stack pointer `r` (`r + 8` = the entry's). -/
theorem grant3' (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hdd : dd < 2 ^ 64) :
    memRegion (r + 8#64 - BitVec.ofNat 64 dd) dd =
      memRegion r 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)) := by
  have h := grant3 (r + 8#64) h16 hdd
  rw [BitVec.add_sub_cancel] at h
  exact h

/-! ## Outcomes -/

theorem rng_exh {V : Tables2} {dm dd : Nat} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    (rangeC V dm dd).Outcome dd x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨rfl, h14, h15, hdf, hkept⟩, hm⟩

theorem rng_ret {V : Tables2} {dm dd : Nat} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tp kk : BitVec 64) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (c' : BitVec 64) (hd : dd < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x tp kk gen' ws' c') ∗ R)) :
    (rangeC V dm dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right tp (Entails.sepExists_right kk (Entails.sepExists_right gen'
      (Entails.sepExists_right ws' (Entails.sepExists_right c' (SepProp.pure_intro hres))))))))

/-! ## The cut table -/

/-- The entry's facts, at every cut. -/
def Facts (V : Tables2) (dm dd : Nat) (x : Args V) (t : MachineData) : Prop :=
  t.df = false ∧ (rangeC V dm dd).args x t ∧ (rangeC V dm dd).acc x t ∧ StackOK dd t ∧
    RdOK t.regs.rsp.toBitVec 8 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dd < 2 ^ 64

/-- Past the entry: `k ≠ 0` and `e` not cut at `d`. -/
def Live {V : Tables2} (x : Args V) (t : MachineData) : Prop :=
  x.vs.length ≠ 0 ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat = false

def CallMem {V : Tables2} (dd : Nat) (x : Args V) (R : SepProp) (ra : Int64) (t s : MachineData) (gen : BitVec 32)
    (ws : List (BitVec 64)) (c : BitVec 64) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) ∗
    ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
      Cells s.regs.r14.toBitVec t.regs.rsi.toBitVec x t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen ws c) ∗
      R)

def AtCall (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rcx ∧
    s.regs.rbx = t.regs.rbx ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- A goal printer (development only). -/
syntax "xshow" : tactic
macro_rules
  | `(tactic| xshow) => `(tactic| all_goals (run_tac do
      let g ← Lean.Elab.Tactic.getMainGoal
      g.withContext do
        let mut hs : Lean.MessageData := m!""
        for d in (← Lean.getLCtx) do
          if d.userName.hasMacroScopes && !d.isImplementationDetail then
            hs := hs ++ m!"\n  {d.userName} : {d.type}"
        Lean.logInfo m!"--- HYPS {hs}\n--- GOAL {← g.getType}"))

omit [XHost] in
/-- The range field as `movzwl 2(%r15,%rdi,4), %r8d` leaves it. -/
theorem fld_r8 (w : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 16)))).toNat = w.toNat / 2 ^ 16 % 2 ^ 16 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia

omit [XHost] in
theorem zext_rdi {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; lia

omit [XHost] in
theorem cut_false {a d : Nat} (h : ¬ a < 65535 ∨ d < a) : (decide (a < satLbr) && decide (a ≤ d)) = false := by
  unfold satLbr; rcases h with h | h <;> simp <;> lia

omit [XHost] in
theorem cut_true {a d : Nat} (h1 : a < 65535) (h2 : a ≤ d) : (decide (a < satLbr) && decide (a ≤ d)) = true := by
  unfold satLbr; simp; lia

omit [XHost] in
theorem ult_eq {a b : BitVec 64} {v : Bool} (h : a.ult b = v) : decide (a.toNat < b.toNat) = v := h

/-! ## The calls: helpers -/

omit [XHost] in
theorem Kept.trans' {t c s : MachineData} (h1 : Kept t c) (h2 : Kept c s) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- The callee's stack at a call from `t.rsp - 8`. -/
theorem stk_call {dd d : Nat} {t : MachineData} (h : StackOK dd t) (h16 : 16 ≤ dd) (hdd : dd < 2 ^ 64)
    (hd : d ≤ dd - 16) : StackAt d (t.regs.rsp.toBitVec - 8#64 - 8) := by
  have e : t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]
  have h' := StackAt.call16 (d := dd - 16) (by rw [Nat.sub_add_cancel h16]; exact h) (by lia)
  exact StackAt.mono h' hd (by lia)

omit [XHost] in
theorem sub8_8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub8_8' (r : BitVec 64) : r - 8#64 - 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The callee's stack at a call 24 bytes below the entry (`pushq %rbp; pushq %r13; subq $8, %rsp; callq`). -/
theorem stk_call32 {dd d : Nat} {t : MachineData} (h : StackOK dd t) (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64)
    (hd : d ≤ dd - 32) : StackAt d (t.regs.rsp.toBitVec - 24#64 - 8) := by
  have e : t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 16#64 - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]
  have h1 := StackAt.call16 (d := dd - 16) (by rw [Nat.sub_add_cancel (by lia : 16 ≤ dd)]; exact h) (by lia)
  have h2 := StackAt.call16 (d := dd - 32) (by rw [show dd - 32 + 16 = dd - 16 by lia]; exact h1) (by lia)
  exact StackAt.mono h2 hd (by lia)

omit [XHost] in
/-- The entry's grant `dd` seen from a call's stack pointer `r` 24 below the entry's: the words of the pushed `rbp`
and `r13`, the pad word, the callee's return slot, the callee's grant `dd - 32`. -/
theorem grant5' (r : BitVec 64) {dd : Nat} (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64) :
    memRegion (r + 24#64 - BitVec.ofNat 64 dd) dd =
      memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion r 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32)))) := by
  rw [grant3 _ (by lia) hdd, grant3 (r + 24#64 - 8#64 - 8#64) (dd := dd - 16) (by lia) (by lia),
    show dd - 16 - 16 = dd - 32 by lia]
  have e1 : r + 24#64 - 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 16#64 - 8#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 8#64 - 8#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]

omit [XHost] in
theorem sub16_8 (r : BitVec 64) : r - 16#64 - 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub16_8' (r : BitVec 64) : r - 16#64 - 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub24_8 (r : BitVec 64) : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub24_8' (r : BitVec 64) : r - 24#64 - 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub24_add24 (r : BitVec 64) : r - 24#64 + 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub24_add16 (r : BitVec 64) : r - 24#64 + 16#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub24_add8 (r : BitVec 64) : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem rdx_eq {r : BitVec 64} {n : Nat} (h : r.toNat = n) : r = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := r.isLt; lia)]

omit [XHost] in
/-- `X86WP.Heap`'s 32-bit cell lists are this file's (the same definition in two namespaces). -/
theorem words32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    simp only [X86WP.Heap.pointsToWords32, ConLecheX86.Prove.Store.pointsToWords32, ih]

end ConLecheX86.F2.Prove.Walk.Range
