import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.Walk.WkFull
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.OwnWay
import ConLecheX86.F2.Prove.F11.DepthC
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.WalkFuelCode
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells numW nKey nRes oWn wnWords wnSlots Place IsPlace keyP keyP_of keyP_node wpS_nload)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says KeyOf putK KLookRuns wpS_ask0 wpS_putK wpS_lookK)

namespace ConLecheX86.F2.Prove.F11.DepthGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.DepthGo

open ConLecheX86.F2.Prove.F11.WalkFuelCode
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW)

variable [XHost]

/-- The node shapes the walk memoises (tags 5, 6, 7, 8, 11). -/
def IsComp : NodeE → Prop
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True
  | _ => False

omit [XHost] in
/-- a child handle read as a unit and widened (`movl d(%r15,%rdi,4), %edi`). -/
theorem sw_ofNat {y : Nat} (hy : y < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 y) = BitVec.ofNat 64 y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem setWidth8_eq {m : Nat} (w : BitVec m) : BitVec.setWidth 8 w = BitVec.ofNat 8 (w.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

omit [XHost] in
/-- The five tag tests failed: a leaf, depth 1. -/
theorem leaf_depth {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) {m : Nat} {w : BitVec m}
    (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (h5 : (BitVec.setWidth 8 w == 5#8) = false) (h6 : (BitVec.setWidth 8 w == 6#8) = false)
    (h7 : (BitVec.setWidth 8 w == 7#8) = false) (h8 : (BitVec.setWidth 8 w == 8#8) = false)
    (h11 : (BitVec.setWidth 8 w == 11#8) = false) : depthP st h = 1 := by
  rw [setWidth8_eq, ht] at h5 h6 h7 h8 h11
  rw [depthP, hv]
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
/-- A tag test succeeded: a memoised shape. -/
theorem comp_of_tag {v : NodeE} {m : Nat} {w : BitVec m} (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    {c : BitVec 8} (hc : c = 5#8 ∨ c = 6#8 ∨ c = 7#8 ∨ c = 8#8 ∨ c = 11#8) (he : BitVec.setWidth 8 w = c) :
    IsComp v := by
  rw [setWidth8_eq, ht] at he
  subst he
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp] <;> rcases hc with h | h | h | h | h <;>
    simp_all

omit [XHost] in
/-- The top 32 bytes of the stack area below `r`, as four cells, and the area below them. -/
theorem area_top4 (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)))) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = ((r - 32#64).toNat - lo.toNat) + 8 + 8 + 8 + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega),
    memRegion_split lo _ 8 (by omega)]
  have a1 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat) = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a2 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8) = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a3 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8 + 8) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a4 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8 + 8 + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [a1, a2, a3, a4]
  simp only [sepConj_assoc]
  rw [sepConj_comm (memRegion lo ((r - 32#64).toNat - lo.toNat))]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 32#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 16#64) 8),
    sepConj_left_comm (memRegion (r - 32#64) 8) (memRegion (r - 16#64) 8),
    sepConj_left_comm (memRegion (r - 32#64) 8) (memRegion (r - 24#64) 8)]

omit [XHost] in
/-- The shapes of the miss's default arm (neither `let` nor `proj`). -/
theorem other_shape {v : NodeE} (hc : IsComp v) {m : Nat} {w : BitVec m}
    (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (h8 : (BitVec.setWidth 8 w == 8#8) = false) (h11 : (BitVec.setWidth 8 w == 11#8) = false) :
    ∃ f a, v = .app f a ∨ v = .lam f a ∨ v = .forallE f a := by
  rw [setWidth8_eq, ht] at h8 h11
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp]

omit [XHost] in
theorem let_shape {v : NodeE} (hc : IsComp v) {m : Nat} {w : BitVec m}
    (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v)) (h8 : BitVec.setWidth 8 w = 8#8) :
    ∃ tt vv bb, v = .letE tt vv bb := by
  rw [setWidth8_eq, ht] at h8
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp]

omit [XHost] in
theorem proj_shape {v : NodeE} (hc : IsComp v) {m : Nat} {w : BitVec m}
    (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v)) (h11 : BitVec.setWidth 8 w = 11#8) :
    ∃ sn i e, v = .proj sn i e := by
  rw [setWidth8_eq, ht] at h11
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp]

omit [XHost] in
theorem kid_lt {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) {c : Handle}
    (hc : c ∈ (Node.e v).kids) : c < h :=
  hwf.kids_lt (node_of_viewE hv) c hc

omit [XHost] in
theorem depthP_two {st : Store} {h f a : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hk : v = .app f a ∨ v = .lam f a ∨ v = .forallE f a) (hf : f < h) (ha : a < h) :
    depthP st h = max (depthP st f) (depthP st a) + 1 := by
  rw [depthP, hv]; rcases hk with rfl | rfl | rfl <;> simp [hf, ha]

omit [XHost] in
theorem depthP_let {st : Store} {h t w b : Handle} (hv : st.viewE? h = some (.letE t w b)) (ht : t < h) (hw : w < h)
    (hb : b < h) : depthP st h = max (max (depthP st t) (depthP st w)) (depthP st b) + 1 := by
  rw [depthP, hv]; simp [ht, hw, hb]

omit [XHost] in
theorem depthP_proj {st : Store} {h sn e : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) :
    depthP st h = depthP st e + 1 := by
  rw [depthP, hv]; simp [he]

omit [XHost] in
theorem area_top (lo r : BitVec 64) (n : Nat) (h : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - BitVec.ofNat 64 n) n ∗ memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) := by
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : lo + BitVec.ofNat 64 (r.toNat - n - lo.toNat) = r - BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [e1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e1, show r.toNat - lo.toNat = (r.toNat - n - lo.toNat) + n by omega, memRegion_split lo _ n (by omega), e2, sepConj_comm]

omit [XHost] in
/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

abbrev keyA (x : KWalk) (t : MachineData) : BitVec 64 := keyP t.regs.rdi.toBitVec.toNat 0 x.c.num

omit [XHost] in
theorem depthQ_get {st : Store} {N e : Nat} {r : BitVec 32} (he : e < 2 ^ 32) (h : DepthQ st N (keyP e 0 N) r) : r.toNat = depthP st e :=
  h e 0 rfl he (Nat.zero_le _) rfl

omit [XHost] in
theorem depthQ_mk {st : Store} {N e : Nat} {r : BitVec 32} (he : e < 2 ^ 32) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (h : r.toNat = depthP st e) : DepthQ st N (keyP e 0 N) r :=
  Says.mkP he (by decide) hN1 hN (fun _ => h)

omit [XHost] in
theorem key_node {r : BitVec 64} {N : Nat} (h : r.toNat < 2 ^ 32) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (keyP r.toNat 0 N)) = r := by
  rw [keyP_node h (by decide) hN1 hN, sw_ofNat h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [XHost] in
theorem kid_ok {x : KWalk} {c : NumSt} (hx : KWalkOK (DepthQ x.st x.c.num) x) (h : KAfter (DepthQ x.st x.c.num) x.c c) :
    KWalkOK (DepthQ x.st c.num) { x with c := c } := by
  rw [h.memo.num]; exact h.ok hx

omit [XHost] in
theorem kid_after {x : KWalk} {c c' : NumSt} (h : KAfter (DepthQ x.st x.c.num) x.c c) (h2 : KAfter (DepthQ x.st c.num) c c') : KAfter (DepthQ x.st x.c.num) x.c c' := by
  rw [h.memo.num] at h2; exact h.trans h2

/-! ## The cuts -/

def Visit (n : Nat) (x : KWalk) (t s : MachineData) (c : NumSt) (pl : Place) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (depthGoC n).args x t ∧ (depthGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧
    x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec = hdrAt x.ws t.regs.rdi.toBitVec.toNat ∧
    (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧
    s.regs.rdx.toBitVec = keyA x t ∧ s.regs.rcx.toBitVec = pl.off ∧ IsPlace pl ∧ KAfter (DepthQ x.st x.c.num) x.c c

def Inner (n : Nat) (x : KWalk) (t s : MachineData) (c : NumSt) (pl : Place) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (depthGoC n).args x t ∧ (depthGoC n).acc x t ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
    (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧ IsPlace pl ∧ KAfter (DepthQ x.st x.c.num) x.c c

def VisMem (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KWalkCells t.regs.r14.toBitVec x.lim c ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

def MissMem (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (pl : Place) : SepProp :=
  ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ pl.off) ∗
    ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyA x t) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KWalkCells t.regs.r14.toBitVec x.lim c ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)) ∗ R)

omit [XHost] in
/-- `MissMem` with the three pushed words and the return cell addressed from the stack pointer `r` of the miss. -/
theorem missMem_at {x : KWalk} {R : SepProp} {ra : Int64} {t : MachineData} {c : NumSt} {pl : Place}
    {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 24#64) :
    MissMem x R ra t c pl = ((r ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ pl.off) ∗
      ((r + 16#64) ↦₆₄ keyA x t) ∗ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KWalkCells t.regs.r14.toBitVec x.lim c ∗
        memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)) ∗ R)) := by
  have e1 : r + 8#64 = t.regs.rsp.toBitVec - 16#64 := by subst hr; bv_omega
  have e2 : r + 16#64 = t.regs.rsp.toBitVec - 8#64 := by subst hr; bv_omega
  have e3 : r + 24#64 = t.regs.rsp.toBitVec := by subst hr; bv_omega
  rw [e1, e2, e3, hr]; rfl

omit [XHost] in
/-- At the return: the three pushed words and the callee's return cell go back into the stack area. -/
theorem missMem_ret {x : KWalk} {R : SepProp} {ra : Int64} {t : MachineData} {c : NumSt} {pl : Place}
    {m : DataMem} (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ MissMem x R ra t c pl) : m ⊨ VisMem x R ra t c := by
  unfold VisMem
  rw [area_top4 _ _ hlo]
  unfold MissMem at h
  have h' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) h
  xsep h'

inductive Cut | entry | memo | over (pl : Place) | miss (c : NumSt) (pl : Place) | letb (c : NumSt) (pl : Place) | put (c : NumSt) (pl : Place)

def cuts (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_depth_go"
    | .memo => "ib_depth_go__memo"
    | .over _ => "ib_depth_go__over"
    | .miss _ _ => "ib_depth_go__miss"
    | .letb _ _ => "ib_depth_go__let_b"
    | .put _ _ => "ib_depth_go__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (depthGoC n).args x t ∧
        (depthGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .memo => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (depthGoC n).args x t ∧
        (depthGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rax.toBitVec = hdrAt x.ws t.regs.rdi.toBitVec.toNat ∧
        ∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v
    | .over pl => fun s => Visit n x t s x.c pl
    | .miss c pl => fun s => Visit n x t s c pl
    | .letb c pl => fun s => Inner n x t s c pl ∧ ∃ tt vv bb,
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE tt vv bb) ∧
        s.regs.r12.toBitVec.toNat = max (depthP x.st tt) (depthP x.st vv)
    | .put c pl => fun s => Inner n x t s c pl ∧
        s.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((depthGoC n).pre x t.noMem ∗ R))
    | .memo => fun _ => SepProp.Satisfies (VisMem x R ra t x.c)
    | .over _ => fun _ => SepProp.Satisfies (VisMem x R ra t x.c)
    | .miss c _ => fun _ => SepProp.Satisfies (VisMem x R ra t c)
    | .letb c pl => fun _ => SepProp.Satisfies (MissMem x R ra t c pl)
    | .put c pl => fun _ => SepProp.Satisfies (MissMem x R ra t c pl)
  meas
    | .entry => fun _ => 5
    | .memo => fun _ => 4
    | .over _ => fun _ => 3
    | .miss _ _ => fun _ => 2
    | .letb _ _ => fun _ => 1
    | .put _ _ => fun _ => 0

theorem cuts_pre_memo (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) :
    (cuts n x R ra t).pre .memo s = (s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
      Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
      (depthGoC n).args x t ∧ (depthGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧
      x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec = hdrAt x.ws t.regs.rdi.toBitVec.toNat ∧
      ∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) := rfl

theorem cuts_pre_over (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (pl : Place) :
    (cuts n x R ra t).pre (.over pl) s = Visit n x t s x.c pl := rfl

theorem cuts_pre_miss (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (pl : Place) :
    (cuts n x R ra t).pre (.miss c pl) s = Visit n x t s c pl := rfl

theorem cuts_pre_put (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (pl : Place) :
    (cuts n x R ra t).pre (.put c pl) s = (Inner n x t s c pl ∧ s.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat) := rfl

theorem cuts_pre_letb (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (pl : Place) :
    (cuts n x R ra t).pre (.letb c pl) s = (Inner n x t s c pl ∧ ∃ tt vv bb,
      x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE tt vv bb) ∧
      s.regs.r12.toBitVec.toNat = max (depthP x.st tt) (depthP x.st vv)) := rfl

theorem cuts_mem_memo (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (m : DataMem) :
    (cuts n x R ra t).mem .memo s m = SepProp.Satisfies (VisMem x R ra t x.c) m := rfl

theorem cuts_mem_over (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (pl : Place) (m : DataMem) :
    (cuts n x R ra t).mem (.over pl) s m = SepProp.Satisfies (VisMem x R ra t x.c) m := rfl

theorem cuts_mem_miss (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (pl : Place) (m : DataMem) :
    (cuts n x R ra t).mem (.miss c pl) s m = SepProp.Satisfies (VisMem x R ra t c) m := rfl

theorem cuts_mem_put (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (pl : Place) (m : DataMem) :
    (cuts n x R ra t).mem (.put c pl) s m = SepProp.Satisfies (MissMem x R ra t c pl) m := rfl

theorem cuts_mem_letb (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (pl : Place) (m : DataMem) :
    (cuts n x R ra t).mem (.letb c pl) s m = SepProp.Satisfies (MissMem x R ra t c pl) m := rfl

/-! ## The ends -/

theorem post_intro {n : Nat} {x : KWalk} {t st : MachineData} (c' : NumSt) (ha : KAfter (DepthQ x.st x.c.num) x.c c') :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KWalkCells t.regs.r14.toBitVec x.lim c' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ⊢ (depthGoC n).post x t st :=
  fun h hp => ⟨c', (pure_intro ha) h hp⟩

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

abbrev DepthOwn (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  Own (Kraken.Labels.label! "wk_own_full") (DepthQ x.st x.c.num) (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) x R ra t st

abbrev Fin (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW (depthGoC n) DepthOwn 0 x R ra t st

abbrev Met (n : Nat) : Prop := MeetsW (depthGoC n) DepthOwn 0 (Kraken.Labels.label! "ib_depth_go")

theorem own_kid {x : KWalk} {R F : SepProp} {ra ra' : Int64} {t u : MachineData} {m : DataMem} {st : MachineState} {c : NumSt} {a b d : BitVec 64}
    (hw : DepthOwn { x with c := c } F ra' (callEntry { u with dmem := m } ra') st) (hka : KAfter (DepthQ x.st x.c.num) x.c c) (h14 : u.regs.r14 = t.regs.r14) (h15 : u.regs.r15 = t.regs.r15)
    (hsp : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64) (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hF : F ⊢ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ a) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ b) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ d) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
    (hk : Kept t u) : DepthOwn x R ra t st := by
  have hr := t.regs.rsp.toBitVec.isLt
  refine Own.up0 (x := x) (ra := ra) hw (by rw [← hka.memo.num]) (by show (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec x.ws) = _; rw [h15]) rfl hka h14 h15 hk ?_ ?_
  · rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  · rw [hsp]
    exact entails_trans (sepConj_mono_right hF) (up3 hlo)

/-- A give-up of the walk: its end. -/
theorem go_end {n : Nat} {x : KWalk} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) : Fin n x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨h, hm⟩)

/-- **A return of `ib_depth_go`**: what the outcome asks, from the cells after the walk. -/
theorem go_ret {n : Nat} {x : KWalk} {R : SepProp} {ra : Int64} {t st : MachineData} (c' : NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (ha : KAfter (DepthQ x.st x.c.num) x.c c')
    (hres : st.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat)
    (hm : st.dmem ⊨ VisMem x R ra t c') : Fin n x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, Kept.intro, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (post_intro (n := n) (st := st) c' ha))) hm

/-! ## The regions -/

set_option maxHeartbeats 1000000 in
theorem r_memo {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) .memo := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hal, hargs, hacc, hrR, hgd, hrax, v, hv, hcomp⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  obtain ⟨hB, hS, ⟨hwT, hgeom, hwK⟩, hSA⟩ := id hacc
  obtain ⟨hmemo, hslack⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS hwT
  simp only [VisMem, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  xstep 1
  refine wpS_ask0 (S := s.regs.r14.toBitVec) (c := x.c) (e := t.regs.rdi.toBitVec.toNat) (F := ?F) rfl hmemo.ok hmemo.pos (by rw [hrdi]) h32
    (RdOK.of_wr (hS.sub 3640 4 (by decide))) hwT ?hF ?_
  case hF => xent
  intro j hj
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyP t.regs.rdi.toBitVec.toNat 0 x.c.num := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : BitVec 64, Y = (Place.own j).off := ⟨_, rfl⟩
  rw [← hK, ← hY]
  xstep 1
  ·
    xcutm (Cut.miss x.c (.own j))
    · rw [cuts_pre_miss]
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hargs, hacc, ?_, ?_, ?_, ⟨v, hv, hcomp⟩, ?_, ?_, hj, KAfter.refl hmemo⟩
      · xn hsp
      · xn hrdi
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hal
      · xn hrR
      · xn hgd
      · xn hrax
      · xnormt; exact hK
      · xn hY
    · rw [cuts_mem_miss]
      simp only [VisMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
    · show 2 < 4
      decide
  xstep 1
  ·
    xcutm (Cut.over (.own j))
    · rw [cuts_pre_over]
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hargs, hacc, ?_, ?_, ?_, ⟨v, hv, hcomp⟩, ?_, ?_, hj, KAfter.refl hmemo⟩
      · xn hsp
      · xn hrdi
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hal
      · xn hrR
      · xn hgd
      · xn hrax
      · xnormt; exact hK
      · xn hY
    · rw [cuts_mem_over]
      simp only [VisMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
    · show 3 < 4
      decide
  ·
    have hke : nKey x.c.wn j = K := by
      have h1 : (nKey x.c.wn j).ult K = false := by assumption
      have h2 : K.ult (nKey x.c.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    refine wpS_nload (c := x.c) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmemo.ok.len hj hY hwT ?hF ?_
    case hF => xent
    have hh : (nRes x.c.wn j).toNat = depthP x.st t.regs.rdi.toBitVec.toNat := depthQ_get h32 (hmemo.hit hj (hke.trans hK))
    obtain ⟨W, hW⟩ : ∃ W : BitVec 32, W = nRes x.c.wn j := ⟨_, rfl⟩
    rw [← hW] at hh ⊢
    xrun hk
    xend
    refine go_ret x.c ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (KAfter.refl hmemo) ?_ ?_
    · xnormt; rw [hsp]
    · xn hdf
    · xn hbx
    · xn hbp
    · xn h12
    · xn h13
    · xn h14
    · xn h15
    · xnormt
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := W.isLt; omega), hh]
    · simp only [VisMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_over {k : Nat} (hk : XInfixAt code k) (look : KLookRuns) (n : Nat)
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (pl : Place) :
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) (.over pl) := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hal, hargs, hacc, hrR, hgd, hrax, ⟨v, hv, hcomp⟩, hrdx, hrcx, hpl, -⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  obtain ⟨hB, hS, ⟨hwT, hgeom, hwK⟩, hSA⟩ := id hacc
  obtain ⟨hmemo, hslack⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS hwK
  rw [← h15] at hB
  rw [← hsp] at hSA
  obtain ⟨hs1, hs2⟩ := viewE_span hwf2 har hv
  have hw3 := words_e_ge v
  have hs2' : t.regs.rdi.toBitVec.toNat + (Node.e v).words ≤ x.ws.length :=
    Nat.le_trans (Nat.add_le_add_left (Node.words_le_units _) _) hs2
  have hix : t.regs.rdi.toBitVec.toNat < x.ws.length := by omega
  have hr8 : (s.regs.rsp.toBitVec - BitVec.ofNat 64 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [VisMem, KWalkCells]
  rw [← h14, ← h15, ← hsp, area_top x.lo s.regs.rsp.toBitVec 24 (by omega)]
  xstep 1
  refine wpS_lookK (Q := DepthQ x.st x.c.num) (N := x.c.num) (k := keyA x t) (c := x.c) (i := pl) (F := ?F) look hmemo
    (keyP_of h32 (by decide) hmemo.pos hmemo.lt).1 hrdx hpl hrcx hS hwK hdf
    ((hSA.below (n := 8) (by omega)).guard (by rw [hr8]; omega)) ?hP ?_
  case hP => xent
  intro j hj s' w hm' hmark hsp' hsv' hdf' hrdi' hrdx' hor hmem'
  obtain ⟨gbx, gbp, g12, g13, g14, g15⟩ := id hsv'
  have hK : KAfter (DepthQ x.st x.c.num) x.c { x.c with wk := w } := ⟨hm', rfl, hmark⟩
  have hix' : s'.regs.rdi.toBitVec.toNat < x.ws.length := by rw [hrdi', hrdi]; exact hix
  rw [← hsp'] at hrR
  rw [← g15] at hB
  rw [← g14] at hS
  obtain ⟨Zv, eZv, -⟩ := ConLecheX86.F2.Prove.Walk.Wn.numCells_ents s'.regs.r14.toBitVec { x.c with wk := w }
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj hmem' ?_
  rw [← g14, ← g15, ← hsp', eZv]
  xrun hk
  rotate_left
  ·
    refine own_exit (x := x) (R := R) (ra := ra) (c := { x.c with wk := w }) (fun st h => Or.inl (Or.inr h)) (g14.trans h14) (g15.trans h15) hdf' Kept.intro hK ?_
    simp only [KWalkCells]
    rw [← h14, ← h15, ← hsp, ← hsp', ← g14, ← g15, eZv, hsp', area_top x.lo s.regs.rsp.toBitVec 24 (by omega)]
    xent
  ·
    rename_i h0 _
    obtain ⟨r, hr, hr0, -⟩ | ⟨h1, i, hi, hci⟩ := hor
    · exfalso
      rw [hr] at h0
      exact hr0 (by simpa using h0)
    xcutm (Cut.miss { x.c with wk := w } i)
    · rw [cuts_pre_miss]
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hargs, hacc, ?_, ?_, ?_, ⟨v, hv, hcomp⟩, ?_, ?_, hi, hK⟩
      · xn (hsp'.trans hsp)
      · xn (hrdi'.trans hrdi)
      · xn (gbx.trans hbx)
      · xn (gbp.trans hbp)
      · xn (g12.trans h12)
      · xn (g13.trans h13)
      · xn (g14.trans h14)
      · xn (g15.trans h15)
      · xn hdf'
      · xnormt; rw [hsp']; exact hal
      · xn hrR
      · xnormt; rw [hsp']; exact hgd
      · xnormt; rw [hrdi', hrdi]; try rfl
      · xnormt; rw [hrdx']; exact hrdx
      · xn hci
    · rw [cuts_mem_miss]
      simp only [VisMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, ← g14, ← g15, ← hsp', area_top x.lo s'.regs.rsp.toBitVec 24 (by rw [hsp']; omega), eZv]
      xsep hm
    · show 2 < 3
      decide
  ·
    rename_i h0
    obtain ⟨r, hr, hr0, hq⟩ : ∃ r : BitVec 32, s'.regs.rax.toBitVec = r.setWidth 64 ∧ r ≠ 0#32 ∧ DepthQ x.st x.c.num (keyA x t) r := by
      obtain h | ⟨h1, -⟩ := hor
      · exact h
      · rw [h1] at h0
        simp at h0
    xend
    refine go_ret { x.c with wk := w } ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hK ?_ ?_
    · xnormt; rw [hsp', hsp]
    · xn hdf'
    · xn (gbx.trans hbx)
    · xn (gbp.trans hbp)
    · xn (g12.trans h12)
    · xn (g13.trans h13)
    · xn (g14.trans h14)
    · xn (g15.trans h15)
    · xnormt
      rw [hr, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
      exact depthQ_get h32 hq
    · simp only [VisMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, ← g14, ← g15, ← hsp', area_top x.lo s'.regs.rsp.toBitVec 24 (by rw [hsp']; omega), eZv]
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_put {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (pl : Place) :
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) (.put c pl) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hal, hargs, hacc, hlim, -, hpl, hka⟩, hres⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  have hwf : x.st.WF := hwf2.toWF
  obtain ⟨hB, hS, ⟨hwT, hgeom, hwK⟩, hSA⟩ := id hacc
  obtain ⟨hmemo, hslack⟩ := id hwk
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hWs : WrOK s.regs.rsp.toBitVec 32 := hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hRs : RdOK s.regs.rsp.toBitVec 32 := RdOK.of_wr hWs
  rw [← h14] at hwT hwK
  have hd := depthP_le hwf hve
  have hko : KeyOf x.c.num (keyA x t) := keyP_of h32 (by decide) hmemo.pos hmemo.lt
  have hp : DepthQ x.st x.c.num (keyA x t) (BitVec.setWidth 32 s.regs.rax.toBitVec) :=
    depthQ_mk h32 hmemo.pos hmemo.lt (by rw [BitVec.toNat_setWidth, hres, Nat.mod_eq_of_lt (by omega)])
  have hka' := KAfter.put hka hpl hko hp
  rw [missMem_at hsp]
  simp only [KWalkCells]
  rw [← h14]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyA x t := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : BitVec 64, Y = pl.off := ⟨_, rfl⟩
  rw [← hK] at hka' ⊢
  rw [← hY]
  xstep 4
  refine wpS_putK (S := s.regs.r14.toBitVec) (c := c) (i := pl) (F := ?F) rfl hka.memo.ok hpl hY hwT hwK ?hF ?_
  case hF => xent
  xrun hk
  xend
  have hm2 : m ⊨ MissMem x R ra t (putK c pl K (BitVec.setWidth 32 s.regs.rax.toBitVec)) pl := by
    rw [missMem_at hsp, ← hK, ← hY]
    simp only [KWalkCells]
    rw [← h14]
    xsep hm
  refine go_ret _ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hka' ?_ (missMem_ret hlo32 hm2)
  · xnormt; rw [hsp]; bv_omega
  · xn hdf
  · xn hbx
  · xn hbp
  · xnormt; try rfl
  · xn h13
  · xn h14
  · xn h15
  · xn hres

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : Met n)
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (pl : Place) :
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) (.miss c pl) := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hal, hargs, hacc, hrR, hgd, hrax, ⟨v, hv, hcomp⟩, hrdx, hrcx, hpl, hka⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  have hwf : x.st.WF := hwf2.toWF
  obtain ⟨hB, hS, hNA, hSA⟩ := id hacc
  have hslack := hwk.2
  have hok := kid_ok hwk hka
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS hNA
  rw [← h15] at hB
  rw [← hsp] at hSA
  have hKn : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) = s.regs.rdi.toBitVec := by
    rw [hrdx, hrdi]; exact key_node h32 hwk.1.pos hwk.1.lt
  rw [← hrdi] at hn h32 hve hv hrax
  have hlen := har.len
  obtain ⟨hs1, hs2⟩ := viewE_span hwf2 har hv
  have hw3 := words_e_ge v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).words ≤ x.ws.length :=
    Nat.le_trans (Nat.add_le_add_left (Node.words_le_units _) _) hs2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by omega
  have htag := viewE_tag har hv
  simp only [VisMem, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
  rw [area_top4 x.lo s.regs.rsp.toBitVec hlo32]
  have hWst : WrOK x.lo (s.regs.rsp.toBitVec.toNat + 8 - x.lo.toNat) := hSA.2.2
  have hsp32' : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
  have h32n : (s.regs.rsp.toBitVec - 32#64).toNat = s.regs.rsp.toBitVec.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  xrun hk
  rotate_left 2
  ·
    rename_i h8 h11
    rw [hrax] at h11
    obtain ⟨sn, i, e, rfl⟩ := proj_shape hcomp htag h11
    have hfd : u64At x.ws (s.regs.rdi.toBitVec.toNat + 2) = pack sn e := (viewE_fields har hv).1
    obtain ⟨hes, he3⟩ := echildP hwf hv
    have he3' : (e : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := he3
    have hsn : (sn : Nat) < s.regs.rdi.toBitVec.toNat := kid_lt hwf hv (by simp [Node.kids])
    simp only [Handle] at hsn he3'
    obtain ⟨-, hhi⟩ := ConLecheX86.Prove.Store.u64At_pack hfd (by omega) (by omega)
    have hu := ConLecheX86.Prove.Store.units_big (v := .proj sn i e) rfl
    have hix3 : s.regs.rdi.toBitVec.toNat + 3 < x.ws.length := by
      have hw := words_e_ge (.proj sn i e); rw [hu] at hs2
      exact Nat.lt_of_lt_of_le (by omega) hs2
    xrun hk
    rw [show (0#32 : BitVec 32) = 0 from rfl, hhi, sw_ofNat (by omega)]
    have heN : (BitVec.ofNat 64 e).toNat = e := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine wpS_callO ?htgt ih (x := ({ x with c := c } : KWalk)) (F := ?F) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
    case htgt => xtgt
    case hmem =>
      simp only [depthGoC, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      xnormt
      bv_omega
    case hdf => xn hdf
    case hargs =>
      simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hwf2, har, ?_, ?_, ?_, hok⟩
      · rw [heN]; omega
      · rw [heN]; omega
      · rw [heN]; exact hes
    case hacc =>
      simp only [depthGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32']
      exact ⟨hB, hS, hNA, hSA.below (by omega)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp32']
      exact (hSA.below (n := 32) (by omega)).guard (by rw [h32n]; omega)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
      exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hway =>
      intro m' ra' st hw
      exact Runs.done (Or.inl (Or.inr (own_kid (a := s.regs.r12.toBitVec) (b := s.regs.rcx.toBitVec) (d := s.regs.rdx.toBitVec) hw hka (by xn h14) (by xn h15) (by xnormt; rw [hsp])
        (by rw [← hsp]; exact hlo32) (by rw [← hsp]; xent) Kept.intro)))
    case hret =>
      intro s'' hres
      refine wpS_open1 (fun c1 hφ => ?_)
      simp only [KWalkCells, callEntry, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      have hres' : s''.regs.rax.toBitVec.toNat = depthP x.st e := by
        have h := hres
        simp only [depthGoC] at h
        xnorm_at h
        rw [heN] at h
        exact h
      xrun hk
      xcutm (Cut.put c1 pl)
      · rw [cuts_pre_put]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
          ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, hpl, kid_after hka hφ⟩, ?_⟩
        · xnormt; rw [hsp]
        · xn hbx
        · xn hbp
        · xn h13
        · xn h14
        · xn h15
        · xnormt; try rfl
        · xnormt
          have hes' : e < s.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) he3'
          rw [← hrdi, depthP_proj hv hes']
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
          have := depthP_le hwf hes
          omega
      · rw [cuts_mem_put]
        simp only [MissMem, KWalkCells]
        rw [← hsp, ← h12, ← h14, ← h15, ← hrcx, ← hrdx]
        xsep hm
      · show 0 < 2
        decide
  ·
    rename_i h8 h11
    rw [hrax] at h8 h11
    obtain ⟨f, a, hk2⟩ := other_shape hcomp htag h8 h11
    have hfv : x.ws.getD (s.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
        x.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := by
      have := viewE_fields har hv; rcases hk2 with rfl | rfl | rfl <;> exact this
    obtain ⟨hfs, has, hf3, ha3⟩ := echild2 hwf hv hk2
    have hf3' : (f : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := hf3
    have ha3' : (a : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := ha3
    simp only [Handle] at hf3' ha3'
    have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [show (0#32 : BitVec 32) = 0 from rfl, hfv.1, sw_ofNat (by omega)]
    refine wpS_callO ?htgt ih (x := ({ x with c := c } : KWalk)) (F := ?F) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
    case htgt => xtgt
    case hmem =>
      simp only [depthGoC, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      xnormt
      bv_omega
    case hdf => xn hdf
    case hargs =>
      simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hwf2, har, ?_, ?_, ?_, hok⟩
      · rw [hfN]; omega
      · rw [hfN]; omega
      · rw [hfN]; exact hfs
    case hacc =>
      simp only [depthGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32']
      exact ⟨hB, hS, hNA, hSA.below (by omega)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp32']
      exact (hSA.below (n := 32) (by omega)).guard (by rw [h32n]; omega)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
      exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hway =>
      intro m' ra' st hw
      exact Runs.done (Or.inl (Or.inr (own_kid (a := s.regs.r12.toBitVec) (b := s.regs.rcx.toBitVec) (d := s.regs.rdx.toBitVec) hw hka (by xn h14) (by xn h15) (by xnormt; rw [hsp])
        (by rw [← hsp]; exact hlo32) (by rw [← hsp]; xent) Kept.intro)))
    case hret =>
      intro s'' hres
      refine wpS_open1 (fun c1 hφ1 => ?_)
      simp only [KWalkCells, callEntry, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      have hres1 : s''.regs.rax.toBitVec.toNat = depthP x.st f := by
        have h := hres
        simp only [depthGoC] at h
        xnorm_at h
        rw [hfN] at h
        exact h
      xstep 2
      rw [hKn]
      xrun hk
      rw [show (0#32 : BitVec 32) = 0 from rfl, hfv.2, sw_ofNat (by omega)]
      refine wpS_callO ?htgt ih (x := ({ x with c := c1 } : KWalk)) (F := ?F2) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case htgt => xtgt
      case hmem =>
        simp only [depthGoC, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal =>
        xnormt
        bv_omega
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hwf2, har, ?_, ?_, ?_, kid_ok hwk (kid_after hka hφ1)⟩
        · rw [haN]; omega
        · rw [haN]; omega
        · rw [haN]; exact has
      case hacc =>
        simp only [depthGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp32']
        exact ⟨hB, hS, hNA, hSA.below (by omega)⟩
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp32']
        exact (hSA.below (n := 32) (by omega)).guard (by rw [h32n]; omega)
      case hend =>
        intro ra' a' s'' hends hm'
        have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
        exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (own_kid (a := s.regs.r12.toBitVec) (b := s.regs.rcx.toBitVec) (d := s.regs.rdx.toBitVec) hw (kid_after hka hφ1) (by xn h14) (by xn h15) (by xnormt; rw [hsp])
          (by rw [← hsp]; exact hlo32) (by rw [← hsp]; xent) Kept.intro)))
      case hret =>
        intro s3 hres3
        refine wpS_open1 (fun c2 hφ2 => ?_)
        simp only [KWalkCells, callEntry, Reg64s.get64, Reg64s.set64]
        rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
        have hres2 : s3.regs.rax.toBitVec.toNat = depthP x.st a := by
          have h := hres3
          simp only [depthGoC] at h
          xnorm_at h
          rw [haN] at h
          exact h
        xrun hk
        all_goals
          rename_i hc
          xcutm (Cut.put c2 pl)
          · rw [cuts_pre_put]
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
              ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, hpl, kid_after (kid_after hka hφ1) hφ2⟩, ?_⟩
            · xnormt; rw [hsp]
            · xn hbx
            · xn hbp
            · xn h13
            · xn h14
            · xn h15
            · xnormt; try rfl
            · xnormt
              have hfl : f < s.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3'
              have hal2 : a < s.regs.rdi.toBitVec.toNat :=
                Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ha3'
              rw [← hrdi, depthP_two hv hk2 hfl hal2]
              have e1 := depthP_le hwf hfs
              have e2 := depthP_le hwf has
              simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
                decide_eq_true_eq, decide_eq_false_iff_not] at hc ⊢
              rw [Nat.max_def]
              split <;> omega
          · rw [cuts_mem_put]
            simp only [MissMem, KWalkCells]
            rw [← hsp, ← h12, ← h14, ← h15, ← hrcx, ← hrdx]
            xsep hm
          · show 0 < 2
            decide
  ·
    rename_i h8
    rw [hrax] at h8
    obtain ⟨f, a, bb, rfl⟩ := let_shape hcomp htag h8
    have hfd : u64At x.ws (s.regs.rdi.toBitVec.toNat + 2) = pack f a := (viewE_fields har hv).1
    obtain ⟨hfs, has, hbs, hf3, ha3, hb3⟩ := echild3 hwf hv
    have hf3' : (f : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := hf3
    have ha3' : (a : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := ha3
    simp only [Handle] at hf3' ha3'
    have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hfv := ConLecheX86.Prove.Store.u64At_pack hfd (by omega) (by omega)
    have hu := ConLecheX86.Prove.Store.units_big (v := .letE f a bb) rfl
    have hix3 : s.regs.rdi.toBitVec.toNat + 3 < x.ws.length := by
      have hw := words_e_ge (.letE f a bb); rw [hu] at hs2
      exact Nat.lt_of_lt_of_le (by omega) hs2
    rw [show (0#32 : BitVec 32) = 0 from rfl, hfv.1, sw_ofNat (by omega)]
    refine wpS_callO ?htgt ih (x := ({ x with c := c } : KWalk)) (F := ?F) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
    case htgt => xtgt
    case hmem =>
      simp only [depthGoC, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      xnormt
      bv_omega
    case hdf => xn hdf
    case hargs =>
      simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hwf2, har, ?_, ?_, ?_, hok⟩
      · rw [hfN]; omega
      · rw [hfN]; omega
      · rw [hfN]; exact hfs
    case hacc =>
      simp only [depthGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32']
      exact ⟨hB, hS, hNA, hSA.below (by omega)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp32']
      exact (hSA.below (n := 32) (by omega)).guard (by rw [h32n]; omega)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
      exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hway =>
      intro m' ra' st hw
      exact Runs.done (Or.inl (Or.inr (own_kid (a := s.regs.r12.toBitVec) (b := s.regs.rcx.toBitVec) (d := s.regs.rdx.toBitVec) hw hka (by xn h14) (by xn h15) (by xnormt; rw [hsp])
        (by rw [← hsp]; exact hlo32) (by rw [← hsp]; xent) Kept.intro)))
    case hret =>
      intro s'' hres
      refine wpS_open1 (fun c1 hφ1 => ?_)
      simp only [KWalkCells, callEntry, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      have hres1 : s''.regs.rax.toBitVec.toNat = depthP x.st f := by
        have h := hres
        simp only [depthGoC] at h
        xnorm_at h
        rw [hfN] at h
        exact h
      xstep 2
      rw [hKn]
      xrun hk
      rw [show (0#32 : BitVec 32) = 0 from rfl, hfv.2, sw_ofNat (by omega)]
      refine wpS_callO ?htgt ih (x := ({ x with c := c1 } : KWalk)) (F := ?F2) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case htgt => xtgt
      case hmem =>
        simp only [depthGoC, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal =>
        xnormt
        bv_omega
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hwf2, har, ?_, ?_, ?_, kid_ok hwk (kid_after hka hφ1)⟩
        · rw [haN]; omega
        · rw [haN]; omega
        · rw [haN]; exact has
      case hacc =>
        simp only [depthGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp32']
        exact ⟨hB, hS, hNA, hSA.below (by omega)⟩
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp32']
        exact (hSA.below (n := 32) (by omega)).guard (by rw [h32n]; omega)
      case hend =>
        intro ra' a' s'' hends hm'
        have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
        exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
      case hway =>
        intro m' ra' st hw
        exact Runs.done (Or.inl (Or.inr (own_kid (a := s.regs.r12.toBitVec) (b := s.regs.rcx.toBitVec) (d := s.regs.rdx.toBitVec) hw (kid_after hka hφ1) (by xn h14) (by xn h15) (by xnormt; rw [hsp])
          (by rw [← hsp]; exact hlo32) (by rw [← hsp]; xent) Kept.intro)))
      case hret =>
        intro s3 hres3
        refine wpS_open1 (fun c2 hφ2 => ?_)
        simp only [KWalkCells, callEntry, Reg64s.get64, Reg64s.set64]
        rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
        have hres2 : s3.regs.rax.toBitVec.toNat = depthP x.st a := by
          have h := hres3
          simp only [depthGoC] at h
          xnorm_at h
          rw [haN] at h
          exact h
        xrun hk
        all_goals
          rename_i hc
          xcutm (Cut.letb c2 pl)
          · rw [cuts_pre_letb]
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
              ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, hpl, kid_after (kid_after hka hφ1) hφ2⟩, f, a, bb, by rw [← hrdi]; exact hv, ?_⟩
            · xnormt; rw [hsp]
            · xn hbx
            · xn hbp
            · xn h13
            · xn h14
            · xn h15
            · xnormt; try rfl
            · xnormt
              have e1 := depthP_le hwf hfs
              have e2 := depthP_le hwf has
              simp only [BitVec.ult, BitVec.toNat_setWidth,
                decide_eq_true_eq, decide_eq_false_iff_not] at hc ⊢
              rw [Nat.max_def]
              split <;> omega
          · rw [cuts_mem_letb]
            simp only [MissMem, KWalkCells]
            rw [← hsp, ← h12, ← h14, ← h15, ← hrcx, ← hrdx]
            xsep hm
          · show 1 < 2
            decide

set_option maxHeartbeats 1000000 in
theorem r_letb {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : Met n)
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (pl : Place) :
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) (.letb c pl) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hal, hargs, hacc, hgd, ⟨v, hv, hcomp⟩, hpl, hka⟩,
    tt, vv, bb, hvl, h12m⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  have hwf : x.st.WF := hwf2.toWF
  obtain ⟨hB, hS, hNA, hSA⟩ := id hacc
  have hslack := hwk.2
  have hok := kid_ok hwk hka
  have hlen := har.len
  obtain ⟨hs1, hs2⟩ := viewE_span hwf2 har hvl
  have hw4 : (Node.e (.letE tt vv bb)).words = 4 := rfl
  have hs2' : t.regs.rdi.toBitVec.toNat + (Node.e (.letE tt vv bb)).words ≤ x.ws.length :=
    Nat.le_trans (Nat.add_le_add_left (Node.words_le_units _) _) hs2
  have hix3 : t.regs.rdi.toBitVec.toNat + 3 < x.ws.length := by omega
  have hix6 : t.regs.rdi.toBitVec.toNat + 7 < x.ws.length := by
    have hu := ConLecheX86.Prove.Store.units_big (v := .letE tt vv bb) rfl
    rw [hu, hw4] at hs2
    exact Nat.lt_of_lt_of_le (by omega) hs2
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hsp32' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 := by rw [hsp]; bv_omega
  have h32n : (t.regs.rsp.toBitVec - 32#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hWs : WrOK s.regs.rsp.toBitVec 32 :=
    hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hRs : RdOK s.regs.rsp.toBitVec 32 := RdOK.of_wr hWs
  have hfd3 : u64At x.ws (t.regs.rdi.toBitVec.toNat + 6) = pack bb 0 := (viewE_fields har hvl).2
  obtain ⟨hts, hvs, hbs, ht3, hv3, hb3⟩ := echild3 hwf hvl
  have ht3' : (tt : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := ht3
  have hv3' : (vv : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hv3
  have hb3' : (bb : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hb3
  simp only [Handle] at ht3' hv3' hb3'
  have hfv3 := (ConLecheX86.Prove.Store.u64At_pack hfd3 (by omega) (by decide)).1
  have hbN : (BitVec.ofNat 64 bb).toNat = bb := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [← h14] at hS hNA
  rw [← h15] at hB
  have hKn : BitVec.setWidth 64 (BitVec.setWidth 32 (keyA x t)) = t.regs.rdi.toBitVec := key_node h32 hwk.1.pos hwk.1.lt
  rw [missMem_at hsp]
  simp only [KWalkCells]
  rw [← h14, ← h15]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyA x t := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : BitVec 64, Y = pl.off := ⟨_, rfl⟩
  rw [← hK] at hKn ⊢
  rw [← hY]
  xstep 2
  rw [hKn]
  xrun hk
  rw [show (0#32 : BitVec 32) = 0 from rfl, hfv3, sw_ofNat (by omega)]
  refine wpS_callO ?htgt ih (x := ({ x with c := c } : KWalk)) (F := ?F) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
  case htgt => xtgt
  case hmem =>
    simp only [depthGoC, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal =>
    xnormt
    rw [hsp]
    bv_omega
  case hdf => xn hdf
  case hargs =>
    simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf2, har, ?_, ?_, ?_, hok⟩
    · rw [hbN]; omega
    · rw [hbN]; omega
    · rw [hbN]; exact hbs
  case hacc =>
    simp only [depthGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp32']
    exact ⟨hB, hS, hNA, hSA.below (by omega)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp32']
    exact (hSA.below (n := 32) (by omega)).guard (by rw [h32n]; omega)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
    exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hway =>
    intro m' ra' st hw
    exact Runs.done (Or.inl (Or.inr (own_kid (a := t.regs.r12.toBitVec) (b := Y) (d := K) hw hka (by xn h14) (by xn h15) (by xnormt; exact hsp) hlo32
      (by rw [← hsp, show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 by rw [hsp]; bv_omega, show t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 by rw [hsp]; bv_omega,
        show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 by rw [hsp]; bv_omega]; xent) Kept.intro)))
  case hret =>
    intro s'' hres
    refine wpS_open1 (fun c1 hφ1 => ?_)
    simp only [KWalkCells, callEntry, Reg64s.get64, Reg64s.set64]
    rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
    have hres1 : s''.regs.rax.toBitVec.toNat = depthP x.st bb := by
      have h := hres
      simp only [depthGoC] at h
      xnorm_at h
      rw [hbN] at h
      exact h
    xrun hk
    all_goals
      rename_i hc
      xcutm (Cut.put c1 pl)
      · rw [cuts_pre_put]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hgd, ⟨v, hv, hcomp⟩, hpl, kid_after hka hφ1⟩, ?_⟩
        · xn hsp
        · xn hbx
        · xn hbp
        · xn h13
        · xn h14
        · xn h15
        · xnormt; try rfl
        · xnormt
          have htl : tt < t.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ht3'
          have hvl' : vv < t.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hv3'
          have hbl : bb < t.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hb3'
          rw [depthP_let hvl htl hvl' hbl]
          have e1 := depthP_le hwf hts
          have e2 := depthP_le hwf hvs
          have e3 := depthP_le hwf hbs
          simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
            decide_eq_true_eq, decide_eq_false_iff_not] at hc ⊢
          simp only [Nat.max_def] at h12m ⊢
          split at h12m <;> (repeat' split) <;> omega
      · rw [cuts_mem_put, missMem_at hsp, ← hK, ← hY]
        simp only [KWalkCells]
        rw [← h14, ← h15]
        xsep hm
      · show 0 < 1
        decide

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  have hwf : x.st.WF := hwf2.toWF
  obtain ⟨hB, hS, -, hSA⟩ := id hacc
  rw [← hrdi] at hn h32 hve
  have hlen := har.len
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hve
  have hspan := viewE_span hwf2 har hv
  have hw3 := words_e_ge v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).words ≤ x.ws.length :=
    Nat.le_trans (Nat.add_le_add_left (Node.words_le_units _) _) hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by omega
  have htag := viewE_tag har hv
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS
  rw [← h15] at hB
  rw [← hsp] at hSA
  simp only [depthGoC, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    xend
    exact go_end ⟨GiveUp.exhausted, by xn h14, by xn h15, by xn hdf, Kept.intro⟩ (any_absorb (any_frame hm))
  rotate_right
  ·
    rename_i h5 h6 h7 h8 h11
    xend
    refine go_ret x.c ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (KAfter.refl hwk.1) ?_ ?_
    · xnormt; rw [hsp]
    · xn hdf
    · xn hbx
    · xn hbp
    · xn h12
    · xn h13
    · xn h14
    · xn h15
    · xnormt
      rw [← hrdi, leaf_depth hv htag h5 h6 h7 h8 h11]
    · simp only [VisMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  all_goals
    rename_i he
    have hg := ‹s.regs.rsp.toBitVec.ult x.lim = false›
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hargs, hacc, ?_, ?_, ?_,
        ⟨v, by rw [← hrdi]; exact hv, comp_of_tag htag (by decide) he⟩⟩
      · xn hsp
      · xn hrdi
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hal
      · xn hrR
      · xnormt
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg
        exact hg
      · xnormt
        rw [hrdi]
        try rfl
    · rw [cuts_mem_memo]
      simp only [VisMem, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
    · show 4 < 5
      decide

theorem depthGo_met {k : Nat} (hk : XInfixAt code k) (look : KLookRuns) :
    ∀ n, Met n := by
  intro n
  induction n with
  | zero =>
    intro x R ra t _ hargs _ _
    exact absurd hargs.2.2.1 (Nat.not_lt_zero _)
  | succ n ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) x R ra t).runs_label (fun
      | .entry => r_entry hk n x R ra t
      | .memo => r_memo hk n x R ra t
      | .over pl => r_over hk look n x R ra t pl
      | .miss c pl => r_miss hk n ih x R ra t c pl
      | .letb c pl => r_letb hk n ih x R ra t c pl
      | .put c pl => r_put hk n x R ra t c pl)
      .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, hal, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.DepthGo
