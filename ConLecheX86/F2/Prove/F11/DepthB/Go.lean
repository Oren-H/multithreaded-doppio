import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.DepthB.C
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.WalkFuelBCode
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.DepthB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.DepthGo

open ConLecheX86.F2.Prove.F11.WalkFuelBCode
open_if_ns ConLecheX86.F2.Prove.F11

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
  lia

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
/-- The slot address of kind 9 as one offset from the area's base. -/
theorem slot9 (wbase key : BitVec 64) :
    wbase + BitVec.ofNat 64 (16 * slotOf key) + 9437184#64 = wbase + BitVec.ofNat 64 (16 * slotOf key + 9437184) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
theorem off_eq (wbase : BitVec 64) {J : Nat} (hJ : J < 2 ^ 64) : (wbase + BitVec.ofNat 64 J - wbase).toNat = J := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ]

omit [XHost] in
/-- The top 32 bytes of the stack area below `r`, as four cells, and the area below them. -/
theorem area_top4 (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)))) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = ((r - 32#64).toNat - lo.toNat) + 8 + 8 + 8 + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e, memRegion_split lo _ 8 (by lia), memRegion_split lo _ 8 (by lia), memRegion_split lo _ 8 (by lia),
    memRegion_split lo _ 8 (by lia)]
  have a1 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat) = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a2 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8) = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a3 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8 + 8) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a4 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8 + 8 + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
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
theorem WalkAfter.trans {P : BitVec 64 → BitVec 32 → Prop} {k : Nat} {x : WalkArgs} {m1 m2 : List (BitVec 64)}
    (h1 : WalkAfter P k x m1) (h2 : WalkAfter P k { x with mws := m1 } m2) : WalkAfter P k x m2 :=
  ⟨h2.1, h2.2.1, h2.2.2.1, fun j hj hk => LiveFrom.trans (h1.2.2.2 j hj hk) (h2.2.2.2 j hj hk)⟩

omit [XHost] in
theorem WalkAfter.ok {P : BitVec 64 → BitVec 32 → Prop} {k : Nat} {x : WalkArgs} {m1 : List (BitVec 64)}
    (hx : WalkOK P k x) (h1 : WalkAfter P k x m1) : WalkOK P k { x with mws := m1 } :=
  ⟨h1.1, h1.2.1, h1.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩

omit [XHost] in
theorem WalkAfter.put {P : BitVec 64 → BitVec 32 → Prop} {k : Nat} {x : WalkArgs} {m : List (BitVec 64)}
    (h : WalkAfter P k x m) (hk : k < 16) {i : Nat} (hi : i < kSlots) {key : BitVec 64} {res : BitVec 32}
    (hp : P key res) : WalkAfter P k x (wPut m (kslot k i) key x.gen res) := by
  obtain ⟨hl, hm, hs, hlv⟩ := h
  have hj : 2 * kslot k i + 1 < m.length := by rw [hl]; simp only [kslot, kSlots, aWords, kWords] at *; lia
  refine ⟨by rw [length_wPut]; exact hl, memo_put hm hl hk hi hp, stamps_put hs _ hj key res, ?_⟩
  intro j hj16 hjk
  exact LiveFrom.put_ne (hlv j hj16 hjk) hjk hi key x.gen res

omit [XHost] in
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

/-- The memo slot of the entry's handle (kind 9). -/
abbrev slotA (x : WalkArgs) (t : MachineData) : BitVec 64 :=
  x.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec + 9437184)

def Inner (n : Nat) (x : WalkArgs) (t s : MachineData) (mws : List (BitVec 64)) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (depthGoC n).args x t ∧ (depthGoC n).acc x t ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
    (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧ WalkAfter (DepthSlot x.st) depthKind x mws

/-- The memory while a miss is worked: the three pushed words, the return cell, the walk's cells with the walk
words `mws`, the callee's return cell and the stack area below it, the frame. -/
def MissMem (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (mws : List (BitVec 64)) : SepProp :=
  ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotA x t) ∗
    ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)) ∗ R)

omit [XHost] in
/-- `MissMem` with the three pushed words and the return cell addressed from the stack pointer `r` of the miss. -/
theorem missMem_at {x : WalkArgs} {R : SepProp} {ra : Int64} {t : MachineData} {mws : List (BitVec 64)}
    {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 24#64) :
    MissMem x R ra t mws = ((r ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ slotA x t) ∗
      ((r + 16#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws ∗
        memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)) ∗ R)) := by
  have e1 : r + 8#64 = t.regs.rsp.toBitVec - 16#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 16#64 = t.regs.rsp.toBitVec - 8#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 = t.regs.rsp.toBitVec := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, hr]; rfl

omit [XHost] in
/-- At the return: the three pushed words and the callee's return cell go back into the stack area. -/
theorem missMem_ret {x : WalkArgs} {R : SepProp} {ra : Int64} {t : MachineData} {mws : List (BitVec 64)}
    {m : DataMem} (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ MissMem x R ra t mws) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗
      WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  rw [area_top4 _ _ hlo]
  unfold MissMem at h
  have h' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) h
  xsep h'

inductive Cut | entry | memo | miss | letb (mws : List (BitVec 64)) | put (mws : List (BitVec 64))

def cuts (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_depth_go_b"
    | .memo => "ib_depth_go_b__memo"
    | .miss => "ib_depth_go_b__miss"
    | .letb _ => "ib_depth_go_b__let_b"
    | .put _ => "ib_depth_go_b__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (depthGoC n).args x t ∧
        (depthGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .memo => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (depthGoC n).args x t ∧
        (depthGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rax.toBitVec = hdrAt x.ws t.regs.rdi.toBitVec.toNat ∧
        ∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (depthGoC n).args x t ∧
        (depthGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rax.toBitVec = hdrAt x.ws t.regs.rdi.toBitVec.toNat ∧
        (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧
        s.regs.rcx.toBitVec = x.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec + 9437184)
    | .letb mws => fun s => Inner n x t s mws ∧ ∃ tt vv bb,
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE tt vv bb) ∧
        s.regs.r12.toBitVec.toNat = max (depthP x.st tt) (depthP x.st vv)
    | .put mws => fun s => Inner n x t s mws ∧
        s.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((depthGoC n).pre x t.noMem ∗ R))
    | .memo => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((depthGoC n).pre x t.noMem ∗ R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((depthGoC n).pre x t.noMem ∗ R))
    | .letb mws => fun s => SepProp.Satisfies (MissMem x R ra t mws)
    | .put mws => fun s => SepProp.Satisfies (MissMem x R ra t mws)
  meas
    | .entry => fun _ => 4
    | .memo => fun _ => 3
    | .miss => fun _ => 2
    | .letb _ => fun _ => 1
    | .put _ => fun _ => 0

theorem cuts_pre_miss (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t s : MachineData) :
    (cuts n x R ra t).pre .miss s = (s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
      Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
      (depthGoC n).args x t ∧ (depthGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧
      x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec = hdrAt x.ws t.regs.rdi.toBitVec.toNat ∧
      (∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧
      s.regs.rcx.toBitVec = x.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec + 9437184)) := rfl

theorem cuts_pre_memo (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t s : MachineData) :
    (cuts n x R ra t).pre .memo s = (s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
      Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
      (depthGoC n).args x t ∧ (depthGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧
      x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec = hdrAt x.ws t.regs.rdi.toBitVec.toNat ∧
      ∃ v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) := rfl

theorem cuts_mem (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (m : DataMem) :
    (cuts n x R ra t).mem .miss s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((depthGoC n).pre x t.noMem ∗ R)) m := rfl

theorem cuts_mem_memo (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (m : DataMem) :
    (cuts n x R ra t).mem .memo s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((depthGoC n).pre x t.noMem ∗ R)) m := rfl

theorem cuts_mem_put (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (mws : List (BitVec 64))
    (m : DataMem) : (cuts n x R ra t).mem (.put mws) s m = SepProp.Satisfies (MissMem x R ra t mws) m := rfl

theorem cuts_mem_letb (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (mws : List (BitVec 64))
    (m : DataMem) : (cuts n x R ra t).mem (.letb mws) s m = SepProp.Satisfies (MissMem x R ra t mws) m := rfl

theorem cuts_pre_put (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (mws : List (BitVec 64)) :
    (cuts n x R ra t).pre (.put mws) s = (Inner n x t s mws ∧
      s.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat) := rfl

theorem cuts_pre_letb (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (mws : List (BitVec 64)) :
    (cuts n x R ra t).pre (.letb mws) s = (Inner n x t s mws ∧ ∃ tt vv bb,
      x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE tt vv bb) ∧
      s.regs.r12.toBitVec.toNat = max (depthP x.st tt) (depthP x.st vv)) := rfl

theorem post_intro {n : Nat} {x : WalkArgs} {t st : MachineData} (mws' : List (BitVec 64))
    (ha : WalkAfter (DepthSlot x.st) depthKind x mws') :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ⊢ (depthGoC n).post x t st :=
  fun h hp => ⟨mws', (pure_intro ha) h hp⟩

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- A give-up of the walk: its end. -/
theorem go_end {n : Nat} {x : WalkArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) : (depthGoC n).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, hm⟩

theorem go_ret {n : Nat} {x : WalkArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (mws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (ha : WalkAfter (DepthSlot x.st) depthKind x mws')
    (hres : st.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (depthGoC n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (post_intro (n := n) (st := st) mws' ha))) hm

set_option maxHeartbeats 1000000 in
theorem r_memo {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((depthGoC (n + 1)).Outcome 0 x R ra t) .memo := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hgd, hrax, v, hv, hcomp⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  have hwf : x.st.WF := hwf2.toWF
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  simp only [depthGoC, WalkCells]
  rw [← h14, ← h15]
  have hsl : slotOf s.regs.rdi.toBitVec < 65536 := slotOf_lt s.regs.rdi.toBitVec
  have hml' : x.mws.length = 2097152 := hml
  have hW' : WrOK x.wbase 16777216 := hW
  have hwb' : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  xrun hk
  simp only [slot_off, slot9]
  have hJ16 : (16 * slotOf s.regs.rdi.toBitVec + 9437184) % 16 = 0 := by lia
  have hJ2 : 16 * slotOf s.regs.rdi.toBitVec + 9437184 + 16 ≤ 16777216 := by lia
  generalize hJ : 16 * slotOf s.regs.rdi.toBitVec + 9437184 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < x.mws.length := by lia
  have hj : J / 16 = kslot depthKind (slotOf s.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, depthKind]; lia
  rw [slot_split x.wbase x.mws hJ16 hJl]
  have hAw : WrOK (x.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by lia)]; lia)
  have hAr : RdOK (x.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  rotate_left 2
  ·
    rename_i hkey hgen
    xend
    rw [← hA, ← slot_split x.wbase x.mws hJ16 hJl, h14, h15, hsp] at hm
    refine go_ret x.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.gen x.mws⟩ ?_ hm
    · xnormt; rw [hsp]
    · xn hdf
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
    · refine ⟨?_, ?_, ?_, ?_⟩
      · xn hkept.1
      · xn hkept.2.1
      · xn hkept.2.2.1
      · xn hkept.2.2.2
    rw [hj] at hkey hgen
    have hh : (wRes x.mws (kslot depthKind (slotOf s.regs.rdi.toBitVec))).toNat =
        depthP x.st s.regs.rdi.toBitVec.toNat := memo_hit hmok hsl hkey hgen
    xnormt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (wRes x.mws (J / 16)).isLt; lia), hj, hh, hrdi]
  all_goals
    xcutm Cut.miss
    · rw [cuts_pre_miss]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hargs, hacc, ?_, ?_, ?_, ⟨v, hv, hcomp⟩, ?_⟩
      · xn hsp
      · xn hrdi
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · xn hbx
        · xn hbp
        · xn h12
        · xn h13
        · xn h14
        · xn h15
      · xn hdf
      · refine ⟨?_, ?_, ?_, ?_⟩
        · xn hkept.1
        · xn hkept.2.1
        · xn hkept.2.2.1
        · xn hkept.2.2.2
      · xn hal
      · xn hrR
      · xn hgd
      · xn hrax
      · xnormt; rw [← hA, ← hJ, hrdi]
    · rw [← hA, ← slot_split x.wbase x.mws hJ16 hJl] at hm
      rw [cuts_mem]
      xnormt
      simp only [depthGoC, WalkCells]
      rw [← h14, ← h15]
      xsep hm
    · show 2 < 3
      decide

set_option maxHeartbeats 1000000 in
theorem r_put {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (mws : List (BitVec 64)) :
    (cuts (n + 1) x R ra t).Region ((depthGoC (n + 1)).Outcome 0 x R ra t) (.put mws) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, ⟨v, hv, hcomp⟩, hwa⟩, hres⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  have hwf : x.st.WF := hwf2.toWF
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hlive⟩ := id hwa
  obtain ⟨hml0, hmok0, hmst0, hslack, hwb⟩ := id hwk
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hs24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hWs : WrOK s.regs.rsp.toBitVec 32 := hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 32 := RdOK.of_wr hWs
  rw [← h14] at h56 h532 h928
  rw [missMem_at hsp]
  simp only [WalkCells, slotA]
  rw [← h14]
  have hsl : slotOf t.regs.rdi.toBitVec < 65536 := slotOf_lt t.regs.rdi.toBitVec
  have hml' : mws.length = 2097152 := hml
  have hW' : WrOK x.wbase 16777216 := hW
  have hwb' : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  have hJ16 : (16 * slotOf t.regs.rdi.toBitVec + 9437184) % 16 = 0 := by lia
  have hJ2 : 16 * slotOf t.regs.rdi.toBitVec + 9437184 + 16 ≤ 16777216 := by lia
  generalize hJ : 16 * slotOf t.regs.rdi.toBitVec + 9437184 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < mws.length := by lia
  have hj : J / 16 = kslot depthKind (slotOf t.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, depthKind]; lia
  rw [slot_split x.wbase mws hJ16 hJl]
  have hAw : WrOK (x.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by lia)]; lia)
  have hAr : RdOK (x.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  xend
  have hd := depthP_le hwf hve
  have hm2 : m ⊨ MissMem x R ra t (wPut mws (J / 16) t.regs.rdi.toBitVec x.gen
      (BitVec.setWidth 32 s.regs.rax.toBitVec)) := by
    rw [missMem_at hsp]
    simp only [WalkCells, slotA]
    rw [← h14, hJ, ← slot_join x.wbase mws hJ16 hJl, hA]
    xsep hm
  have hp : DepthSlot x.st t.regs.rdi.toBitVec (BitVec.setWidth 32 s.regs.rax.toBitVec) := by
    show (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = depthP x.st t.regs.rdi.toBitVec.toNat
    rw [BitVec.toNat_setWidth, hres, Nat.mod_eq_of_lt (by lia)]
  refine go_ret _ ?_ ?_ ?_ ?_ (hj ▸ WalkAfter.put hwa (by decide) hsl hp) ?_ (missMem_ret hlo32 hm2)
  · xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · xn hdf
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · xn hbx
    · xn hbp
    · xnormt; try rfl
    · xn h13
    · xn h14
    · xn h15
  · refine ⟨?_, ?_, ?_, ?_⟩
    · xn hkept.1
    · xn hkept.2.1
    · xn hkept.2.2.1
    · xn hkept.2.2.2
  · xn hres

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : (depthGoC n).Meets 0 (Kraken.Labels.label! "ib_depth_go_b"))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((depthGoC (n + 1)).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hgd, hrax, ⟨v, hv, hcomp⟩, hrcx⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  have hwf : x.st.WF := hwf2.toWF
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA
  rw [← hrdi] at hn h32 hve hv hrax hrcx
  have hlen := har.len
  obtain ⟨hs1, hs2⟩ := viewE_span hwf2 har hv
  have hw3 := words_e_ge v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).words ≤ x.ws.length :=
    Nat.le_trans (Nat.add_le_add_left (Node.words_le_units _) _) hs2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by lia
  have htag := viewE_tag har hv
  simp only [depthGoC, WalkCells]
  rw [← h14, ← h15, ← hsp]
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [area_top4 x.lo s.regs.rsp.toBitVec hlo32]
  have hWst : WrOK x.lo (s.regs.rsp.toBitVec.toNat + 8 - x.lo.toNat) := hSA.2.2
  have hsp32 : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp32' : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h32n : (s.regs.rsp.toBitVec - 32#64).toNat = s.regs.rsp.toBitVec.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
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
    obtain ⟨-, hhi⟩ := ConLecheX86.Prove.Store.u64At_pack hfd (by lia) (by lia)
    have hu := ConLecheX86.Prove.Store.units_big (v := .proj sn i e) rfl
    have hix3 : s.regs.rdi.toBitVec.toNat + 3 < x.ws.length := by
      have hw := words_e_ge (.proj sn i e); rw [hu] at hs2
      exact Nat.lt_of_lt_of_le (by lia) hs2
    xrun hk
    rw [show (0#32 : BitVec 32) = 0 from rfl, hhi, sw_ofNat (by lia)]
    have heN : (BitVec.ofNat 64 e).toNat = e := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    xcallHe ih with x (frame := F)
    case hd => lia
    case hmem =>
      simp only [depthGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal =>
      xnormt
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs =>
      simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hwf2, har, ?_, ?_, ?_, hwk⟩
      · rw [heN]; lia
      · rw [heN]; lia
      · rw [heN]; exact hes
    case hacc =>
      simp only [depthGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32']
      exact ⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp32']
      exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s'' hres
      refine wpS_open1 (fun mws1 hφ => ?_)
      simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      have hres' : s''.regs.rax.toBitVec.toNat = depthP x.st e := by
        have h := hres
        simp only [depthGoC] at h
        xnorm_at h
        rw [heN] at h
        exact h
      xrun hk
      xcutm (Cut.put mws1)
      · rw [cuts_pre_put]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
          ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, hφ⟩, ?_⟩
        · xnormt; rw [hsp]
        · xn hbx
        · xn hbp
        · xn h13
        · xn h14
        · xn h15
        · xnormt; try rfl
        · refine ⟨?_, ?_, ?_, ?_⟩
          · xn hkept.1
          · xn hkept.2.1
          · xn hkept.2.2.1
          · xn hkept.2.2.2
        · xnormt
          have hes' : e < s.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) he3'
          rw [← hrdi, depthP_proj hv hes']
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
          have := depthP_le hwf hes
          lia
      · rw [cuts_mem_put]
        simp only [MissMem, WalkCells, slotA]
        rw [← hsp, ← h12, ← hrdi, ← h14, ← h15, ← hrcx]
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
    have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    rw [show (0#32 : BitVec 32) = 0 from rfl, hfv.1, sw_ofNat (by lia)]
    xcallHe ih with x (frame := F)
    case hd => lia
    case hmem =>
      simp only [depthGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs =>
      simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hwf2, har, ?_, ?_, ?_, hwk⟩
      · rw [hfN]; lia
      · rw [hfN]; lia
      · rw [hfN]; exact hfs
    case hacc =>
      simp only [depthGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32']
      exact ⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp32']
      exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s'' hres
      refine wpS_open1 (fun mws1 hφ1 => ?_)
      simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      have hres1 : s''.regs.rax.toBitVec.toNat = depthP x.st f := by
        have h := hres
        simp only [depthGoC] at h
        xnorm_at h
        rw [hfN] at h
        exact h
      xrun hk
      rw [show (0#32 : BitVec 32) = 0 from rfl, hfv.2, sw_ofNat (by lia)]
      xcallHe ih with ({ x with mws := mws1 } : WalkArgs) (frame := F2)
      case hd => lia
      case hmem =>
        simp only [depthGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hwf2, har, ?_, ?_, ?_, WalkAfter.ok hwk hφ1⟩
        · rw [haN]; lia
        · rw [haN]; lia
        · rw [haN]; exact has
      case hacc =>
        simp only [depthGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp32']
        exact ⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp32']
        exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
      case hend =>
        intro ra' a' s'' hends hm'
        have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
          ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
        exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
      case hret =>
        intro s3 hres3
        refine wpS_open1 (fun mws2 hφ2 => ?_)
        simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
          xcutm (Cut.put mws2)
          · rw [cuts_pre_put]
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
              ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, WalkAfter.trans hφ1 hφ2⟩, ?_⟩
            · xnormt; rw [hsp]
            · xn hbx
            · xn hbp
            · xn h13
            · xn h14
            · xn h15
            · xnormt; try rfl
            · refine ⟨?_, ?_, ?_, ?_⟩
              · xn hkept.1
              · xn hkept.2.1
              · xn hkept.2.2.1
              · xn hkept.2.2.2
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
              split <;> lia
          · rw [cuts_mem_put]
            simp only [MissMem, WalkCells, slotA]
            rw [← hsp, ← h12, ← hrdi, ← h14, ← h15, ← hrcx]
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
    have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have hfv := ConLecheX86.Prove.Store.u64At_pack hfd (by lia) (by lia)
    have hu := ConLecheX86.Prove.Store.units_big (v := .letE f a bb) rfl
    have hix3 : s.regs.rdi.toBitVec.toNat + 3 < x.ws.length := by
      have hw := words_e_ge (.letE f a bb); rw [hu] at hs2
      exact Nat.lt_of_lt_of_le (by lia) hs2
    rw [show (0#32 : BitVec 32) = 0 from rfl, hfv.1, sw_ofNat (by lia)]
    xcallHe ih with x (frame := F)
    case hd => lia
    case hmem =>
      simp only [depthGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs =>
      simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hwf2, har, ?_, ?_, ?_, hwk⟩
      · rw [hfN]; lia
      · rw [hfN]; lia
      · rw [hfN]; exact hfs
    case hacc =>
      simp only [depthGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32']
      exact ⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp32']
      exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s'' hres
      refine wpS_open1 (fun mws1 hφ1 => ?_)
      simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      have hres1 : s''.regs.rax.toBitVec.toNat = depthP x.st f := by
        have h := hres
        simp only [depthGoC] at h
        xnorm_at h
        rw [hfN] at h
        exact h
      xrun hk
      rw [show (0#32 : BitVec 32) = 0 from rfl, hfv.2, sw_ofNat (by lia)]
      xcallHe ih with ({ x with mws := mws1 } : WalkArgs) (frame := F2)
      case hd => lia
      case hmem =>
        simp only [depthGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hwf2, har, ?_, ?_, ?_, WalkAfter.ok hwk hφ1⟩
        · rw [haN]; lia
        · rw [haN]; lia
        · rw [haN]; exact has
      case hacc =>
        simp only [depthGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp32']
        exact ⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp32']
        exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
      case hend =>
        intro ra' a' s'' hends hm'
        have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
          ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
        exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
      case hret =>
        intro s3 hres3
        refine wpS_open1 (fun mws2 hφ2 => ?_)
        simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
          xcutm (Cut.letb mws2)
          · rw [cuts_pre_letb]
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
              ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, WalkAfter.trans hφ1 hφ2⟩, f, a, bb, by rw [← hrdi]; exact hv, ?_⟩
            · xnormt; rw [hsp]
            · xn hbx
            · xn hbp
            · xn h13
            · xn h14
            · xn h15
            · xnormt; try rfl
            · refine ⟨?_, ?_, ?_, ?_⟩
              · xn hkept.1
              · xn hkept.2.1
              · xn hkept.2.2.1
              · xn hkept.2.2.2
            · xnormt
              have e1 := depthP_le hwf hfs
              have e2 := depthP_le hwf has
              simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
                decide_eq_true_eq, decide_eq_false_iff_not] at hc ⊢
              rw [Nat.max_def]
              split <;> lia
          · rw [cuts_mem_letb]
            simp only [MissMem, WalkCells, slotA]
            rw [← hsp, ← h12, ← hrdi, ← h14, ← h15, ← hrcx]
            xsep hm
          · show 1 < 2
            decide

set_option maxHeartbeats 1000000 in
theorem r_letb {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : (depthGoC n).Meets 0 (Kraken.Labels.label! "ib_depth_go_b"))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (mws : List (BitVec 64)) :
    (cuts (n + 1) x R ra t).Region ((depthGoC (n + 1)).Outcome 0 x R ra t) (.letb mws) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hgd, ⟨v, hv, hcomp⟩, hwa⟩,
    tt, vv, bb, hvl, h12m⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  have hwf : x.st.WF := hwf2.toWF
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  have hlen := har.len
  obtain ⟨hs1, hs2⟩ := viewE_span hwf2 har hvl
  have hw4 : (Node.e (.letE tt vv bb)).words = 4 := rfl
  have hs2' : t.regs.rdi.toBitVec.toNat + (Node.e (.letE tt vv bb)).words ≤ x.ws.length :=
    Nat.le_trans (Nat.add_le_add_left (Node.words_le_units _) _) hs2
  have hix3 : t.regs.rdi.toBitVec.toNat + 3 < x.ws.length := by lia
  have hix6 : t.regs.rdi.toBitVec.toNat + 7 < x.ws.length := by
    have hu := ConLecheX86.Prove.Store.units_big (v := .letE tt vv bb) rfl
    rw [hu, hw4] at hs2
    exact Nat.lt_of_lt_of_le (by lia) hs2
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by have := hwk.2.2.2.1; lia
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hsp32' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h32n : (t.regs.rsp.toBitVec - 32#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hWs : WrOK s.regs.rsp.toBitVec 32 :=
    hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 32 := RdOK.of_wr hWs
  have hfd3 : u64At x.ws (t.regs.rdi.toBitVec.toNat + 6) = pack bb 0 := (viewE_fields har hvl).2
  obtain ⟨hts, hvs, hbs, ht3, hv3, hb3⟩ := echild3 hwf hvl
  have ht3' : (tt : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := ht3
  have hv3' : (vv : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hv3
  have hb3' : (bb : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hb3
  simp only [Handle] at ht3' hv3' hb3'
  have hfv3 := (ConLecheX86.Prove.Store.u64At_pack hfd3 (by lia) (by decide)).1
  have hbN : (BitVec.ofNat 64 bb).toNat = bb := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [missMem_at hsp]
  simp only [WalkCells, slotA]
  rw [← h14, ← h15]
  xrun hk
  rw [show (0#32 : BitVec 32) = 0 from rfl, hfv3, sw_ofNat (by lia)]
  xcallHe ih with ({ x with mws := mws } : WalkArgs) (frame := F)
  case hd => lia
  case hmem =>
    simp only [depthGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf2, har, ?_, ?_, ?_, WalkAfter.ok hwk hwa⟩
    · rw [hbN]; lia
    · rw [hbN]; lia
    · rw [hbN]; exact hbs
  case hacc =>
    simp only [depthGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp32']
    exact ⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp32']
    exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    exact Runs.done (Or.inl (go_end hg (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
    intro s'' hres
    refine wpS_open1 (fun mws1 hφ1 => ?_)
    simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
      xcutm (Cut.put mws1)
      · rw [cuts_pre_put]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hgd, ⟨v, hv, hcomp⟩, WalkAfter.trans hwa hφ1⟩, ?_⟩
        · xn hsp
        · xn hbx
        · xn hbp
        · xn h13
        · xn h14
        · xn h15
        · xnormt; try rfl
        · refine ⟨?_, ?_, ?_, ?_⟩
          · xn hkept.1
          · xn hkept.2.1
          · xn hkept.2.2.1
          · xn hkept.2.2.2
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
          split at h12m <;> (repeat' split) <;> lia
      · rw [cuts_mem_put, missMem_at hsp]
        simp only [WalkCells, slotA]
        rw [← h14, ← h15]
        xsep hm
      · show 0 < 1
        decide

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : (depthGoC n).Meets 0 (Kraken.Labels.label! "ib_depth_go_b"))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((depthGoC (n + 1)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf2, har, hn, h32, hve, hwk⟩ := id hargs
  have hwf : x.st.WF := hwf2.toWF
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  rw [← hrdi] at hn h32 hve
  have hlen := har.len
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hve
  have hspan := viewE_span hwf2 har hv
  have hw3 := words_e_ge v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).words ≤ x.ws.length :=
    Nat.le_trans (Nat.add_le_add_left (Node.words_le_units _) _) hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by lia
  have htag := viewE_tag har hv
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA
  simp only [depthGoC, WalkCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    xend
    exact go_end ⟨GiveUp.exhausted, by xn h14, by xn h15, by xn hdf,
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩⟩ (any_absorb (any_frame hm))
  rotate_right
  ·
    rename_i h5 h6 h7 h8 h11
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.gen x.mws⟩ ?_ hm
    · xnormt; rw [hsp]
    · xn hdf
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
    · refine ⟨?_, ?_, ?_, ?_⟩
      · xn hkept.1
      · xn hkept.2.1
      · xn hkept.2.2.1
      · xn hkept.2.2.2
    · xnormt
      rw [← hrdi, leaf_depth hv htag h5 h6 h7 h8 h11]
  all_goals
    rename_i he
    have hg := ‹s.regs.rsp.toBitVec.ult x.lim = false›
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hargs, hacc, ?_, ?_, ?_,
        ⟨v, by rw [← hrdi]; exact hv, comp_of_tag htag (by decide) he⟩⟩
      · xn hsp
      · xn hrdi
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · xn hbx
        · xn hbp
        · xn h12
        · xn h13
        · xn h14
        · xn h15
      · xn hdf
      · refine ⟨?_, ?_, ?_, ?_⟩
        · xn hkept.1
        · xn hkept.2.1
        · xn hkept.2.2.1
        · xn hkept.2.2.2
      · xn hal
      · xn hrR
      · xnormt
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg
        exact hg
      · xnormt
        rw [hrdi]
        try rfl
    · rw [cuts_mem_memo]
      xnormt
      simp only [depthGoC, WalkCells]
      rw [← h14, ← h15]
      xsep hm
    · show 3 < 4
      decide

theorem depthGo_meets {k : Nat} (hk : XInfixAt code k) :
    ∀ n, (depthGoC n).Meets 0 (Kraken.Labels.label! "ib_depth_go_b") := by
  intro n
  induction n with
  | zero =>
    intro x R ra t _ hargs _ _
    exact absurd hargs.2.2.1 (Nat.not_lt_zero _)
  | succ n ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) x R ra t).runs_label (fun
      | .entry => r_entry hk n ih x R ra t
      | .memo => r_memo hk n x R ra t
      | .miss => r_miss hk n ih x R ra t
      | .letb mws => r_letb hk n ih x R ra t mws
      | .put mws => r_put hk n x R ra t mws)
      .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.DepthB
