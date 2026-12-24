import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.NestOccBCode
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F11.NestOccB.C
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9.LpsHas (lpsHasC Untouched)

namespace ConLecheX86.F2.Prove.F11.NestOccB.Go
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.F2.Prove.F11.NestOccBCode
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-- The node shapes the walk memoises (tags 5, 6, 7, 8, 11). -/
def IsComp : NodeE → Prop
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True
  | _ => False

omit [XHost] in
theorem setWidth8_eq {wn : Nat} (w : BitVec wn) : BitVec.setWidth 8 w = BitVec.ofNat 8 (w.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

omit [XHost] in
/-- The seven tag tests failed: no member and no hole. -/
theorem leaf_nocc {st : Store} {names : List Handle} {lo hi : Nat} {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) {wn : Nat} {w : BitVec wn}
    (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (h2 : (BitVec.setWidth 8 w == 2#8) = false) (h4 : (BitVec.setWidth 8 w == 4#8) = false)
    (h5 : (BitVec.setWidth 8 w == 5#8) = false) (h6 : (BitVec.setWidth 8 w == 6#8) = false)
    (h7 : (BitVec.setWidth 8 w == 7#8) = false) (h8 : (BitVec.setWidth 8 w == 8#8) = false)
    (h11 : (BitVec.setWidth 8 w == 11#8) = false) : noccP st names lo hi h = false := by
  rw [setWidth8_eq, ht] at h2 h4 h5 h6 h7 h8 h11
  rw [noccP, hv]
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
/-- A tag test succeeded: a memoised shape (the test first). -/
theorem comp_of_tag' {v : NodeE} {wn : Nat} {w : BitVec wn} (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    {c : BitVec 8} (he : BitVec.setWidth 8 w = c) (hc : c = 5#8 ∨ c = 6#8 ∨ c = 7#8 ∨ c = 8#8 ∨ c = 11#8) :
    IsComp v := by
  rw [setWidth8_eq, ht] at he
  subst he
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp] <;> rcases hc with h | h | h | h | h <;>
    simp_all

omit [XHost] in
/-- The slot address of kind 8 as one offset from the area's base. -/
theorem slot8 (wbase key : BitVec 64) :
    wbase + BitVec.ofNat 64 (16 * slotOf key) + 8388608#64 = wbase + BitVec.ofNat 64 (16 * slotOf key + 8388608) := by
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
theorem other_shape {v : NodeE} (hc : IsComp v) {wn : Nat} {w : BitVec wn}
    (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (h8 : (BitVec.setWidth 8 w == 8#8) = false) (h11 : (BitVec.setWidth 8 w == 11#8) = false) :
    ∃ f a, v = .app f a ∨ v = .lam f a ∨ v = .forallE f a := by
  rw [setWidth8_eq, ht] at h8 h11
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp]

omit [XHost] in
theorem let_shape {v : NodeE} (hc : IsComp v) {wn : Nat} {w : BitVec wn}
    (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v)) (h8 : BitVec.setWidth 8 w = 8#8) :
    ∃ tt vv bb, v = .letE tt vv bb := by
  rw [setWidth8_eq, ht] at h8
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp]

omit [XHost] in
theorem proj_shape {v : NodeE} (hc : IsComp v) {wn : Nat} {w : BitVec wn}
    (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v)) (h11 : BitVec.setWidth 8 w = 11#8) :
    ∃ sn i e, v = .proj sn i e := by
  rw [setWidth8_eq, ht] at h11
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp]

omit [XHost] in
theorem kid_lt {st : Store} (hwf : st.WF2) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) {c : Handle}
    (hc : c ∈ (Node.e v).kids) : c < h :=
  hwf.toWF.kids_lt (node_of_viewE hv) c hc

omit [XHost] in
theorem noccP_two {st : Store} {names : List Handle} {lo hi : Nat} {h f a : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hk : v = .app f a ∨ v = .lam f a ∨ v = .forallE f a) (hf : f < h) (ha : a < h) :
    noccP st names lo hi h = (noccP st names lo hi f || noccP st names lo hi a) := by
  rw [noccP, hv]; rcases hk with rfl | rfl | rfl <;> simp [hf, ha]

omit [XHost] in
theorem noccP_let {st : Store} {names : List Handle} {lo hi : Nat} {h t w b : Handle}
    (hv : st.viewE? h = some (.letE t w b)) (ht : t < h) (hw : w < h) (hb : b < h) :
    noccP st names lo hi h = (noccP st names lo hi t || noccP st names lo hi w || noccP st names lo hi b) := by
  rw [noccP, hv]; simp [ht, hw, hb]

omit [XHost] in
theorem noccP_proj {st : Store} {names : List Handle} {lo hi : Nat} {h sn e : Handle} {i : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) :
    noccP st names lo hi h = noccP st names lo hi e := by
  rw [noccP, hv]; simp [he]

omit [XHost] in
theorem unit64 {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD j 0#32) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [ConLecheX86.Prove.Store.unit_val hf ha, BitVec.toNat_ofNat]
  lia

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

/-- The memo slot of the entry's handle (kind 8). -/
abbrev slotA (x : NArgs) (t : MachineData) : BitVec 64 :=
  x.w.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec + 8388608)

def Inner (n : Nat) (x : NArgs) (t s : MachineData) (mws : List (BitVec 64)) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (noccGoC n).args x t ∧ (noccGoC n).acc x t ∧
    x.w.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
    (∃ v, x.w.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧ WalkAfter (NoccSlot x) noccKind x.w mws

/-- The memory while a miss is worked: the pad word, the two pushed words, the return cell, the walk's cells with
the walk words `mws`, the callee's return cell and the stack area below it, the frame. -/
def MissMem (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (mws : List (BitVec 64)) : SepProp :=
  memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotA x t) ∗
    ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
      WalkCells t.regs.r14.toBitVec x.w.lim x.w.gen x.w.wbase mws ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.w.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.w.lo.toNat)) ∗ R)

omit [XHost] in
/-- `MissMem` with the pad, the two pushed words and the return cell addressed from the stack pointer `r` of the
miss. -/
theorem missMem_at {x : NArgs} {R : SepProp} {ra : Int64} {t : MachineData} {mws : List (BitVec 64)}
    {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 24#64) :
    MissMem x R ra t mws = (memRegion r 8 ∗ ((r + 8#64) ↦₆₄ slotA x t) ∗
      ((r + 16#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
        WalkCells t.regs.r14.toBitVec x.w.lim x.w.gen x.w.wbase mws ∗
        memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          memRegion x.w.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.w.lo.toNat)) ∗ R)) := by
  have e1 : r + 8#64 = t.regs.rsp.toBitVec - 16#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 16#64 = t.regs.rsp.toBitVec - 8#64 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 = t.regs.rsp.toBitVec := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, hr]; rfl

omit [XHost] in
/-- At the return: the pad, the two pushed words and the callee's return cell go back into the stack area. -/
theorem missMem_ret {x : NArgs} {R : SepProp} {ra : Int64} {t : MachineData} {mws : List (BitVec 64)}
    {m : DataMem} (hlo : x.w.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) (h : m ⊨ MissMem x R ra t mws) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
      WalkCells t.regs.r14.toBitVec x.w.lim x.w.gen x.w.wbase mws ∗
        memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ∗ R) := by
  rw [area_top4 _ _ hlo]
  unfold MissMem at h
  have h' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) h
  xsep h'

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

inductive Cut | entry | memo | miss | put (mws : List (BitVec 64))

def cuts (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_nest_occ_go_b"
    | .memo => "ib_nest_occ_go_b__memo"
    | .miss => "ib_nest_occ_go_b__miss"
    | .put _ => "ib_nest_occ_go_b__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (noccGoC n).args x t ∧
        (noccGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .memo => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (noccGoC n).args x t ∧
        (noccGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧ x.w.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.w.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
        ∃ v, x.w.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (noccGoC n).args x t ∧
        (noccGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧ x.w.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.w.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
        (∃ v, x.w.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧
        s.regs.rcx.toBitVec = x.w.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec + 8388608)
    | .put mws => fun s => Inner n x t s mws ∧
        s.regs.rax.toBitVec = if noccV x t.regs.rdi.toBitVec.toNat then 1#64 else 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((noccGoC n).pre x t.noMem ∗ R))
    | .memo => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((noccGoC n).pre x t.noMem ∗ R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((noccGoC n).pre x t.noMem ∗ R))
    | .put mws => fun _ => SepProp.Satisfies (MissMem x R ra t mws)
  meas
    | .entry => fun _ => 3
    | .memo => fun _ => 2
    | .miss => fun _ => 1
    | .put _ => fun _ => 0

theorem cuts_pre_miss (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) :
    (cuts n x R ra t).pre .miss s = (s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
      Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
      (noccGoC n).args x t ∧ (noccGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧
      x.w.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec = BitVec.setWidth 64 (x.w.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
      (∃ v, x.w.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) ∧
      s.regs.rcx.toBitVec = x.w.wbase + BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec + 8388608)) := rfl

theorem cuts_pre_memo (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) :
    (cuts n x R ra t).pre .memo s = (s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
      Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
      (noccGoC n).args x t ∧ (noccGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8 ∧
      x.w.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec = BitVec.setWidth 64 (x.w.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
      ∃ v, x.w.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v) := rfl

theorem cuts_mem (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (m : DataMem) :
    (cuts n x R ra t).mem .miss s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((noccGoC n).pre x t.noMem ∗ R)) m := rfl

theorem cuts_mem_memo (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (m : DataMem) :
    (cuts n x R ra t).mem .memo s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((noccGoC n).pre x t.noMem ∗ R)) m := rfl

theorem cuts_mem_put (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (mws : List (BitVec 64))
    (m : DataMem) : (cuts n x R ra t).mem (.put mws) s m = SepProp.Satisfies (MissMem x R ra t mws) m := rfl

theorem cuts_pre_put (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (mws : List (BitVec 64)) :
    (cuts n x R ra t).pre (.put mws) s = (Inner n x t s mws ∧
      s.regs.rax.toBitVec = if noccV x t.regs.rdi.toBitVec.toNat then 1#64 else 0#64) := rfl

theorem post_intro {n : Nat} {x : NArgs} {t st : MachineData} (mws' : List (BitVec 64))
    (ha : WalkAfter (NoccSlot x) noccKind x.w mws') :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
      WalkCells t.regs.r14.toBitVec x.w.lim x.w.gen x.w.wbase mws' ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ⊢ (noccGoC n).post x t st :=
  fun h hp => ⟨mws', (pure_intro ha) h hp⟩

theorem go_ret {n : Nat} {x : NArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (mws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (ha : WalkAfter (NoccSlot x) noccKind x.w mws')
    (hres : st.regs.rax.toBitVec = if noccV x t.regs.rdi.toBitVec.toNat then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
        WalkCells t.regs.r14.toBitVec x.w.lim x.w.gen x.w.wbase mws' ∗
        memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ∗ R)) :
    (noccGoC n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (post_intro (n := n) (st := st) mws' ha))) hm

/-- A give-up of the walk: its end. -/
theorem go_end {n : Nat} {x : NArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) : (noccGoC n).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, hm⟩

omit [XHost] in
theorem setWidth64_ite (b : Bool) :
    BitVec.setWidth 64 (if b then 1#32 else 0#32) = if b then 1#64 else 0#64 := by
  cases b <;> rfl

set_option maxHeartbeats 1000000 in
theorem r_memo {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((noccGoC (n + 1)).Outcome 0 x R ra t) .memo := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hgd, hrax, v, hv, hcomp⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, hasl, hr12, hr13⟩ := id hargs
  obtain ⟨⟨hB, h56, h532, h928, hW, hSA⟩, hP⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  simp only [noccGoC, WalkCells]
  rw [← h14, ← h15]
  have hsl : slotOf s.regs.rdi.toBitVec < 65536 := slotOf_lt s.regs.rdi.toBitVec
  have hml' : x.w.mws.length = 2097152 := hml
  have hW' : WrOK x.w.wbase 16777216 := hW
  have hwb' : x.w.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  xrun hk
  simp only [slot_off, slot8]
  have hJ16 : (16 * slotOf s.regs.rdi.toBitVec + 8388608) % 16 = 0 := by lia
  have hJ2 : 16 * slotOf s.regs.rdi.toBitVec + 8388608 + 16 ≤ 16777216 := by lia
  generalize hJ : 16 * slotOf s.regs.rdi.toBitVec + 8388608 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < x.w.mws.length := by lia
  have hj : J / 16 = kslot noccKind (slotOf s.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, noccKind]; lia
  rw [slot_split x.w.wbase x.w.mws hJ16 hJl]
  have hAw : WrOK (x.w.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by lia)]; lia)
  have hAr : RdOK (x.w.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.w.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  rotate_left 2
  ·
    rename_i hkey hgen
    xend
    rw [← hA, ← slot_split x.w.wbase x.w.mws hJ16 hJl, h14, h15, hsp] at hm
    refine go_ret x.w.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.w.gen x.w.mws⟩ ?_ hm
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
    have hh : wRes x.w.mws (kslot noccKind (slotOf s.regs.rdi.toBitVec)) =
        if noccV x s.regs.rdi.toBitVec.toNat then 1#32 else 0#32 := memo_hit hmok hsl hkey hgen
    xnormt
    rw [hj, hh, setWidth64_ite, hrdi]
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
    · rw [← hA, ← slot_split x.w.wbase x.w.mws hJ16 hJl] at hm
      rw [cuts_mem]
      xnormt
      simp only [noccGoC, WalkCells]
      rw [← h14, ← h15]
      xsep hm
    · show 1 < 2
      decide

omit [XHost] in
theorem fvar_of_tag {v : NodeE} {wn : Nat} {w : BitVec wn} (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (he : BitVec.setWidth 8 w = 2#8) : ∃ i ty, v = .fvar i ty := by
  rw [setWidth8_eq, ht] at he
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
theorem const_of_tag {v : NodeE} {wn : Nat} {w : BitVec wn} (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (he : BitVec.setWidth 8 w = 4#8) : ∃ c us, v = .const c us := by
  rw [setWidth8_eq, ht] at he
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
theorem noccP_fvar {st : Store} {names : List Handle} {lo hi : Nat} {h i ty : Nat}
    (hv : st.viewE? h = some (.fvar i ty)) : noccP st names lo hi h = (decide (lo ≤ i) && decide (i < hi)) := by
  rw [noccP, hv]

omit [XHost] in
theorem noccP_const {st : Store} {names : List Handle} {lo hi : Nat} {h c us : Nat}
    (hv : st.viewE? h = some (.const c us)) : noccP st names lo hi h = names.contains c := by
  rw [noccP, hv]

omit [XHost] in
/-- An `fvar`'s index fits 32 bits (M1's `Node.fits`). -/
theorem fvar_fits {st : Store} (hwf : st.WF2) {h i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) : i < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have := hwf.fits h ent he
  rw [hn] at this
  simpa [Node.fits] using this

omit [XHost] in
/-- A constant's name is a child, below the node. -/
theorem const_name_lt {st : Store} (hwf : st.WF2) {h c us : Nat} (hv : st.viewE? h = some (.const c us)) :
    c < h ∧ us < h :=
  ⟨hwf.toWF.kids_lt (node_of_viewE hv) c (by simp [Node.kids]), hwf.toWF.kids_lt (node_of_viewE hv) us (by simp [Node.kids])⟩

omit [XHost] in
/-- The u32 list's cells as handles: membership of a handle below `2^32`. -/
theorem mem_hs {as : List (BitVec 32)} {c : Nat} (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 c ∈ as) = ((IbList.hs as).contains c = true) := by
  apply propext
  simp only [IbList.hs, List.contains_iff_mem, List.mem_map]
  constructor
  · intro hm; exact ⟨_, hm, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]⟩
  · rintro ⟨a, ha, rfl⟩; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [XHost] in
/-- The top 16 bytes of the stack area below `r`, as two cells, and the area below them. -/
theorem area_top2 (lo r : BitVec 64) (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 16#64).toNat - lo.toNat)) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = ((r - 16#64).toNat - lo.toNat) + 8 + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e, memRegion_split lo _ 8 (by lia), memRegion_split lo _ 8 (by lia)]
  have a1 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a2 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1, a2]
  rw [sepConj_assoc, sepConj_comm (memRegion lo _), sepConj_assoc]

omit [XHost] in
theorem end_mem' {m : DataMem} {A B R : SepProp} (hm : m ⊨ A ∗ B ∗ R) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h

omit [XHost] in
theorem ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq] at h; exact h

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hlps : lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((noccGoC (n + 1)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, hasl, hr12, hr13⟩ := id hargs
  obtain ⟨⟨hB, h56, h532, h928, hW, hSA⟩, hP⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  rw [← hrdi] at hn h32 hve
  have hlen := har.len
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hve
  have hspan := viewE_span hwf har hv
  have hw3 : 3 ≤ (Node.e v).units := by
    have := words_e_ge v; unfold Node.units; split <;> lia
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.w.ws.length := hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.w.ws.length := by lia
  have htag := viewE_tag har hv
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA
  simp only [noccGoC, WalkCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    xend
    refine Or.inr ⟨⟨GiveUp.exhausted, ?_, ?_, ?_, ?_⟩, end_mem' hm⟩
    · xn h14
    · xn h15
    · xn hdf
    · refine ⟨?_, ?_, ?_, ?_⟩
      · xn hkept.1
      · xn hkept.2.1
      · xn hkept.2.2.1
      · xn hkept.2.2.2
  iterate 5
    ·
      have hg : x.w.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := ult_false (by assumption)
      have hc : IsComp v := comp_of_tag' htag (by assumption) (by decide)
      have hv' : x.w.st.viewE? t.regs.rdi.toBitVec.toNat = some v := by rw [← hrdi]; exact hv
      xcutm Cut.memo
      · rw [cuts_pre_memo]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hargs, hacc, ?_, ?_, ?_, ⟨v, hv', hc⟩⟩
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
        · xn hg
        · xnormt; rw [hrdi]
      · rw [cuts_mem_memo]
        xnormt
        simp only [noccGoC, WalkCells]
        rw [← h14, ← h15]
        xsep hm
      · show 2 < 3
        decide
  ·
    rename_i hg h2 h4 h5 h6 h7 h8 h11 _
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.w.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.w.gen x.w.mws⟩ ?_ hm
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
    · have hf : noccV x s.regs.rdi.toBitVec.toNat = false := leaf_nocc hv htag h2 h4 h5 h6 h7 h8 h11
      xnormt
      rw [← hrdi]
      simp only [hf, Bool.false_eq_true, ite_false]
  ·
    rename_i hg h2 _ hlt
    obtain ⟨i, ty, rfl⟩ := fvar_of_tag htag h2
    have hi32 : i < 2 ^ 32 := fvar_fits hwf hv
    have hty32 : ty < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ty 3) (echildF hwf.toWF hv).2) h32
    have hf : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 i :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack (viewE_fields har hv) hi32 hty32).1 hi32
    have hv0 := noccP_fvar (names := IbList.hs x.as) (lo := x.flo.toNat) (hi := x.fhi.toNat) hv
    rw [hf, h12, hr12] at hlt
    have hlt' := ult_true hlt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at hlt'
    have hres : noccV x s.regs.rdi.toBitVec.toNat = false := by
      simp only [noccV, hv0, Bool.and_eq_false_iff, decide_eq_false_iff_not]; lia
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.w.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.w.gen x.w.mws⟩ ?_ hm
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
      rw [← hrdi]
      simp only [hres, Bool.false_eq_true, ite_false]
  ·
    rename_i hg h2 _ hge hgh
    obtain ⟨i, ty, rfl⟩ := fvar_of_tag htag h2
    have hi32 : i < 2 ^ 32 := fvar_fits hwf hv
    have hty32 : ty < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ty 3) (echildF hwf.toWF hv).2) h32
    have hf : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 i :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack (viewE_fields har hv) hi32 hty32).1 hi32
    have hv0 := noccP_fvar (names := IbList.hs x.as) (lo := x.flo.toNat) (hi := x.fhi.toNat) hv
    rw [hf, h13, hr13] at hgh
    have hgh' := ult_false hgh
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at hgh'
    have hres : noccV x s.regs.rdi.toBitVec.toNat = false := by
      simp only [noccV, hv0, Bool.and_eq_false_iff, decide_eq_false_iff_not]; lia
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.w.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.w.gen x.w.mws⟩ ?_ hm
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
      rw [← hrdi]
      simp only [hres, Bool.false_eq_true, ite_false]
  ·
    rename_i hg h2 _ hge hlt
    obtain ⟨i, ty, rfl⟩ := fvar_of_tag htag h2
    have hi32 : i < 2 ^ 32 := fvar_fits hwf hv
    have hty32 : ty < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ty 3) (echildF hwf.toWF hv).2) h32
    have hf : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 i :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack (viewE_fields har hv) hi32 hty32).1 hi32
    have hv0 := noccP_fvar (names := IbList.hs x.as) (lo := x.flo.toNat) (hi := x.fhi.toNat) hv
    rw [hf, h12, hr12] at hge
    rw [hf, h13, hr13] at hlt
    have hge' := ult_false hge
    have hlt' := ult_true hlt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at hge' hlt'
    have hres : noccV x s.regs.rdi.toBitVec.toNat = true := by
      simp only [noccV, hv0, Bool.and_eq_true, decide_eq_true_eq]; lia
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.w.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.w.gen x.w.mws⟩ ?_ hm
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
      rw [← hrdi]
      simp only [hres, ite_true]
  ·
    rename_i hg h2 h4
    obtain ⟨c, us, rfl⟩ := const_of_tag htag h4
    have hcu := const_name_lt hwf hv
    have hc32 : c < 2 ^ 32 := Nat.lt_of_lt_of_le hcu.1 (Nat.le_of_lt h32)
    have hus32 : us < 2 ^ 32 := Nat.lt_of_lt_of_le hcu.2 (Nat.le_of_lt h32)
    have hf : x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 c := by
      rw [show (0#32 : BitVec 32) = 0 from rfl]
      exact (ConLecheX86.Prove.Store.u64At_pack (viewE_fields har hv) hc32 hus32).1
    have hv0 := noccP_const (names := IbList.hs x.as) (lo := x.flo.toNat) (hi := x.fhi.toNat) hv
    have hg' : x.w.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := ult_false hg
    have hlo16 : x.w.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by rw [← hsp]; lia
    have hlo16' : x.w.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by lia
    rw [← hsp, area_top2 x.w.lo s.regs.rsp.toBitVec hlo16']
    rw [hf]
    xcallHe hlps with ({ p := x.p, as := x.as, h := BitVec.ofNat 32 c } : ConLecheX86.Prove.F9.LpsHas.Args)
      (frame := F)
    case hd => lia
    case hmem =>
      simp only [lpsHasC]
      xnormt
      xent
    case hal =>
      xnormt
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs =>
      simp only [lpsHasC]
      xnormt
      refine ⟨by rw [hbx, hrbx], by rw [hbp, hrbp], ?_, hasl⟩
      apply BitVec.eq_of_toNat_eq
      simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_zero]
      all_goals lia
    case hacc => exact hP
    case hstk =>
      xnormt
      exact (hSA.below (n := 16) (by lia)).guard (slack := 0) (by
        have e : (s.regs.rsp.toBitVec - BitVec.ofNat 64 16).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        rw [e]; lia)
    case hend =>
      intro ra' a' s' hends _
      exact False.elim hends
    case hret =>
      intro s' hres
      obtain ⟨hrax, -⟩ := hres
      simp only [afterCall, MachineData.noMem] at hrax
      simp only [lpsHasC]
      xrun hk
      xend
      rw [h14, h15, hsp] at hm
      refine go_ret x.w.mws ?_ ?_ ?_ ?_ ⟨hml, hmok, hmst, fun j _ _ => LiveFrom.refl j x.w.gen x.w.mws⟩ ?_ ?_
      · xnormt; rw [hsp]
      · xnormt; rfl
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
        rw [hrax, ← hrdi]
        simp only [noccV, hv0, mem_hs hc32]
      · xnormt
        rw [area_top2 x.w.lo t.regs.rsp.toBitVec hlo16]
        simp only [WalkCells]
        xsep hm

set_option maxHeartbeats 1000000 in
theorem r_put {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (mws : List (BitVec 64)) :
    (cuts (n + 1) x R ra t).Region ((noccGoC (n + 1)).Outcome 0 x R ra t) (.put mws) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, ⟨v, hv, hcomp⟩, hwa⟩, hres⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, hasl, hr12, hr13⟩ := id hargs
  obtain ⟨⟨hB, h56, h532, h928, hW, hSA⟩, hP⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hlive⟩ := id hwa
  obtain ⟨hml0, hmok0, hmst0, hslack, hwb⟩ := id hwk
  have hlo32 : x.w.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hs24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hWs : WrOK s.regs.rsp.toBitVec 32 :=
    hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 32 := RdOK.of_wr hWs
  rw [← h14] at h56 h532 h928
  rw [missMem_at hsp]
  simp only [WalkCells, slotA]
  rw [← h14]
  have hsl : slotOf t.regs.rdi.toBitVec < 65536 := slotOf_lt t.regs.rdi.toBitVec
  have hml' : mws.length = 2097152 := hml
  have hW' : WrOK x.w.wbase 16777216 := hW
  have hwb' : x.w.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  have hJ16 : (16 * slotOf t.regs.rdi.toBitVec + 8388608) % 16 = 0 := by lia
  have hJ2 : 16 * slotOf t.regs.rdi.toBitVec + 8388608 + 16 ≤ 16777216 := by lia
  generalize hJ : 16 * slotOf t.regs.rdi.toBitVec + 8388608 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < mws.length := by lia
  have hj : J / 16 = kslot noccKind (slotOf t.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, noccKind]; lia
  rw [slot_split x.w.wbase mws hJ16 hJl]
  have hAw : WrOK (x.w.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by lia)]; lia)
  have hAr : RdOK (x.w.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.w.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  xend
  have hm2 : m ⊨ MissMem x R ra t (wPut mws (J / 16) t.regs.rdi.toBitVec x.w.gen
      (BitVec.setWidth 32 s.regs.rax.toBitVec)) := by
    rw [missMem_at hsp]
    simp only [WalkCells, slotA]
    rw [← h14, hJ, ← slot_join x.w.wbase mws hJ16 hJl, hA]
    xsep hm
  have hp : NoccSlot x t.regs.rdi.toBitVec (BitVec.setWidth 32 s.regs.rax.toBitVec) := by
    show BitVec.setWidth 32 s.regs.rax.toBitVec = if noccV x t.regs.rdi.toBitVec.toNat then 1#32 else 0#32
    rw [hres]; cases noccV x t.regs.rdi.toBitVec.toNat <;> rfl
  refine go_ret _ ?_ ?_ ?_ ?_ (hj ▸ WalkAfter.put hwa (by decide) hsl hp) ?_ (missMem_ret hlo32 hm2)
  · xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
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
  · xn hres

set_option maxHeartbeats 1600000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : (noccGoC n).Meets 0 (Kraken.Labels.label! "ib_nest_occ_go_b"))
    (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((noccGoC (n + 1)).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hgd, hrax, ⟨v, hv, hcomp⟩, hrcx⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, hasl, hr12, hr13⟩ := id hargs
  obtain ⟨⟨hB, h56, h532, h928, hW, hSA⟩, hP⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA
  rw [← hrdi] at hn h32 hve hv hrax hrcx
  have hlen := har.len
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hv
  have hw3 : 3 ≤ (Node.e v).units := by
    have := words_e_ge v; unfold Node.units; split <;> lia
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.w.ws.length := hs2
  have hix : s.regs.rdi.toBitVec.toNat < x.w.ws.length := by lia
  have htag := viewE_tag har hv
  simp only [noccGoC, WalkCells]
  rw [← h14, ← h15, ← hsp]
  have hlo32 : x.w.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [area_top4 x.w.lo s.regs.rsp.toBitVec hlo32]
  have hWst : WrOK x.w.lo (s.regs.rsp.toBitVec.toNat + 8 - x.w.lo.toNat) := hSA.2.2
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
    obtain ⟨hes, he3⟩ := echildP hwf.toWF hv
    have he3' : (e : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := he3
    have hsn : (sn : Nat) < s.regs.rdi.toBitVec.toNat := kid_lt hwf hv (by simp [Node.kids])
    simp only [Handle] at hsn he3'
    have hfv : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 e :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack (viewE_fields har hv).1 (by lia) (by lia)).2 (by lia)
    have hu8 : (Node.e (.proj sn i e)).units = 8 := rfl
    have hix3 : s.regs.rdi.toBitVec.toNat + 3 < x.w.ws.length := by lia
    xrun hk
    rw [hfv]
    have heN : (BitVec.ofNat 64 e).toNat = e := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    xcallHe ih with x (frame := F)
    case hd => lia
    case hmem =>
      simp only [noccGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs =>
      simp only [noccGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hwf, har, ?_, ?_, ?_, hwk, by rw [hbx, hrbx], by rw [hbp, hrbp], hasl, by rw [h12, hr12],
        by rw [h13, hr13]⟩
      · rw [heN]; lia
      · rw [heN]; lia
      · rw [heN]; exact hes
    case hacc =>
      simp only [noccGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32']
      exact ⟨⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩, hP⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp32']
      exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      repeat (first | exact Runs.done (Or.inl (go_end hg hm')) | replace hm' := any_absorb hm')
    case hret =>
      intro s'' hres
      refine wpS_open1 (fun mws1 hφ => ?_)
      simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      have hres' : s''.regs.rax.toBitVec = if noccV x e then 1#64 else 0#64 := by
        have h := hres
        simp only [noccGoC] at h
        xnorm_at h
        rw [heN] at h
        exact h
      have hes' : e < s.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) he3'
      have hval : noccV x t.regs.rdi.toBitVec.toNat = noccV x e := by
        rw [← hrdi]; exact noccP_proj hv hes'
      xrun hk
      xcutm (Cut.put mws1)
      · rw [cuts_pre_put]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
          ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, ?_⟩, ?_⟩
        · xnormt; rw [hsp]
        · xn hbx
        · xn hbp
        · xn h12
        · xn h13
        · xn h14
        · xn h15
        · xnormt; try rfl
        · refine ⟨?_, ?_, ?_, ?_⟩
          · xn hkept.1
          · xn hkept.2.1
          · xn hkept.2.2.1
          · xn hkept.2.2.2
        · exact hφ
        · xnormt; rw [hres', hval]
      · rw [cuts_mem_put]
        simp only [MissMem, WalkCells, slotA]
        rw [← hsp, ← hrdi, ← h14, ← h15, ← hrcx]
        xsep hm
      · show 0 < 1
        decide
  ·
    rename_i h8 h11
    rw [hrax] at h8 h11
    obtain ⟨f, a, hk2⟩ := other_shape hcomp htag h8 h11
    have hfv0 : x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
        x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := by
      have := viewE_fields har hv; rcases hk2 with rfl | rfl | rfl <;> exact this
    obtain ⟨hfs, has, hf3, ha3⟩ := echild2 hwf.toWF hv hk2
    have hf3' : (f : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := hf3
    have ha3' : (a : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := ha3
    simp only [Handle] at hf3' ha3'
    have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have hval : noccV x t.regs.rdi.toBitVec.toNat = (noccV x f || noccV x a) := by
      rw [← hrdi]
      exact noccP_two hv hk2 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3')
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ha3')
    have hfv : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = BitVec.ofNat 64 f :=
      unit64 hfv0.1 (by lia)
    have hav : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 a :=
      unit64 hfv0.2 (by lia)
    rw [hfv]
    xcallHe ih with x (frame := F)
    case hd => lia
    case hmem =>
      simp only [noccGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs =>
      simp only [noccGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hwf, har, ?_, ?_, ?_, hwk, by rw [hbx, hrbx], by rw [hbp, hrbp], hasl, by rw [h12, hr12],
        by rw [h13, hr13]⟩
      · rw [hfN]; lia
      · rw [hfN]; lia
      · rw [hfN]; exact hfs
    case hacc =>
      simp only [noccGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32']
      exact ⟨⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩, hP⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp32']
      exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      repeat (first | exact Runs.done (Or.inl (go_end hg hm')) | replace hm' := any_absorb hm')
    case hret =>
      intro s'' hres
      refine wpS_open1 (fun mws1 hφ1 => ?_)
      simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      have hres1 : s''.regs.rax.toBitVec = if noccV x f then 1#64 else 0#64 := by
        have h := hres
        simp only [noccGoC] at h
        xnorm_at h
        rw [hfN] at h
        exact h
      xrun hk
      ·
        rename_i _ hnz
        have hf1 : noccV x f = true := by
          cases hb : noccV x f
          · revert hnz; rw [hres1, hb]; decide
          · rfl
        xcutm (Cut.put mws1)
        · rw [cuts_pre_put]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
            ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, ?_⟩, ?_⟩
          · xnormt; rw [hsp]
          · xn hbx
          · xn hbp
          · xn h12
          · xn h13
          · xn h14
          · xn h15
          · xnormt; try rfl
          · refine ⟨?_, ?_, ?_, ?_⟩
            · xn hkept.1
            · xn hkept.2.1
            · xn hkept.2.2.1
            · xn hkept.2.2.2
          · exact hφ1
          · xnormt; rw [hres1, hval, hf1]; rfl
        · rw [cuts_mem_put]
          simp only [MissMem, WalkCells, slotA]
          rw [← hsp, ← hrdi, ← h14, ← h15, ← hrcx]
          xsep hm
        · show 0 < 1
          decide
      ·
        rename_i _ hz
        have hf0 : noccV x f = false := by
          cases hb : noccV x f
          · rfl
          · revert hz; rw [hres1, hb]; decide
        rw [hav]
        xcallHe ih with ({ x with w := { x.w with mws := mws1 } } : NArgs) (frame := F2)
        case hd => lia
        case hmem =>
          simp only [noccGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
          xent
        case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => first | xn hdf | (xnormt; rfl) | xnormt
        case hargs =>
          simp only [noccGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hwf, har, ?_, ?_, ?_, WalkAfter.ok hwk hφ1, by rw [hbx, hrbx], by rw [hbp, hrbp], hasl,
            by rw [h12, hr12], by rw [h13, hr13]⟩
          · rw [haN]; lia
          · rw [haN]; lia
          · rw [haN]; exact has
        case hacc =>
          simp only [noccGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [hsp32']
          exact ⟨⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩, hP⟩
        case hstk =>
          simp only [Reg64s.get64]
          rw [hsp32']
          exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
        case hend =>
          intro ra' a' s'' hends hm'
          have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
            ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
          repeat (first | exact Runs.done (Or.inl (go_end hg hm')) | replace hm' := any_absorb hm')
        case hret =>
          intro s3 hres
          refine wpS_open1 (fun mws2 hφ2 => ?_)
          simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
          have hres2 : s3.regs.rax.toBitVec = if noccV x a then 1#64 else 0#64 := by
            have h := hres
            simp only [noccGoC] at h
            xnorm_at h
            rw [haN] at h
            exact h
          xrun hk
          xcutm (Cut.put mws2)
          · rw [cuts_pre_put]
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
              ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, ?_⟩, ?_⟩
            · xnormt; rw [hsp]
            · xn hbx
            · xn hbp
            · xn h12
            · xn h13
            · xn h14
            · xn h15
            · xnormt; try rfl
            · refine ⟨?_, ?_, ?_, ?_⟩
              · xn hkept.1
              · xn hkept.2.1
              · xn hkept.2.2.1
              · xn hkept.2.2.2
            · exact WalkAfter.trans hφ1 hφ2
            · xnormt; rw [hres2, hval, hf0]; rfl
          · rw [cuts_mem_put]
            simp only [MissMem, WalkCells, slotA]
            rw [← hsp, ← hrdi, ← h14, ← h15, ← hrcx]
            xsep hm
          · show 0 < 1
            decide
  ·
    rename_i h8
    rw [hrax] at h8
    obtain ⟨tt, vv, bb, rfl⟩ := let_shape hcomp htag h8
    obtain ⟨hfv1', hfv3'⟩ := viewE_fields har hv
    have hw4 : (Node.e (.letE tt vv bb)).units = 8 := rfl
    have hix3 : s.regs.rdi.toBitVec.toNat + 6 < x.w.ws.length := by lia
    obtain ⟨hts, hvs, hbs, ht3, hv3, hb3⟩ := echild3 hwf.toWF hv
    have ht3' : (tt : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := ht3
    have hv3' : (vv : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := hv3
    have hb3' : (bb : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := hb3
    simp only [Handle] at ht3' hv3' hb3'
    have htN : (BitVec.ofNat 64 tt).toNat = tt := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have hvN : (BitVec.ofNat 64 vv).toNat = vv := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have hbN : (BitVec.ofNat 64 bb).toNat = bb := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have hval : noccV x t.regs.rdi.toBitVec.toNat = (noccV x tt || noccV x vv || noccV x bb) := by
      rw [← hrdi]
      exact noccP_let hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ht3')
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hv3')
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hb3')
    have hfv1 : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 tt :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack hfv1' (by lia) (by lia)).1 (by lia)
    have hfv2 : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 vv :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack hfv1' (by lia) (by lia)).2 (by lia)
    have hfv3 : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 6) 0#32) = BitVec.ofNat 64 bb :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack hfv3' (by lia) (by decide)).1 (by lia)
    rw [hfv1]
    xcallHe ih with x (frame := F)
    case hd => lia
    case hmem =>
      simp only [noccGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs =>
      simp only [noccGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hwf, har, ?_, ?_, ?_, hwk, by rw [hbx, hrbx], by rw [hbp, hrbp], hasl, by rw [h12, hr12],
        by rw [h13, hr13]⟩
      · rw [htN]; lia
      · rw [htN]; lia
      · rw [htN]; exact hts
    case hacc =>
      simp only [noccGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32']
      exact ⟨⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩, hP⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp32']
      exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      repeat (first | exact Runs.done (Or.inl (go_end hg hm')) | replace hm' := any_absorb hm')
    case hret =>
      intro s'' hres
      refine wpS_open1 (fun mws1 hφ1 => ?_)
      simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
      have hres1 : s''.regs.rax.toBitVec = if noccV x tt then 1#64 else 0#64 := by
        have h := hres
        simp only [noccGoC] at h
        xnorm_at h
        rw [htN] at h
        exact h
      xrun hk
      ·
        rename_i _ hnz
        have hf1 : noccV x tt = true := by
          cases hb : noccV x tt
          · revert hnz; rw [hres1, hb]; decide
          · rfl
        xcutm (Cut.put mws1)
        · rw [cuts_pre_put]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
            ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, ?_⟩, ?_⟩
          · xnormt; rw [hsp]
          · xn hbx
          · xn hbp
          · xn h12
          · xn h13
          · xn h14
          · xn h15
          · xnormt; try rfl
          · refine ⟨?_, ?_, ?_, ?_⟩
            · xn hkept.1
            · xn hkept.2.1
            · xn hkept.2.2.1
            · xn hkept.2.2.2
          · exact hφ1
          · xnormt; rw [hres1, hval, hf1]; rfl
        · rw [cuts_mem_put]
          simp only [MissMem, WalkCells, slotA]
          rw [← hsp, ← hrdi, ← h14, ← h15, ← hrcx]
          xsep hm
        · show 0 < 1
          decide
      ·
        rename_i _ hz
        have hf0 : noccV x tt = false := by
          cases hb : noccV x tt
          · rfl
          · revert hz; rw [hres1, hb]; decide
        rw [hfv2]
        xcallHe ih with ({ x with w := { x.w with mws := mws1 } } : NArgs) (frame := F2)
        case hd => lia
        case hmem =>
          simp only [noccGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
          xent
        case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => first | xn hdf | (xnormt; rfl) | xnormt
        case hargs =>
          simp only [noccGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hwf, har, ?_, ?_, ?_, WalkAfter.ok hwk hφ1, by rw [hbx, hrbx], by rw [hbp, hrbp], hasl,
            by rw [h12, hr12], by rw [h13, hr13]⟩
          · rw [hvN]; lia
          · rw [hvN]; lia
          · rw [hvN]; exact hvs
        case hacc =>
          simp only [noccGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [hsp32']
          exact ⟨⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩, hP⟩
        case hstk =>
          simp only [Reg64s.get64]
          rw [hsp32']
          exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
        case hend =>
          intro ra' a' s'' hends hm'
          have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
            ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
          repeat (first | exact Runs.done (Or.inl (go_end hg hm')) | replace hm' := any_absorb hm')
        case hret =>
          intro s3 hres
          refine wpS_open1 (fun mws2 hφ2 => ?_)
          simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
          have hres2 : s3.regs.rax.toBitVec = if noccV x vv then 1#64 else 0#64 := by
            have h := hres
            simp only [noccGoC] at h
            xnorm_at h
            rw [hvN] at h
            exact h
          have hφ12 := WalkAfter.trans hφ1 hφ2
          xrun hk
          ·
            rename_i _ hnz
            have hv1 : noccV x vv = true := by
              cases hb : noccV x vv
              · revert hnz; rw [hres2, hb]; decide
              · rfl
            xcutm (Cut.put mws2)
            · rw [cuts_pre_put]
              refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
                ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, ?_⟩, ?_⟩
              · xnormt; rw [hsp]
              · xn hbx
              · xn hbp
              · xn h12
              · xn h13
              · xn h14
              · xn h15
              · xnormt; try rfl
              · refine ⟨?_, ?_, ?_, ?_⟩
                · xn hkept.1
                · xn hkept.2.1
                · xn hkept.2.2.1
                · xn hkept.2.2.2
              · exact hφ12
              · xnormt; rw [hres2, hval, hf0, hv1]; rfl
            · rw [cuts_mem_put]
              simp only [MissMem, WalkCells, slotA]
              rw [← hsp, ← hrdi, ← h14, ← h15, ← hrcx]
              xsep hm
            · show 0 < 1
              decide
          ·
            rename_i _ hz2
            have hv0 : noccV x vv = false := by
              cases hb : noccV x vv
              · rfl
              · revert hz2; rw [hres2, hb]; decide
            rw [hfv3]
            xcallHe ih with ({ x with w := { x.w with mws := mws2 } } : NArgs) (frame := F3)
            case hd => lia
            case hmem =>
              simp only [noccGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
              xent
            case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            case hdf => first | xn hdf | (xnormt; rfl) | xnormt
            case hargs =>
              simp only [noccGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              refine ⟨hwf, har, ?_, ?_, ?_, WalkAfter.ok hwk hφ12, by rw [hbx, hrbx], by rw [hbp, hrbp], hasl,
                by rw [h12, hr12], by rw [h13, hr13]⟩
              · rw [hbN]; lia
              · rw [hbN]; lia
              · rw [hbN]; exact hbs
            case hacc =>
              simp only [noccGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              rw [hsp32']
              exact ⟨⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩, hP⟩
            case hstk =>
              simp only [Reg64s.get64]
              rw [hsp32']
              exact (hSA.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
            case hend =>
              intro ra' a' s'' hends hm'
              have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
                ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
              repeat (first | exact Runs.done (Or.inl (go_end hg hm')) | replace hm' := any_absorb hm')
            case hret =>
              intro s4 hres
              refine wpS_open1 (fun mws3 hφ3 => ?_)
              simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              rw [hsp32', memRegion_zero, SepProp.emp_sepConj]
              have hres3 : s4.regs.rax.toBitVec = if noccV x bb then 1#64 else 0#64 := by
                have h := hres
                simp only [noccGoC] at h
                xnorm_at h
                rw [hbN] at h
                exact h
              xrun hk
              xcutm (Cut.put mws3)
              · rw [cuts_pre_put]
                refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hgd,
                  ⟨_, by rw [← hrdi]; exact hv, hcomp⟩, ?_⟩, ?_⟩
                · xnormt; rw [hsp]
                · xn hbx
                · xn hbp
                · xn h12
                · xn h13
                · xn h14
                · xn h15
                · xnormt; try rfl
                · refine ⟨?_, ?_, ?_, ?_⟩
                  · xn hkept.1
                  · xn hkept.2.1
                  · xn hkept.2.2.1
                  · xn hkept.2.2.2
                · exact WalkAfter.trans hφ12 hφ3
                · xnormt; rw [hres3, hval, hf0, hv0]; rfl
              · rw [cuts_mem_put]
                simp only [MissMem, WalkCells, slotA]
                rw [← hsp, ← hrdi, ← h14, ← h15, ← hrcx]
                xsep hm
              · show 0 < 1
                decide

theorem noccGo_meets {k : Nat} (hk : XInfixAt code k)
    (hlps : lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) :
    ∀ n, (noccGoC n).Meets 0 (Kraken.Labels.label! "ib_nest_occ_go_b")
  | 0 => by
    intro x R ra t _ hargs
    exact absurd hargs.2.2.1 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) x R ra t).runs_label
      (fun
        | .entry => r_entry hk n hlps x R ra t
        | .memo => r_memo hk n x R ra t
        | .miss => r_miss hk n (noccGo_meets hk hlps n) x R ra t
        | .put mws => r_put hk n x R ra t mws)
      .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk.ret (by decide)⟩
      hmem

end ConLecheX86.F2.Prove.F11.NestOccB.Go

namespace ConLecheX86.F2.Prove.F11.NestOccB

variable [XHost]

end ConLecheX86.F2.Prove.F11.NestOccB
