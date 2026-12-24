import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.Walk.WkFull
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.NestOccCode
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.OwnWay
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9.LpsHas (lpsHasC Untouched)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells oWn wnWords wnSlots Place IsPlace NumAcc nKey nRes keyP keyP_of keyP_node keyP_inj KeyLe wpS_nload)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo KeyOf putK Says KLookRuns wpS_ask0 wpS_putK1 wpS_lookK)

namespace ConLecheX86.F2.Prove.F11.NestOccGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.F2.Prove.F11.NestOccCode
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW wpS_callW)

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
  omega

abbrev NArgs.now (x : NArgs) (c : NumSt) : NArgs := { x with w := { x.w with c := c } }

def keyA (x : NArgs) (t : MachineData) : BitVec 64 := keyP t.regs.rdi.toBitVec.toNat 0 x.w.c.num

omit [XHost] in
theorem noccQ_now {x : NArgs} {c : NumSt} (h : c.num = x.w.c.num) : noccQ (x.now c) = noccQ x := by
  show Says (2 ^ 32) 65535 c.num (NoccP x) = Says (2 ^ 32) 65535 x.w.c.num (NoccP x)
  rw [h]

omit [XHost] in
theorem now_ok {x : NArgs} {c : NumSt} (hx : KWalkOK (noccQ x) x.w) (h : KAfter (noccQ x) x.w.c c) : KWalkOK (noccQ (x.now c)) (x.now c).w := by
  rw [noccQ_now h.memo.num]; exact KAfter.ok hx h

omit [XHost] in
theorem now_after {x : NArgs} {c c' : NumSt} (h : KAfter (noccQ x) x.w.c c) (h' : KAfter (noccQ (x.now c)) (x.now c).w.c c') : KAfter (noccQ x) x.w.c c' := by
  rw [noccQ_now h.memo.num] at h'; exact h.trans h'

section
omit [XHost]
variable {x : NArgs} {t : MachineData}

theorem keyA_of (hm : Memo (noccQ x) x.w.c.num x.w.c) (h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32) : KeyOf x.w.c.num (keyA x t) := keyP_of h32 (by decide) hm.pos hm.lt

theorem keyA_low (hm : Memo (noccQ x) x.w.c.num x.w.c) (h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (keyA x t)) = t.regs.rdi.toBitVec := by
  rw [keyA, keyP_node h32 (by decide) hm.pos hm.lt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem keyA_get {r : BitVec 32} (h : noccQ x (keyA x t) r) (h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32) :
    r = if noccV x t.regs.rdi.toBitVec.toNat then 2#32 else 1#32 := Says.get h h32 (by decide) rfl

theorem keyA_put (hm : Memo (noccQ x) x.w.c.num x.w.c) (h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32) {r : BitVec 32}
    (h : r = if noccV x t.regs.rdi.toBitVec.toNat then 2#32 else 1#32) : noccQ x (keyA x t) r := Says.mkP h32 (by decide) hm.pos hm.lt fun _ => h

end

omit [XHost] in
theorem kept_sub {r : BitVec 32} {b : Bool} (h : r = if b then 2#32 else 1#32) :
    BitVec.setWidth 64 (r - 1#32) = if b then 1#64 else 0#64 := by
  subst h; cases b <;> decide

omit [XHost] in
theorem ans_true {a : BitVec 64} {b : Bool} (ha : a = if b then 1#64 else 0#64) (h : (BitVec.setWidth 32 a == 0#32) = false) : b = true := by
  subst ha
  cases b
  · exact absurd h (by decide)
  · rfl

omit [XHost] in
theorem ans_false {a : BitVec 64} {b : Bool} (ha : a = if b then 1#64 else 0#64) (h : BitVec.setWidth 32 a = 0#32) : b = false := by
  subst ha
  cases b
  · rfl
  · exact absurd h (by decide)

omit [XHost] in
theorem kept_add {a : BitVec 64} {b : Bool} (h : a = if b then 1#64 else 0#64) : BitVec.setWidth 32 (a + 1#64) = if b then 2#32 else 1#32 := by
  subst h; cases b <;> decide

omit [XHost] in
theorem area_look (lo r : BitVec 64) (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - BitVec.ofNat 64 24) 24 ∗ memRegion lo (r.toNat - lo.toNat - 24) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = r.toNat - lo.toNat - 24 + 24 := by omega
  have a : lo + BitVec.ofNat 64 (r.toNat - lo.toNat - 24) = r - BitVec.ofNat 64 24 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h2 := memRegion_split lo (r.toNat - lo.toNat - 24) 24 (by omega)
  rw [← e, a, sepConj_comm] at h2
  exact h2

structure Vis (n : Nat) (x : NArgs) (t : MachineData) : Prop where
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  args : (noccGoC n).args x t
  acc : (noccGoC n).acc x t
  lim : x.w.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  comp : ∃ v, x.w.st.viewE? t.regs.rdi.toBitVec.toNat = some v ∧ IsComp v

structure Inner (x : NArgs) (t s : MachineData) (c : NumSt) (pl : Place) : Prop where
  sp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false
  pl : IsPlace pl
  after : KAfter (noccQ x) x.w.c c

def MissMem (x : NArgs) (R : SepProp) (ra : Int64) (K : BitVec 64) (pl : Place) (c : NumSt) (s : MachineData) : SepProp :=
  memRegion s.regs.rsp.toBitVec 8 ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ pl.off) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ K) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
    (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.w.lim) ∗ NumCells s.regs.r14.toBitVec c) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion x.w.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.w.lo.toNat)) ∗ R)

omit [XHost] in
/-- At the return: the pad, the two pushed words and the callee's return cell go back into the stack area. -/
theorem missMem_ret {x : NArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {K : BitVec 64} {pl : Place} {c : NumSt} {m : DataMem} (hlo : x.w.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (h : m ⊨ MissMem x R ra K pl c s) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
      KWalkCells t.regs.r14.toBitVec x.w.lim c ∗ memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ∗ R) := by
  have e1 : t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 := by bv_omega
  have e2 : t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 := by bv_omega
  have e3 : t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec := by bv_omega
  have e4 : t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 := by bv_omega
  rw [area_top4 _ _ hlo]
  unfold MissMem at h
  rw [hsp, h14, h15, e1, e2, e3, e4] at h
  have h' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) h
  simp only [KWalkCells]
  xsep h'

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

inductive Cut | entry | memo | miss (c : NumSt) (pl : Place) | put (c : NumSt) (pl : Place)

def cuts (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_nest_occ_go"
    | .memo => "ib_nest_occ_go__memo"
    | .miss _ _ => "ib_nest_occ_go__miss"
    | .put _ _ => "ib_nest_occ_go__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (noccGoC n).args x t ∧
        (noccGoC n).acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .memo => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ RdOK s.regs.rsp.toBitVec 8 ∧ Vis n x t ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.w.ws.getD t.regs.rdi.toBitVec.toNat 0#32)
    | .miss c pl => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ RdOK s.regs.rsp.toBitVec 8 ∧ Vis n x t ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.w.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
        s.regs.rdx.toBitVec = keyA x t ∧ s.regs.rcx.toBitVec = pl.off ∧ IsPlace pl ∧ KAfter (noccQ x) x.w.c c
    | .put c pl => fun s => Inner x t s c pl ∧ Vis n x t ∧
        s.regs.rax.toBitVec = if noccV x t.regs.rdi.toBitVec.toNat then 1#64 else 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((noccGoC n).pre x t.noMem ∗ R))
    | .memo => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((noccGoC n).pre x t.noMem ∗ R))
    | .miss c _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((noccGoC n).pre (x.now c) t.noMem ∗ R))
    | .put c pl => fun s => SepProp.Satisfies (MissMem x R ra (keyA x t) pl c s)
  meas
    | .entry => fun _ => 3
    | .memo => fun _ => 2
    | .miss _ _ => fun _ => 1
    | .put _ _ => fun _ => 0

theorem cuts_pre_miss (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (pl : Place) :
    (cuts n x R ra t).pre (.miss c pl) s = (s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ RdOK s.regs.rsp.toBitVec 8 ∧ Vis n x t ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.w.ws.getD t.regs.rdi.toBitVec.toNat 0#32) ∧
        s.regs.rdx.toBitVec = keyA x t ∧ s.regs.rcx.toBitVec = pl.off ∧ IsPlace pl ∧ KAfter (noccQ x) x.w.c c) := rfl

theorem cuts_pre_memo (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) :
    (cuts n x R ra t).pre .memo s = (s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ RdOK s.regs.rsp.toBitVec 8 ∧ Vis n x t ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.w.ws.getD t.regs.rdi.toBitVec.toNat 0#32)) := rfl

theorem cuts_mem_miss (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (pl : Place) (m : DataMem) :
    (cuts n x R ra t).mem (.miss c pl) s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((noccGoC n).pre (x.now c) t.noMem ∗ R)) m := rfl

theorem cuts_mem_memo (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (m : DataMem) :
    (cuts n x R ra t).mem .memo s m = SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((noccGoC n).pre x t.noMem ∗ R)) m := rfl

theorem post_intro {n : Nat} {x : NArgs} {t st : MachineData} (c' : NumSt) (ha : KAfter (noccQ x) x.w.c c') :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
      KWalkCells t.regs.r14.toBitVec x.w.lim c' ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ⊢ (noccGoC n).post x t st :=
  fun h hp => ⟨c', (pure_intro ha) h hp⟩

abbrev NoccOwn (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  Own (Kraken.Labels.label! "wk_own_full") (noccQ x) ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as)) x.w R ra t st

abbrev Fin (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW (noccGoC n) NoccOwn 0 x R ra t st

abbrev Met (n : Nat) : Prop := MeetsW (noccGoC n) NoccOwn 0 (Kraken.Labels.label! "ib_nest_occ_go")

/-- **A return of `ib_nest_occ_go`**: what the outcome asks, from the cells after the walk. -/
theorem go_ret {n : Nat} {x : NArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (c' : NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (ha : KAfter (noccQ x) x.w.c c')
    (hres : st.regs.rax.toBitVec = if noccV x t.regs.rdi.toBitVec.toNat then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
        KWalkCells t.regs.r14.toBitVec x.w.lim c' ∗
        memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ∗ R)) :
    Fin n x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (post_intro (n := n) (st := st) c' ha))) hm

/-- A give-up of the walk: its end. -/
theorem go_end {n : Nat} {x : NArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) : Fin n x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨h, hm⟩)

set_option maxHeartbeats 2000000 in
theorem r_memo {k : Nat} (hk : XInfixAt code k) (look : KLookRuns) (n : Nat)
    (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) .memo := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hrR, hvis, hrax⟩ := hpre
  obtain ⟨hal, hargs, hacc, hgd, v, hv, hcomp⟩ := id hvis
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, hasl, hr12, hr13⟩ := id hargs
  obtain ⟨⟨hB, hS, ⟨hwn, hgeo, hwk2⟩, hSA⟩, hP⟩ := id hacc
  obtain ⟨hmo, hslack⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS hwn hwk2
  rw [← h15] at hB
  rw [← hsp] at hSA
  have hgd' : x.w.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hgd
  have h3640 : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr (hS.sub 3640 4 (by decide))
  have hKof := keyA_of hmo h32
  have hlen := har.len
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hv
  have hw3 : 3 ≤ (Node.e v).units := by
    have := words_e_ge v; unfold Node.units; split <;> omega
  have hs2' : t.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.w.ws.length := hs2
  have hlo24 : x.w.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [noccGoC, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  xstep 1
  refine wpS_ask0 (c := x.w.c) (e := t.regs.rdi.toBitVec.toNat) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmo.ok hmo.pos (by rw [hrdi]) h32 h3640 hwn ?hF (fun j hj => ?_)
  case hF => xent
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyA x t := ⟨_, rfl⟩
  rw [show keyP t.regs.rdi.toBitVec.toNat 0 x.w.c.num = K from hK.symm]
  rw [← hK] at hKof
  xstep 1
  ·
    xcutm (Cut.miss x.w.c (.own j))
    · rw [cuts_pre_miss]
      exact ⟨hsp, hrdi, hsaved, hdf, hrR, hvis, hrax, hK, rfl, hj, KAfter.refl hmo⟩
    · rw [cuts_mem_miss, memRegion_zero, SepProp.emp_sepConj]
      simp only [noccGoC, KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
    · show 1 < 2
      decide
  xstep 1
  ·
    rw [area_look x.w.lo s.regs.rsp.toBitVec hlo24]
    xrun hk
    refine wpS_lookK look (c := x.w.c) (i := .own j) (k := K) (Q := noccQ x) (N := x.w.c.num) (F := ?F) hmo hKof.1 rfl hj rfl hS hwk2 hdf ?hst ?hP ?_
    case hP => xent
    case hst =>
      refine (hSA.below (n := 8) (by omega)).guard (slack := 16) ?_
      have e : (s.regs.rsp.toBitVec - BitVec.ofNat 64 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [e]; omega
    intro i hi s' v' hm' hmk hsp' hsv' hdf' hdi' hdx' hor hmem'
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv'
    replace hsp' : s'.regs.rsp = s.regs.rsp := hsp'
    replace hdi' : s'.regs.rdi = t.regs.rdi := hdi'.trans hrdi
    replace g5 : s'.regs.r14 = s.regs.r14 := g5
    replace g6 : s'.regs.r15 = s.regs.r15 := g6
    have hsaved' : Kraken.X64.SysV.SavedRegs t s' := ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    have hm2 : s'.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
        (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.w.lim) ∗ NumCells s.regs.r14.toBitVec { x.w.c with wk := v' }) ∗
        memRegion x.w.lo (s.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ∗ R) := by
      rw [area_look x.w.lo s.regs.rsp.toBitVec hlo24]
      xsep hmem'
    rw [← hsp', ← g5, ← g6] at hm2
    rw [← hsp'] at hrR
    rw [← g6] at hB
    rw [← g5] at hS
    have hix : s'.regs.rdi.toBitVec.toNat < x.w.ws.length := by rw [hdi']; omega
    have haf : KAfter (noccQ x) x.w.c { x.w.c with wk := v' } := ⟨hm', rfl, hmk⟩
    obtain ⟨Zv, eZv, -⟩ := ConLecheX86.F2.Prove.Walk.Wn.numCells_ents s'.regs.r14.toBitVec { x.w.c with wk := v' }
    rw [eZv] at hm2
    refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hi hm2 ?_
    xrun hk
    ·
      rcases hor with ⟨r, hr, -, hq⟩ | ⟨h0, -⟩
      · have hr32 : BitVec.setWidth 32 s'.regs.rax.toBitVec = r := by rw [hr]; bv_omega
        xend
        refine go_ret { x.w.c with wk := v' } ?_ hdf' hsaved' Kept.intro haf ?_ ?_
        · xnormt; rw [hsp', hsp]
        · xnormt; rw [hr32]; exact kept_sub (keyA_get (hK ▸ hq) h32)
        · simp only [KWalkCells]
          rw [← h14, ← h15, ← hsp, ← hsp', ← g5, ← g6, eZv]
          xsep hm
      · exfalso
        have hz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        rw [h0] at hz
        exact absurd hz (by decide)
    ·
      refine own_exit (x := x.w) (R := R) (ra := ra) (c := { x.w.c with wk := v' }) (fun st h => Or.inl (Or.inr h)) (g5.trans h14) (g6.trans h15) hdf' Kept.intro haf ?_
      simp only [KWalkCells]
      rw [← h14, ← h15, ← hsp, ← hsp', ← g5, ← g6, eZv]
      xent
    ·
      rcases hor with ⟨r, hr, hr0, -⟩ | ⟨-, pl, hpl, hcl⟩
      · exfalso
        have hz : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
        rw [hr] at hz
        exact hr0 (by bv_omega)
      · xcutm (Cut.miss { x.w.c with wk := v' } pl)
        · rw [cuts_pre_miss]
          exact ⟨hsp'.trans hsp, hdi', hsaved', hdf', hrR, hvis, by xnormt; rw [hdi'], (congrArg UInt64.toBitVec hdx').trans hK, hcl, hpl, haf⟩
        · rw [cuts_mem_miss, memRegion_zero, SepProp.emp_sepConj]
          simp only [noccGoC, KWalkCells]
          rw [← h14, ← h15, ← hsp, ← hsp', ← g5, ← g6, eZv]
          xsep hm
        · show 1 < 2
          decide
  ·
    have hke : nKey x.w.c.wn j = K := by
      have h1 : (nKey x.w.c.wn j).ult K = false := by assumption
      have h2 : K.ult (nKey x.w.c.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    have hr := keyA_get (hK ▸ hmo.hit hj hke) h32
    refine wpS_nload (c := x.w.c) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmo.ok.len hj rfl hwn ?hF ?_
    case hF => xent
    xrun hk
    xend
    refine go_ret x.w.c ?_ hdf hsaved Kept.intro (KAfter.refl hmo) ?_ ?_
    · xnormt; rw [hsp]
    · exact kept_sub hr
    · simp only [KWalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm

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
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega)]
  have a1 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a2 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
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
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, hasl, hr12, hr13⟩ := id hargs
  obtain ⟨⟨hB, hS, hN, hSA⟩, hP⟩ := id hacc
  obtain ⟨hmo, hslack⟩ := id hwk
  rw [← hrdi] at hn h32 hve
  have hlen := har.len
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hve
  have hspan := viewE_span hwf har hv
  have hw3 : 3 ≤ (Node.e v).units := by
    have := words_e_ge v; unfold Node.units; split <;> omega
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.w.ws.length := hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.w.ws.length := by omega
  have htag := viewE_tag har hv
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS
  have h56 : RdOK (s.regs.r14.toBitVec + 56#64) 8 := RdOK.of_wr (hS.sub 56 8 (by decide))
  rw [← h15] at hB
  rw [← hsp] at hSA
  simp only [noccGoC, KWalkCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    xend
    refine Or.inl (Or.inr ⟨⟨GiveUp.exhausted, ?_, ?_, ?_, ?_⟩, end_mem' hm⟩)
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
        exact ⟨hsp, hrdi, hsaved, hdf, hrR, ⟨by rw [← hsp]; exact hal, hargs, hacc, by rw [← hsp]; exact hg, v, hv', hc⟩, by xnormt; rw [hrdi]⟩
      · rw [cuts_mem_memo]
        xnormt
        simp only [noccGoC, KWalkCells]
        rw [← h14, ← h15]
        xsep hm
      · show 2 < 3
        decide
  ·
    rename_i hg h2 h4 h5 h6 h7 h8 h11 _
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.w.c ?_ ?_ ?_ ?_ (KAfter.refl hmo) ?_ hm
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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt'
    have hres : noccV x s.regs.rdi.toBitVec.toNat = false := by
      simp only [noccV, hv0, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.w.c ?_ ?_ ?_ ?_ (KAfter.refl hmo) ?_ hm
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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hgh'
    have hres : noccV x s.regs.rdi.toBitVec.toNat = false := by
      simp only [noccV, hv0, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.w.c ?_ ?_ ?_ ?_ (KAfter.refl hmo) ?_ hm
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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hge' hlt'
    have hres : noccV x s.regs.rdi.toBitVec.toNat = true := by
      simp only [noccV, hv0, Bool.and_eq_true, decide_eq_true_eq]; omega
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.w.c ?_ ?_ ?_ ?_ (KAfter.refl hmo) ?_ hm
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
    have hlo16 : x.w.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by rw [← hsp]; omega
    have hlo16' : x.w.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by omega
    rw [← hsp, area_top2 x.w.lo s.regs.rsp.toBitVec hlo16']
    rw [hf]
    xcallHe hlps with ({ p := x.p, as := x.as, h := BitVec.ofNat 32 c } : ConLecheX86.Prove.F9.LpsHas.Args)
      (frame := F)
    case hd => omega
    case hmem =>
      simp only [lpsHasC]
      xnormt
      xent
    case hal =>
      xnormt
      bv_omega
    case hdf => xn hdf
    case hargs =>
      simp only [lpsHasC]
      xnormt
      refine ⟨by rw [hbx, hrbx], by rw [hbp, hrbp], ?_, hasl⟩
      apply BitVec.eq_of_toNat_eq
      simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_zero]
      all_goals omega
    case hacc => exact hP
    case hstk =>
      xnormt
      exact (hSA.below (n := 16) (by omega)).guard (slack := 0) (by
        have e : (s.regs.rsp.toBitVec - BitVec.ofNat 64 16).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        rw [e]; omega)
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
      refine go_ret x.w.c ?_ ?_ ?_ ?_ (KAfter.refl hmo) ?_ ?_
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
        simp only [KWalkCells]
        xsep hm

set_option maxHeartbeats 1000000 in
theorem r_put {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (pl : Place) :
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) (.put c pl) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hpl, haf⟩, ⟨hal, hargs, hacc, hlim, -⟩, hres⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, hasl, hr12, hr13⟩ := id hargs
  obtain ⟨⟨hB, hS, ⟨hwn, hgeo, hwk2⟩, hSA⟩, hP⟩ := id hacc
  obtain ⟨hmo, hslack⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hlo32 : x.w.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hWs : WrOK s.regs.rsp.toBitVec 32 :=
    hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hRs : RdOK s.regs.rsp.toBitVec 32 := RdOK.of_wr hWs
  rw [← h14] at hwn hwk2
  simp only [MissMem]
  xstep 4
  refine wpS_putK1 (c := c) (i := pl) (F := ?F) (S := s.regs.r14.toBitVec) rfl haf.memo.ok hpl rfl hwn hwk2 ?hF ?_
  case hF => xent
  xrun hk
  xend
  have hm2 : m ⊨ MissMem x R ra (keyA x t) pl (putK c pl (keyA x t) (BitVec.setWidth 32 (s.regs.rax.toBitVec + 1#64))) s := by
    simp only [MissMem]
    xsep hm
  refine go_ret _ ?_ hdf hsaved Kept.intro (haf.put hpl (keyA_of hmo h32) (keyA_put hmo h32 (kept_add hres))) hres (missMem_ret hlo32 hsp h14 h15 hm2)
  xnormt; rw [hsp]; bv_omega

set_option maxHeartbeats 1000000 in
theorem wpS_kid {rest : Program} {Q0 : MachineData → Prop} {T : MachineState → Prop} {n : Nat} (ih : Met n)
    {x : NArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {c : NumSt} {pl : Place} {e : Nat} {P : SepProp}
    (hvis : Vis (n + 1) x t) (hin : Inner x t s c pl) (hdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 e) (he : e < t.regs.rdi.toBitVec.toNat) (hve : (x.w.st.viewE? e).isSome)
    (hP : P ⊢ MissMem x R ra (keyA x t) pl c s) (hT : ∀ st, Fin (n + 1) x R ra t st → T st)
    (h : ∀ (s' : MachineData) (c' : NumSt), Inner x t s' c' pl → s'.regs.rax.toBitVec = (if noccV x e then 1#64 else 0#64) →
      wpS rest Q0 (fun a s' => Runs a s' T) s' (Satisfies (MissMem x R ra (keyA x t) pl c' s'))) :
    wpS (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "ib_nest_occ_go") .after_current_instruction)))) :: rest) Q0 (fun a s' => Runs a s' T) s (Satisfies P) := by
  obtain ⟨hal, hargs, hacc, hlim, -⟩ := hvis
  obtain ⟨hsp, hsaved, hdf, hpl, haf⟩ := hin
  obtain ⟨hwf, har, hn, h32, -, hwk, hrbx, hrbp, hasl, hr12, hr13⟩ := id hargs
  obtain ⟨⟨hB, hS, hN, hSA⟩, hPx⟩ := id hacc
  have hslack := hwk.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hlo32 : x.w.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hs24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e32 : t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; bv_omega
  have hSA' : StackArea x.w.lo (s.regs.rsp.toBitVec - 8#64) := e32 ▸ hSA.below (n := 32) (by omega)
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp8 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
  have heN : (BitVec.ofNat 64 e).toNat = e := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wpS_conseq (fun m hm => Satisfies.mono hP hm) ?_
  simp only [MissMem]
  refine wpS_callW ?htgt ih (x := x.now c) (D := 8) (F := memRegion s.regs.rsp.toBitVec 8 ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ pl.off) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R) (by decide) (by decide) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
  case htgt => xtgt
  case hmem =>
    simp only [noccGoC, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8]
    xent
  case hal => rw [hs24]; omega
  case hdf => exact hdf
  case hargs =>
    simp only [noccGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, now_ok hwk haf, by rw [hbx, hrbx], by rw [hbp, hrbp], hasl, by rw [h12, hr12], by rw [h13, hr13]⟩
    · rw [hdi, heN]; omega
    · rw [hdi, heN]; omega
    · rw [hdi, heN]; exact hve
  case hacc =>
    simp only [noccGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8, h14, h15]
    exact ⟨⟨hB, hS, hN, hSA'⟩, hPx⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8]
    exact hSA'.guard (by rw [hs8]; omega)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends h14 h15 Kept.intro
    repeat (first | exact Runs.done (hT _ (go_end hg hm')) | replace hm' := any_absorb hm')
  case hway =>
    intro m ra' st hw
    have hlo24 : x.w.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    refine Runs.done (hT _ (Or.inr (Own.up (x := x.w) (ra := ra) hw (noccQ_now haf.memo.num) (by show (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) = _; rw [h15]) rfl haf h14 h15 Kept.intro hlo24 ?_)))
    rw [hsp, show t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 by bv_omega, show t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 by bv_omega,
      show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec by bv_omega]
    exact entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) (up3r hlo32)
  case hret =>
    intro s'' hres
    refine wpS_open0 (fun c' hφ => ?_)
    simp only [KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 8#64 from rfl, hsp8]
    have hres' : s''.regs.rax.toBitVec = if noccV x e then 1#64 else 0#64 := by
      have h := hres
      simp only [noccGoC] at h
      xnorm_at h
      rw [hdi, heN] at h
      exact h
    refine wpS_conseq (fun m hm => ?_) (h _ c' ⟨hsp, hsaved, ?_, hpl, now_after haf hφ⟩ hres')
    · simp only [MissMem, afterCall]
      xsep hm
    · first | exact hdf | rfl

theorem Inner.rd {n : Nat} {x : NArgs} {t s : MachineData} {c : NumSt} {pl : Place} (h : Inner x t s c pl) (hv : Vis (n + 1) x t) : RdOK s.regs.rsp.toBitVec 32 := by
  obtain ⟨-, hargs, ⟨⟨-, -, -, hSA⟩, -⟩, hlim, -⟩ := hv
  have hslack := hargs.2.2.2.2.2.1.2
  have hr8 := t.regs.rsp.toBitVec.isLt
  exact RdOK.of_wr (hSA.2.2.within (by rw [h.sp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega))

theorem Inner.rdB {n : Nat} {x : NArgs} {t s : MachineData} {c : NumSt} {pl : Place} (h : Inner x t s c pl) (hv : Vis (n + 1) x t) :
    RdOK s.regs.r15.toBitVec (4 * x.w.ws.length) := by
  rw [h.saved.2.2.2.2.2]; exact hv.acc.1.1

theorem cuts_pre_put (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (pl : Place) :
    (cuts n x R ra t).pre (.put c pl) s = (Inner x t s c pl ∧ Vis n x t ∧
        s.regs.rax.toBitVec = if noccV x t.regs.rdi.toBitVec.toNat then 1#64 else 0#64) := rfl

theorem cuts_mem_put (n : Nat) (x : NArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (pl : Place) (m : DataMem) :
    (cuts n x R ra t).mem (.put c pl) s m = SepProp.Satisfies (MissMem x R ra (keyA x t) pl c s) m := rfl

set_option maxHeartbeats 1600000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : Met n)
    (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (pl : Place) :
    (cuts (n + 1) x R ra t).Region (Fin (n + 1) x R ra t) (.miss c pl) := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hrR, hvis, hrax, hrdx, hrcx, hpl, haf⟩ := hpre
  obtain ⟨hal, hargs, hacc, hgd, v, hv, hcomp⟩ := id hvis
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx, hrbp, hasl, hr12, hr13⟩ := id hargs
  obtain ⟨⟨hB, hS, hN, hSA⟩, hP⟩ := id hacc
  obtain ⟨hmo, hslack⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hlow : BitVec.setWidth 64 (BitVec.setWidth 32 (keyA x t)) = s.regs.rdi.toBitVec := by rw [hrdi]; exact keyA_low hmo h32
  rw [← h15] at hB
  rw [← hsp] at hSA hgd
  rw [← hrdi] at h32 hv hrax
  have hlen := har.len
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hv
  have hw3 : 3 ≤ (Node.e v).units := by
    have := words_e_ge v; unfold Node.units; split <;> omega
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.w.ws.length := hs2
  have hix : s.regs.rdi.toBitVec.toNat < x.w.ws.length := by omega
  have htag := viewE_tag har hv
  simp only [noccGoC, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  have hlo32 : x.w.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
  rw [area_top4 x.w.lo s.regs.rsp.toBitVec hlo32]
  have hWst : WrOK x.w.lo (s.regs.rsp.toBitVec.toNat + 8 - x.w.lo.toNat) := hSA.2.2
  have hsp32 : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
  have hsp16 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
  have hsp8 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
  have hsp0 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by bv_omega
  have hsp24 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hsp]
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
    have hes' : e < s.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) he3'
    have hfv : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 e :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack (viewE_fields har hv).1 (by omega) (by omega)).2 (by omega)
    have hu8 : (Node.e (.proj sn i e)).units = 8 := rfl
    have hix3 : s.regs.rdi.toBitVec.toNat + 3 < x.w.ws.length := by omega
    have hval : noccV x t.regs.rdi.toBitVec.toNat = noccV x e := by rw [← hrdi]; exact noccP_proj hv hes'
    xrun hk
    rw [hfv]
    refine wpS_kid (R := R) (ra := ra) (c := c) (pl := pl) (e := e) ih hvis ⟨hsp24, hsaved, hdf, hpl, haf⟩ rfl (by rw [← hrdi]; exact hes') hes ?hP (fun st h => Or.inl h)
      (fun s1 c1 hin1 hax1 => ?_)
    case hP => simp only [MissMem]; rw [hsp32, hsp16, hsp8, hsp0, hrdx, hrcx]; xent
    simp only [MissMem]
    xrun hk
    xcutm (Cut.put c1 pl)
    · rw [cuts_pre_put]
      refine ⟨⟨hin1.sp, hin1.saved, hin1.df, hin1.pl, hin1.after⟩, hvis, ?_⟩
      rw [hval]; exact hax1
    · rw [cuts_mem_put]
      simp only [MissMem]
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
    have hfl : f < s.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3'
    have hal' : a < s.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ha3'
    have hval : noccV x t.regs.rdi.toBitVec.toNat = (noccV x f || noccV x a) := by
      rw [← hrdi]; exact noccP_two hv hk2 hfl hal'
    have hfv : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = BitVec.ofNat 64 f := unit64 hfv0.1 (by omega)
    have hav : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 a := unit64 hfv0.2 (by omega)
    rw [hfv]
    refine wpS_kid (R := R) (ra := ra) (c := c) (pl := pl) (e := f) ih hvis ⟨hsp24, hsaved, hdf, hpl, haf⟩ rfl (by rw [← hrdi]; exact hfl) hfs ?hP (fun st h => Or.inl h)
      (fun s1 c1 hin1 hax1 => ?_)
    case hP => simp only [MissMem]; rw [hsp32, hsp16, hsp8, hsp0, hrdx, hrcx]; xent
    have hR1 := hin1.rd hvis
    have hB1 := hin1.rdB hvis
    simp only [MissMem]
    xstep 1
    xstep 1
    ·
      have hf1 : noccV x f = true := ans_true hax1 (by assumption)
      xcutm (Cut.put c1 pl)
      · rw [cuts_pre_put]
        refine ⟨⟨hin1.sp, hin1.saved, hin1.df, hin1.pl, hin1.after⟩, hvis, ?_⟩
        rw [hval, hf1]; rw [hf1] at hax1; exact hax1
      · rw [cuts_mem_put]
        simp only [MissMem]
        xsep hm
      · show 0 < 1
        decide
    ·
      have hf0 : noccV x f = false := ans_false hax1 (by assumption)
      xstep 1
      rw [hlow]
      xrun hk
      rw [hav]
      refine wpS_kid (R := R) (ra := ra) (c := c1) (pl := pl) (e := a) ih hvis ⟨hin1.sp, hin1.saved, hin1.df, hin1.pl, hin1.after⟩ rfl (by rw [← hrdi]; exact hal') has ?hP2
        (fun st h => Or.inl h) (fun s2 c2 hin2 hax2 => ?_)
      case hP2 => simp only [MissMem]; xent
      simp only [MissMem]
      xrun hk
      xcutm (Cut.put c2 pl)
      · rw [cuts_pre_put]
        refine ⟨⟨hin2.sp, hin2.saved, hin2.df, hin2.pl, hin2.after⟩, hvis, ?_⟩
        rw [hval, hf0, Bool.false_or]; exact hax2
      · rw [cuts_mem_put]
        simp only [MissMem]
        xsep hm
      · show 0 < 1
        decide
  ·
    rename_i h8
    rw [hrax] at h8
    obtain ⟨tt, vv, bb, rfl⟩ := let_shape hcomp htag h8
    obtain ⟨hfv1', hfv3'⟩ := viewE_fields har hv
    have hw4 : (Node.e (.letE tt vv bb)).units = 8 := rfl
    have hix3 : s.regs.rdi.toBitVec.toNat + 6 < x.w.ws.length := by omega
    obtain ⟨hts, hvs, hbs, ht3, hv3, hb3⟩ := echild3 hwf.toWF hv
    have ht3' : (tt : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := ht3
    have hv3' : (vv : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := hv3
    have hb3' : (bb : Nat) + 3 ≤ s.regs.rdi.toBitVec.toNat := hb3
    simp only [Handle] at ht3' hv3' hb3'
    have htl : tt < s.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ht3'
    have hvl : vv < s.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hv3'
    have hbl : bb < s.regs.rdi.toBitVec.toNat := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hb3'
    have hval : noccV x t.regs.rdi.toBitVec.toNat = (noccV x tt || noccV x vv || noccV x bb) := by
      rw [← hrdi]; exact noccP_let hv htl hvl hbl
    have hfv1 : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 tt :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack hfv1' (by omega) (by omega)).1 (by omega)
    have hfv2 : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 vv :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack hfv1' (by omega) (by omega)).2 (by omega)
    have hfv3 : BitVec.setWidth 64 (x.w.ws.getD (s.regs.rdi.toBitVec.toNat + 6) 0#32) = BitVec.ofNat 64 bb :=
      unit64 (ConLecheX86.Prove.Store.u64At_pack hfv3' (by omega) (by decide)).1 (by omega)
    rw [hfv1]
    refine wpS_kid (R := R) (ra := ra) (c := c) (pl := pl) (e := tt) ih hvis ⟨hsp24, hsaved, hdf, hpl, haf⟩ rfl (by rw [← hrdi]; exact htl) hts ?hP (fun st h => Or.inl h)
      (fun s1 c1 hin1 hax1 => ?_)
    case hP => simp only [MissMem]; rw [hsp32, hsp16, hsp8, hsp0, hrdx, hrcx]; xent
    have hR1 := hin1.rd hvis
    have hB1 := hin1.rdB hvis
    simp only [MissMem]
    xstep 1
    xstep 1
    ·
      have hf1 : noccV x tt = true := ans_true hax1 (by assumption)
      xcutm (Cut.put c1 pl)
      · rw [cuts_pre_put]
        refine ⟨⟨hin1.sp, hin1.saved, hin1.df, hin1.pl, hin1.after⟩, hvis, ?_⟩
        rw [hval, hf1]; rw [hf1] at hax1; exact hax1
      · rw [cuts_mem_put]
        simp only [MissMem]
        xsep hm
      · show 0 < 1
        decide
    ·
      have hf0 : noccV x tt = false := ans_false hax1 (by assumption)
      xstep 1
      rw [hlow]
      xrun hk
      rw [hfv2]
      refine wpS_kid (R := R) (ra := ra) (c := c1) (pl := pl) (e := vv) ih hvis ⟨hin1.sp, hin1.saved, hin1.df, hin1.pl, hin1.after⟩ rfl (by rw [← hrdi]; exact hvl) hvs ?hP2
        (fun st h => Or.inl h) (fun s2 c2 hin2 hax2 => ?_)
      case hP2 => simp only [MissMem]; xent
      have hR2 := hin2.rd hvis
      have hB2 := hin2.rdB hvis
      simp only [MissMem]
      xstep 1
      xstep 1
      ·
        have hv1 : noccV x vv = true := ans_true hax2 (by assumption)
        xcutm (Cut.put c2 pl)
        · rw [cuts_pre_put]
          refine ⟨⟨hin2.sp, hin2.saved, hin2.df, hin2.pl, hin2.after⟩, hvis, ?_⟩
          rw [hval, hf0, hv1]; rw [hv1] at hax2; exact hax2
        · rw [cuts_mem_put]
          simp only [MissMem]
          xsep hm
        · show 0 < 1
          decide
      ·
        have hv0 : noccV x vv = false := ans_false hax2 (by assumption)
        xstep 1
        rw [hlow]
        xrun hk
        rw [hfv3]
        refine wpS_kid (R := R) (ra := ra) (c := c2) (pl := pl) (e := bb) ih hvis ⟨hin2.sp, hin2.saved, hin2.df, hin2.pl, hin2.after⟩ rfl (by rw [← hrdi]; exact hbl) hbs ?hP3
          (fun st h => Or.inl h) (fun s3 c3 hin3 hax3 => ?_)
        case hP3 => simp only [MissMem]; xent
        simp only [MissMem]
        xrun hk
        xcutm (Cut.put c3 pl)
        · rw [cuts_pre_put]
          refine ⟨⟨hin3.sp, hin3.saved, hin3.df, hin3.pl, hin3.after⟩, hvis, ?_⟩
          rw [hval, hf0, hv0, Bool.false_or, Bool.false_or]; exact hax3
        · rw [cuts_mem_put]
          simp only [MissMem]
          xsep hm
        · show 0 < 1
          decide

theorem noccGo_met {k : Nat} (hk : XInfixAt code k)
    (hlps : lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) (look : KLookRuns) :
    ∀ n, Met n
  | 0 => by
    intro x R ra t _ hargs
    exact absurd hargs.2.2.1 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) x R ra t).runs_label
      (fun
        | .entry => r_entry hk n hlps x R ra t
        | .memo => r_memo hk look n x R ra t
        | .miss c pl => r_miss hk n (noccGo_met hk hlps look n) x R ra t c pl
        | .put c pl => r_put hk n x R ra t c pl)
      .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk.ret (by decide)⟩
      hmem

end ConLecheX86.F2.Prove.F11.NestOccGo
