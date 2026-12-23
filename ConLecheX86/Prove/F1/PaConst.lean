import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.F1.ListBuf
import ConLecheX86.Prove.F1.PaBVar
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.GenMakersVC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.ListBuf

namespace ConLecheX86.Prove.F1.PaConst

def b0 : Program := ⸨prog|
pa_const:
  movq 1064(%r14), %rax
  cmpq %rax, %rdi
  jne cl_decline
  cmpq 1072(%r14), %rdi
  jae cl_decline
  cmpq 1048(%r14), %rsi
  jae cl_reject
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq 1024(%r14), %rax
  movl (%rax,%rsi,4), %ebx
  movq %rdx, %rbp
  movq %rcx, %r12
  movq 1056(%r14), %r8
  movq 1032(%r14), %r9
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
pa_const__loop:
  cmpq %r12, %rcx
  jae pa_const__done
  movq (%rbp,%rcx,8), %rax
  cmpq %r8, %rax
  jae pa_const__undef
  movl (%r9,%rax,4), %eax
  movl %eax, (%rbp,%rcx,4)
  addq $1, %rcx
  jmp pa_const__loop⸩

def b2 : Program := ⸨prog|
pa_const__done:
  movq %rbp, %rdi
  movq %r12, %rsi
  callq st_mk_llist
  movl %ebx, %edi
  movl %eax, %esi
  callq st_mk_const
  popq %r12
  popq %rbp
  popq %rbx
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 1064(%r14)
  retq⸩

def b3 : Program := ⸨prog|
pa_const__undef:
  popq %r12
  popq %rbp
  popq %rbx
  jmp cl_reject⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-! ## The model -/

def regs : ExprRec → MachineData → Prop
  | .const n us, t => t.regs.rsi.toBitVec.toNat = n ∧ t.regs.rcx.toBitVec.toNat = us.length ∧
      8 * us.length < 2 ^ 64 ∧ ∀ u ∈ us, u < 2 ^ 64
  | _, _ => False

/-- The scanner's 64-bit words of the level ids. -/
def ids64 (us : List Nat) : List (BitVec 64) := us.map (BitVec.ofNat 64)

/-- The handles of the first `i` level ids, as the map's cells hold them. -/
def hsOf (m : MapImg) (us : List Nat) (i : Nat) : List (BitVec 32) :=
  (us.take i).map (fun u => m.cells.getD u 0#32)

theorem mapM_lk {a : Array Handle} : ∀ {us : List Nat}, (∀ u ∈ us, u < a.size) →
    us.mapM (lk a) = .ok (us.map (fun u => a[u]?.getD 0))
  | [], _ => rfl
  | u :: us, h => by
    have hu : u < a.size := h u (List.mem_cons_self ..)
    have ih := mapM_lk (us := us) (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [List.mapM_cons, ih]
    simp only [lk, Array.getElem?_eq_getElem hu, bind, Except.bind, List.map_cons, Option.getD_some]
    rfl

/-- A handle that decodes as a level list is live. -/
theorem live_of_decodeLs {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) :
    ∃ v, st.node? h = some (.ls v) := by
  have hne : st.viewLs? h ≠ none := by
    intro h0
    rw [Store.decodeLs, h0] at hd
    simp at hd
  unfold Store.viewLs? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

/-- The handles the machine hands to `st_mk_llist` are M5's `us.mapM (lk levels)`. -/
theorem hsOf_toNat {a : Array Handle} {m : MapImg} {nn cap : Nat} (h : MapOK a m nn cap) {us : List Nat}
    (hus : ∀ u ∈ us, u < a.size) :
    (hsOf m us us.length).map (·.toNat) = us.map (fun u => a[u]?.getD 0) := by
  simp only [hsOf, List.take_length, List.map_map]
  apply List.map_congr_left
  intro u hu
  simp only [Function.comp, Array.getElem?_eq_getElem (hus u hu), Option.getD_some]
  exact h.cell u (hus u hu)

/-- Every handle handed to `st_mk_llist` decodes as a level. -/
theorem hsOf_dec {p : PState} {m : MapImg} {nn cap : Nat} (h : MapOK p.levels m nn cap)
    (hd : Link.Parse.AllDec p.st.decodeL p.levels) {us : List Nat} (hus : ∀ u ∈ us, u < p.levels.size) :
    ∀ v ∈ hsOf m us us.length, (p.st.decodeL v.toNat).isSome := by
  intro v hv
  simp only [hsOf, List.take_length, List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  rw [h.cell u (hus u hu)]
  exact hd _ (Array.getElem_mem (hus u hu))

theorem toNat_sw32 {v : BitVec 64} (h : v.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem toNat_sw32' (c : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 c))).toNat = c.toNat := by
  have := c.isLt
  rw [toNat_sw32 (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact this),
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

variable [XHost]

/-- The callee's stack at a call made 32 bytes below the applier's entry (three pushes and the call). -/
theorem StackAt.call32 {d : Nat} {r : BitVec 64} (h : StackAt (d + 32) r) (hd : d + 32 < 2 ^ 64) :
    StackAt d (r - 32#64) := by
  have e : r - 32#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 32) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; bv_omega
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

omit [XHost] in
/-- The grant below the three slots: the call's return slot and the callee's grant. -/
theorem grant_call (r : BitVec 64) (dg : Nat) (hd : dg + 8 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 8)) (dg + 8) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dg) dg := by
  rw [memRegion_split_top (n := 8) (by omega) hd, show dg + 8 - 8 = dg by omega]
  have hb : r - BitVec.ofNat 64 8 = r - 8#64 := rfl
  have hc : r - BitVec.ofNat 64 (dg + 8) = r - 8#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
  rw [hb, hc]

omit [XHost] in
/-- The applier's grant of `dg + 32` bytes below its entry `rsp` (`r + 24`): the three slots, the call's return
slot, the callee's grant. -/
theorem grant_fin (r : BitVec 64) (dg : Nat) (hd : dg + 32 < 2 ^ 64) :
    memRegion (r + 24#64 - BitVec.ofNat 64 (dg + 32)) (dg + 32) =
      memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion r 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dg) dg))) := by
  have h1 := memRegion_split_top (r := r + 24#64) (n := 8) (d := dg + 32) (by omega) hd
  have h2 := memRegion_split_top (r := r + 16#64) (n := 8) (d := dg + 24) (by omega) (by omega)
  have h3 := memRegion_split_top (r := r + 8#64) (n := 8) (d := dg + 16) (by omega) (by omega)
  have h4 := memRegion_split_top (r := r) (n := 8) (d := dg + 8) (by omega) (by omega)
  have e1 : r + 24#64 - BitVec.ofNat 64 (dg + 32) = r + 16#64 - BitVec.ofNat 64 (dg + 24) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
  have e2 : r + 16#64 - BitVec.ofNat 64 (dg + 24) = r + 8#64 - BitVec.ofNat 64 (dg + 16) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
  have e3 : r + 8#64 - BitVec.ofNat 64 (dg + 16) = r - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
  have a1 : r + 24#64 - BitVec.ofNat 64 8 = r + 16#64 := by bv_omega
  have a2 : r + 16#64 - BitVec.ofNat 64 8 = r + 8#64 := by bv_omega
  have a3 : r + 8#64 - BitVec.ofNat 64 8 = r := by bv_omega
  rw [h1, show dg + 32 - 8 = dg + 24 by omega, a1, e1, h2, show dg + 24 - 8 = dg + 16 by omega, a2, e2, h3,
    show dg + 16 - 8 = dg + 8 by omega, a3, e3, grant_call r dg (by omega)]

omit [XHost] in
/-- The memory at the return: the slots and the callee's pieces as the applier's grant, the rewritten buffer as
its bytes. -/
theorem fin_mem {r A : BitVec 64} {dg c : Nat} {hs : List (BitVec 32)} {a b d w : BitVec 64}
    {S Vc I R : SepProp} (hl : hs.length = c) (hb : 8 * c < 2 ^ 64) (hd : dg + 32 < 2 ^ 64) :
    ((r + 24#64) ↦₆₄ w) ∗ (((r + 16#64) ↦₆₄ d) ∗ (((r + 8#64) ↦₆₄ b) ∗ ((r ↦₆₄ a) ∗
      (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dg) dg)))) ∗
      ((S ∗ (Vc ∗ (I ∗ ((A ↦₃₂* hs) ∗ memRegion (A + BitVec.ofNat 64 (4 * c)) (4 * c))))) ∗ R) ⊢
    memRegion (r + 24#64) 8 ∗ memRegion (r + 24#64 - BitVec.ofNat 64 (dg + 32)) (dg + 32) ∗
      ((S ∗ (Vc ∗ (I ∗ memRegion A (8 * c)))) ∗ R) := by
  rw [grant_fin r dg hd]
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono ?_
    (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_)))))
  · exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))
  · have h := LB_region (A := A) (ws := List.replicate c 0#64) (hs := hs) (by simp [hl]) (by simp; omega)
    rw [LB_full (by simp [hl])] at h
    simp only [List.length_replicate] at h
    exact h

/-- The caller's buffer: the level ids as 64-bit words at `rdx`. -/
def buf : ExprRec → MachineData → SepProp
  | .const _ us, t => t.regs.rdx.toBitVec ↦₆₄* ids64 us
  | _, _ => emp

/-- The buffer given back: its bytes, owned (rewritten in place, contents not specified). -/
def bufOut : ExprRec → MachineData → SepProp
  | .const _ us, t => memRegion t.regs.rdx.toBitVec (8 * us.length)
  | _, _ => emp

/-- The buffer's access fact: its bytes may be written. -/
def bufAcc : ExprRec → MachineData → Prop
  | .const _ us, t => WrOK t.regs.rdx.toBitVec (8 * us.length)
  | _, _ => True

inductive Cut | entry | loop (i : Nat) | done

omit [XHost] in
theorem hsOf_succ (m : MapImg) {us : List Nat} {i : Nat} (hi : i < us.length) :
    hsOf m us (i + 1) = hsOf m us i ++ [m.cells.getD us[i] 0#32] := by
  simp only [hsOf, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.map_cons, List.map_nil]

omit [XHost] in
theorem take_succ_lt {us : List Nat} {i b : Nat} (hi : i < us.length) (h : ∀ u ∈ us.take i, u < b)
    (hu : us[i] < b) : ∀ u ∈ us.take (i + 1), u < b := by
  intro u hu'
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mem_append, List.mem_singleton] at hu'
  rcases hu' with h1 | h1
  · exact h u h1
  · rw [h1]; exact hu

/-- A load the proof states itself, given to the stepper as an assumption (the memory assertion as in the goal). -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

omit [XHost] in
/-- A 32-bit load of cell `j` of a list of 32-bit cells, its value as the cell. -/
theorem rd32_at {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat} (h : P ⊢ (a ↦₃₂* vs) ∗ F)
    (hk : (ea - a).toNat = 4 * j) (hj : j < vs.length) : MemRd (Satisfies P) ea .W32 (vs.getD j 0#32) := by
  have := MemRd.of_words32_in h hk (by omega) (by omega : 4 * j / 4 < vs.length)
  rwa [show 4 * j / 4 = j by omega] at this

/-- A store the proof states itself, given to the stepper as an assumption. -/
theorem wpS_wr {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop} (hw : MemWr (Satisfies P) a w v M)
    (k : MemWr (Satisfies P) a w v M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hw

omit [XHost] in
theorem regs_const {r : ExprRec} {t : MachineData} (h : regs r t) : ∃ n us, r = .const n us := by
  cases r <;> simp only [regs] at h
  exact ⟨_, _, rfl⟩

end ConLecheX86.Prove.F1.PaConst
