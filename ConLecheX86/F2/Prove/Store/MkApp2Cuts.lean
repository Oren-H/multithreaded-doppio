import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import X86WP.Heap.FieldBytes
import ConLecheX86.Hand.F2.HdrMask5

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Hand.Prove.Store.HotSeq

namespace ConLecheX86.F2.Prove.Store.MkApp

variable [XHost]

/-- The cuts of `st_mk_app`. -/
inductive Cut | entry | tab | probe | miss (d : Nat) | beh | new

/-- The registers every probe cut keeps: the caller's frame, the key in `r9`, T_APP's base in `r8`. -/
def ProbeRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.r9.toBitVec = x.k ∧ s.regs.r8.toBitVec = x.img.tapp.base

/-- The probes before `d` met occupied slots whose node is not `app f a`. -/
def Before (x : Args) (d : Nat) : Prop :=
  ∀ e, e < d → x.img.tapp.slot (x.slotAt e) ≠ 0 ∧ NotApp x.img.us (x.img.tapp.slot (x.slotAt e)) x.f x.a

/-- What the two registers of a walker that counts the slots hold after `d` steps: the running key and the count. -/
def Walk (x : Args) (d : Nat) (s : MachineData) : Prop :=
  s.regs.r11.toBitVec = runKey4 x.k d ∧ BitVec.setWidth 32 s.regs.rcx.toBitVec = left4 d

omit [XHost] in
/-- No place ends: one slot further. -/
theorem step_on {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st : Store} {g : HotImg} (ht : HotOKs keyOf Ex st g) {k r : BitVec 64} {n : Nat}
    (hr : r.toNat = slotSeq g k n) (h : (BitVec.setWidth 8 (left4 (n + 1)) &&& 3#8 == 0#8) = false) :
    ((r + 1#64) &&& BitVec.ofNat 64 (g.n - 1)).toNat = slotSeq g k (n + 1) ∧ runKey4 k n = runKey4 k (n + 1) := by
  have h4 := fun e => beq_eq_false_iff_ne.mp h ((left4_low2 _).mpr e)
  exact ⟨ht.on_step hr (Or.inl h4), (runKey4_on k (Or.inl h4)).symm⟩

omit [XHost] in
/-- The last place ends: one slot further. -/
theorem step_ring {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st : Store} {g : HotImg} (ht : HotOKs keyOf Ex st g) {k r : BitVec 64} {n : Nat}
    (hr : r.toNat = slotSeq g k n) (h32 : n + 1 < 2 ^ 32) (h : BitVec.setWidth 8 (left4 (n + 1)) &&& 3#8 = 0#8) (ha : (256#32).ult (left4 (n + 1)) = true) :
    ((r + 1#64) &&& BitVec.ofNat 64 (g.n - 1)).toNat = slotSeq g k (n + 1) ∧ runKey4 k n = runKey4 k (n + 1) := by
  have hn := (left4_above ((left4_low2 _).mp h) (Nat.succ_pos n) h32).mp (by simpa only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] using ha)
  exact ⟨ht.on_step hr (Or.inr hn), (runKey4_on k (Or.inr hn)).symm⟩

omit [XHost] in
/-- A place ends and is not the last one: the running key at the next. -/
theorem step_key {k r : BitVec 64} {n : Nat} (hr : r = runKey4 k n) (h32 : n + 1 < 2 ^ 32) (h : BitVec.setWidth 8 (left4 (n + 1)) &&& 3#8 = 0#8)
    (ha : (256#32).ult (left4 (n + 1)) = false) : r * 11400714819323198485#64 = runKey4 k (n + 1) := by
  have h4 := (left4_low2 _).mp h
  have hn := fun e => (decide_eq_false_iff_not.mp ha) ((left4_above h4 (Nat.succ_pos n) h32).mpr e)
  rw [hr, BitVec.mul_comm]
  exact runKey4_far k h4 (Nat.lt_of_not_le hn)

omit [XHost] in
/-- The next place is one of the near ones: `mulq S_TAPP_NEAR`. -/
theorem step_near {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st : Store} {g : HotImg} (ht : HotOKs keyOf Ex st g) {k r : BitVec 64} {n : Nat}
    (hr : r = runKey4 k (n + 1)) (h32 : n + 1 < 2 ^ 32) (h : BitVec.setWidth 8 (left4 (n + 1)) &&& 3#8 = 0#8) (ha : (256#32).ult (left4 (n + 1)) = false)
    (hb : (left4 (n + 1)).ult 248#32 = false) : (BitVec.ofInt 64 ((BitVec.unsigned r * (BitVec.ofNat 64 g.near).unsigned) >>> 64)).toNat = slotSeq g k (n + 1) := by
  have h4 := (left4_low2 _).mp h
  have hn := fun e => (decide_eq_false_iff_not.mp ha) ((left4_above h4 (Nat.succ_pos n) h32).mpr e)
  have hb' := fun e => (decide_eq_false_iff_not.mp hb) ((left4_near (Nat.lt_of_not_le hn) h4).mpr e)
  exact ht.near_step hr h4 (Nat.le_of_not_lt hb')

omit [XHost] in
/-- The next place is none of the near ones: `mulq S_TAPP_CAP`. -/
theorem step_far {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st : Store} {g : HotImg} (ht : HotOKs keyOf Ex st g) {k r : BitVec 64} {n : Nat}
    (hr : r = runKey4 k (n + 1)) (h32 : n + 1 < 2 ^ 32) (h : BitVec.setWidth 8 (left4 (n + 1)) &&& 3#8 = 0#8) (ha : (256#32).ult (left4 (n + 1)) = false)
    (hb : (left4 (n + 1)).ult 248#32 = true) : (BitVec.ofInt 64 ((BitVec.unsigned r * (BitVec.ofNat 64 g.limit).unsigned) >>> 64)).toNat = slotSeq g k (n + 1) := by
  have h4 := (left4_low2 _).mp h
  have hn := fun e => (decide_eq_false_iff_not.mp ha) ((left4_above h4 (Nat.succ_pos n) h32).mpr e)
  exact ht.far_step hr h4 ((left4_near (Nat.lt_of_not_le hn) h4).mp (of_decide_eq_true hb)) (Nat.lt_of_not_le hn)

/-- What every cut of the table's probe may access, the store's bytes and the return cell; and what the tests before the table
left: the node behind the younger child is not `app f a`. -/
def CutAcc (x : Args) (s : MachineData) : Prop :=
  StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ RdOK s.regs.rsp.toBitVec 8 ∧ NotBehind x

/-- What the cuts before the table keep: the caller's frame and the key in `r9`. -/
def KeyRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.r9.toBitVec = x.k

/-- The cut table of `st_mk_app`. -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "st_mk_app" | .probe => "st_mk_app__probe"
      | .miss _ => "st_mk_app__miss" | .tab => "st_mk_app__ntab" | .beh => "st_mk_app__nbeh" | .new => "st_mk_app_new"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        mkAppC2.args x s ∧ mkAppC2.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .tab => fun s => KeyRegs x t s ∧ s.regs.rdi.toBitVec.toNat = x.f ∧ s.regs.rsi.toBitVec.toNat = x.a * 2 ^ 32 ∧ CutAcc x s
    | .beh => fun s => KeyRegs x t s ∧ s.regs.rdi.toBitVec.toNat = x.f ∧ s.regs.rsi.toBitVec.toNat = x.a * 2 ^ 32 ∧
        s.regs.rcx.toBitVec.toNat = max x.f x.a + 3 ∧ max x.f x.a + 3 ≠ x.img.top ∧
        (x.img.us.getD (max x.f x.a + 3 + 1) 0#32 = BitVec.ofNat 32 x.f ∧
          x.img.us.getD (max x.f x.a + 3 + 2) 0#32 = BitVec.ofNat 32 x.a) ∧
        StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ RdOK s.regs.rsp.toBitVec 8
    | .new => fun s => KeyRegs x t s ∧ max x.f x.a + 3 = x.img.top ∧
        StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ RdOK s.regs.rsp.toBitVec 8
    | .probe => fun s => ProbeRegs x t s ∧ s.regs.rdi.toBitVec.toNat = x.f ∧ s.regs.rsi.toBitVec.toNat = x.a * 2 ^ 32 ∧
        s.regs.rdx.toBitVec.toNat = x.slotAt 0 ∧ CutAcc x s
    | .miss d => fun s => ProbeRegs x t s ∧ s.regs.rdi.toBitVec.toNat = x.f ∧ s.regs.rsi.toBitVec.toNat = x.a * 2 ^ 32 ∧
        s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ x.img.tapp.slot (x.slotAt d) = 0 ∧
        Before x d ∧ CutAcc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkAppC2.pre x t.noMem ∗ R))
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 4
    | .beh => fun _ => 2 ^ 64 + 3
    | .tab => fun _ => 2 ^ 64 + 2
    | .new => fun _ => 0
    | .probe => fun _ => 2 ^ 64 + 1
    | .miss _ => fun _ => 0

theorem mkAppC2_pre (x : Args) (t : MachineData) :
    mkAppC2.pre x t = StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := rfl

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem mk_exh {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    mkAppRC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨rfl, hsp, h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `st_mk_app`: what the contract's outcome asks, from the result and the memory. -/
theorem mk_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.mkApp2 x.f x.a = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 x.img img' ∧ AppStep x.img img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ R)) :
    mkAppRC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [mkAppRC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (SepProp.pure_intro hres))

/-- `shlq $32, %rsi; leaq (%rsi,%rdi), %r9` is the key `pack f a`: the shifted second child has zero low bits. -/
theorem key_regs_add {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32)
    (ha : a < 2 ^ 32) : y <<< 32 + x = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hx, hy, pack_toNat hf ha, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a * 2 ^ 32 < 2 ^ 64)]
  omega

/-- The second child shifted up by 32 bits (`shlq $32, %rsi`). -/
theorem shl32_toNat {y : BitVec 64} {a : Nat} (hy : y.toNat = a) (ha : a < 2 ^ 32) :
    (y <<< 32).toNat = a * 2 ^ 32 := by
  rw [BitVec.toNat_shiftLeft, hy, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

/-- The second child shifted back (`shrq $32, %rsi`). -/
theorem shr32_toNat {y : BitVec 64} {a : Nat} (hy : y.toNat = a * 2 ^ 32) : (y >>> 32).toNat = a := by
  rw [BitVec.toNat_ushiftRight, hy, Nat.shiftRight_eq_div_pow]
  omega

/-- The key's low half (`movl %r9d, %esi`) is its first child. -/
theorem swk_key_lo {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (pack f a))).toNat = f := by
  have hp : (pack f a).toNat = f + a * 2 ^ 32 := by
    unfold pack; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hp]
  omega

/-- The key's high half (`movq %r9, %rdi; shrq $32, %rdi`) is its second child. -/
theorem swk_key_hi {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) : (pack f a >>> 32).toNat = a := by
  have hp : (pack f a).toNat = f + a * 2 ^ 32 := by
    unfold pack; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  rw [BitVec.toNat_ushiftRight, hp, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
/-- Units `h+1`, `h+2` read as ONE 64-bit word (a probe's `cmpq %r9, 4(..)`, `u64At`) are the key `pack f a`
exactly when they are `f` and `a` (`f < 2 ^ 32`). -/
theorem u64At_key_iff {us : List (BitVec 32)} {h f a : Nat} (hf : f < 2 ^ 32) :
    u64At us (h + 1) = pack f a ↔
      (us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ us.getD (h + 2) 0#32 = BitVec.ofNat 32 a) := by
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · rw [← WordsU.u64At_lo us (h + 1), he, pack_loU]
    · rw [show h + 2 = h + 1 + 1 by omega, ← WordsU.u64At_hi us (h + 1), he, pack_hiU hf]
  · rintro ⟨h1, h2⟩
    exact u64At_eq_packU h1 h2 hf

omit [XHost] in
/-- The 64-bit compare of a probe with the key failed: the slot's node is not `app f a`. -/
theorem notApp_of_ne64 {us : List (BitVec 32)} {h f a : Nat} {r : BitVec 64} (hr : r = pack f a)
    (hf : f < 2 ^ 32) (hne : (u64At us (h + 1) == r) = false) : NotApp us h f a := by
  rintro ⟨h1, h2⟩
  rw [(u64At_key_iff (us := us) (h := h) (a := a) hf).2 ⟨h1, h2⟩, hr] at hne
  simp at hne

/-! ## The header unit of a new app node, as the miss blocks compute it -/

/-- The height class of the new header as the miss block computes it: the masked height field `m` of the child with
the larger low half, plus one class by a 16-bit add whose carry means "saturated", then the saturation cell. -/
def hdrH3 (x y : BitVec 32) : BitVec 32 :=
  if decide (65536 ≤ 4096 + (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true then y
      else x) &&& 61440#32)).toNat) = true then 61440#32
  else BitVec.setWidth 32 ((BitVec.setWidth 64 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true then y
      else x) &&& 61440#32)).replaceLow (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true
      then y else x) &&& 61440#32) + 4096#16))

def hdrApp3 (x y : BitVec 32) : BitVec 32 :=
  BitVec.setWidth 32 ((BitVec.setWidth 64 (if x.ult y = true then y else x)).replaceLow
    (BitVec.setWidth 16 (BitVec.setWidth 64 ((x ||| y) &&& 3840#32) + BitVec.setWidth 64 (hdrH3 x y) + 5#64)))

theorem hdrH3_eq (x y : BitVec 32) : hdrH3 x y = hdrC x y := by
  have hH : (61440#32).toNat = 61440 := by decide
  have ex : (x &&& 61440#32).toNat = 4096 * (x.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have ey : (y &&& 61440#32).toNat = 4096 * (y.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have hp : x.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hq : y.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold hdrH3 hdrC
  rw [hdrH_eq]
  dsimp only
  have hm : ∃ j, j < 16 ∧
      (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32).toNat =
        4096 * j := by
    split
    · exact ⟨_, hq, ey⟩
    · exact ⟨_, hp, ex⟩
  obtain ⟨j, hj, ej⟩ := hm
  generalize (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32
    else x &&& 61440#32) = a at ej ⊢
  have e16 : (BitVec.setWidth 16 a).toNat = 4096 * j := by
    rw [BitVec.toNat_setWidth, ej]; omega
  have ec : (a + 4096#32).toNat = 4096 * (j + 1) := by
    rw [BitVec.toNat_add, ej]; simp only [BitVec.toNat_ofNat]; omega
  rw [e16]
  by_cases h15 : j = 15
  · subst h15
    have : (61440#32).ult (a + 4096#32) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, ec, hH]; omega
    simp [this]
  · have hd : decide (65536 ≤ 4096 + 4096 * j) = false := by
      rw [decide_eq_false_iff_not]; omega
    have hn : (61440#32).ult (a + 4096#32) = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, ec, hH]; omega
    rw [hd, hn]
    simp only [Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat_replaceLow _ _ (by decide), ec, BitVec.toNat_add, e16]
    simp only [BitVec.toNat_setWidth, ej, X86WP.Heap.fld, BitVec.toNat_ofNat]
    have e1 : (4096 * j + 4096 % 2 ^ 16) % 2 ^ 16 = 4096 * (j + 1) := by omega
    have e2 : 4096 * j % 2 ^ 64 / 2 ^ 16 % 2 ^ (64 - 16) = 0 := by
      rw [Nat.mod_eq_of_lt (by omega : 4096 * j < 2 ^ 64)]
      rw [Nat.div_eq_of_lt (by omega : 4096 * j < 2 ^ 16)]
    rw [e1, e2]
    omega

def hdrApp5 (x y : BitVec 32) : BitVec 32 :=
  (((x ||| y) &&& 3840#32 ||| hdrR x y) ||| hdrC x y) ||| 5#32

/-- `hdrApp5` as a sum of its disjoint fields. -/
theorem hdrApp5_toNat (x y : BitVec 32) : ∃ k, k < 16 ∧
    ((hdrApp5 x y).setWidth 64).toNat = 5 + 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4) + 4096 * k +
      65536 * max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) := by
  have hm : max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) < 65536 := by
    rw [Nat.max_def]; split <;> omega
  obtain ⟨k, hk, ec⟩ := hdrC_toNat x y
  exact ⟨k, hk, ConLecheX86.Hand.F2.HdrMask5.word_toNat5 x y (hdrR x y) (hdrC x y) 5#32 (hdrR_toNat _ _) hm ec hk
    (by decide)⟩

theorem hdrApp3_eq (x y : BitVec 32) : hdrApp3 x y = hdrApp5 x y := by
  have hx := x.isLt
  have hy := y.isLt
  have hm : max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) < 65536 := by
    rw [Nat.max_def]; split <;> omega
  obtain ⟨k, hk, ec⟩ := hdrC_toNat x y
  have h2 : ((hdrApp5 x y).setWidth 64).toNat = (5#32).toNat + 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4) +
      4096 * k + 65536 * max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) :=
    ConLecheX86.Hand.F2.HdrMask5.word_toNat5 x y (hdrR x y) (hdrC x y) 5#32 (hdrR_toNat _ _) hm ec hk (by decide)
  have hl2 := (hdrApp5 x y).isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at h2
  apply BitVec.eq_of_toNat_eq
  rw [h2]
  unfold hdrApp3
  rw [hdrH3_eq]
  have hF : ((x ||| y) &&& 3840#32).toNat = 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4) := by
    rw [ConLecheX86.Hand.F2.HdrMask5.flags5_toNat, BitVec.toNat_or]
  have hg : (x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
  have hP : (if x.ult y = true then y else x).toNat / 65536 = max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) := by
    split
    · rename_i h
      rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
      rw [Nat.max_def]; split <;> omega
    · rename_i h
      rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
      rw [Nat.max_def]; split <;> omega
  have hPl := (if x.ult y = true then y else x).isLt
  generalize (x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4 = g at hF hg h2 ⊢
  have hS : (BitVec.setWidth 64 ((x ||| y) &&& 3840#32) + BitVec.setWidth 64 (hdrC x y) + 5#64).toNat =
      256 * g + 4096 * k + 5 := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, hF, ec, BitVec.toNat_ofNat]
    omega
  generalize (if x.ult y = true then y else x) = P at hP hPl ⊢
  rw [BitVec.toNat_setWidth, toNat_replaceLow _ _ (by decide), BitVec.toNat_setWidth, hS,
    BitVec.toNat_setWidth]
  simp only [X86WP.Heap.fld]
  have e1 : (256 * g + 4096 * k + 5) % 2 ^ 16 = 256 * g + 4096 * k + 5 := Nat.mod_eq_of_lt (by omega)
  have e2 : P.toNat % 2 ^ 64 / 2 ^ 16 % 2 ^ (64 - 16) = P.toNat / 65536 := by
    rw [Nat.mod_eq_of_lt (by omega : P.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, hP]
  have h5 : (5#32).toNat = 5 := rfl
  rw [h5]
  omega

/-- `hdrApp3` unfolded, in the form the symbolic run of the miss block leaves in memory. -/
theorem hdr3_fold (x y : BitVec 32) :
    BitVec.setWidth 32 ((BitVec.setWidth 64 (if x.ult y = true then y else x)).replaceLow
      (BitVec.setWidth 16 (BitVec.setWidth 64 ((x ||| y) &&& 3840#32) +
        BitVec.setWidth 64 (if decide (65536 ≤ 4096 + (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult
            (BitVec.setWidth 16 y) = true then y else x) &&& 61440#32)).toNat) = true then 61440#32
          else BitVec.setWidth 32 ((BitVec.setWidth 64 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true
            then y else x) &&& 61440#32)).replaceLow (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult
            (BitVec.setWidth 16 y) = true then y else x) &&& 61440#32) + 4096#16))) + 5#64))) = hdrApp5 x y :=
  hdrApp3_eq x y

/-- `HotImg.n` of a record written out field by field: `2 ^ lg`. -/
theorem n_mk {b : BitVec 64} {l c m f : Nat} {sl : List (BitVec 32)} : (HotImg.mk b l c m sl f).n = 2 ^ l := rfl

/-- The miss block's `subq $1` on T_APP's room word `limit - count`, when room is left: the room after the put. -/
theorem room_sub1 {L C : Nat} (h : C < L) (h2 : L < 2 ^ 64) :
    BitVec.ofNat 64 (L - C) - 1#64 = BitVec.ofNat 64 (L - (C + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The miss block's `jb` not taken: the room word `limit - count` is not zero, so `count < limit`. -/
theorem room_pos {L C : Nat} (h : (BitVec.ofNat 64 (L - C)).ult 1#64 = false) (h2 : L < 2 ^ 64) : C < L := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  have : (1#64).toNat = 1 := by decide
  omega

theorem hdrApp5_ok {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {f a : Nat}
    (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome) :
    HdrOK ((hdrApp5 (us.getD f 0) (us.getD a 0)).setWidth 64) (.e (.app f a)) (hdrOf st (.e (.app f a)))
      (st.resOf (.e (.app f a))) := by
  obtain ⟨vf, hvf⟩ := live_of_decodeE hf
  obtain ⟨entf, hentf, -⟩ := node?_eq_some hvf
  obtain ⟨va, hva⟩ := live_of_decodeE ha
  obtain ⟨enta, henta, -⟩ := node?_eq_some hva
  have HF := (har.node f entf hentf).1
  have HA := (har.node a enta henta).1
  have hdf : st.hdrD f = entf.hdr := by unfold Store.hdrD Store.hdr?; rw [hentf]; rfl
  have hda : st.hdrD a = enta.hdr := by unfold Store.hdrD Store.hdr?; rw [henta]; rfl
  unfold hdrAt at HF HA
  generalize us.getD f 0 = wx at HF ⊢
  generalize us.getD a 0 = wy at HA ⊢
  have sx : (wx.setWidth 64).toNat = wx.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := wx.isLt; omega)
  have sy : (wy.setWidth 64).toNat = wy.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := wy.isLt; omega)
  obtain ⟨k, hk, e⟩ := hdrApp5_toNat wx wy
  have bf8 : wx.toNat.testBit 8 = entf.hdr.fv := bool_eq_of (by rw [← sx, ← fld1_iff]; exact HF.fv)
  have ba8 : wy.toNat.testBit 8 = enta.hdr.fv := bool_eq_of (by rw [← sy, ← fld1_iff]; exact HA.fv)
  have bf9 : wx.toNat.testBit 9 = entf.hdr.lp := bool_eq_of (by rw [← sx, ← fld1_iff]; exact HF.lp)
  have ba9 : wy.toNat.testBit 9 = enta.hdr.lp := bool_eq_of (by rw [← sy, ← fld1_iff]; exact HA.lp)
  have bf10 : wx.toNat.testBit 10 = !st.resBit f := bool_eq_of (by
    rw [← sx, ← fld1_iff, HF.nres]; cases st.resBit f <;> simp)
  have ba10 : wy.toNat.testBit 10 = !st.resBit a := bool_eq_of (by
    rw [← sy, ← fld1_iff, HA.nres]; cases st.resBit a <;> simp)
  have hlf : wx.toNat / 65536 % 65536 = entf.hdr.lbr := by rw [← HF.lbr]; unfold ConLecheX86.Prove.Store.fld; rw [sx]
  have hla : wy.toNat / 65536 % 65536 = enta.hdr.lbr := by rw [← HA.lbr]; unfold ConLecheX86.Prove.Store.fld; rw [sy]
  have hmx : max entf.hdr.lbr enta.hdr.lbr < 65536 := by
    rw [← hlf, ← hla, Nat.max_def]; split <;> omega
  rw [hlf, hla] at e
  generalize hO : wx.toNat ||| wy.toNat = O at e
  have hOb : ∀ j, O.testBit j = (wx.toNat.testBit j || wy.toNat.testBit j) := by
    intro j
    rw [← hO, Nat.testBit_or]
  have bitO : ∀ j, (O / 2 ^ j % 2 = 1) = (O.testBit j = true) := fun j => by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  generalize hM : max entf.hdr.lbr enta.hdr.lbr = Mx at e hmx
  have hres : st.resOf (.e (.app f a)) = (st.resBit f && st.resBit a) := rfl
  have hhdr : hdrOf st (.e (.app f a)) =
      { lbr := max entf.hdr.lbr enta.hdr.lbr, fv := entf.hdr.fv || enta.hdr.fv,
        lp := entf.hdr.lp || enta.hdr.lp } := by
    simp only [hdrOf, hdf, hda]
  rw [hhdr, hres]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ConLecheX86.Prove.Store.fld _ 0 8 = 5
    unfold ConLecheX86.Prove.Store.fld
    rw [e]
    omega
  · rw [show ConLecheX86.Prove.Store.fld ((hdrApp5 wx wy).setWidth 64) 8 1 = O / 2 ^ 8 % 2 by unfold ConLecheX86.Prove.Store.fld; rw [e]; omega, bitO,
      hOb 8, bf8, ba8]
  · rw [show ConLecheX86.Prove.Store.fld ((hdrApp5 wx wy).setWidth 64) 9 1 = O / 2 ^ 9 % 2 by unfold ConLecheX86.Prove.Store.fld; rw [e]; omega, bitO,
      hOb 9, bf9, ba9]
  · rw [show ConLecheX86.Prove.Store.fld ((hdrApp5 wx wy).setWidth 64) 10 1 = O / 2 ^ 10 % 2 by unfold ConLecheX86.Prove.Store.fld; rw [e]; omega, bitO,
      hOb 10, bf10, ba10]
    cases st.resBit f <;> cases st.resBit a <;> simp
  · show ConLecheX86.Prove.Store.fld _ 16 16 = max entf.hdr.lbr enta.hdr.lbr
    rw [hM]
    unfold ConLecheX86.Prove.Store.fld
    rw [e]
    omega

omit [XHost] in
/-- **Bit 11 (F_FVR) of the header unit of a new app node is the OR of its children's, its height class one more than the larger one's** (`FvrW` of the node,
the children read in the units `us` the miss block reads them from). -/
theorem hdrApp5_fvr (us : List (BitVec 32)) (f a : Nat) :
    FvrW ((hdrApp5 (us.getD f 0) (us.getD a 0)).setWidth 64) us (.e (.app f a)) := by
  have hm : max ((us.getD f 0).toNat / 65536 % 65536) ((us.getD a 0).toNat / 65536 % 65536) < 65536 := by
    rw [Nat.max_def]; split <;> omega
  obtain ⟨k, hk, ec⟩ := hdrC_toNat (us.getD f 0) (us.getD a 0)
  refine ⟨?_, ?_⟩
  · show decide (ConLecheX86.Prove.Store.fld ((hdrApp5 (us.getD f 0) (us.getD a 0)).setWidth 64) 11 1 = 1) = (bit11 us f || bit11 us a)
    unfold bit11 hdrAt
    exact ConLecheX86.Hand.F2.HdrMask5.fld11_word5 _ _ (hdrR _ _) (hdrC _ _) 5#32 (hdrR_toNat _ _) hm ec hk
      (by decide)
  · show ConLecheX86.Prove.Store.fld ((hdrApp5 (us.getD f 0) (us.getD a 0)).setWidth 64) 12 4 = min 15 (max (cls us f) (cls us a) + 1)
    rw [cls_unit, cls_unit]
    exact ConLecheX86.Hand.F2.HdrMask5.fld12_word5 _ _ (hdrR _ _) (hdrC _ _) 5#32 (hdrR_toNat _ _) hm (ConLecheX86.Hand.F2.HdrMask5.hdrC_val _ _)
      (by omega) (by decide)

end ConLecheX86.F2.Prove.Store.MkApp
