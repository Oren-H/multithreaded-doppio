import DoppioParStart.Child
import DoppioParStart.Cut

/-!
# The forks: from the choice of the number of workers to the last answer of `os_clone`

`workers_started` (167): the start code either goes to the call for the whole list (174), with no child; or it comes to the
waiting loop (245, `_start__wait`) with `Waiting`: for every range one place in the table of pids, which holds a negative
number (that fork failed) or the pid of a child in the list, and every run of that child ends, with 0 only if the claim holds
for the range; the pids of two ranges differ. So the ranges follow each other from 0 to 2^64-1, whatever the cut points are
(`hiOf`), and `ranges_claimed` says what it means when every child is there and every one is reported with 0.

`os_clone` may fail at any fork. The start code goes on, and finds the failure in the waiting loop, which is not proved here.
-/

open Kraken.X64

namespace Doppio.Par.Fork

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Check ConLecheX86.Start
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Text.Start.code ++ rest)] (image : Nat → Prop)

variable {code ro : Program} {k0 k1 : Nat} {himg : X86WP.Heap.Heap} {P : Strong.CallArgs → List (BitVec 8) → Prop}
  {claim : ByteArray → Nat → Nat → Prop} {b : ByteArray} {w : List (BitVec 8)}

/-- The place of range `j` in the table of pids: 8 bytes, behind the 8 bytes for the status word. -/
def slot (bx : BitVec 64) (j : Nat) : BitVec 64 := bx + BitVec.ofNat 64 (8 + 8 * j)

/-- **The ranges from `i` on have their workers**, `n` ranges in all: range `j` goes from `lo j` to `hiOf n lo j`, and `pid j`
is what `os_clone` answered for it. -/
structure Begun [Host] (C : Nat → Nat → Prop) (n i : Nat) (lo : Nat → Nat) (pid : Nat → BitVec 64) (bx : BitVec 64)
    (m : DataMem) (kids : List Kid) : Prop where
  table : ∀ j, i ≤ j → j < n → HasAt m (slot bx j) (Int.toBytes 8 (pid j).toInt)
  child : ∀ j, i ≤ j → j < n → (pid j).msb = true ∨
    ∃ k ∈ kids, k.pid = pid j ∧ KidEnds image (C (lo j) (hiOf n lo j)) k.start
  apart : ∀ j j', i ≤ j → j < j' → j' < n → (pid j).msb = false → pid j ≠ pid j'

/-- `f` with another value at `i`. -/
def put {α : Type} (f : Nat → α) (i : Nat) (v : α) (j : Nat) : α := if j = i then v else f j

theorem put_same {α : Type} (f : Nat → α) (i : Nat) (v : α) : put f i v i = v := ite_eq_left rfl

theorem put_other {α : Type} (f : Nat → α) {i j : Nat} (v : α) (h : j ≠ i) : put f i v j = f j := ite_eq_right h

/-- The end of a later range does not depend on where range `i` starts. -/
theorem hiOf_put {n i j : Nat} (lo : Nat → Nat) (v : Nat) (h : i ≤ j) : hiOf n (put lo i v) j = hiOf n lo j := by
  unfold hiOf
  rw [put_other lo v (by omega)]

/-- An answer that is no failure is not a failure's. -/
theorem msb_of_small {x : BitVec 64} (h : x.toNat < 2 ^ 31) : x.msb = false := by
  rw [BitVec.msb_eq_decide]
  exact decide_eq_false (by omega)

/-- `Begun` goes on over a change of the memory outside the table. -/
theorem Begun.agree [Host] {C : Nat → Nat → Prop} {n i : Nat} {lo : Nat → Nat} {pid : Nat → BitVec 64} {bx : BitVec 64}
    {m m' : DataMem} {kids : List Kid} (h : Begun image C n i lo pid bx m kids)
    (hold : ∀ j, i ≤ j → j < n → ∀ q, q < 8 → m'[slot bx j + BitVec.ofNat 64 q]? = m[slot bx j + BitVec.ofNat 64 q]?) :
    Begun image C n i lo pid bx m' kids :=
  ⟨fun j hj hn q hq => (hold j hj hn q (by rwa [Int.toBytes_length] at hq)).trans (h.table j hj hn q hq), h.child, h.apart⟩

/-- **One more range**: its answer is written to the table, and when it is a pid there is one more child, whose every run ends
with 0 only if the claim holds of the range. -/
theorem Begun.more [Host] {C : Nat → Nat → Prop} {n i : Nat} {lo : Nat → Nat} {pid : Nat → BitVec 64} {bx : BitVec 64}
    {m m' : DataMem} {kids kids' : List Kid} (h : Begun image C n (i + 1) lo pid bx m kids) {start : Nat} {res : BitVec 64}
    (hold : ∀ j, i < j → j < n → ∀ q, q < 8 → m'[slot bx j + BitVec.ofNat 64 q]? = m[slot bx j + BitVec.ofNat 64 q]?)
    (hnew : HasAt m' (slot bx i) (Int.toBytes 8 res.toInt))
    (hkids : ∀ k ∈ kids, k ∈ kids')
    (hres : res.msb = true ∨ ((∀ k ∈ kids, k.pid ≠ res) ∧ res.toNat < 2 ^ 31 ∧
      ∃ k ∈ kids', k.pid = res ∧ KidEnds image (C start (hiOf n lo i)) k.start)) :
    Begun image C n i (put lo i start) (put pid i res) bx m' kids' := by
  refine ⟨fun j hj hn => ?_, fun j hj hn => ?_, fun j j' hj hjj hn hm => ?_⟩
  · by_cases e : j = i
    · subst e
      rw [put_same]
      exact hnew
    · rw [put_other pid res e]
      intro q hq
      have hq' : q < 8 := by rwa [Int.toBytes_length] at hq
      rw [hold j (by omega) hn q hq']
      exact h.table j (by omega) hn q hq
  · rw [hiOf_put lo start hj]
    by_cases e : j = i
    · subst e
      rw [put_same, put_same]
      exact hres.imp id fun x => x.2.2
    · rw [put_other pid res e, put_other lo start e]
      exact (h.child j (by omega) hn).imp id fun ⟨k, hk, hp⟩ => ⟨k, hkids k hk, hp⟩
  · rw [put_other pid res (show j' ≠ i by omega)]
    by_cases e : j = i
    · subst e
      rw [put_same] at hm ⊢
      rcases hres with hf | ⟨hfr, hsm, -⟩
      · rw [hf] at hm
        cases hm
      · rcases h.child j' (by omega) hn with hb | ⟨k, hk, hp, -⟩
        · intro he
          rw [← he, hm] at hb
          cases hb
        · exact fun he => hfr k hk (hp.trans he.symm)
    · rw [put_other pid res e] at hm ⊢
      exact h.apart j j' (by omega) hjj hn hm

/-- **The state at the head of the loop over the ranges** (196, `_start__range`): `r10` is the number of ranges, `r15` the
number of those that have no worker yet, `r8` the end of the next one to get one. -/
structure Forking (P : Strong.CallArgs → List (BitVec 8) → Prop) (claim : ByteArray → Nat → Nat → Prop)
    (himg : X86WP.Heap.Heap) (b : ByteArray) (w : List (BitVec 8)) (n i : Nat) (lo : Nat → Nat)
    (pid : Nat → BitVec 64) (d : MachineData) (kids : List Kid) : Prop extends Shared image himg b w d where
  parsed : P ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w
  least : 2 ≤ n
  most : n ≤ 16
  left : i ≤ n
  count : d.regs.r10.toNat = n
  here : d.regs.r15.toNat = i
  high : d.regs.r8.toNat = if i = n then 2 ^ 64 - 1 else lo i
  begun : @Begun image (host rest) (claim b) n i lo pid d.regs.rbx.toBitVec d.dmem kids

/-- **The state before a fork** (234, `_start__fork`), and behind it (238): range `i` goes from `r14` to `r8`, and the ranges
after it have their workers. -/
structure AtFork (P : Strong.CallArgs → List (BitVec 8) → Prop) (claim : ByteArray → Nat → Nat → Prop)
    (himg : X86WP.Heap.Heap) (b : ByteArray) (w : List (BitVec 8)) (n i : Nat) (lo : Nat → Nat)
    (pid : Nat → BitVec 64) (d : MachineData) (kids : List Kid) : Prop extends Shared image himg b w d where
  parsed : P ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w
  least : 2 ≤ n
  most : n ≤ 16
  left : i < n
  count : d.regs.r10.toNat = n
  here : d.regs.r15.toNat = i
  high : d.regs.r8.toNat = hiOf n lo i
  zero : i = 0 → d.regs.r14.toNat = 0
  begun : @Begun image (host rest) (claim b) n (i + 1) lo pid d.regs.rbx.toBitVec d.dmem kids

/-- **The state at the waiting loop** (245, `_start__wait`), where the forks are over: `r12` is the number of ranges, `r15` is
0; the first range starts at 0; the table at `rbx` is mapped and apart from the 8 bytes below `rsp`; and every range has its
worker, or its fork failed. -/
structure Waiting (claim : ByteArray → Nat → Nat → Prop) (himg : X86WP.Heap.Heap) (b : ByteArray) (n : Nat)
    (lo : Nat → Nat) (pid : Nat → BitVec 64) (d : MachineData) (kids : List Kid) : Prop extends Frame image himg d where
  least : 2 ≤ n
  most : n ≤ 16
  count : d.regs.r12.toNat = n
  first : d.regs.r15.toNat = 0
  zero : lo 0 = 0
  tabOk : d.regs.rbx.toBitVec.toNat + (8 + 8 * n) ≤ 2 ^ 63
  tabMapped : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < 8 + 8 * n → x ∈ d.dmem
  tabStack : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < 8 + 8 * n →
    ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  tabTables : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < 8 + 8 * n → himg.phys x = none
  begun : @Begun image (host rest) (claim b) n 0 lo pid d.regs.rbx.toBitVec d.dmem kids

/-- A byte of a place in the table, as an offset from `rbx`. -/
theorem slot_off (bx : BitVec 64) {j q : Nat} (hj : j < 16) (hq : q < 8) :
    (slot bx j + BitVec.ofNat 64 q - bx).toNat = 8 + 8 * j + q := by
  have e : slot bx j + BitVec.ofNat 64 q = bx + BitVec.ofNat 64 (8 + 8 * j + q) := by
    unfold slot
    bv_omega
  rw [e, sub_add_ofNat (by omega)]

/-- Two places of the table have no byte in common. -/
theorem slot_apart (bx : BitVec 64) {i j q : Nat} (hi : i < 16) (hj : j < 16) (hij : i ≠ j) (hq : q < 8) :
    ¬ (slot bx j + BitVec.ofNat 64 q - slot bx i).toNat < 8 := by
  unfold slot
  bv_omega

/-- A byte near a place in the table is a byte of the table. -/
theorem slot_in (bx x : BitVec 64) {i : Nat} (hi : i < 16) (h : (x - slot bx i).toNat < 8) :
    (x - bx).toNat < 4096 := by
  unfold slot at h
  bv_omega

/-! ## One fork -/

variable {n i : Nat} {lo : Nat → Nat} {pid : Nat → BitVec 64} {kids : List Kid}

/-- The state before a fork is that behind it, but for what `os_clone` answers and adds. -/
theorem AtFork.called {d d' : MachineData} {v : Int} (h : AtFork rest image P claim himg b w n i lo pid d kids)
    (hdf : d'.df = d.df) (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx = d.regs.rbx)
    (hbp : d'.regs.rbp = d.regs.rbp) (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (h8 : d'.regs.r8 = d.regs.r8) (h10 : d'.regs.r10 = d.regs.r10) (h14 : d'.regs.r14 = d.regs.r14)
    (h15 : d'.regs.r15 = d.regs.r15)
    (hm : d'.dmem = Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) :
    AtFork rest image P claim himg b w n i lo pid d' kids := by
  refine ⟨h.toShared.called image hdf hsp hbx hbp h12 h13 hm, by rw [hbx, h12, h13]; exact h.parsed, h.least, h.most, h.left,
    h10 ▸ h.count, h15 ▸ h.here, h8 ▸ h.high, h14 ▸ h.zero,
    ?_⟩
  have hmost := h.most
  have hroom := h.room
  rw [hbx, hm]
  refine @Begun.agree image (host rest) _ _ _ _ _ _ _ _ _ h.begun fun j hj hn q hq => ?_
  exact getElem?_storeInt_out (by omega) (h.tabStack _ (by rw [slot_off _ (by omega) hq]; omega))

/-- **The answer of `os_clone` is written to the table**: with it, range `i` has its worker, or a failed fork. -/
theorem AtFork.stored {d d' : MachineData} {kids' : List Kid} {res : BitVec 64}
    (h : AtFork rest image P claim himg b w n i lo pid d kids)
    (hdf : d'.df = d.df) (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx = d.regs.rbx)
    (hbp : d'.regs.rbp = d.regs.rbp) (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (h8 : d'.regs.r8 = d.regs.r14) (h10 : d'.regs.r10 = d.regs.r10) (h15 : d'.regs.r15 = d.regs.r15)
    (hm : d'.dmem = Mem.storeInt d.dmem (slot d.regs.rbx.toBitVec i) 8 res.toInt)
    (hkids : ∀ k ∈ kids, k ∈ kids')
    (hres : res.msb = true ∨ ((∀ k ∈ kids, k.pid ≠ res) ∧ res.toNat < 2 ^ 31 ∧
      ∃ k ∈ kids', k.pid = res ∧ @KidEnds (host rest) image (claim b d.regs.r14.toNat (hiOf n lo i)) k.start)) :
    Forking rest image P claim himg b w n i (put lo i d.regs.r14.toNat) (put pid i res) d' kids' := by
  have hmost := h.most
  have hleft := h.left
  have hroom := h.room
  refine ⟨h.toShared.keeps image hdf hsp hbx hbp h12 h13 (fun x hx => hm ▸ mem_storeInt hx) (fun x _ hx => ?_),
    by rw [hbx, h12, h13]; exact h.parsed, h.least, h.most, by omega, h10 ▸ h.count, h15 ▸ h.here, ?_, ?_⟩
  · rw [hm]
    exact getElem?_storeInt_out (by omega) fun hi => hx (Nat.lt_of_lt_of_le (slot_in _ _ (by omega) hi) hroom)
  · rw [h8, ite_eq_right (by omega), put_same]
  · rw [hbx]
    refine @Begun.more image (host rest) (claim b) n i lo pid _ d.dmem d'.dmem kids kids' h.begun _ res
      (fun j hj hn q hq => ?_) (fun q hq => ?_) hkids hres
    · rw [hm]
      exact getElem?_storeInt_out (by omega) (slot_apart _ (by omega) (by omega) (by omega) hq)
    · rw [hm]
      exact getElem?_storeBytes_in (by rw [Int.toBytes_length]; omega) hq

/-- With no range left, the loop's state is the waiting loop's. -/
theorem Forking.waiting {d d' : MachineData} (h : Forking rest image P claim himg b w n 0 lo pid d kids) (h0 : lo 0 = 0)
    (hdf : d'.df = d.df) (hsp : d'.regs.rsp = d.regs.rsp) (hbx : d'.regs.rbx = d.regs.rbx)
    (h12 : d'.regs.r12 = d.regs.r10) (h15 : d'.regs.r15 = d.regs.r15) (hm : d'.dmem = d.dmem) :
    Waiting rest image claim himg b n lo pid d' kids := by
  have hmost := h.most
  have hroom := h.room
  refine ⟨⟨hdf.trans h.df, hsp ▸ h.aligned, by rw [hm, hsp]; exact h.cell, by rw [hsp]; exact h.cellApart,
    by rw [hm]; exact h.tablesIn, by rw [hsp]; exact h.tablesOff⟩, h.least, h.most, h12 ▸ h.count, h15 ▸ h.here, h0,
    ?_, ?_, ?_, ?_, by rw [hbx, hm]; exact h.begun⟩
  · have := h.tabOk
    rw [hbx]
    omega
  · rw [hbx, hm]
    exact fun x hx => h.tabMapped x (by omega)
  · rw [hbx, hsp]
    exact fun x hx => h.tabStack x (by omega)
  · rw [hbx]
    exact fun x hx => h.tabTables x (by omega)

/-- Where a fork leads: to the head of the loop when ranges are left, else to the waiting loop. -/
structure Onward (post : Par → Prop) (inp : Option Input) (P : Strong.CallArgs → List (BitVec 8) → Prop)
    (claim : ByteArray → Nat → Nat → Prop) (himg : X86WP.Heap.Heap) (b : ByteArray) (w : List (BitVec 8)) (n i : Nat) :
    Prop where
  more : ∀ lo pid d kids, i ≠ 0 → Forking rest image P claim himg b w n i lo pid d kids →
    Eventually (@parentStep (host rest) image) post
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 196⟩, inp⟩, kids⟩
  over : ∀ lo pid d kids, Waiting rest image claim himg b n lo pid d kids →
    Eventually (@parentStep (host rest) image) post
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 245⟩, inp⟩, kids⟩

variable {post : Par → Prop} {inp : Option Input}

#guard_msgs (drop info) in
/-- 244: with no range left, the number of ranges goes to `r12`, and the waiting loop begins. -/
theorem last_run (E : @OsEntries (host rest)) (O : Onward rest image post inp P claim himg b w n i) {d : MachineData}
    (hi : i = 0) (h : Forking rest image P claim himg b w n i lo pid d kids) (h0 : lo i = 0) :
    Eventually (@parentStep (host rest) image) post
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 244⟩, inp⟩, kids⟩ := by
  subst hi
  apply parent_runs rest image E
  sym =>
  kstep 1
  tactic =>
  exact .done _ (O.over _ _ _ _ (h.waiting rest image h0 rfl rfl rfl rfl rfl rfl))

#guard_msgs (drop info) in
/-- 238, in the parent: the answer, which is not 0, goes to the table; this range's start is the next one's end. -/
theorem fork_stored (E : @OsEntries (host rest)) (O : Onward rest image post inp P claim himg b w n i) {d : MachineData}
    {kids' : List Kid} {res : BitVec 64} (h : AtFork rest image P claim himg b w n i lo pid d kids)
    (hax : d.regs.rax.toBitVec = res) (hkids : ∀ k ∈ kids, k ∈ kids')
    (hres : res.msb = true ∨ (0 < res.toNat ∧ (∀ k ∈ kids, k.pid ≠ res) ∧ res.toNat < 2 ^ 31 ∧
      ∃ k ∈ kids', k.pid = res ∧ @KidEnds (host rest) image (claim b d.regs.r14.toNat (hiOf n lo i)) k.start)) :
    Eventually (@parentStep (host rest) image) post
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 238⟩, inp⟩, kids'⟩ := by
  subst hax
  apply parent_runs rest image E
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : (vt == BitVec.zero 64) = false := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
    apply beq_false_of_ne
    intro he
    rw [he] at hres
    rcases hres with h0 | ⟨h0, -⟩
    · cases h0
    · exact absurd h0 (by decide)
  simp only [hvt, Bool.false_eq_true, ↓reduceIte]
  have hmost := h.most
  have hleft := h.left
  have hroom := h.room
  have ea : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d.regs.rbx.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 d.regs.r15.toNat).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 8)) = slot d.regs.rbx.toBitVec i := by
    have hy : d.regs.r15.toBitVec = BitVec.ofNat 64 i := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact h.here)
    rw [addr_bid d.regs.rbx d.regs.r15 8, hy, show (8 : Int64).toBitVec = 8#64 from rfl]
    unfold slot
    bv_omega
  have hcell : Cell d.dmem (slot d.regs.rbx.toBitVec i) := fun q hq =>
    h.tabMapped _ (by rw [slot_off _ (by omega) hq]; omega)
  obtain ⟨bs, hl, hf⟩ := hcell.focus
  rw [← ea] at hf
  sym =>
  kstep 1
  case h_mem => tactic => exact hf
  case h_len => tactic => exact hl
  kstep 3
  tactic =>
  rename_i v0 _
  have hv0' : (v0 == BitVec.zero 64) = decide (i = 0) := by
    have e : v0 = d.regs.r15.toBitVec := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.and_self]
    rw [e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, ← h.here]
    exact Iff.rfl
  have hval := congrArg (fun A => Mem.storeInt d.dmem A 8 d.regs.rax.toBitVec.toInt) ea
  have hst := fun d' hdf hsp hbx hbp h12 h13 h8 h10 h15 hm =>
    AtFork.stored rest image (d' := d') h hdf hsp hbx hbp h12 h13 h8 h10 h15 hm hkids (hres.imp id And.right)
  clear hf hl hcell
  clear_value v0 vt
  by_cases hi : i = 0
  · simp only [hv0', hi, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine .done _ (last_run rest image E O hi (hst _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hval)
      ((put_same _ _ _).trans (h.zero hi)))
  · simp only [hv0', hi, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ (O.more _ _ _ _ hi (hst _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hval))

/-- A register of 32 bits, xored with itself, is 0. -/
theorem xor_same (x : BitVec 32) : BitVec.setWidth 64 (x ^^^ x) = 0#64 := by simp

#guard_msgs (drop info) in
/-- 234 (`_start__fork`): **one fork**: `os_clone` fails, or there is one more child, which starts behind the call with the
answer 0 and then does what `kid_ends` says. -/
theorem fork_run (G : Given rest image code ro k0 k1 himg P claim) (O : Onward rest image post inp P claim himg b w n i)
    {d : MachineData} (h : AtFork rest image P claim himg b w n i lo pid d kids) :
    Eventually (@parentStep (host rest) image) post
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 234⟩, inp⟩, kids⟩ := by
  obtain ⟨bs, hl, hf⟩ := h.cell.focus
  apply parent_runs rest image G.entries
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @parent_clone (host rest) image _ _ _ _ ⟨?_, ?_, (Text.Start.code ++ rest).toExecutable.addrOf 238,
    retAddr_storeInt h.cell _, ?_⟩
  · exact xor_same _
  · exact xor_same _
  intro rcx r11 fl z
  refine ⟨fun res hres => ?_, fun res hpos hsmall hfresh rcx' r11' fl' z' => ?_⟩
  · refine fork_stored rest image G.entries O (kids := kids) (h.called rest image rfl (BitVec.sub_add_cancel _ _)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl (fun _ hk => hk) (.inl hres)
  · refine fork_stored rest image G.entries O (kids := kids) (h.called rest image rfl (BitVec.sub_add_cancel _ _)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl (fun _ hk => List.mem_cons_of_mem _ hk)
      (.inr ⟨hpos, hfresh, hsmall, _, List.mem_cons_self, rfl, ?_⟩)
    exact kid_ends rest image G _ inp b w rfl h.high h.parsed
      (h.toShared.called image rfl (BitVec.sub_add_cancel _ _) rfl rfl rfl rfl rfl) rfl

/-! ## The loop over the ranges -/

/-- The state at the head of the loop, with `r15` one lower and a start in `r14`, is the state before the fork. -/
theorem Forking.taken {d d' : MachineData} (h : Forking rest image P claim himg b w n (i + 1) lo pid d kids)
    (hdf : d'.df = d.df) (hsp : d'.regs.rsp = d.regs.rsp) (hbx : d'.regs.rbx = d.regs.rbx)
    (hbp : d'.regs.rbp = d.regs.rbp) (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (h8 : d'.regs.r8 = d.regs.r8) (h10 : d'.regs.r10 = d.regs.r10) (h15 : d'.regs.r15.toNat = i)
    (h14 : i = 0 → d'.regs.r14.toNat = 0) (hm : d'.dmem = d.dmem) :
    AtFork rest image P claim himg b w n i lo pid d' kids := by
  refine ⟨h.toShared.regs image hdf (by rw [hsp]) hbx hbp h12 h13 hm, by rw [hbx, h12, h13]; exact h.parsed, h.least,
    h.most, h.left, h10 ▸ h.count, h15, ?_, h14, by rw [hbx, hm]; exact h.begun⟩
  rw [h8, h.high]
  rfl

#guard_msgs (drop info) in
/-- 196 (`_start__range`): the next range, `i`, gets a start: 0 when it is the first one, else a cut point. -/
theorem range_run (G : Given rest image code ro k0 k1 himg P claim) (O : Onward rest image post inp P claim himg b w n i)
    {d : MachineData} (h : Forking rest image P claim himg b w n (i + 1) lo pid d kids) :
    Eventually (@parentStep (host rest) image) post
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 196⟩, inp⟩, kids⟩ := by
  have hmost := h.most
  have hleft := h.left
  apply parent_runs rest image G.entries
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v.toNat = i := by
    have e : v = d.regs.r15.toBitVec - 1#64 := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hh : d.regs.r15.toBitVec.toNat = i + 1 := h.here
    rw [e]
    bv_omega
  have hv0 : (v == BitVec.zero 64) = decide (i = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, hv]
    exact Iff.rfl
  clear_value v
  by_cases hi : i = 0
  · simp only [hv0, hi, decide_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    refine .done _ (fork_run rest image G O (Forking.taken rest image h rfl rfl rfl rfl rfl rfl rfl rfl hv (fun _ => ?_) rfl))
    exact congrArg BitVec.toNat (xor_same _)
  · simp only [hv0, hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine cut_ends rest (h.toShared.regs image rfl rfl rfl rfl rfl rfl rfl) ?_ fun d' S => .done _ (fork_run rest image G O
      (Forking.taken rest image h S.df S.rsp S.rbx S.rbp S.r12 S.r13 S.r8 S.r10 ?_ (fun h0 => absurd h0 hi) S.mem))
    · show v.toNat ≤ 16
      omega
    · rw [S.r15]
      exact hv

/-- **The loop over the ranges comes to the waiting loop.** -/
theorem ranges_run (G : Given rest image code ro k0 k1 himg P claim)
    (over : ∀ lo pid d kids, Waiting rest image claim himg b n lo pid d kids →
      Eventually (@parentStep (host rest) image) post
        ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 245⟩, inp⟩, kids⟩) :
    ∀ (i : Nat) {lo : Nat → Nat} {pid : Nat → BitVec 64} {kids : List Kid} {d : MachineData},
      Forking rest image P claim himg b w n (i + 1) lo pid d kids →
      Eventually (@parentStep (host rest) image) post
        ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 196⟩, inp⟩, kids⟩
  | 0, _, _, _, _, h => range_run rest image G ⟨fun _ _ _ _ h0 => absurd rfl h0, over⟩ h
  | i + 1, _, _, _, _, h => range_run rest image G ⟨fun _ _ _ _ _ h' => ranges_run G over i h', over⟩ h

/-! ## The whole -/

#guard_msgs (drop info) in
/-- 193 (`_start__split`): the loop begins with no worker and the end 2^64-1. -/
theorem split_run (G : Given rest image code ro k0 k1 himg P claim) {d : MachineData} (h : Shared image himg b w d)
    (hP : P ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (h2 : 2 ≤ d.regs.r15.toNat) (h16 : d.regs.r15.toNat ≤ 16)
    (over : ∀ n lo pid d kids, Waiting rest image claim himg b n lo pid d kids →
      Eventually (@parentStep (host rest) image) post
        ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 245⟩, inp⟩, kids⟩) :
    Eventually (@parentStep (host rest) image) post
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 193⟩, inp⟩, []⟩ := by
  apply parent_runs rest image G.entries
  sym =>
  kstep 2
  tactic =>
  obtain ⟨i, hi⟩ : ∃ i, d.regs.r15.toNat = i + 1 := ⟨d.regs.r15.toNat - 1, by omega⟩
  refine .done _ (ranges_run rest image G (over (i + 1)) i (lo := fun _ => 0) (pid := fun _ => 0#64) (kids := [])
    (P := P) (w := w)
    ⟨h.regs image rfl rfl rfl rfl rfl rfl rfl, hP, by omega, by omega, Nat.le_refl _, hi, hi, ?_, ?_⟩)
  · rw [ite_eq_left rfl]
    rfl
  · exact @Begun.mk image (host rest) _ _ _ _ _ _ _ _ (fun j hj hn => by omega) (fun j hj hn => by omega)
      fun j j' hj hjj hn => by omega

#guard_msgs (drop info) in
/-- **The workers are started** (167, behind `cl_parse`). `r15` is the number of workers that is wanted, at most 16; the code
lowers it for a small file. Then the start code

* goes to the call for the whole list (174), with everything as it was and no child; or
* comes to the waiting loop (245) with `Waiting`: two to 16 ranges that follow each other from 0 to 2^64-1, and for each of
  them a child whose every run ends, with 0 only if the claim holds of the range, or the note that its fork failed. -/
theorem workers_started (G : Given rest image code ro k0 k1 himg P claim) {d : MachineData} (inp : Option Input)
    (h : Shared image himg b w d) (hP : P ⟨d.regs.rbx.toBitVec, b, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (h16 : d.regs.r15.toNat ≤ 16) :
    Eventually (@parentStep (host rest) image)
      (fun s => s.p.input = inp ∧
        ((s.p.m.pc = (Text.Start.code ++ rest).toExecutable.addrOf 174 ∧ s.kids = [] ∧
          Shared image himg b w s.p.m.data ∧
          P ⟨s.p.m.data.regs.rbx.toBitVec, b, s.p.m.data.regs.r12.toBitVec, s.p.m.data.regs.r13.toNat⟩ w) ∨
        (s.p.m.pc = (Text.Start.code ++ rest).toExecutable.addrOf 245 ∧
          ∃ n lo pid, Waiting rest image claim himg b n lo pid s.p.m.data s.kids)))
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 167⟩, inp⟩, []⟩ := by
  obtain ⟨cs, hcl, hcm⟩ := h.field 72 (k := 72) rfl (by omega)
  apply parent_runs rest image G.entries
  sym =>
  kstep 1
  case h_mem => tactic => exact hcm
  case h_len => tactic => exact hcl
  kstep 6
  tactic =>
  rename_i v5 _ _ _ _ v1 v0 _
  clear_value v5
  have hv1 : v1 = if d.regs.r15.toBitVec.toNat > v5.toNat then v5 else d.regs.r15.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, ja_cond,
      decide_eq_true_eq, gt_iff_lt]
  have hv0 : v0 = v1 - 1#64 := by
    clear_value v1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv : BitVec.ofNat 64 (BitVec.ofNat 64 v1.toNat).toNat = v1 := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hle : v1.toNat ≤ 16 := by
    have : d.regs.r15.toBitVec.toNat ≤ 16 := h16
    rw [hv1]
    split <;> omega
  clear_value v0 v1
  subst hv0
  simp only [hv, ja_cond]
  by_cases h1 : (1#64 : BitVec 64).toNat < v1.toNat
  · simp only [h1, decide_true, ↓reduceIte]
    exact .done _ (split_run rest image G (h.regs image rfl rfl rfl rfl rfl rfl rfl) hP h1 hle
      fun n lo pid d kids hw => .done _ ⟨rfl, .inr ⟨rfl, n, lo, pid, hw⟩⟩)
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (.done _ ⟨rfl, .inl ⟨rfl, rfl, h.regs image rfl rfl rfl rfl rfl rfl rfl, hP⟩⟩)

/-- **What the children say together**: when no fork failed, and `os_wait4` may report 0 of every child that the table names,
then the first range starts at 0 and the claim holds of every range. This is the form in which the recombination
(`Doppio.Par.accOwnB_of_ranges`) takes it, whatever the other cut points are. That the waiting loop says yes only in this case
is NOT proved here. -/
theorem ranges_claimed {n : Nat} {lo : Nat → Nat} {pid : Nat → BitVec 64} {d : MachineData} {kids : List Kid}
    (h : Waiting rest image claim himg b n lo pid d kids)
    (hyes : ∀ i, i < n → (pid i).msb = false ∧ ∀ k ∈ kids, k.pid = pid i → @Reported (host rest) image k.start 0) :
    lo 0 = 0 ∧ ∀ i, i ≤ n - 1 → claim b (lo i) (if i = n - 1 then 2 ^ 64 - 1 else lo (i + 1)) := by
  refine ⟨h.zero, fun i hi => ?_⟩
  have hn := h.least
  have e : hiOf n lo i = if i = n - 1 then 2 ^ 64 - 1 else lo (i + 1) := by
    unfold hiOf
    by_cases hl : i = n - 1
    · rw [ite_eq_left hl, ite_eq_left (by omega)]
    · rw [ite_eq_right hl, ite_eq_right (by omega)]
  rw [← e]
  obtain ⟨hp, hr⟩ := hyes i (by omega)
  rcases @Begun.child image (host rest) _ _ _ _ _ _ _ _ h.begun i (Nat.zero_le _) (by omega) with hb | ⟨k, hk, hpk, he⟩
  · rw [hp] at hb
    cases hb
  · exact @claim_of_reported_zero (host rest) image _ _ he (hr k hk hpk)

end Doppio.Par.Fork

#print axioms Doppio.Par.Fork.workers_started
#print axioms Doppio.Par.Fork.ranges_claimed
