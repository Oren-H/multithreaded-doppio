import DoppioParStart.Exits
import DoppioParStart.Fork
import Doppio.Start.Setup

/-!
# The waiting loop

`wait_run` (245, `_start__wait`): from the state in which the forks leave the parent (`Waiting`), every run of the parent comes
to `os_exit`, with 0 only if the claim holds of every range. So a child that a signal ended, a child with another status, a fork
that failed and a `wait4` that failed all lead to another status than 0.

The parent waits for the ranges in their order. `WaitAt` is the state at the head of the loop with the range `i`: the claim holds
of the ranges before it, and the ranges from `i` on have their workers in the list, or a note of a failed fork.
-/

open Kraken.X64

namespace Doppio.Par.Fork

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Check ConLecheX86.Start
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Text.Start.code ++ rest)] (image : Nat → Prop) (isFile : ZeroMeans)

variable {himg : X86WP.Heap.Heap} {claim : ByteArray → Nat → Nat → Prop} {b : ByteArray} {n i : Nat} {lo : Nat → Nat}
  {pid : Nat → BitVec 64} {d : MachineData} {kids : List Kid} {inp : Option Input}

/-- At the address of `os_wait4`, its call is a step of the parent. -/
theorem parent_wait4 [Host] (image : Nat → Prop) {d : MachineData} {inp : Option Input} {kids : List Kid} {post : Par → Prop}
    (h : waitCall image ⟨⟨⟨d, entryNew .wait4⟩, inp⟩, kids⟩ (Eventually (parentStep image) post)) :
    Eventually (parentStep image) post ⟨⟨⟨d, entryNew .wait4⟩, inp⟩, kids⟩ :=
  .step _ _ (.inr (.inr ⟨rfl, h⟩)) fun _ => id

/-- **The state at the head of the waiting loop** (245), with the range `i`. -/
structure WaitAt (claim : ByteArray → Nat → Nat → Prop) (himg : X86WP.Heap.Heap) (b : ByteArray) (n i : Nat)
    (lo : Nat → Nat) (pid : Nat → BitVec 64) (d : MachineData) (kids : List Kid) : Prop extends Frame image himg d where
  most : n ≤ 16
  left : i < n
  count : d.regs.r12.toNat = n
  here : d.regs.r15.toNat = i
  zero : lo 0 = 0
  tabOk : d.regs.rbx.toBitVec.toNat + (8 + 8 * n) ≤ 2 ^ 63
  tabMapped : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < 8 + 8 * n → x ∈ d.dmem
  tabStack : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < 8 + 8 * n →
    ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  tabTables : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < 8 + 8 * n → himg.phys x = none
  begun : @Begun image (host rest) (claim b) n i lo pid d.regs.rbx.toBitVec d.dmem kids
  past : ∀ j, j < i → claim b (lo j) (hiOf n lo j)

/-- The forks leave the parent at the first range. -/
theorem Waiting.at (h : Waiting rest image claim himg b n lo pid d kids) : WaitAt rest image claim himg b n 0 lo pid d kids :=
  ⟨h.toFrame, h.most, Nat.lt_of_lt_of_le (by decide) h.least, h.count, h.first, h.zero, h.tabOk, h.tabMapped, h.tabStack,
    h.tabTables, h.begun, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- The bytes of a place in the table are in the table. -/
theorem slot_table (bx : BitVec 64) {j q n : Nat} (hn : n ≤ 16) (hj : j < n) (hq : q < 8) :
    (slot bx j + BitVec.ofNat 64 q - bx).toNat < 8 + 8 * n := by
  rw [slot_off bx (by omega) hq]
  omega

/-- **`WaitAt` goes on over a change of the memory** in the 8 bytes for the status word and the 8 bytes below `rsp`, with the
registers `rsp`, `rbx`, `r12`, `r15` kept. -/
theorem WaitAt.keeps {d' : MachineData} (h : WaitAt rest image claim himg b n i lo pid d kids) (hdf : d'.df = d.df)
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx = d.regs.rbx) (h12 : d'.regs.r12 = d.regs.r12)
    (h15 : d'.regs.r15 = d.regs.r15) (hin : ∀ x : BitVec 64, x ∈ d.dmem → x ∈ d'.dmem)
    (hout : ∀ x : BitVec 64, ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8 → ¬ (x - d.regs.rbx.toBitVec).toNat < 8 →
      d'.dmem[x]? = d.dmem[x]?) : WaitAt rest image claim himg b n i lo pid d' kids := by
  have hmost := h.most
  refine ⟨⟨hdf.trans h.df, hsp ▸ h.aligned, ?_, by rw [hsp]; exact h.cellApart, ?_, by rw [hsp]; exact h.tablesOff⟩, h.most,
    h.left, h12 ▸ h.count, h15 ▸ h.here, h.zero, hbx ▸ h.tabOk, ?_, by rw [hbx, hsp]; exact h.tabStack,
    by rw [hbx]; exact h.tabTables, ?_, h.past⟩
  · rw [hsp]
    exact fun q hq => hin _ (h.cell q hq)
  · refine kmatches_agree h.tablesIn fun x c hc => hout x (fun hx => ?_) fun hx => ?_
    · rw [h.tablesOff x hx] at hc
      cases hc
    · rw [h.tabTables x (by omega)] at hc
      cases hc
  · rw [hbx]
    exact fun x hx => hin x (h.tabMapped x hx)
  · rw [hbx]
    refine @Begun.agree image (host rest) _ _ _ _ _ _ _ _ _ h.begun fun j hj hn q hq => ?_
    refine hout _ (h.tabStack _ (slot_table _ hmost hn hq)) ?_
    rw [slot_off _ (by omega) hq]
    omega

/-- **The child of range `i` was reported with 0**: its claim holds, and the next range is at the head of the loop. The other
children are still in the list. -/
theorem WaitAt.next {d' : MachineData} {before after : List Kid} {k : Kid} (h : WaitAt rest image claim himg b n i lo pid d kids)
    (hn : i + 1 < n) (hk : kids = before ++ k :: after) (hp : k.pid = pid i) (hm : (pid i).msb = false)
    (hc : claim b (lo i) (hiOf n lo i)) (hdf : d'.df = d.df) (hsp : d'.regs.rsp = d.regs.rsp)
    (hbx : d'.regs.rbx = d.regs.rbx) (h12 : d'.regs.r12 = d.regs.r12) (h15 : d'.regs.r15.toNat = i + 1)
    (hmem : d'.dmem = d.dmem) : WaitAt rest image claim himg b n (i + 1) lo pid d' (before ++ after) := by
  refine ⟨⟨hdf.trans h.df, hsp ▸ h.aligned, by rw [hsp, hmem]; exact h.cell, by rw [hsp]; exact h.cellApart, hmem ▸ h.tablesIn,
    by rw [hsp]; exact h.tablesOff⟩, h.most, hn, h12 ▸ h.count, h15, h.zero, hbx ▸ h.tabOk, by rw [hbx, hmem]; exact h.tabMapped,
    by rw [hbx, hsp]; exact h.tabStack, by rw [hbx]; exact h.tabTables, ?_, fun j hj => ?_⟩
  · rw [hbx, hmem]
    have hb := h.begun
    refine @Begun.mk image (host rest) _ _ _ _ _ _ _ _
      (fun j hj hn => @Begun.table image (host rest) _ _ _ _ _ _ _ _ hb j (by omega) hn) (fun j hj hn => ?_)
      (fun j j' hj hjj hn => @Begun.apart image (host rest) _ _ _ _ _ _ _ _ hb j j' (by omega) hjj hn)
    refine (@Begun.child image (host rest) _ _ _ _ _ _ _ _ hb j (by omega) hn).imp id fun ⟨k', hk', hp', he⟩ => ⟨k', ?_, hp', he⟩
    have hne : k' ≠ k := by
      rintro rfl
      exact @Begun.apart image (host rest) _ _ _ _ _ _ _ _ hb i j (Nat.le_refl _) (by omega) hn hm (hp.symm.trans hp')
    rw [hk] at hk'
    rcases List.mem_append.mp hk' with h1 | h1
    · exact List.mem_append_left _ h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact absurd h2 hne
      · exact List.mem_append_right _ h2
  · by_cases e : j = i
    · subst e
      exact hc
    · exact h.past j (by omega)

/-- **What the four bytes of a status word say when they read as 0**: the word is 0. -/
theorem word_zero {word : Nat} (hw : word < 2 ^ 32)
    (h : BitVec.ofInt 32 (Int.ofBytes ((List.range 4).map fun i => UInt8.ofNat (word / 256 ^ i % 256))) = 0#32) : word = 0 := by
  have e : Int.ofBytes ((List.range 4).map fun i => UInt8.ofNat (word / 256 ^ i % 256)) = (word : Int) := by
    simp [List.range, List.range.loop, Int.ofBytes]
    omega
  rw [e] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofInt] at this
  simp at this
  omega

/-- What the 0 of the parent needs: the claims of all ranges together. -/
def AllMean (claim : ByteArray → Nat → Nat → Prop) (good : ByteArray → Prop) (b : ByteArray) : Prop :=
  ∀ (n : Nat) (lo : Nat → Nat), lo 0 = 0 → (∀ i, i ≤ n → claim b (lo i) (if i = n then 2 ^ 64 - 1 else lo (i + 1))) → good b

/-- The claims of the ranges 0 to `n - 1` with the ends as the loop makes them. -/
theorem AllMean.use {good : ByteArray → Prop} (h : AllMean claim good b) (h0 : lo 0 = 0) (hn : 0 < n)
    (hc : ∀ j, j < n → claim b (lo j) (hiOf n lo j)) : good b := by
  refine h (n - 1) lo h0 fun i hi => ?_
  have e : hiOf n lo i = if i = n - 1 then 2 ^ 64 - 1 else lo (i + 1) := by
    unfold hiOf
    by_cases hl : i = n - 1
    · rw [ite_eq_left hl, ite_eq_left (by omega)]
    · rw [ite_eq_right hl, ite_eq_right (by omega)]
  exact e ▸ hc i (by omega)

/-- Where the parent ends. -/
abbrev Stops (s : Par) : Prop := @Ended (host rest) isFile s.p

/-- A run of the parent alone that ends is a run of the parent that stops, whatever children it has. -/
theorem stops_of_ended {p : Proc} (h : Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile) p) :
    Eventually (@parentStep (host rest) image) (Stops rest isFile) ⟨p, kids⟩ :=
  @parent_of_sys (host rest) image _ _ _ _ h fun _ hq => .done _ hq

/-! ## The runs -/

/-- The low 32 bits of a 32-bit value in a 64-bit register. -/
theorem low32 (v : BitVec 32) : BitVec.ofNat 32 (BitVec.setWidth 64 v).toNat = v :=
  BitVec.eq_of_toNat_eq (by have := v.isLt; rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega)

/-- Its low byte. -/
theorem low8 (v : BitVec 32) : BitVec.ofNat 8 (BitVec.ofNat 64 (BitVec.setWidth 64 v).toNat).toNat = BitVec.ofNat 8 v.toNat :=
  BitVec.eq_of_toNat_eq (by
    have := v.isLt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega)

#guard_msgs (drop info) in
/-- 264 (`_start__not_yes`): the status word `v` is not 0. When its low byte is 0, the next byte is the child's exit status, which
is then not 0: it is the answer when it is at most 3. Everything else is a failure. -/
theorem not_yes (E : @OsEntries (host rest)) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    {v : BitVec 32} (hv : d.regs.rax.toBitVec = BitVec.setWidth 64 v) (h0 : v ≠ 0#32) :
    Eventually (@parentStep (host rest) image) (Stops rest isFile)
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 264⟩, inp⟩, kids⟩ := by
  apply parent_runs rest image E
  sym =>
  kstep 2
  tactic =>
  rename_i v1 _
  refine all_ite (fun _ => .done _ (stops_of_ended rest image isFile (die_no_status rest image isFile E _ inp hc))) (fun hz => ?_)
  sym =>
  kstep 3
  tactic =>
  rename_i v2 _ _ _ _
  refine all_ite (fun _ => .done _ (stops_of_ended rest image isFile (die_no_status rest image isFile E _ inp hc))) (fun _ => ?_)
  have hv2 : v2 = v >>> 8 := by
    have e : BitVec.ofNat 32 d.regs.rax.toBitVec.toNat = v := by
      rw [hv]
      exact low32 v
    exact congrArg (BitVec.ushiftRight · 8) e
  have hlow : v.toNat % 256 = 0 := by
    have e : v1 = BitVec.ofNat 8 v.toNat := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, hv, BitVec.and_self]
      exact low8 v
    have e0 : v1 = 0#8 := by
      by_cases h1 : v1 = 0#8
      · exact h1
      · refine absurd ?_ hz
        rw [Bool.not_eq_true', beq_eq_false_iff_ne]
        exact h1
    have := congrArg BitVec.toNat (e.symm.trans e0)
    simpa using this
  clear_value v2
  subst hv2
  sym =>
  kstep 1
  tactic =>
  refine .done _ (stops_of_ended rest image isFile (answer_run rest image isFile E _ inp hc fun h => ?_))
  refine absurd ?_ h0
  have h' : (BitVec.setWidth 64 (v >>> 8)).toNat = 0 := h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h'
  have := v.isLt
  exact BitVec.eq_of_toNat_eq (by simp; omega)

#guard_msgs (drop info) in
/-- 255: `os_wait4` has answered. Another answer than the pid: a failure. -/
theorem wait_other (E : @OsEntries (host rest)) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hne : d.regs.rax.toBitVec ≠ d.regs.r14.toBitVec) :
    Eventually (@parentStep (host rest) image) (Stops rest isFile)
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 255⟩, inp⟩, kids⟩ := by
  apply parent_runs rest image E
  sym =>
  kstep 2
  tactic =>
  refine all_ite (fun _ => .done _ (stops_of_ended rest image isFile (die_no_wait rest image isFile E _ inp hc))) (fun hz => ?_)
  refine absurd ?_ hz
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro he
  apply hne
  have e : d.regs.rax.toBitVec - d.regs.r14.toBitVec = 0#64 := by
    refine Eq.trans ?_ he
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

#guard_msgs (drop info) in
/-- 255: `os_wait4` has answered with the pid, and the status word is `word`. When it is 0 the child ended by itself with 0
(`hzero`), so the claim holds of the range: the next range, or the answer 0. Else `not_yes`. -/
theorem wait_pid (E : @OsEntries (host rest)) {before after : List Kid} {k : Kid} {word : Nat}
    (h : WaitAt rest image claim himg b n i lo pid d kids) (hk : kids = before ++ k :: after) (hp : k.pid = pid i)
    (hm : (pid i).msb = false) (heq : d.regs.rax.toBitVec = d.regs.r14.toBitVec) (hw : word < 2 ^ 32)
    (hat : HasAt d.dmem d.regs.rbx.toBitVec ((List.range 4).map fun i => UInt8.ofNat (word / 256 ^ i % 256)))
    (hzero : word = 0 → claim b (lo i) (hiOf n lo i))
    (hall : (∀ j, j < n → claim b (lo j) (hiOf n lo j)) → Accepts isFile inp)
    (hnext : ∀ d' kids', WaitAt rest image claim himg b n (i + 1) lo pid d' kids' →
      Eventually (@parentStep (host rest) image) (Stops rest isFile)
        ⟨⟨⟨d', (Text.Start.code ++ rest).toExecutable.addrOf 245⟩, inp⟩, kids'⟩) :
    Eventually (@parentStep (host rest) image) (Stops rest isFile)
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 255⟩, inp⟩, before ++ after⟩ := by
  have hf := focus hat (by simp)
  have ea := addr_disp d.regs.rbx 0
  rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at ea
  rw [← ea] at hf
  apply parent_runs rest image E
  sym =>
  kstep 2
  tactic =>
  rename_i vc _
  have hvc : (vc == BitVec.zero 64) = true := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [heq, BitVec.sub_self]
    rfl
  simp only [hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic => exact hf
  case h_len => tactic => simp
  kstep 2
  tactic =>
  rename_i v1 _
  have hv1 : v1 = BitVec.ofInt 32 (Int.ofBytes ((List.range 4).map fun i => UInt8.ofNat (word / 256 ^ i % 256))) := by
    refine Eq.trans ?_ (low32 _)
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.and_self, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hz1 : (v1 == BitVec.zero 32) = decide (v1 = 0#32) := rfl
  clear_value v1
  subst hv1
  rw [hz1]
  by_cases h0 : BitVec.ofInt 32 (Int.ofBytes ((List.range 4).map fun i => UInt8.ofNat (word / 256 ^ i % 256))) = 0#32
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hc := hzero (word_zero hw h0)
    have h12 : d.regs.r12.toBitVec.toNat = n := h.count
    have h15 : d.regs.r15.toBitVec.toNat = i := h.here
    have hmost := h.most
    have hleft := h.left
    sym =>
    kstep 3
    tactic =>
    rename_i vi _ vj _
    have hvi : vi.toNat = i + 1 := by
      have e : vi = d.regs.r15.toBitVec + 1#64 := congrArg (· + 1#64) (ofNat_shift _)
      rw [e, BitVec.toNat_add, h15, show (1#64 : BitVec 64).toNat = 1 from rfl]
      omega
    have hvj : vj = vi - d.regs.r12.toBitVec := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear_value vi vj
    subst hvj
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [jb_cond, h12, hvi]
    by_cases hlt : i + 1 < n
    · simp only [hlt, decide_true, ↓reduceIte]
      exact .done _ (hnext _ _ (h.next rest image hlt hk hp hm hc rfl rfl rfl rfl hvi rfl))
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      refine .done _ (stops_of_ended rest image isFile (answer_run rest image isFile E _ inp h.cell fun _ => hall fun j hj => ?_))
      by_cases e : j = i
      · subst e
        exact hc
      · exact h.past j (by omega)
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ (not_yes rest image isFile E h.cell rfl h0)

#guard_msgs (drop info) in
/-- 250: the word for the status is written: `os_wait4` for the range, then `wait_other` or `wait_pid`. -/
theorem wait_called (E : @OsEntries (host rest)) {k : Kid}
    (h : WaitAt rest image claim himg b n i lo pid d kids) (hk : k ∈ kids) (hp : k.pid = pid i)
    (he : @KidEnds (host rest) image (claim b (lo i) (hiOf n lo i)) k.start) (hm : (pid i).msb = false)
    (h14 : d.regs.r14.toBitVec = pid i)
    (hall : (∀ j, j < n → claim b (lo j) (hiOf n lo j)) → Accepts isFile inp)
    (hnext : ∀ d' kids', WaitAt rest image claim himg b n (i + 1) lo pid d' kids' →
      Eventually (@parentStep (host rest) image) (Stops rest isFile)
        ⟨⟨⟨d', (Text.Start.code ++ rest).toExecutable.addrOf 245⟩, inp⟩, kids'⟩) :
    Eventually (@parentStep (host rest) image) (Stops rest isFile)
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 250⟩, inp⟩, kids⟩ := by
  have hmost := h.most
  have hleft := h.left
  obtain ⟨before, after, hka⟩ := List.append_of_mem hk
  obtain ⟨bs, hl, hf⟩ := h.cell.focus
  apply parent_runs rest image E
  sym =>
  kstep 5
  tactic =>
  refine .done _ ?_
  refine @parent_wait4 (host rest) image _ _ _ _ ⟨rfl, xor_same _, ?_, before, k, after, hka, hp.trans h14.symm, ?_⟩
  · intro x hx
    exact mem_storeInt (h.tabMapped x (Nat.lt_of_lt_of_le hx (by omega)))
  intro mem hch
  have hch' : ChangedIn (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
      ((Text.Start.code ++ rest).toExecutable.addrOf 255).toBitVec.toInt) d.regs.rbx.toBitVec 4 mem := hch
  clear hch
  have hin : ∀ x : BitVec 64, x ∈ d.dmem → x ∈ mem := fun x hx => (hch'.1 x).mpr (mem_storeInt hx)
  have hout : ∀ x : BitVec 64, ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8 → ¬ (x - d.regs.rbx.toBitVec).toNat < 8 →
      mem[x]? = d.dmem[x]? := fun x h1 h2 =>
    (hch'.2 x (by omega)).trans (getElem?_storeInt_out (by omega) h1)
  refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 255, ?_, ?_⟩
  · refine retAddr_agree _ h.cell fun q hq => hch'.2 _ fun hlt => ?_
    exact h.tabStack _ (Nat.lt_of_lt_of_le hlt (by omega)) (by rw [sub_add_ofNat (by omega)]; exact hq)
  intro rcx r11 fl z
  refine ⟨fun res hres => ?_, fun word hw hat hword => ?_⟩
  · refine wait_other rest image isFile E (fun q hq => ?_) fun he => hres (he.trans (h14.trans hp.symm))
    refine hin _ ?_
    have e : d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64 = d.regs.rsp.toBitVec - 8#64 := sub_add_sub _
    exact (congrArg (· + BitVec.ofNat 64 q ∈ d.dmem) e).mpr (h.cell q hq)
  · refine wait_pid rest image isFile E (h.keeps rest image ?_ ?_ ?_ ?_ ?_ ?_ ?_) hka hp hm ?_ hw hat (fun h0 => ?_) hall hnext
    · rfl
    · exact BitVec.sub_add_cancel _ _
    · rfl
    · rfl
    · rfl
    · exact hin
    · exact hout
    · exact hp.trans h14.symm
    · rcases hword with ⟨st, hst, he'⟩ | hne
      · have : st = 0 := by omega
        subst this
        exact @claim_of_reported_zero (host rest) image _ _ he hst
      · exact absurd (by rw [h0]) hne

#guard_msgs (drop info) in
/-- 249: the range has a pid: `os_wait4` for it, then `wait_other` or `wait_pid`. -/
theorem wait_call (E : @OsEntries (host rest)) {k : Kid}
    (h : WaitAt rest image claim himg b n i lo pid d kids) (hk : k ∈ kids) (hp : k.pid = pid i)
    (he : @KidEnds (host rest) image (claim b (lo i) (hiOf n lo i)) k.start) (hm : (pid i).msb = false)
    (h14 : d.regs.r14.toBitVec = pid i)
    (hall : (∀ j, j < n → claim b (lo j) (hiOf n lo j)) → Accepts isFile inp)
    (hnext : ∀ d' kids', WaitAt rest image claim himg b n (i + 1) lo pid d' kids' →
      Eventually (@parentStep (host rest) image) (Stops rest isFile)
        ⟨⟨⟨d', (Text.Start.code ++ rest).toExecutable.addrOf 245⟩, inp⟩, kids'⟩) :
    Eventually (@parentStep (host rest) image) (Stops rest isFile)
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 249⟩, inp⟩, kids⟩ := by
  have hmost := h.most
  obtain ⟨bs, hl, hf⟩ := split_at (m := d.dmem) (a := d.regs.rbx.toBitVec) (n := 4) (by omega)
    fun q hq => h.tabMapped _ (by rw [sub_add_ofNat (by omega)]; omega)
  have ea := addr_disp d.regs.rbx 0
  rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at ea
  rw [← ea] at hf
  apply parent_runs rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hf
  case h_len => tactic => exact hl
  tactic =>
  have hval := congrArg (fun A => Mem.storeInt d.dmem A 4 (-1)) ea
  refine .done _ (wait_called rest image isFile E (h.keeps rest image rfl rfl rfl rfl rfl
    (fun x hx => mem_storeInt hx) fun x _ hx => ?_) hk hp he hm h14 hall hnext)
  exact (congrArg (·[x]?) hval).trans (getElem?_storeInt_out (by omega) (by omega))

/-- The place in the table that `8(%rbx,%r15,8)` names. -/
theorem slot_read (bx r15 : UInt64) (h : r15.toBitVec.toNat = i) (hi : i < 16) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 bx.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 r15.toNat).toInt * ((8 : Nat) : Int)) + BitVec.ofInt 64 (8 : Int64).toInt) =
      slot bx.toBitVec i := by
  have hy : r15.toBitVec = BitVec.ofNat 64 i := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact h)
  rw [addr_bid bx r15 8, hy, show (8 : Int64).toBitVec = 8#64 from rfl]
  unfold slot
  bv_omega

set_option maxRecDepth 100000 in
/-- The label `_start__wait` takes no bytes: it is the address of the load behind it. -/
theorem wait_place : (Text.Start.code ++ rest).toExecutable.addrOf 245 = (Text.Start.code ++ rest).toExecutable.addrOf 246 := by
  have hl : (Text.Start.code ++ rest)[245]? = some (.label "_start__wait") := rfl
  have hs : L.toLayout.size 245 = 0 := by
    unfold Kraken.Layout.size
    rw [hl]
  have hp : (Text.Start.code ++ rest).toExecutable.program[245]? = some ⟨.label "_start__wait", 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, hl, Option.map_some, hs]
  rw [Kraken.Executable.addrOf_succ _ hp]
  exact (Int64.add_zero _).symm

#guard_msgs (drop info) in
/-- 245 (`_start__wait`): one range: its pid is read from the table; a negative one is the note of a failed fork. -/
theorem wait_one (E : @OsEntries (host rest)) (h : WaitAt rest image claim himg b n i lo pid d kids)
    (hall : (∀ j, j < n → claim b (lo j) (hiOf n lo j)) → Accepts isFile inp)
    (hnext : ∀ d' kids', WaitAt rest image claim himg b n (i + 1) lo pid d' kids' →
      Eventually (@parentStep (host rest) image) (Stops rest isFile)
        ⟨⟨⟨d', (Text.Start.code ++ rest).toExecutable.addrOf 245⟩, inp⟩, kids'⟩) :
    Eventually (@parentStep (host rest) image) (Stops rest isFile)
      ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 245⟩, inp⟩, kids⟩ := by
  have hmost := h.most
  have hleft := h.left
  have hh : d.regs.r15.toBitVec.toNat = i := h.here
  obtain ⟨bs, hl, hval, hf⟩ : ∃ bs : List UInt8, bs.length = 8 ∧ BitVec.ofInt 64 (Int.ofBytes bs) = pid i ∧
      (d.dmem =⋆ Eq (bs.At (slot d.regs.rbx.toBitVec i)) ⋆ Eq (without d.dmem (slot d.regs.rbx.toBitVec i) 8)) := by
    refine ⟨Int.toBytes 8 (pid i).toInt, Int.toBytes_length _ _, BitVec.ofInt_ofBytes_toBytes 64 8 rfl _, ?_⟩
    have := focus (@Begun.table image (host rest) _ _ _ _ _ _ _ _ h.begun i (Nat.le_refl _) hleft)
      (by rw [Int.toBytes_length]; decide)
    rw [Int.toBytes_length] at this
    exact this
  rw [← slot_read _ _ hh (Nat.lt_of_lt_of_le hleft hmost)] at hf
  rw [wait_place rest]
  apply parent_runs rest image E
  sym =>
  kstep 1
  case h_mem => tactic => exact hf
  case h_len => tactic => exact hl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = pid i := by
    refine Eq.trans ?_ hval
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.and_self, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hvm : v.msb = (pid i).msb := congrArg BitVec.msb hv
  by_cases hm : (pid i).msb = true
  · simp only [hvm.trans hm, ↓reduceIte]
    exact .done _ (stops_of_ended rest image isFile (die_no_fork rest image isFile E _ inp h.cell))
  · simp only [hvm.trans (Bool.eq_false_iff.mpr hm), Bool.false_eq_true, ↓reduceIte]
    rcases @Begun.child image (host rest) _ _ _ _ _ _ _ _ h.begun i (Nat.le_refl _) hleft with h1 | ⟨k, hk, hp, he⟩
    · exact absurd h1 hm
    · exact .done _ (wait_call rest image isFile E (h.keeps rest image rfl rfl rfl rfl rfl (fun _ hx => hx) fun _ _ _ => rfl)
        hk hp he (by simpa using hm) hval hall hnext)

/-- **The waiting loop**: every run of the parent from its head comes to `os_exit` with 0 to 3 or 125, and with 0 only if the
input is accepted, which has to follow from the claims of all ranges. -/
theorem wait_run (E : @OsEntries (host rest))
    (hall : (∀ j, j < n → claim b (lo j) (hiOf n lo j)) → Accepts isFile inp) :
    ∀ (f i : Nat) (d : MachineData) (kids : List Kid), n ≤ i + f → WaitAt rest image claim himg b n i lo pid d kids →
      Eventually (@parentStep (host rest) image) (Stops rest isFile)
        ⟨⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 245⟩, inp⟩, kids⟩
  | 0, i, d, kids, hf, h => absurd h.left (by omega)
  | f + 1, i, d, kids, hf, h => wait_one rest image isFile E h hall fun d' kids' h' =>
      wait_run E hall f (i + 1) d' kids' (by omega) h'

#print axioms wait_run
#print axioms AllMean.use

end Doppio.Par.Fork
