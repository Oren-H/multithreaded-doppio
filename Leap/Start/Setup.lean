module

public import Leap.Start.Fail
import all Leap.Start.Text
import Kraken.Tactics
import Kraken.X64.Sep

/-!
# From the command line to the first call of the checker: the input is opened and read to its end

Each lemma is about a state at a numbered directive of the start code and ends by applying the lemma of the next
stretch.

* `parsed_run` (62), `open_run` (69): `os_openat`; the memory for the input, as large as the work
  region (the number of GiB times 2^30 bytes).
* `area_run` (81), `huge_run` (88): what `os_mmap` left, and the advice to use huge pages.
* `read_run` (89), `got_run` (96): one round of the loop: `os_read` into the rest of the memory. An error
  is a failure; the answer 0 ends the loop; else the bytes are counted, and when the memory is full the run fails, so
  no part of an input is taken for the whole. `read_loop`: the loop, by induction on the bytes of the memory that are
  still free: every round but the last fills at least one.
* `work_run` (106), `map_work_run` (115): the work region's `os_mmap`, its address rounded up to a
  multiple of 2 MiB, the advice to use huge pages. The state is then `Ready` (126).
-/

public section

namespace ConLecheX86.Start

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image : Nat → Prop)
  (isFile : ZeroMeans)

/-- What the run goes on with from the state `Ready` (126), with an input that was read to its end. -/
@[expose] def Goes (himg : X86WP.Heap.Heap) : Prop :=
  ∀ (d : MachineData) (f : Input), f.ended = true → isFile f.name → Ready image himg f.bytes d →
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 126⟩, some f⟩

#guard_msgs (drop info) in
/-- 115: after the work region's `os_mmap`. A failure: the failure line. Else the work region's address is
rounded up to 2 MiB, `os_madvise` asks for huge pages, and the state is `Ready`. -/
theorem map_work_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name)
    (hf : Frame image himg d) (hi : Area himg f.bytes d) (hlen : d.regs.rbp.toNat = f.bytes.size)
    (m : DataMem) (him : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → x ∈ m)
    (hz : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat →
      ZeroPages image himg m d d.regs.rax.toBitVec (pageUp (d.regs.r13.toNat + 2097152))) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 115⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  rename_i v st
  have hv : v = d.regs.rax.toBitVec - 18446744073709547520#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [ja_cond]
  by_cases hgt : (18446744073709547520#64 : BitVec 64).toNat < d.regs.rax.toBitVec.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    exact .done _ (die_no_map rest image isFile E _ _ hf.cell)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    rename_i _ _ _ _ vw _ _
    have hw : vw = (2097151#64 + d.regs.rax.toBitVec) - ((2097151#64 + d.regs.rax.toBitVec) &&& 2097151#64) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have zp := hz (by rw [lit_4096] at hgt; exact hgt)
    have hn := le_pageUp (d.regs.r13.toNat + 2097152)
    have hzo := zp.ok
    have hq := round_2m d.regs.rax.toBitVec (by omega)
    rw [← hw] at hq
    have hin : ∀ x : BitVec 64, (x - vw).toNat < d.regs.r13.toNat →
        (x - d.regs.rax.toBitVec).toNat < pageUp (d.regs.r13.toNat + 2097152) :=
      fun x hx => block_in hq.1 (by omega) (by omega) hx
    refine .done _ ?_
    refine @sys_call (host rest) image E .madvise _ _ _ ?_
    refine Or.inl ⟨rfl, fun res => ⟨(Start.code ++ rest).toExecutable.addrOf 126, retAddr_storeInt hf.cell _, ?_⟩⟩
    intro rcx r11 fl z
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    refine hk _ f hend hname ⟨hf.keeps image rfl hsp (keeps_storeInt _ _ _), hi.keeps hsp rfl rfl (keeps_storeInt _ _ _),
      hlen, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi'
      rw [List.getElem_replicate]
      have hi2 : i < d.regs.r13.toNat := by
        rw [List.length_replicate] at hi'
        exact hi'
      have hx : (vw + BitVec.ofNat 64 i - vw).toNat < d.regs.r13.toNat := by
        rw [sub_add_ofNat (by omega)]
        exact hi2
      exact (getElem?_storeInt_out (by omega) (zp.stack _ (hin _ hx))).trans (zp.zero _ (hin _ hx))
    · show vw.toNat + d.regs.r13.toNat ≤ 2 ^ 64
      omega
    · intro x hx
      show ¬ (x - (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)).toNat < 8
      rw [sub_add_sub]
      exact zp.stack x (hin x hx)
    · exact fun x hx => zp.tables x (hin x hx)
    · exact fun x hx hx' => zp.fresh x (hin x hx') (him x hx)
    · exact fun x hx => zp.apart x (hin x hx)

#guard_msgs (drop info) in
/-- 106: the input is read to its end: the work region's `os_mmap` (2 MiB more than its length), then
`map_work_run`. -/
theorem work_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name)
    (hf : Frame image himg d) (hi : Area himg f.bytes d) (hlen : d.regs.rbp.toNat = f.bytes.size)
    (h13 : d.regs.r13.toNat ≤ 2 ^ 46) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 106⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  rename_i v4 _ vs _ v1 _ _
  have h4 : BitVec.setWidth 64 v4 = 0#64 := by simp (config := { zetaDelta := true })
  have h1 : BitVec.setWidth 64 v1 = 0#64 := by simp (config := { zetaDelta := true })
  have hs : vs = 2097152#64 + d.regs.r13.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h13' : d.regs.r13.toBitVec.toNat ≤ 2 ^ 46 := h13
  have hsn : vs.toNat = d.regs.r13.toNat + 2097152 := by
    have e : (2097152#64 : BitVec 64).toNat = 2097152 := rfl
    have e' : d.regs.r13.toNat = d.regs.r13.toBitVec.toNat := rfl
    rw [hs, BitVec.toNat_add, e, e']
    omega
  have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  refine .done _ ?_
  refine @sys_call (host rest) image E .mmap _ _ _ ?_
  refine ⟨h4, rfl, rfl, h1, ?_, ?_⟩
  · intro res hres
    refine ⟨(Start.code ++ rest).toExecutable.addrOf 115, retAddr_storeInt hf.cell _, ?_⟩
    intro rcx r11 fl z
    exact map_work_run rest image isFile E himg hk _ f hend hname (hf.keeps image rfl hsp (keeps_storeInt _ _ _))
      (hi.keeps hsp rfl rfl (keeps_storeInt _ _ _)) hlen d.dmem hi.mapped (fun hn => absurd hres hn)
  · intro q hfr0
    have hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
        ((Start.code ++ rest).toExecutable.addrOf 115).toBitVec.toInt) q (pageUp vs.toNat) := hfr0
    have hN : pageUp vs.toNat ≤ 2 ^ 64 := by have := hfr.2.1; omega
    refine ⟨(Start.code ++ rest).toExecutable.addrOf 115,
      retAddr_fresh (bs := List.replicate (pageUp vs.toNat) (0 : UInt8)) _ hf.cell
        (by rw [List.length_replicate]; exact hN)
        (fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi)), ?_⟩
    intro rcx r11 fl z
    have hkeep := (keeps_storeInt (d.regs.rsp.toBitVec - 8#64) d.dmem
      ((Start.code ++ rest).toExecutable.addrOf 115).toBitVec.toInt).trans
      (keeps_fresh (bs := List.replicate (pageUp vs.toNat) (0 : UInt8)) (by rw [List.length_replicate]; exact hN)
        fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi))
    refine map_work_run rest image isFile E himg hk _ f hend hname (hf.keeps image rfl hsp hkeep)
      (hi.keeps hsp rfl rfl hkeep) hlen d.dmem hi.mapped (fun _ => ?_)
    have e : pageUp vs.toNat = pageUp (d.regs.r13.toNat + 2097152) := by rw [hsn]
    refine zeroPages_intro image hf (e ▸ hfr) ?_ hsp
    show Mem.storeBytes _ q (List.replicate (pageUp vs.toNat) 0) = _
    rw [e]
    rfl

/-- **The rest of the loop**: from its head (89) with a record of the input that is longer than `n` bytes. -/
def Again (himg : X86WP.Heap.Heap) (n : Nat) : Prop :=
  ∀ (d : MachineData) (f : Input), isFile f.name → Frame image himg d → Area himg f.bytes d →
    d.regs.rbp.toNat = f.bytes.size → d.regs.r14.toBitVec = f.fd → d.regs.r13.toNat ≤ 2 ^ 46 →
    f.bytes.size < d.regs.r13.toNat → n < f.bytes.size →
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 89⟩, some f⟩

set_option maxRecDepth 100000 in
/-- `_start__read` is the directive 89 of the program. -/
theorem lbl_read : @Labels.label! (Start.code ++ rest).toExecutable.labels "_start__read" =
    (Start.code ++ rest).toExecutable.addrOf 89 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

/-- The condition of `jb` after `cmp b, a`: `a` is below `b`, unsigned. -/
theorem jb_cond (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  have hs : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, BitVec.unsigned]
  omega

#guard_msgs (drop info) in
/-- 96: after `os_read`, which has handed over the bytes `bs` (or has failed). An error: the failure line. No
byte: the input is read to its end (`work_run`). Else the bytes are counted; the memory is full: the failure line; it is
not: the next round. -/
theorem got_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (inp : Option Input) (n : Nat) (hf : Frame image himg d) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hbp : d.regs.rbp.toNat = n)
    (hgot : d.regs.rax.toBitVec.msb = false → ∃ (f : Input) (bs : ByteArray), inp = some f ∧ isFile f.name ∧
      Area himg f.bytes d ∧ d.regs.r14.toBitVec = f.fd ∧ f.bytes.size = n + bs.size ∧ f.ended = bs.isEmpty ∧
      d.regs.rax.toBitVec = BitVec.ofNat 64 bs.size)
    (hagain : Again rest image isFile himg n) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 96⟩, inp⟩ := by
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_read rest image isFile E _ _ hf.cell)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, bs, rfl, hname, hi, h14, hsz, hend, hax⟩ := hgot (by simpa using hneg)
    have hfits := hi.fits
    have haxn : d.regs.rax.toBitVec.toNat = bs.size := by
      rw [hax, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    sym =>
    kstep
    tactic =>
    refine all_ite (fun hz => ?_) (fun hz => ?_)
    · have h0 : bs.size = 0 := by
        rw [← haxn, eq_of_beq hz]
        rfl
      exact .done _ (work_run rest image isFile E himg hk _ f (by rw [hend]; exact beq_iff_eq.mpr h0) hname
        ⟨hf.df, hf.aligned, hf.cell, hf.cellApart, hf.tablesIn, hf.tablesOff⟩
        ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩ (by show d.regs.rbp.toNat = _; omega) h13)
    · have h0 : bs.size ≠ 0 := by
        intro h0
        apply hz
        rw [hax, h0]
        rfl
      sym =>
      kstep
      tactic =>
      rename_i vr _ vc _
      have hvr : vr = d.regs.rax.toBitVec + d.regs.rbp.toBitVec := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hvc : vc = vr - d.regs.r13.toBitVec := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hbp' : d.regs.rbp.toBitVec.toNat = n := hbp
      have h13' : d.regs.r13.toBitVec.toNat ≤ 2 ^ 46 := h13
      have hfits' : f.bytes.size ≤ d.regs.r13.toBitVec.toNat := hfits
      have hsum : vr.toNat = f.bytes.size := by
        rw [hvr, BitVec.toNat_add, haxn, hbp']
        omega
      have hf2 : ∀ (r : Reg64s) (st : StatusFlags), r.rsp = d.regs.rsp →
          Frame image himg { d with regs := r, status := st } := fun r st hr =>
        ⟨hf.df, hr ▸ hf.aligned, hr ▸ hf.cell, hr ▸ hf.cellApart, hf.tablesIn, hr ▸ hf.tablesOff⟩
      refine all_ite (fun hlt => ?_) (fun _ => ?_)
      · have hlt' : vr.toNat < d.regs.r13.toBitVec.toNat := by
          rw [hvc, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, jb_cond] at hlt
          exact of_decide_eq_true hlt
        exact .done _ (hagain _ f hname (hf2 _ _ rfl) ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩
          hsum h14 h13 (by show _ < d.regs.r13.toBitVec.toNat; omega) (by omega))
      · exact .done _ (die_too_large rest image isFile E _ _ hf.cell)

#guard_msgs (drop info) in
/-- 89: one round of the loop: `os_read` into the memory that is still free, then `got_run`. -/
theorem read_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (f : Input) (hname : isFile f.name) (hf : Frame image himg d) (hi : Area himg f.bytes d)
    (hlen : d.regs.rbp.toNat = f.bytes.size) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hroom : f.bytes.size < d.regs.r13.toNat) (hagain : Again rest image isFile himg f.bytes.size) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 89⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  rename_i vs _ vd _ _
  have hvs : vs = d.regs.rbp.toBitVec + d.regs.rbx.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hvd : vd = d.regs.r13.toBitVec - d.regs.rbp.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen' : d.regs.rbp.toBitVec.toNat = f.bytes.size := hlen
  have h13' : d.regs.r13.toBitVec.toNat ≤ 2 ^ 46 := h13
  have hroom' : f.bytes.size < d.regs.r13.toBitVec.toNat := hroom
  have hok : d.regs.rbx.toBitVec.toNat + d.regs.r13.toBitVec.toNat ≤ 2 ^ 63 := hi.ok
  have hsn : vs.toNat = d.regs.rbx.toBitVec.toNat + f.bytes.size := by
    rw [hvs, BitVec.toNat_add, hlen']
    omega
  have hdn : f.bytes.size + vd.toNat = d.regs.r13.toNat := by
    show _ = d.regs.r13.toBitVec.toNat
    rw [hvd, BitVec.toNat_sub, hlen']
    omega
  have hin : ∀ x : BitVec 64, (x - vs).toNat < vd.toNat → (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat :=
    fun x hx => block_in (by omega) (by omega) (by have := hi.ok; omega) hx
  have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  have hdn' : f.bytes.size + vd.toNat = d.regs.r13.toBitVec.toNat := hdn
  refine .done _ ?_
  refine @sys_call (host rest) image E .read _ _ _ ?_
  refine ⟨f, rfl, h14, (show 0 < vd.toNat by omega), fun x hx => mem_storeInt (hi.mapped x (hin x hx)), ?_⟩
  intro mem hch0
  have hch : ChangedIn (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
      ((Start.code ++ rest).toExecutable.addrOf 96).toBitVec.toInt) vs vd.toNat mem := hch0
  refine ⟨fun res hres => ?_, fun got hgl hgot => ?_⟩
  · refine ⟨(Start.code ++ rest).toExecutable.addrOf 96, retAddr_changed image _ hf hi hin hch, ?_⟩
    intro rcx r11 fl z
    exact got_run rest image isFile E himg hk _ _ f.bytes.size (hf.changed image hi hin hch rfl hsp) h13 hlen
      (fun h => by rw [show (back _ res _ rcx r11 fl z).regs.rax.toBitVec = res from rfl, hres] at h; cases h) hagain
  · refine ⟨(Start.code ++ rest).toExecutable.addrOf 96, retAddr_changed image _ hf hi hin hch, ?_⟩
    intro rcx r11 fl z
    exact got_run rest image isFile E himg hk _ _ f.bytes.size (hf.changed image hi hin hch rfl hsp) h13 hlen
      (fun _ => ⟨_, got, rfl, hname, hi.read hsn hdn hgl hch hgot hsp rfl rfl, h14, ByteArray.size_append, rfl, rfl⟩)
      hagain

/-- **The loop ends**: from its head every run ends, by induction on the bytes of the memory that are still free. -/
theorem read_loop (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg) (m : Nat) :
    ∀ (d : MachineData) (f : Input), isFile f.name → Frame image himg d → Area himg f.bytes d →
      d.regs.rbp.toNat = f.bytes.size → d.regs.r14.toBitVec = f.fd → d.regs.r13.toNat ≤ 2 ^ 46 →
      f.bytes.size < d.regs.r13.toNat → 2 ^ 46 ≤ f.bytes.size + m →
      Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
        ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 89⟩, some f⟩ := by
  induction m with
  | zero =>
    intro d f _ _ _ _ _ h13 hroom hm
    omega
  | succ m ih =>
    intro d f hname hf hi hlen h14 h13 hroom hm
    exact read_run rest image isFile E himg hk d f hname hf hi hlen h14 h13 hroom
      fun d' f' hname' hf' hi' hlen' h14' h13' hroom' hlt =>
        ih d' f' hname' hf' hi' hlen' h14' h13' hroom' (by omega)

#guard_msgs (drop info) in
/-- 88: `xorl %ebp, %ebp`: no byte is read yet; then the loop. -/
theorem huge_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (f : Input) (hname : isFile f.name) (hf : Frame image himg d) (hi : Area himg f.bytes d)
    (h0 : f.bytes.size = 0) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hpos : 0 < d.regs.r13.toNat) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 88⟩, some f⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : BitVec.setWidth 64 v = 0#64 := by simp (config := { zetaDelta := true })
  refine .done _ (read_loop rest image isFile E himg hk (2 ^ 46) _ f hname
    ⟨hf.df, hf.aligned, hf.cell, hf.cellApart, hf.tablesIn, hf.tablesOff⟩
    ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩ ?_ h14 h13 (h0 ▸ hpos) (by omega))
  show (BitVec.setWidth 64 v).toNat = f.bytes.size
  rw [hv, h0]
  rfl

#guard_msgs (drop info) in
/-- 81: after the `os_mmap` for the input. A failure: the failure line. Else the advice to use huge pages,
then `huge_run`. -/
theorem area_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (f : Input) (hname : isFile f.name) (hf : Frame image himg d)
    (h0 : f.bytes = .empty) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hpos : 0 < d.regs.r13.toNat) (hw : d.regs.r13.toNat % 4096 = 0) (m : DataMem)
    (hz : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat →
      ZeroPages image himg m d d.regs.rax.toBitVec (pageUp d.regs.r13.toNat)) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 81⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  rename_i v st
  have hv : v = d.regs.rax.toBitVec - 18446744073709547520#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [ja_cond]
  by_cases hgt : (18446744073709547520#64 : BitVec 64).toNat < d.regs.rax.toBitVec.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    exact .done _ (die_no_map rest image isFile E _ _ hf.cell)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    have zp := hz (by rw [lit_4096] at hgt; exact hgt)
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    have ha : Area himg .empty { d with regs := { d.regs with rbx := d.regs.rax } } :=
      area_empty (n := pageUp d.regs.r13.toNat) image (m := m)
        ⟨zp.ok, zp.zero, zp.stack, zp.tables, zp.fresh, zp.apart⟩ (le_pageUp _) hw
    refine .done _ ?_
    refine @sys_call (host rest) image E .madvise _ _ _ ?_
    refine Or.inl ⟨rfl, fun res => ⟨(Start.code ++ rest).toExecutable.addrOf 88, retAddr_storeInt hf.cell _, ?_⟩⟩
    intro rcx r11 fl z
    refine huge_run rest image isFile E himg hk _ f hname (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) ?_
      (by rw [h0]; rfl) h14 h13 hpos
    rw [h0]
    exact ha.keeps hsp rfl rfl (keeps_storeInt _ _ _)

#guard_msgs (drop info) in
/-- 69: after `os_openat`. A failure: the failure line. Else the number of GiB times 2^30, and the `os_mmap` of
that many bytes for the input; then `area_run`. -/
theorem open_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (inp : Option Input) (hf : Frame image himg d)
    (h12 : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hopen : d.regs.rax.toBitVec.msb = false → ∃ f : Input, inp = some f ∧ isFile f.name ∧
      d.regs.rax.toBitVec = f.fd ∧ f.bytes = .empty) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 69⟩, inp⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_open rest image isFile E _ _ hf.cell)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, rfl, hname, hfd, h0⟩ := hopen (by simpa using hneg)
    sym =>
    kstep
    tactic =>
    rename_i count
    have hc : count = 30 := rfl
    clear_value count
    subst hc
    simp only [show ((30 : Nat) == 0) = false from rfl, show (30 : Nat) < 64 from by decide,
      show ((30 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    rename_i v4 _ v1 _ _
    have h4 : BitVec.setWidth 64 v4 = 0#64 := by simp (config := { zetaDelta := true })
    have h1 : BitVec.setWidth 64 v1 = 0#64 := by simp (config := { zetaDelta := true })
    have h12a : 1 ≤ d.regs.r12.toBitVec.toNat := h12.1
    have h12b : d.regs.r12.toBitVec.toNat ≤ 65536 := h12.2
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨S, hS⟩ : ∃ S, d.regs.r12.toBitVec <<< 30 = S := ⟨_, rfl⟩
    rw [hS]
    have h13 : S.toNat = d.regs.r12.toBitVec.toNat * 2 ^ 30 := by
      rw [← hS, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    refine .done _ ?_
    refine @sys_call (host rest) image E .mmap _ _ _ ?_
    refine ⟨h4, rfl, rfl, h1, ?_, ?_⟩
    · intro res hres
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 81, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact area_run rest image isFile E himg hk _ f hname (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) h0 hfd
        (by show S.toNat ≤ 2 ^ 46; omega)
        (by show 0 < S.toNat; omega) (by show S.toNat % 4096 = 0; omega) d.dmem (fun hn => absurd hres hn)
    · intro q hfr0
      have hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
          ((Start.code ++ rest).toExecutable.addrOf 81).toBitVec.toInt) q
          (pageUp S.toNat) := hfr0
      have hN : pageUp S.toNat ≤ 2 ^ 64 := by have := hfr.2.1; omega
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 81,
        retAddr_fresh (bs := List.replicate (pageUp S.toNat) (0 : UInt8)) _ hf.cell
          (by rw [List.length_replicate]; exact hN)
          (fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi)), ?_⟩
      intro rcx r11 fl z
      have hkeep := (keeps_storeInt (d.regs.rsp.toBitVec - 8#64) d.dmem
        ((Start.code ++ rest).toExecutable.addrOf 81).toBitVec.toInt).trans
        (keeps_fresh (bs := List.replicate (pageUp S.toNat) (0 : UInt8))
          (by rw [List.length_replicate]; exact hN)
          fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi))
      exact area_run rest image isFile E himg hk _ f hname (hf.keeps image rfl hsp hkeep) h0 hfd
        (by show S.toNat ≤ 2 ^ 46; omega)
        (by show 0 < S.toNat; omega) (by show S.toNat % 4096 = 0; omega) d.dmem
        (fun _ => zeroPages_intro image hf hfr rfl hsp)

#guard_msgs (drop info) in
/-- 62 (`_start__parsed`): no file was named: the failure line. Else `os_openat`, then `open_run`. -/
theorem parsed_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (hp : Parsed image isFile himg d) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 62⟩, none⟩ := by
  have hf := hp.toFrame
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  sym =>
  kstep
  tactic =>
  rename_i vz _
  have hvz : vz = d.regs.rbx.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases h0 : (vz == BitVec.zero 64) = true
  · simp only [h0, ↓reduceIte]
    exact .done _ (die_no_file rest image isFile E _ _ hf.cell)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    -- the file's name, in the memory that holds the return address of the call
    obtain ⟨path, hc, hmay, hoff⟩ := hp.name fun hz => h0 (by rw [hvz, hz]; rfl)
    sym =>
    kstep
    tactic =>
    refine .done _ ?_
    refine @sys_call (host rest) image E .openat _ _ _
      ⟨rfl, (show (18446744073709551516#64 : BitVec 64).toInt = -100 by decide),
        by simp (config := { zetaDelta := true }), path, hc.storeInt hoff, ?_, ?_⟩
    · intro res hres
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 69, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact open_run rest image isFile E himg hk _ _ (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) hp.gib
        (fun h => by rw [show (back _ res _ rcx r11 fl z).regs.rax.toBitVec = res from rfl, hres] at h; cases h)
    · intro fd hfd
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 69, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact open_run rest image isFile E himg hk _ _ (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) hp.gib
        (fun _ => ⟨_, rfl, hmay, rfl, rfl⟩)

end ConLecheX86.Start
