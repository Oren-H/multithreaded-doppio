import DoppioParStart.Args
import Doppio.Start.Setup
import Kraken.Tactics
import Kraken.X64.Sep

/-!
# The start code opens and reads the file, and maps the work region

The release's `Doppio/Start/Setup.lean` for the start code of `doppio-par`: the same instructions at other numbers, the same
proofs. Two things are carried along that the forks need and the release does not have: the number of jobs in `r15`, 1 to 16, and
that the memory for the input is at least 2^30 bytes long (`Big`).

`parsed_run`: from `_start__parsed` (86) every run of the process ends with the exit status 125, or it comes to the call of
`cl_parse` (150) in the state `Ready` with a file that was read to its end (`Till`).
-/

open Kraken.X64

namespace Doppio.Par.Fork

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Check ConLecheX86.Start
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Text.Start.code ++ rest)] (image : Nat → Prop)
  (isFile : ZeroMeans)

/-- The memory for the input has at least 2^30 bytes, and the number of jobs is 1 to 16. -/
def Big (d : MachineData) : Prop := 2 ^ 30 ≤ d.regs.r13.toNat ∧ Jobs d

/-- **Where the part before `cl_parse` ends**: at the end of the run, or at the call of `cl_parse` (150) in the state `Ready`, with
an input that was read to its end. -/
def Till (himg : X86WP.Heap.Heap) (q : Proc) : Prop :=
  @Ended (host rest) isFile q ∨
    (q.m.pc = (Text.Start.code ++ rest).toExecutable.addrOf 150 ∧ ∃ f : Input, q.input = some f ∧ f.ended = true ∧
      isFile f.name ∧ Ready image himg f.bytes q.m.data ∧ Big q.m.data)

/-- A run that ends is a run that comes there. -/
theorem till_die {himg : X86WP.Heap.Heap} {p : Proc}
    (h : Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile) p) :
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg) p :=
  eventually_weaken _ _ _ _ (fun _ h => Or.inl h) h

/-- What the run goes on with from the state `Ready` (150), with an input that was read to its end. -/
def Goes (himg : X86WP.Heap.Heap) : Prop :=
  ∀ (d : MachineData) (f : Input), Big d → f.ended = true → isFile f.name → Ready image himg f.bytes d →
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 150⟩, some f⟩

/-- There the part before `cl_parse` ends. -/
theorem goes_done (himg : X86WP.Heap.Heap) : Goes rest image isFile himg :=
  fun _ f hb hend hname hr => .done _ (.inr ⟨rfl, f, rfl, hend, hname, hr, hb⟩)

#guard_msgs (drop info) in
/-- 139: after the work region's `os_mmap`. A failure: the failure line. Else the work region's address is
rounded up to 2 MiB, `os_madvise` asks for huge pages, and the state is `Ready`. -/
theorem map_work_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (hb : Big d) (f : Input) (hend : f.ended = true) (hname : isFile f.name)
    (hf : Frame image himg d) (hi : Area himg f.bytes d) (hlen : d.regs.rbp.toNat = f.bytes.size)
    (m : DataMem) (him : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → x ∈ m)
    (hz : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat →
      ZeroPages image himg m d d.regs.rax.toBitVec (pageUp (d.regs.r13.toNat + 2097152))) :
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 139⟩, some f⟩ := by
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
    exact .done _ (till_die rest image isFile (die_no_map rest image isFile E _ _ hf.cell))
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
    refine Or.inl ⟨rfl, fun res => ⟨(Text.Start.code ++ rest).toExecutable.addrOf 150, retAddr_storeInt hf.cell _, ?_⟩⟩
    intro rcx r11 fl z
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    refine hk _ f (by exact hb) hend hname ⟨hf.keeps image rfl hsp (keeps_storeInt _ _ _), hi.keeps hsp rfl rfl (keeps_storeInt _ _ _),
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
/-- 130: the input is read to its end: the work region's `os_mmap` (2 MiB more than its length), then
`map_work_run`. -/
theorem work_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (hb : Big d) (f : Input) (hend : f.ended = true) (hname : isFile f.name)
    (hf : Frame image himg d) (hi : Area himg f.bytes d) (hlen : d.regs.rbp.toNat = f.bytes.size)
    (h13 : d.regs.r13.toNat ≤ 2 ^ 46) :
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 130⟩, some f⟩ := by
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
    refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 139, retAddr_storeInt hf.cell _, ?_⟩
    intro rcx r11 fl z
    exact map_work_run rest image isFile E himg hk _ (by exact hb) f hend hname (hf.keeps image rfl hsp (keeps_storeInt _ _ _))
      (hi.keeps hsp rfl rfl (keeps_storeInt _ _ _)) hlen d.dmem hi.mapped (fun hn => absurd hres hn)
  · intro q hfr0
    have hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
        ((Text.Start.code ++ rest).toExecutable.addrOf 139).toBitVec.toInt) q (pageUp vs.toNat) := hfr0
    have hN : pageUp vs.toNat ≤ 2 ^ 64 := by have := hfr.2.1; omega
    refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 139,
      retAddr_fresh (bs := List.replicate (pageUp vs.toNat) (0 : UInt8)) _ hf.cell
        (by rw [List.length_replicate]; exact hN)
        (fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi)), ?_⟩
    intro rcx r11 fl z
    have hkeep := (keeps_storeInt (d.regs.rsp.toBitVec - 8#64) d.dmem
      ((Text.Start.code ++ rest).toExecutable.addrOf 139).toBitVec.toInt).trans
      (keeps_fresh (bs := List.replicate (pageUp vs.toNat) (0 : UInt8)) (by rw [List.length_replicate]; exact hN)
        fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi))
    refine map_work_run rest image isFile E himg hk _ (by exact hb) f hend hname (hf.keeps image rfl hsp hkeep)
      (hi.keeps hsp rfl rfl hkeep) hlen d.dmem hi.mapped (fun _ => ?_)
    have e : pageUp vs.toNat = pageUp (d.regs.r13.toNat + 2097152) := by rw [hsn]
    refine zeroPages_intro image hf (e ▸ hfr) ?_ hsp
    show Mem.storeBytes _ q (List.replicate (pageUp vs.toNat) 0) = _
    rw [e]
    rfl

/-- **The rest of the loop**: from its head (89) with a record of the input that is longer than `n` bytes. -/
def Again (himg : X86WP.Heap.Heap) (n : Nat) : Prop :=
  ∀ (d : MachineData) (f : Input), Big d → isFile f.name → Frame image himg d → Area himg f.bytes d →
    d.regs.rbp.toNat = f.bytes.size → d.regs.r14.toBitVec = f.fd → d.regs.r13.toNat ≤ 2 ^ 46 →
    f.bytes.size < d.regs.r13.toNat → n < f.bytes.size →
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 113⟩, some f⟩

set_option maxRecDepth 100000 in
/-- `_start__read` is the directive 113 of the program. -/
theorem lbl_read : @Labels.label! (Text.Start.code ++ rest).toExecutable.labels "_start__read" =
    (Text.Start.code ++ rest).toExecutable.addrOf 113 :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf rfl)

#guard_msgs (drop info) in
/-- 120: after `os_read`, which has handed over the bytes `bs` (or has failed). An error: the failure line. No
byte: the input is read to its end (`work_run`). Else the bytes are counted; the memory is full: the failure line; it is
not: the next round. -/
theorem got_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (hb : Big d) (inp : Option Input) (n : Nat) (hf : Frame image himg d) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hbp : d.regs.rbp.toNat = n)
    (hgot : d.regs.rax.toBitVec.msb = false → ∃ (f : Input) (bs : ByteArray), inp = some f ∧ isFile f.name ∧
      Area himg f.bytes d ∧ d.regs.r14.toBitVec = f.fd ∧ f.bytes.size = n + bs.size ∧ f.ended = bs.isEmpty ∧
      d.regs.rax.toBitVec = BitVec.ofNat 64 bs.size)
    (hagain : Again rest image isFile himg n) :
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 120⟩, inp⟩ := by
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
    exact .done _ (till_die rest image isFile (die_no_read rest image isFile E _ _ hf.cell))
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
      exact .done _ (work_run rest image isFile E himg hk _ (by exact hb) f (by rw [hend]; exact beq_iff_eq.mpr h0) hname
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
        exact .done _ (hagain _ f (by exact hb) hname (hf2 _ _ rfl) ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩
          hsum h14 h13 (by show _ < d.regs.r13.toBitVec.toNat; omega) (by omega))
      · exact .done _ (till_die rest image isFile (die_too_large rest image isFile E _ _ hf.cell))

#guard_msgs (drop info) in
/-- 113: one round of the loop: `os_read` into the memory that is still free, then `got_run`. -/
theorem read_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (hb : Big d) (f : Input) (hname : isFile f.name) (hf : Frame image himg d) (hi : Area himg f.bytes d)
    (hlen : d.regs.rbp.toNat = f.bytes.size) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hroom : f.bytes.size < d.regs.r13.toNat) (hagain : Again rest image isFile himg f.bytes.size) :
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 113⟩, some f⟩ := by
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
      ((Text.Start.code ++ rest).toExecutable.addrOf 120).toBitVec.toInt) vs vd.toNat mem := hch0
  refine ⟨fun res hres => ?_, fun got hgl hgot => ?_⟩
  · refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 120, retAddr_changed image _ hf hi hin hch, ?_⟩
    intro rcx r11 fl z
    exact got_run rest image isFile E himg hk _ (by exact hb) _ f.bytes.size (hf.changed image hi hin hch rfl hsp) h13 hlen
      (fun h => by rw [show (back _ res _ rcx r11 fl z).regs.rax.toBitVec = res from rfl, hres] at h; cases h) hagain
  · refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 120, retAddr_changed image _ hf hi hin hch, ?_⟩
    intro rcx r11 fl z
    exact got_run rest image isFile E himg hk _ (by exact hb) _ f.bytes.size (hf.changed image hi hin hch rfl hsp) h13 hlen
      (fun _ => ⟨_, got, rfl, hname, hi.read hsn hdn hgl hch hgot hsp rfl rfl, h14, ByteArray.size_append, rfl, rfl⟩)
      hagain

/-- **The loop ends**: from its head every run ends, by induction on the bytes of the memory that are still free. -/
theorem read_loop (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg) (m : Nat) :
    ∀ (d : MachineData) (f : Input), Big d → isFile f.name → Frame image himg d → Area himg f.bytes d →
      d.regs.rbp.toNat = f.bytes.size → d.regs.r14.toBitVec = f.fd → d.regs.r13.toNat ≤ 2 ^ 46 →
      f.bytes.size < d.regs.r13.toNat → 2 ^ 46 ≤ f.bytes.size + m →
      Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
        ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 113⟩, some f⟩ := by
  induction m with
  | zero =>
    intro d f _ _ _ _ _ _ h13 hroom hm
    omega
  | succ m ih =>
    intro d f hb hname hf hi hlen h14 h13 hroom hm
    exact read_run rest image isFile E himg hk d hb f hname hf hi hlen h14 h13 hroom
      fun d' f' hb' hname' hf' hi' hlen' h14' h13' hroom' hlt =>
        ih d' f' hb' hname' hf' hi' hlen' h14' h13' hroom' (by omega)

#guard_msgs (drop info) in
/-- 112: `xorl %ebp, %ebp`: no byte is read yet; then the loop. -/
theorem huge_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (hb : Big d) (f : Input) (hname : isFile f.name) (hf : Frame image himg d) (hi : Area himg f.bytes d)
    (h0 : f.bytes.size = 0) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hpos : 0 < d.regs.r13.toNat) :
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 112⟩, some f⟩ := by
  apply sys_run rest image E
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : BitVec.setWidth 64 v = 0#64 := by simp (config := { zetaDelta := true })
  refine .done _ (read_loop rest image isFile E himg hk (2 ^ 46) _ f (by exact hb) hname
    ⟨hf.df, hf.aligned, hf.cell, hf.cellApart, hf.tablesIn, hf.tablesOff⟩
    ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩ ?_ h14 h13 (h0 ▸ hpos) (by omega))
  show (BitVec.setWidth 64 v).toNat = f.bytes.size
  rw [hv, h0]
  rfl

#guard_msgs (drop info) in
/-- 105: after the `os_mmap` for the input. A failure: the failure line. Else the advice to use huge pages,
then `huge_run`. -/
theorem area_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (hb : Big d) (f : Input) (hname : isFile f.name) (hf : Frame image himg d)
    (h0 : f.bytes = .empty) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hpos : 0 < d.regs.r13.toNat) (hw : d.regs.r13.toNat % 4096 = 0) (m : DataMem)
    (hz : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat →
      ZeroPages image himg m d d.regs.rax.toBitVec (pageUp d.regs.r13.toNat)) :
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 105⟩, some f⟩ := by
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
    exact .done _ (till_die rest image isFile (die_no_map rest image isFile E _ _ hf.cell))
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
    refine Or.inl ⟨rfl, fun res => ⟨(Text.Start.code ++ rest).toExecutable.addrOf 112, retAddr_storeInt hf.cell _, ?_⟩⟩
    intro rcx r11 fl z
    refine huge_run rest image isFile E himg hk _ (by exact hb) f hname (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) ?_
      (by rw [h0]; rfl) h14 h13 hpos
    rw [h0]
    exact ha.keeps hsp rfl rfl (keeps_storeInt _ _ _)

#guard_msgs (drop info) in
/-- 93: after `os_openat`. A failure: the failure line. Else the number of GiB times 2^30, and the `os_mmap` of
that many bytes for the input; then `area_run`. -/
theorem open_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (hj : Jobs d) (inp : Option Input) (hf : Frame image himg d)
    (h12 : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hopen : d.regs.rax.toBitVec.msb = false → ∃ f : Input, inp = some f ∧ isFile f.name ∧
      d.regs.rax.toBitVec = f.fd ∧ f.bytes = .empty) :
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 93⟩, inp⟩ := by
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
    exact .done _ (till_die rest image isFile (die_no_open rest image isFile E _ _ hf.cell))
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, rfl, hname, hfd, h0⟩ := hopen (by simpa using hneg)
    sym =>
    kstep
    tactic =>
    rename_i v13 _ _ v4 _ v1 _ _
    have h13v : v13 = d.regs.r12.toBitVec <<< 30 := by simp (config := { zetaDelta := true })
    have h4 : BitVec.setWidth 64 v4 = 0#64 := by simp (config := { zetaDelta := true })
    have h1 : BitVec.setWidth 64 v1 = 0#64 := by simp (config := { zetaDelta := true })
    have h12a : 1 ≤ d.regs.r12.toBitVec.toNat := h12.1
    have h12b : d.regs.r12.toBitVec.toNat ≤ 65536 := h12.2
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨S, hS⟩ : ∃ S, d.regs.r12.toBitVec <<< 30 = S := ⟨_, rfl⟩
    clear_value v13
    subst h13v
    rw [hS]
    have h13 : S.toNat = d.regs.r12.toBitVec.toNat * 2 ^ 30 := by
      rw [← hS, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    refine .done _ ?_
    refine @sys_call (host rest) image E .mmap _ _ _ ?_
    refine ⟨h4, rfl, rfl, h1, ?_, ?_⟩
    · intro res hres
      refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 105, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact area_run rest image isFile E himg hk _ (by exact ⟨by show 2 ^ 30 ≤ S.toNat; omega, hj⟩) f hname (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) h0 hfd
        (by show S.toNat ≤ 2 ^ 46; omega)
        (by show 0 < S.toNat; omega) (by show S.toNat % 4096 = 0; omega) d.dmem (fun hn => absurd hres hn)
    · intro q hfr0
      have hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
          ((Text.Start.code ++ rest).toExecutable.addrOf 105).toBitVec.toInt) q
          (pageUp S.toNat) := hfr0
      have hN : pageUp S.toNat ≤ 2 ^ 64 := by have := hfr.2.1; omega
      refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 105,
        retAddr_fresh (bs := List.replicate (pageUp S.toNat) (0 : UInt8)) _ hf.cell
          (by rw [List.length_replicate]; exact hN)
          (fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi)), ?_⟩
      intro rcx r11 fl z
      have hkeep := (keeps_storeInt (d.regs.rsp.toBitVec - 8#64) d.dmem
        ((Text.Start.code ++ rest).toExecutable.addrOf 105).toBitVec.toInt).trans
        (keeps_fresh (bs := List.replicate (pageUp S.toNat) (0 : UInt8))
          (by rw [List.length_replicate]; exact hN)
          fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi))
      exact area_run rest image isFile E himg hk _ (by exact ⟨by show 2 ^ 30 ≤ S.toNat; omega, hj⟩) f hname (hf.keeps image rfl hsp hkeep) h0 hfd
        (by show S.toNat ≤ 2 ^ 46; omega)
        (by show 0 < S.toNat; omega) (by show S.toNat % 4096 = 0; omega) d.dmem
        (fun _ => zeroPages_intro image hf hfr rfl hsp)

#guard_msgs (drop info) in
/-- 86 (`_start__parsed`): no file was named: the failure line. Else `os_openat`, then `open_run`. -/
theorem parsed_run (E : @OsEntries (host rest)) (himg : X86WP.Heap.Heap) (hk : Goes rest image isFile himg)
    (d : MachineData) (hj : Jobs d) (hp : Parsed image isFile himg d) :
    Eventually (@sysStep (host rest) image) (Till rest image isFile himg)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 86⟩, none⟩ := by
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
    exact .done _ (till_die rest image isFile (die_no_file rest image isFile E _ _ hf.cell))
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
      refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 93, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact open_run rest image isFile E himg hk _ (by exact hj) _ (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) hp.gib
        (fun h => by rw [show (back _ res _ rcx r11 fl z).regs.rax.toBitVec = res from rfl, hres] at h; cases h)
    · intro fd hfd
      refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 93, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact open_run rest image isFile E himg hk _ (by exact hj) _ (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) hp.gib
        (fun _ => ⟨_, rfl, hmay, rfl, rfl⟩)

#print axioms parsed_run

end Doppio.Par.Fork
