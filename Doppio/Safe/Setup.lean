module

public import Doppio.Start.Setup
public import Doppio.Safe.Fail
import all Doppio.Start.Text
import Doppio.Safe.Tactic
import Kraken.Tactics
import Kraken.X64.Sep

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Start.Safe

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap
open Doppio (BlockIn)

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image Ow Ar Rd Wr : Nat → Prop)
  (M0 : DataMem) (isFile : ZeroMeans)

def Goes (himg : X86WP.Heap.Heap) : Prop :=
  ∀ (d : MachineData) (f : Input), f.ended = true → isFile f.name → Ready image himg f.bytes d →
    Inv Wr M0 d →
    (∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat) →
    (∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat) →
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 126⟩, some f⟩

variable {rest image Ow Ar Rd Wr M0} in
/-- **Fresh pages are memory the process mapped itself**: they were not mapped in a memory that holds every byte that
was mapped at the entry. -/
theorem fresh_own (G : Sets (host rest) image Ow Ar Rd Wr M0) {m : DataMem} {q : BitVec 64} {n : Nat}
    (hm : ∀ x : BitVec 64, x ∈ M0 → x ∈ m) (hfr : Fresh image m q n) :
    ∀ x : BitVec 64, (x - q).toNat < n → Ow x.toNat :=
  fun x hx => G.fresh x fun hM => hfr.2.2.1 _ hx (by rw [← eq_add_of_sub]; exact hm x hM)

/-- 115: after the work region's `os_mmap`. A failure: the failure line. Else the work region's address is
rounded up to 2 MiB, `os_madvise` asks for huge pages, and the state is `Ready`. -/
theorem map_work_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name)
    (hf : Frame image himg d) (hi : Area himg f.bytes d) (hlen : d.regs.rbp.toNat = f.bytes.size)
    (hI : Inv Wr M0 d)
    (hIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat)
    (m : DataMem) (him : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → x ∈ m)
    (hz : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat →
      ZeroPages image himg m d d.regs.rax.toBitVec (pageUp (d.regs.r13.toNat + 2097152)))
    (hzo : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat → ∀ x : BitVec 64,
      (x - d.regs.rax.toBitVec).toNat < pageUp (d.regs.r13.toNat + 2097152) → Ow x.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 115⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  apply sysS_run rest E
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
    exact .done _ (die_no_map rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    rename_i _ _ _ _ vw _ _
    have hw' : vw = (2097151#64 + d.regs.rax.toBitVec) - ((2097151#64 + d.regs.rax.toBitVec) &&& 2097151#64) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have zp := hz (by rw [lit_4096] at hgt; exact hgt)
    have zo := hzo (by rw [lit_4096] at hgt; exact hgt)
    have hn := le_pageUp (d.regs.r13.toNat + 2097152)
    have hzo' := zp.ok
    have hq := round_2m d.regs.rax.toBitVec (by omega)
    rw [← hw'] at hq
    have hin : ∀ x : BitVec 64, (x - vw).toNat < d.regs.r13.toNat →
        (x - d.regs.rax.toBitVec).toNat < pageUp (d.regs.r13.toNat + 2097152) :=
      fun x hx => block_in hq.1 (by omega) (by omega) hx
    refine .done _ ?_
    refine @sysS_call (host rest) image Ow Ar Rd Wr E .madvise _ _ _ ?_ (blockIn_mono G.wr_rd hw) ?_
    · show BlockIn Ow (BitVec.ofNat 64 (BitVec.ofNat 64 vw.toNat).toNat) (pageUp d.regs.r13.toNat)
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [pageUp_whole hi.whole]
      exact blockIn_of_lt (by omega) fun x hx => zo x (hin x hx)
    refine Or.inl ⟨rfl, fun res => ⟨(Start.code ++ rest).toExecutable.addrOf 126, retAddr_storeInt hf.cell _, ?_⟩⟩
    intro rcx r11 fl z
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    refine hk _ f hend hname ⟨hf.keeps image rfl hsp (keeps_storeInt _ _ _), hi.keeps hsp rfl rfl (keeps_storeInt _ _ _),
      hlen, ?_, ?_, ?_, ?_, ?_, ?_⟩ (hI.keeps hsp (keeps_storeInt _ _ _).1) hIn (fun x hx => zo x (hin x hx))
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

/-- 106: the input is read to its end: the work region's `os_mmap` (2 MiB more than its length), then
`map_work_run`. -/
theorem work_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name)
    (hf : Frame image himg d) (hi : Area himg f.bytes d) (hlen : d.regs.rbp.toNat = f.bytes.size)
    (hI : Inv Wr M0 d)
    (hIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat)
    (h13 : d.regs.r13.toNat ≤ 2 ^ 46) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 106⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  apply sysS_run rest E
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
  refine @sysS_call (host rest) image Ow Ar Rd Wr E .mmap _ _ _ trivial (blockIn_mono G.wr_rd hw) ?_
  refine ⟨h4, rfl, rfl, h1, ?_, ?_⟩
  · intro res hres
    refine ⟨(Start.code ++ rest).toExecutable.addrOf 115, retAddr_storeInt hf.cell _, ?_⟩
    intro rcx r11 fl z
    exact map_work_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f hend hname
      (hf.keeps image rfl hsp (keeps_storeInt _ _ _))
      (hi.keeps hsp rfl rfl (keeps_storeInt _ _ _)) hlen (hI.keeps hsp (keeps_storeInt _ _ _).1) hIn d.dmem
      hi.mapped (fun hn => absurd hres hn) (fun hn => absurd hres hn)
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
    have e : pageUp vs.toNat = pageUp (d.regs.r13.toNat + 2097152) := by rw [hsn]
    refine map_work_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f hend hname (hf.keeps image rfl hsp hkeep)
      (hi.keeps hsp rfl rfl hkeep) hlen (hI.keeps hsp hkeep.1) hIn d.dmem hi.mapped (fun _ => ?_)
      (fun _ x hx => fresh_own G (fun y hy => mem_storeInt (hI.mono y hy)) hfr x (by rw [e]; exact hx))
    refine zeroPages_intro image hf (e ▸ hfr) ?_ hsp
    show Mem.storeBytes _ q (List.replicate (pageUp vs.toNat) 0) = _
    rw [e]
    rfl

/-- **The rest of the loop**: from its head (89) with a record of the input that is longer than `n` bytes. -/
def Again (himg : X86WP.Heap.Heap) (n : Nat) : Prop :=
  ∀ (d : MachineData) (f : Input), isFile f.name → Frame image himg d → Area himg f.bytes d →
    Inv Wr M0 d →
    (∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat) →
    d.regs.rbp.toNat = f.bytes.size → d.regs.r14.toBitVec = f.fd → d.regs.r13.toNat ≤ 2 ^ 46 →
    f.bytes.size < d.regs.r13.toNat → n < f.bytes.size →
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 89⟩, some f⟩

/-- 96: after `os_read`, which has handed over the bytes `bs` (or has failed). -/
theorem got_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (inp : Option Input) (n : Nat) (hf : Frame image himg d)
    (hI : Inv Wr M0 d)
    (hIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat)
    (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hbp : d.regs.rbp.toNat = n)
    (hgot : d.regs.rax.toBitVec.msb = false → ∃ (f : Input) (bs : ByteArray), inp = some f ∧ isFile f.name ∧
      Area himg f.bytes d ∧ d.regs.r14.toBitVec = f.fd ∧ f.bytes.size = n + bs.size ∧ f.ended = bs.isEmpty ∧
      d.regs.rax.toBitVec = BitVec.ofNat 64 bs.size)
    (hagain : Again rest image Ow Ar Rd Wr M0 isFile himg n) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 96⟩, inp⟩ := by
  have hw := hI.slot
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_read rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, bs, rfl, hname, hi, h14, hsz, hend, hax⟩ := hgot (by simpa using hneg)
    have hfits := hi.fits
    have haxn : d.regs.rax.toBitVec.toNat = bs.size := by
      rw [hax, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    sym =>
    kstep
    tactic =>
    refine allS_ite (fun hz => ?_) (fun hz => ?_)
    · have h0 : bs.size = 0 := by
        rw [← haxn, eq_of_beq hz]
        rfl
      exact .done _ (work_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f
        (by rw [hend]; exact beq_iff_eq.mpr h0) hname
        ⟨hf.df, hf.aligned, hf.cell, hf.cellApart, hf.tablesIn, hf.tablesOff⟩
        ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩ (by show d.regs.rbp.toNat = _; omega)
        ⟨hI.slot, hI.mono⟩ hIn h13)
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
      refine allS_ite (fun hlt => ?_) (fun _ => ?_)
      · have hlt' : vr.toNat < d.regs.r13.toBitVec.toNat := by
          rw [hvc, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, jb_cond] at hlt
          exact of_decide_eq_true hlt
        exact .done _ (hagain _ f hname (hf2 _ _ rfl) ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩
          ⟨hI.slot, hI.mono⟩ hIn
          hsum h14 h13 (by show _ < d.regs.r13.toBitVec.toNat; omega) (by omega))
      · exact .done _ (die_too_large rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)

/-- 89: one round of the loop: `os_read` into the memory that is still free, then `got_run`. -/
theorem read_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (f : Input) (hname : isFile f.name) (hf : Frame image himg d) (hi : Area himg f.bytes d)
    (hI : Inv Wr M0 d)
    (hIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat)
    (hlen : d.regs.rbp.toNat = f.bytes.size) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hroom : f.bytes.size < d.regs.r13.toNat) (hagain : Again rest image Ow Ar Rd Wr M0 isFile himg f.bytes.size) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 89⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  apply sysS_run rest E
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
  refine @sysS_call (host rest) image Ow Ar Rd Wr E .read _ _ _ ?_ (blockIn_mono G.wr_rd hw) ?_
  · show BlockIn Ow vs vd.toNat
    exact blockIn_of_lt (by omega) fun x hx => hIn x (hin x hx)
  refine ⟨f, rfl, h14, (show 0 < vd.toNat by omega), fun x hx => mem_storeInt (hi.mapped x (hin x hx)), ?_⟩
  intro mem hch0
  have hch : ChangedIn (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
      ((Start.code ++ rest).toExecutable.addrOf 96).toBitVec.toInt) vs vd.toNat mem := hch0
  have hI' : ∀ (r : Reg64s) (z : RegZmms) (st : StatusFlags) (df : Bool),
      r.rsp.toBitVec = d.regs.rsp.toBitVec →
      Inv Wr M0 { regs := r, zmms := z, status := st, df := df, dmem := mem } := fun r z st df hr =>
    ⟨hr ▸ hI.slot, fun x hx => (hch.1 x).mpr (mem_storeInt (hI.mono x hx))⟩
  refine ⟨fun res hres => ?_, fun got hgl hgot => ?_⟩
  · refine ⟨(Start.code ++ rest).toExecutable.addrOf 96, retAddr_changed image _ hf hi hin hch, ?_⟩
    intro rcx r11 fl z
    exact got_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ _ f.bytes.size (hf.changed image hi hin hch rfl hsp)
      (hI' _ _ _ _ hsp) hIn h13 hlen
      (fun h => by rw [show (back _ res _ rcx r11 fl z).regs.rax.toBitVec = res from rfl, hres] at h; cases h) hagain
  · refine ⟨(Start.code ++ rest).toExecutable.addrOf 96, retAddr_changed image _ hf hi hin hch, ?_⟩
    intro rcx r11 fl z
    exact got_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ _ f.bytes.size (hf.changed image hi hin hch rfl hsp)
      (hI' _ _ _ _ hsp) hIn h13 hlen
      (fun _ => ⟨_, got, rfl, hname, hi.read hsn hdn hgl hch hgot hsp rfl rfl, h14, ByteArray.size_append, rfl, rfl⟩)
      hagain

/-- **The loop ends**: from its head every run ends, by induction on the bytes of the memory that are still free. -/
theorem read_loop (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg) (m : Nat) :
    ∀ (d : MachineData) (f : Input), isFile f.name → Frame image himg d → Area himg f.bytes d →
      Inv Wr M0 d →
      (∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat) →
      d.regs.rbp.toNat = f.bytes.size → d.regs.r14.toBitVec = f.fd → d.regs.r13.toNat ≤ 2 ^ 46 →
      f.bytes.size < d.regs.r13.toNat → 2 ^ 46 ≤ f.bytes.size + m →
      Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
        ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 89⟩, some f⟩ := by
  induction m with
  | zero =>
    intro d f _ _ _ _ _ _ _ h13 hroom hm
    omega
  | succ m ih =>
    intro d f hname hf hi hI hIn hlen h14 h13 hroom hm
    exact read_run rest image Ow Ar Rd Wr M0 isFile G E himg hk d f hname hf hi hI hIn hlen h14 h13 hroom
      fun d' f' hname' hf' hi' hI' hIn' hlen' h14' h13' hroom' hlt =>
        ih d' f' hname' hf' hi' hI' hIn' hlen' h14' h13' hroom' (by omega)

/-- 88: `xorl %ebp, %ebp`: no byte is read yet; then the loop. -/
theorem huge_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (f : Input) (hname : isFile f.name) (hf : Frame image himg d) (hi : Area himg f.bytes d)
    (hI : Inv Wr M0 d)
    (hIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat)
    (h0 : f.bytes.size = 0) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hpos : 0 < d.regs.r13.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 88⟩, some f⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : BitVec.setWidth 64 v = 0#64 := by simp (config := { zetaDelta := true })
  refine .done _ (read_loop rest image Ow Ar Rd Wr M0 isFile G E himg hk (2 ^ 46) _ f hname
    ⟨hf.df, hf.aligned, hf.cell, hf.cellApart, hf.tablesIn, hf.tablesOff⟩
    ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩ ⟨hI.slot, hI.mono⟩ hIn ?_ h14 h13
    (h0 ▸ hpos) (by omega))
  show (BitVec.setWidth 64 v).toNat = f.bytes.size
  rw [hv, h0]
  rfl

/-- 81: after the `os_mmap` for the input. A failure: the failure line. Else the advice to use huge pages,
then `huge_run`. -/
theorem area_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (f : Input) (hname : isFile f.name) (hf : Frame image himg d)
    (hI : Inv Wr M0 d)
    (h0 : f.bytes = .empty) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hpos : 0 < d.regs.r13.toNat) (hw13 : d.regs.r13.toNat % 4096 = 0) (m : DataMem)
    (hz : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat →
      ZeroPages image himg m d d.regs.rax.toBitVec (pageUp d.regs.r13.toNat))
    (hzo : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat → ∀ x : BitVec 64,
      (x - d.regs.rax.toBitVec).toNat < pageUp d.regs.r13.toNat → Ow x.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 81⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  apply sysS_run rest E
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
    exact .done _ (die_no_map rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    have zp := hz (by rw [lit_4096] at hgt; exact hgt)
    have zo := hzo (by rw [lit_4096] at hgt; exact hgt)
    have hzok := zp.ok
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    have ha : Area himg .empty { d with regs := { d.regs with rbx := d.regs.rax } } :=
      area_empty (n := pageUp d.regs.r13.toNat) image (m := m)
        ⟨zp.ok, zp.zero, zp.stack, zp.tables, zp.fresh, zp.apart⟩ (le_pageUp _) hw13
    refine .done _ ?_
    refine @sysS_call (host rest) image Ow Ar Rd Wr E .madvise _ _ _ ?_ (blockIn_mono G.wr_rd hw) ?_
    · show BlockIn Ow d.regs.rax.toBitVec (pageUp d.regs.r13.toNat)
      exact blockIn_of_lt (by omega) zo
    refine Or.inl ⟨rfl, fun res => ⟨(Start.code ++ rest).toExecutable.addrOf 88, retAddr_storeInt hf.cell _, ?_⟩⟩
    intro rcx r11 fl z
    refine huge_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f hname
      (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) ?_
      (hI.keeps hsp (keeps_storeInt _ _ _).1) (fun x hx => zo x (Nat.lt_of_lt_of_le hx (le_pageUp _)))
      (by rw [h0]; rfl) h14 h13 hpos
    rw [h0]
    exact ha.keeps hsp rfl rfl (keeps_storeInt _ _ _)

/-- 69: after `os_openat`. A failure: the failure line. Else the number of GiB times 2^30, and the `os_mmap` of
that many bytes for the input; then `area_run`. -/
theorem open_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (inp : Option Input) (hf : Frame image himg d)
    (hI : Inv Wr M0 d)
    (h12 : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hopen : d.regs.rax.toBitVec.msb = false → ∃ f : Input, inp = some f ∧ isFile f.name ∧
      d.regs.rax.toBitVec = f.fd ∧ f.bytes = .empty) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 69⟩, inp⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_open rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)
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
    refine @sysS_call (host rest) image Ow Ar Rd Wr E .mmap _ _ _ trivial (blockIn_mono G.wr_rd hw) ?_
    refine ⟨h4, rfl, rfl, h1, ?_, ?_⟩
    · intro res hres
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 81, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact area_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f hname
        (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) (hI.keeps hsp (keeps_storeInt _ _ _).1) h0 hfd
        (by show S.toNat ≤ 2 ^ 46; omega)
        (by show 0 < S.toNat; omega) (by show S.toNat % 4096 = 0; omega) d.dmem (fun hn => absurd hres hn)
        (fun hn => absurd hres hn)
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
      exact area_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f hname (hf.keeps image rfl hsp hkeep)
        (hI.keeps hsp hkeep.1) h0 hfd
        (by show S.toNat ≤ 2 ^ 46; omega)
        (by show 0 < S.toNat; omega) (by show S.toNat % 4096 = 0; omega) d.dmem
        (fun _ => zeroPages_intro image hf hfr rfl hsp)
        (fun _ => fresh_own G (fun x hx => mem_storeInt (hI.mono x hx)) hfr)

/-- 62 (`_start__parsed`): no file was named: the failure line. Else `os_openat`, then `open_run`. -/
theorem parsed_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (hp : Parsed image isFile himg d)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec) (hI : Inv Wr M0 d) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 62⟩, none⟩ := by
  have hf := hp.toFrame
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  apply sysS_run rest E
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
    exact .done _ (die_no_file rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hnz : d.regs.rbx.toBitVec ≠ 0#64 := fun hz => h0 (by rw [hvz, hz]; rfl)
    obtain ⟨path, hc, hmay, hoff⟩ := hp.name hnz
    sym =>
    kstep
    tactic =>
    refine .done _ ?_
    refine @sysS_call (host rest) image Ow Ar Rd Wr E .openat _ _ _ ?_ (blockIn_mono G.wr_rd hw)
      ⟨rfl, (show (18446744073709551516#64 : BitVec 64).toInt = -100 by decide),
        by simp (config := { zetaDelta := true }), path, hc.storeInt hoff, ?_, ?_⟩
    · intro name hn
      have hn' : CStr (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
          ((Start.code ++ rest).toExecutable.addrOf 69).toBitVec.toInt) d.regs.rbx.toBitVec name := hn
      obtain rfl : name = path := CStr.unique hn' (hc.storeInt hoff)
      have hb := hc.2.2
      show BlockIn Ar d.regs.rbx.toBitVec (name.length + 1)
      exact blockIn_of_lt (by omega) fun x hx => hNA hnz name hc x (by omega)
    · intro res hres
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 69, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact open_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ _ (hf.keeps image rfl hsp (keeps_storeInt _ _ _))
        (hI.keeps hsp (keeps_storeInt _ _ _).1) hp.gib
        (fun h => by rw [show (back _ res _ rcx r11 fl z).regs.rax.toBitVec = res from rfl, hres] at h; cases h)
    · intro fd hfd
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 69, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact open_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ _ (hf.keeps image rfl hsp (keeps_storeInt _ _ _))
        (hI.keeps hsp (keeps_storeInt _ _ _).1) hp.gib
        (fun _ => ⟨_, rfl, hmay, rfl, rfl⟩)

end ConLecheX86.Start.Safe
