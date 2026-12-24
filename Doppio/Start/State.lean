module

public import Doppio.Start.Heap
public import Doppio.Start.Lift
public import Doppio.Start.Text
import all Doppio.Start.Text

open Kraken.X64

/-!
# The states of the start code's run, and its memory

What the proofs about the start code (`Doppio/Start/Fail.lean` to `Doppio/Start/Whole.lean`) say of a state of the process:

* `host`: the program of the process: the start code (`ConLecheX86.Text.Start.code`, as `Doppio/Start/Text.lean` reads
  it) followed by any rest. `Ended`: where every run ends.
* `Frame`: the stack and the tables, true at every directive after the command line is read. `Parsed`: the state when
  the command line is read. `Area`: the memory for the input and the bytes that were read into it. `Ready`: the state
  when the input is read to its end and the work region is there. `Folding`: the state between the two calls.
* `Keeps`, `ZeroPages`: what a call's push, a new mapping and `os_read` leave of the memory.
-/

@[expose] public section

namespace ConLecheX86.Start

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap

/-- **What the status 0 is to mean**: the names that count as the FILE of the command line (`file`), and what holds of
the bytes that were read (`good`), as the premise on the checker's text has it. The proofs about the start code hold for
every choice of the two. A value of it stands for its `file` where a set of names is asked for. -/
structure ZeroMeans where
  file : List UInt8 → Prop
  good : ByteArray → Prop

instance : CoeFun ZeroMeans fun _ => List UInt8 → Prop := ⟨ZeroMeans.file⟩

/-- What the status 0 needs of the record of the input: a file was opened under a name that counts as FILE, it was read
until `read` answered 0, and `isFile.good` holds of the bytes that were read. -/
def Accepts (isFile : ZeroMeans) (inp : Option Input) : Prop :=
  ∃ f : Input, inp = some f ∧ f.ended = true ∧ isFile f.name ∧ isFile.good f.bytes

/-- **The end of a run**: the process is at `os_exit` with one of the four answers or 125 in `rdi`, and with 0 only if
the input is accepted (`Accepts`). `isFile`: what the status 0 is to mean. -/
def Ended [Host] (isFile : ZeroMeans) (p : Proc) : Prop :=
  Exited p ∧ (p.m.data.regs.rdi.toNat < 4 ∨ p.m.data.regs.rdi.toNat = 125) ∧
  (p.m.data.regs.rdi.toNat = 0 → Accepts isFile p.input)

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)]

/-- **The program of the process**: the start code first, then the rest (the routines of `os.s`, the checker's
text and tables, and what lies between them). -/
@[reducible] def host : Host := ⟨Start.code ++ rest, L⟩

variable (image : Nat → Prop) (isFile : ZeroMeans)

/-- A run of Kraken's step that ends where runs of the process go on is a run of the process. -/
theorem sys_run (E : @OsEntries (host rest)) {s : MachineState} {inp : Option Input} {post : Proc → Prop}
    (h : Eventually (step1 (Start.code ++ rest).toExecutable)
      (fun m => Eventually (@sysStep (host rest) image) post ⟨m, inp⟩) s) :
    Eventually (@sysStep (host rest) image) post ⟨s, inp⟩ :=
  @sys_of_step1 (host rest) image E _ s inp post h fun _ hm => hm

/-- The condition of `ja` after `cmp b, a`: `a` is above `b`, unsigned. -/
theorem ja_cond (a b : BitVec 64) :
    (!((a - b).unsigned != a.unsigned - b.unsigned) && !((a - b) == BitVec.zero 64)) =
      decide (b.toNat < a.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  have hs : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  have hz : ((a - b) == BitVec.zero 64) = decide ((a - b).toNat = 0) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  have hc : ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, BitVec.unsigned]
    omega
  rw [hz, hc, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- The stack pointer after a routine's return is the one before the call. -/
theorem sub_add_sub (x : BitVec 64) : x - 8#64 + 8#64 - 8#64 = x - 8#64 := by
  rw [BitVec.sub_add_cancel]

/-- The eight bytes below the stack pointer stay mapped over a call and its return. -/
theorem cell_back {m : DataMem} {x : BitVec 64} {v : Int} (hc : Cell m (x - 8#64)) :
    Cell (Mem.storeInt m (x - 8#64) 8 v) (x - 8#64 + 8#64 - 8#64) := by
  rw [sub_add_sub]
  exact hc.storeInt

theorem not_125 : ({ toBitVec := 125#64 } : UInt64).toNat ≠ 0 := by decide

theorem le_pageUp (n : Nat) : n ≤ pageUp n := by
  unfold pageUp
  omega

theorem pageUp_whole {n : Nat} (h : n % 4096 = 0) : pageUp n = n := by
  unfold pageUp
  omega

open X86WP.Heap in
/-- **The stack and the tables**: the direction flag is clear, `rsp` is 16-byte aligned, the eight bytes below it are
mapped and are no bytes of the program's own image, the text's image `himg` is in memory and has no cell in those
eight bytes. (That `himg` is the heap of the text's image is said beside this, where the placement of the text is at
hand.) -/
structure Frame (himg : Heap) (d : MachineData) : Prop where
  df : d.df = false
  aligned : d.regs.rsp.toBitVec.toNat % 16 = 0
  cell : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)
  cellApart : ∀ x : BitVec 64, (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8 → ¬ image x.toNat
  tablesIn : himg.KMatches d.dmem
  tablesOff : ∀ x : BitVec 64, (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8 → himg.phys x = none

open X86WP.Heap in
/-- **The state when the arguments are read** (`_start__parsed`): the stack and the tables (`Frame`); `r12` is the
number of GiB, 1 to 65536; `rbx`, when it is not 0, is the address of a name that counts as FILE (`isFile`). No byte of
that name, the zero byte counted, is one of the eight bytes below `rsp`, so the return address that the call of
`os_openat` stores there leaves the name as it is. -/
structure Parsed (himg : Heap) (d : MachineData) : Prop extends Frame image himg d where
  gib : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536
  name : d.regs.rbx.toBitVec ≠ 0#64 → ∃ path : List UInt8, CStr d.dmem d.regs.rbx.toBitVec path ∧ isFile path ∧
    ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat ≤ path.length →
      ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8

open X86WP.Heap in
/-- **The memory for the input**: the `r13` bytes at `rbx`, mapped, in the lower half of the address space, apart from
the eight bytes below `rsp` and from the text's image; it is a number of whole pages; it begins with the bytes `b`, what
was read so far. -/
structure Area (himg : Heap) (b : ByteArray) (d : MachineData) : Prop where
  fits : b.size ≤ d.regs.r13.toNat
  bytes : HasAt d.dmem d.regs.rbx.toBitVec b.data.toList
  ok : d.regs.rbx.toBitVec.toNat + d.regs.r13.toNat ≤ 2 ^ 63
  mapped : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → x ∈ d.dmem
  stack : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat →
    ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  tables : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → himg.phys x = none
  whole : d.regs.r13.toNat % 4096 = 0

open X86WP.Heap in
/-- **The state when the input is read and the work region is there** (after the last system call before the checker):
the stack and the tables (`Frame`), the input (`Area`) with its length in `rbp`, and the work region: the `r13` bytes at
`r12`; it holds zero bytes and is apart from the eight bytes below `rsp`, from the text's image, from the memory for the
input and from the program's own image. -/
structure Ready (himg : Heap) (b : ByteArray) (d : MachineData) : Prop
    extends Frame image himg d, Area himg b d where
  inLen : d.regs.rbp.toNat = b.size
  work : HasAt d.dmem d.regs.r12.toBitVec (List.replicate d.regs.r13.toNat 0)
  workOk : d.regs.r12.toBitVec.toNat + d.regs.r13.toNat ≤ 2 ^ 64
  workStack : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat →
    ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  workTables : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → himg.phys x = none
  workIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat →
    ¬ (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat
  workApart : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → ¬ image x.toNat

/-- A block that is apart from the program's image, address by address. -/
theorem not_image_of_inBlock {p : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64)
    (h : ∀ x : BitVec 64, (x - p).toNat < n → ¬ image x.toNat) {x : Nat} (hx : V2.InBlock p n x) :
    ¬ image x := by
  obtain ⟨i, hi, rfl⟩ := hx
  have := h (p + BitVec.ofNat 64 i) (by rw [sub_add_ofNat (by omega)]; exact hi)
  rwa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at this

/-- **The memory `m'` keeps the memory `m` but for the eight bytes at `c`**: every byte of `m` is mapped in `m'`,
and holds what it held unless it is one of the eight. A call's push, a new mapping and a system call that leaves
the memory alone all keep it so. -/
def Keeps (c : BitVec 64) (m m' : DataMem) : Prop :=
  (∀ x : BitVec 64, x ∈ m → x ∈ m') ∧
  (∀ x : BitVec 64, x ∈ m → ¬ (x - c).toNat < 8 → m'[x]? = m[x]?)

theorem keeps_storeInt (c : BitVec 64) (m : DataMem) (v : Int) : Keeps c m (Mem.storeInt m c 8 v) :=
  ⟨fun _ hx => mem_storeInt hx, fun _ _ hx => getElem?_storeInt_out (by omega) hx⟩

theorem Keeps.trans {c : BitVec 64} {m m' m'' : DataMem} (h : Keeps c m m') (h' : Keeps c m' m'') :
    Keeps c m m'' :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx hc => (h'.2 x (h.1 x hx) hc).trans (h.2 x hx hc)⟩

theorem mem_of_getElem? {m : DataMem} {x : BitVec 64} {v : UInt8} (h : m[x]? = some v) : x ∈ m := by
  rw [mem_iff_isSome_getElem?, h]
  rfl

open X86WP.Heap in
theorem Frame.keeps {himg : Heap} {d d' : MachineData} (h : Frame image himg d)
    (hdf : d'.df = d.df) (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec)
    (hm : Keeps (d.regs.rsp.toBitVec - 8#64) d.dmem d'.dmem) : Frame image himg d' := by
  refine ⟨hdf.trans h.df, hsp ▸ h.aligned, ?_, ?_, ?_, ?_⟩
  · rw [hsp]
    exact fun i hi => hm.1 _ (h.cell i hi)
  · rw [hsp]
    exact h.cellApart
  · refine kmatches_agree h.tablesIn fun x c hc => hm.2 x ?_ fun hx => ?_
    · have := h.tablesIn x c hc
      rw [get?_eq_getElem?] at this
      exact mem_of_getElem? this
    · rw [h.tablesOff x hx] at hc
      cases hc
  · rw [hsp]
    exact h.tablesOff

open X86WP.Heap in
theorem Area.keeps {himg : Heap} {b : ByteArray} {d d' : MachineData} (h : Area himg b d)
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx = d.regs.rbx)
    (h13 : d'.regs.r13 = d.regs.r13) (hm : Keeps (d.regs.rsp.toBitVec - 8#64) d.dmem d'.dmem) :
    Area himg b d' := by
  have hdl : b.data.toList.length = b.size := by rw [Array.length_toList]; rfl
  have hfits := h.fits
  have hok := h.ok
  refine ⟨h13 ▸ h.fits, ?_, by rw [hbx, h13]; exact h.ok, ?_, ?_, by rw [hbx, h13]; exact h.tables,
    h13 ▸ h.whole⟩
  · intro i hi
    rw [hbx]
    have hlt : (d.regs.rbx.toBitVec + BitVec.ofNat 64 i - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat := by
      rw [sub_add_ofNat (by omega)]
      omega
    rw [hm.2 _ (h.mapped _ hlt) (h.stack _ hlt)]
    exact h.bytes i hi
  · rw [hbx, h13]
    exact fun x hx => hm.1 x (h.mapped x hx)
  · rw [hbx, h13, hsp]
    exact h.stack

/-- A block inside a block. -/
theorem block_in {q w x : BitVec 64} {m n : Nat} (h1 : q.toNat ≤ w.toNat) (h2 : w.toNat + m ≤ q.toNat + n)
    (h3 : q.toNat + n ≤ 2 ^ 64) (hx : (x - w).toNat < m) : (x - q).toNat < n := by
  have e1 := BitVec.toNat_sub x w
  have e2 := BitVec.toNat_sub x q
  have := x.isLt
  have := w.isLt
  have := q.isLt
  omega

/-- **Fresh zero pages**: `n` bytes at `q`, in the lower half of the address space; they hold zero bytes and are
apart from the eight bytes below `rsp`, from the text's image, from everything that was mapped in the memory `m` before
and from the program's own image. What a successful `os_mmap` leaves. -/
structure ZeroPages (himg : X86WP.Heap.Heap) (m : DataMem) (d : MachineData) (q : BitVec 64) (n : Nat) :
    Prop where
  ok : q.toNat + n ≤ 2 ^ 63
  zero : ∀ x : BitVec 64, (x - q).toNat < n → d.dmem[x]? = some 0
  stack : ∀ x : BitVec 64, (x - q).toNat < n → ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  tables : ∀ x : BitVec 64, (x - q).toNat < n → himg.phys x = none
  fresh : ∀ x : BitVec 64, (x - q).toNat < n → x ∉ m
  apart : ∀ x : BitVec 64, (x - q).toNat < n → ¬ image x.toNat

/-- A store of fresh bytes keeps the memory. -/
theorem keeps_fresh {c p : BitVec 64} {m : DataMem} {bs : List UInt8} (hl : bs.length ≤ 2 ^ 64)
    (hfr : ∀ i, i < bs.length → (p + BitVec.ofNat 64 i) ∉ m) : Keeps c m (Mem.storeBytes m p bs) :=
  ⟨fun _ hx => mem_storeBytes hx, fun x hx _ =>
    getElem?_storeBytes_out hl fun hlt => hfr _ hlt (by rw [← eq_add_of_sub]; exact hx)⟩

/-- **What a successful `os_mmap` leaves**: the fresh pages are zero pages, apart from what the process held when it
made the call (`d` is the state before the call instruction, `d'` a state after the return). -/
theorem zeroPages_intro {himg : X86WP.Heap.Heap} {d d' : MachineData} {q : BitVec 64} {n : Nat}
    {v : Int} (hf : Frame image himg d)
    (hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) q n)
    (hmem : d'.dmem = Mem.storeBytes (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) q
      (List.replicate n 0))
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) :
    ZeroPages image himg d.dmem d' q n := by
  obtain ⟨-, hok, hnew, hap⟩ := hfr
  have hfresh : ∀ x : BitVec 64, (x - q).toNat < n → x ∈ d.dmem → False := fun x hx hm =>
    hnew _ hx (by rw [← eq_add_of_sub]; exact mem_storeInt hm)
  refine ⟨hok, ?_, ?_, ?_, hfresh, ?_⟩
  · intro x hx
    have h := getElem?_storeBytes_in (m := Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) (a := q)
      (bs := List.replicate n (0 : UInt8)) (by rw [List.length_replicate]; omega)
      (i := (x - q).toNat) (by rw [List.length_replicate]; exact hx)
    rw [← eq_add_of_sub, List.getElem_replicate] at h
    rw [hmem]
    exact h
  · intro x hx hs
    rw [hsp] at hs
    refine hfresh x hx ?_
    have := hf.cell _ hs
    rwa [← eq_add_of_sub] at this
  · intro x hx
    apply Classical.byContradiction
    intro hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have := hf.tablesIn x c hc
    rw [get?_eq_getElem?] at this
    exact hfresh x hx (mem_of_getElem? this)
  · intro x hx
    have h := hap _ hx
    have e : x.toNat = q.toNat + (x - q).toNat := by
      have e1 := BitVec.toNat_sub x q
      have := x.isLt
      have := q.isLt
      omega
    rw [e]
    exact h

/-- **The memory for the input, just mapped**: no byte read yet. -/
theorem area_empty {himg : X86WP.Heap.Heap} {m : DataMem} {d : MachineData} {n : Nat}
    (h : ZeroPages image himg m d d.regs.rbx.toBitVec n) (hn : d.regs.r13.toNat ≤ n)
    (hw : d.regs.r13.toNat % 4096 = 0) : Area himg .empty d := by
  have hok := h.ok
  refine ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), by omega, ?_, ?_, ?_, hw⟩
  · exact fun x hx => mem_of_getElem? (h.zero x (by omega))
  · exact fun x hx => h.stack x (by omega)
  · exact fun x hx => h.tables x (by omega)

/-- **The memory for the input after `os_read`** has handed over the bytes `bs` (`d` is the state before the call
instruction, `d'` a state after the return; `b` was read before): it begins with `b` and then `bs`. -/
theorem Area.read {himg : X86WP.Heap.Heap} {b bs : ByteArray} {d d' : MachineData} {v : Int} {a : BitVec 64} {n : Nat}
    (h : Area himg b d) (ha : a.toNat = d.regs.rbx.toBitVec.toNat + b.size) (hn : b.size + n = d.regs.r13.toNat)
    (hl : bs.size ≤ n)
    (hc : ChangedIn (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) a n d'.dmem)
    (hb : HasAt d'.dmem a bs.data.toList)
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx = d.regs.rbx)
    (h13 : d'.regs.r13 = d.regs.r13) : Area himg (b ++ bs) d' := by
  have hdl : b.data.toList.length = b.size := by rw [Array.length_toList]; rfl
  have hdl' : bs.data.toList.length = bs.size := by rw [Array.length_toList]; rfl
  have hok := h.ok
  have hlist : (b ++ bs).data.toList = b.data.toList ++ bs.data.toList := by
    rw [ByteArray.data_append, Array.toList_append]
  refine ⟨by rw [ByteArray.size_append, h13]; omega, ?_, by rw [hbx, h13]; exact h.ok, ?_, ?_,
    by rw [hbx, h13]; exact h.tables, h13 ▸ h.whole⟩
  · rw [hlist, hbx]
    intro i hi
    rw [List.length_append, hdl, hdl'] at hi
    by_cases hib : i < b.size
    · have hx : (d.regs.rbx.toBitVec + BitVec.ofNat 64 i - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat := by
        rw [sub_add_ofNat (by omega)]
        omega
      have hout : ¬ (d.regs.rbx.toBitVec + BitVec.ofNat 64 i - a).toNat < n := by
        intro hlt
        have e1 := BitVec.toNat_sub (d.regs.rbx.toBitVec + BitVec.ofNat 64 i) a
        have e2 := BitVec.toNat_add d.regs.rbx.toBitVec (BitVec.ofNat 64 i)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at e2
        omega
      rw [hc.2 _ hout, getElem?_storeInt_out (by omega) (h.stack _ hx), List.getElem_append_left (by omega)]
      exact h.bytes i (by omega)
    · have e : d.regs.rbx.toBitVec + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i - b.size) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha,
          Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i - b.size < 2 ^ 64 by omega)]
        congr 1
        omega
      have hi' : i - b.size < bs.data.toList.length := by omega
      rw [e, hb _ hi', List.getElem_append_right (by omega)]
      simp only [hdl]
  · rw [hbx, h13]
    exact fun x hx => (hc.1 x).mpr (mem_storeInt (h.mapped x hx))
  · rw [hbx, h13, hsp]
    exact h.stack

/-- **The stack and the tables after a call that may have changed the memory for the input** (`os_read`, or the
`os_madvise` that gives it back; `d` is the state before the call instruction, `d'` a state after the return). -/
theorem Frame.changed {himg : X86WP.Heap.Heap} {b : ByteArray} {d d' : MachineData} {v : Int} {a : BitVec 64} {n : Nat}
    (hf : Frame image himg d) (h : Area himg b d)
    (hin : ∀ x : BitVec 64, (x - a).toNat < n → (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat)
    (hc : ChangedIn (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) a n d'.dmem)
    (hdf : d'.df = d.df) (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) : Frame image himg d' := by
  refine ⟨hdf.trans hf.df, hsp ▸ hf.aligned, ?_, by rw [hsp]; exact hf.cellApart, ?_,
    by rw [hsp]; exact hf.tablesOff⟩
  · rw [hsp]
    exact fun i hi => (hc.1 _).mpr (mem_storeInt (hf.cell i hi))
  · refine kmatches_agree hf.tablesIn fun x c hx => ?_
    refine (hc.2 x fun hlt => ?_).trans (getElem?_storeInt_out (by omega) fun hlt => ?_)
    · rw [h.tables x (hin x hlt)] at hx
      cases hx
    · rw [hf.tablesOff x hlt] at hx
      cases hx

/-- The return address is still in its cell after a call that may have changed the memory for the input. -/
theorem retAddr_changed {himg : X86WP.Heap.Heap} {b : ByteArray} {d : MachineData} {mem : DataMem} {a : BitVec 64}
    {n : Nat} (ra : Int64) (hf : Frame image himg d) (h : Area himg b d)
    (hin : ∀ x : BitVec 64, (x - a).toNat < n → (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat)
    (hc : ChangedIn (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 ra.toBitVec.toInt) a n mem) :
    ∃ v : Int, Mem.loadInt mem (d.regs.rsp.toBitVec - 8#64) 8 = some v ∧
      ra = Int64.ofBitVec (BitVec.ofInt 64 v) :=
  retAddr_agree ra hf.cell fun i hi => hc.2 _ fun hlt =>
    h.stack _ (hin _ hlt) (by rw [sub_add_ofNat (by omega)]; exact hi)

/-- The address `q + 2 MiB - 1` without its low 21 bits is `q` rounded up to a multiple of 2 MiB: at least `q`,
less than 2 MiB above it. -/
theorem round_2m (q : BitVec 64) (hq : q.toNat + 2097152 ≤ 2 ^ 63) :
    q.toNat ≤ ((2097151#64 + q) - ((2097151#64 + q) &&& 2097151#64)).toNat ∧
    ((2097151#64 + q) - ((2097151#64 + q) &&& 2097151#64)).toNat ≤ q.toNat + 2097151 := by
  have h1 : (2097151#64 + q).toNat = (2097151 + q.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add]
    rfl
  have h2 : ((2097151#64 + q) &&& 2097151#64).toNat = (2097151#64 + q).toNat % 2097152 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 21
  rw [BitVec.toNat_sub, h2, h1]
  omega

theorem lit_4096 : (18446744073709547520#64 : BitVec 64).toNat = 2 ^ 64 - 4096 := by decide

end ConLecheX86.Start
