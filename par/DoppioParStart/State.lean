import DoppioParStart.Step
import DoppioParStart.Text
import Doppio.Start.State
import Doppio.Start.Calls

/-!
# The states of the start code while it starts the workers

`Doppio/Start/State.lean` has the release's states, which are used here as they are: they speak of the registers and the
memory, not of the program. New:

* `host`: the program: the start code of `doppio-par` and any rest.
* `Shared`: the state between `cl_parse` and the forks: the release's `Folding`, and the memory of the input, which the
  parent uses for its table of pids.
* `WorkerStepAt`: what is ASSUMED of `rg_cl_fold`: the second step of the release's two-call statement, for a range. Step 5
  of `PLAN-parallel.md` is to prove it; nothing here does.
* `hiOf`: where the range of a worker ends, as the loop makes it.
-/

open Kraken.X64

namespace Doppio.Par.Fork

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Check ConLecheX86.Start
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Text.Start.code ++ rest)]

/-- **The program**: the start code of `doppio-par`, then the rest. -/
@[reducible] def host : Host := ⟨Text.Start.code ++ rest, L⟩

variable (image : Nat → Prop)

/-- `kid_run`, at this program. -/
theorem kid_runs (E : @OsEntries (host rest)) {s : MachineState} {inp : Option Input} {post : Proc → Prop}
    (h : Eventually (step1 (Text.Start.code ++ rest).toExecutable)
      (fun m => Eventually (@kidStep (host rest) image) post ⟨m, inp⟩) s) :
    Eventually (@kidStep (host rest) image) post ⟨s, inp⟩ :=
  @kid_run (host rest) image E s inp post h

/-- A run of the checked step, in which the checker's routines are stated, continued by the child. -/
theorem kid_checked (E : @OsEntries (host rest)) {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    {Q : MachineState → Prop} {s : MachineState} {inp : Option Input} {post : Proc → Prop}
    (h : Eventually (V2.step1P Rd Wr Ex (@Host.exe (host rest))) Q s)
    (hQ : ∀ m, Q m → Eventually (@kidStep (host rest) image) post ⟨m, inp⟩) :
    Eventually (@kidStep (host rest) image) post ⟨s, inp⟩ :=
  @kid_run (host rest) image E s inp post (eventually_weaken _ _ _ _ hQ (eventually_step1_of_checked h))

/-- `parent_run`, at this program. -/
theorem parent_runs (E : @OsEntries (host rest)) {s : MachineState} {inp : Option Input} {kids : List Kid}
    {post : Par → Prop}
    (h : Eventually (step1 (Text.Start.code ++ rest).toExecutable)
      (fun m => Eventually (@parentStep (host rest) image) post ⟨⟨m, inp⟩, kids⟩) s) :
    Eventually (@parentStep (host rest) image) post ⟨⟨s, inp⟩, kids⟩ :=
  @parent_run (host rest) image E s inp kids post h

open X86WP.Heap in
/-- **The state between `cl_parse` and the forks**: as between the release's two calls (`Folding`), where `r12` and `r13` are
the work region with the bytes `w` that `cl_parse` left. And the `r13` bytes at `rbx`, where the input was: they are mapped,
in the lower half of the address space, apart from the 8 bytes below `rsp`, from the text's image and from the work region.
Nothing is said of what they hold. -/
structure Shared (himg : Heap) (b : ByteArray) (w : List (BitVec 8)) (d : MachineData) : Prop
    extends Folding image himg b w d where
  tabOk : d.regs.rbx.toBitVec.toNat + d.regs.r13.toNat ≤ 2 ^ 63
  tabMapped : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → x ∈ d.dmem
  tabStack : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat →
    ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  tabTables : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → himg.phys x = none
  tabWork : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat →
    ¬ (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat
  room : 4096 ≤ d.regs.r13.toNat

/-- **`Shared` goes on over a change of the other registers and of the memory**: `rsp`, `rbx`, `rbp`, `r12`, `r13` are kept;
no byte becomes unmapped; and only the 8 bytes below `rsp` and the bytes where the input was may hold something else. -/
theorem Shared.keeps {himg : X86WP.Heap.Heap} {b : ByteArray} {w : List (BitVec 8)} {d d' : MachineData}
    (h : Shared image himg b w d) (hdf : d'.df = d.df)
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx = d.regs.rbx)
    (hbp : d'.regs.rbp = d.regs.rbp) (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (hin : ∀ x : BitVec 64, x ∈ d.dmem → x ∈ d'.dmem)
    (hout : ∀ x : BitVec 64, ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8 →
      ¬ (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → d'.dmem[x]? = d.dmem[x]?) :
    Shared image himg b w d' := by
  refine ⟨⟨⟨hdf.trans h.df, hsp ▸ h.aligned, ?_, by rw [hsp]; exact h.cellApart, ?_, by rw [hsp]; exact h.tablesOff⟩,
    hbp ▸ h.inLen, hbx ▸ h.inOk, h13 ▸ h.wlen, ?_, by rw [h12, h13]; exact h.workOk,
    by rw [h12, h13, hsp]; exact h.workStack, by rw [h12, h13]; exact h.workTables,
    by rw [h12, h13]; exact h.workApart⟩, by rw [hbx, h13]; exact h.tabOk, ?_, by rw [hbx, h13, hsp]; exact h.tabStack,
    by rw [hbx, h13]; exact h.tabTables, by rw [hbx, h13, h12]; exact h.tabWork, by rw [h13]; exact h.room⟩
  · rw [hsp]
    exact fun i hi => hin _ (h.cell i hi)
  · refine kmatches_agree h.tablesIn fun x c hc => hout x (fun hx => ?_) fun hx => ?_
    · rw [h.tablesOff x hx] at hc
      cases hc
    · rw [h.tabTables x hx] at hc
      cases hc
  · rw [h12]
    refine kmatches_agree h.work fun x c hc => ?_
    obtain ⟨hi, -⟩ := block_some hc
    rw [h.wlen] at hi
    exact hout x (h.workStack x hi) fun hx => h.tabWork x hx hi
  · rw [hbx, h13]
    exact fun x hx => hin x (h.tabMapped x hx)

/-- `Shared` over a change of the other registers alone. -/
theorem Shared.regs {himg : X86WP.Heap.Heap} {b : ByteArray} {w : List (BitVec 8)} {d d' : MachineData}
    (h : Shared image himg b w d) (hdf : d'.df = d.df)
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx = d.regs.rbx)
    (hbp : d'.regs.rbp = d.regs.rbp) (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (hm : d'.dmem = d.dmem) : Shared image himg b w d' :=
  h.keeps image hdf hsp hbx hbp h12 h13 (fun _ hx => hm ▸ hx) fun _ _ _ => by rw [hm]

/-- `Shared` after the call and the return of a routine that leaves the memory alone. -/
theorem Shared.called {himg : X86WP.Heap.Heap} {b : ByteArray} {w : List (BitVec 8)} {d d' : MachineData} {v : Int}
    (h : Shared image himg b w d) (hdf : d'.df = d.df)
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hbx : d'.regs.rbx = d.regs.rbx)
    (hbp : d'.regs.rbp = d.regs.rbp) (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (hm : d'.dmem = Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) : Shared image himg b w d' :=
  h.keeps image hdf hsp hbx hbp h12 h13 (fun _ hx => hm ▸ mem_storeInt hx)
    fun _ hx _ => by rw [hm]; exact getElem?_storeInt_out (by omega) hx

/-! ## What is assumed of the worker's routine -/

/-- The label of the worker's routine. -/
def WORKER_ENTRY : Kraken.Label := "rg_cl_fold"

open X86WP.Heap in
/-- **ASSUMED of `rg_cl_fold`, at a placement of the checker's text**: as step two of the release's two-call statement
(`Strong.FoldStepAt` with `Strong.FoldConcl`), but with the range in `rdx` and `rcx`: a call with the arguments of `cl_parse`,
the work region as `cl_parse` left it (`P`) and the range from `lo` to `hi` returns on every path, touches only what it was
handed over, answers 0 to 3, and 0 only if `claim` holds of the input and the range. -/
def WorkerStepAt [Host] (P : Strong.CallArgs → List (BitVec 8) → Prop) (claim : ByteArray → Nat → Nat → Prop)
    (code ro : Program) (k0 k1 : Nat) : Prop :=
  ∀ (a : Strong.CallArgs) (w : List (BitVec 8)) (R : SepProp) (ra : Int64) (t : MachineData),
    P a w → w.length = a.wlen →
    Kraken.X64.SysV.Call STACK_ROOM (Satisfies (Strong.callPreFold code ro k0 k1 a w ∗ R)) ra t →
    Strong.CallIn a t → Strong.CodeApart code k0 a t →
    Eventually (Strong.foldStep code ro k0 k1 a t)
      (Strong.ReturnedFold (fun a c => c = ACCEPT → claim a.b t.regs.rdx.toNat t.regs.rcx.toNat) code ro k0 k1 a R ra t)
      ⟨t, Labels.label! WORKER_ENTRY⟩

/-! ## The ranges -/

/-- **Where range `i` of `n` ends**: the last at `2 ^ 64 - 1`, every other one where the next begins. -/
def hiOf (n : Nat) (lo : Nat → Nat) (i : Nat) : Nat := if i + 1 = n then 2 ^ 64 - 1 else lo (i + 1)

end Doppio.Par.Fork
