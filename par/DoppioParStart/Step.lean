import DoppioParOs.Contract
import Doppio.Start.Lift

/-!
# A call of `os_clone`, `os_wait4` or `os_prctl`, as one step

DEFINITIONS, and the lemmas that carry a run of Kraken's steps over to a process with children. As in the release
(`Doppio/Start/Step.lean`), the start code is proved over a program in Kraken's syntax, in which a call of a routine of
`os.s` is one step: the contract's part, then the routine's `retq`. The first six routines are those of the release
(`sysStep`). For the three new ones this file says the same as `par/DoppioParOs/Contract.lean` says of the bytes; the
draft there explains the clauses. One thing differs: a child begins here behind the `retq` of its `os_clone`, there
behind the `syscall`.

* `kidStep`: a step of a child: `sysStep`, or `os_prctl`.
* `parentStep`: a step of the parent and its list of children: `sysStep`, `os_clone` or `os_wait4`.

That the bytes of a program file do what these steps say is proved in `par/DoppioParLink/` for every file that holds the texts. That
`doppio-par` is such a file is `Doppio.Par.binaryLayer` (`checker/par/layer.sh`). The contract of the three calls is taken, not proved.
-/

open Kraken.X64

namespace Doppio.Par.Fork

open ConLecheX86.Start
open Doppio.Par (Kid Par)

/-- The three new routines of `checker/par/start/os.s`. -/
inductive NewCall where
  | clone | wait4 | prctl

/-- The label of a new routine. -/
def NewCall.name : NewCall → Kraken.Label
  | .clone => "os_clone"
  | .wait4 => "os_wait4"
  | .prctl => "os_prctl"

/-- The address of a new routine in the program. -/
def entryNew [Host] (c : NewCall) : Int64 := Kraken.Labels.label! c.name

/-! ## A child -/

/-- **`os_prctl(1, 9)`**: any answer, and nothing else changes. -/
def prctlCall (p : Proc) (post : Proc → Prop) : Prop :=
  p.m.data.regs.rdi.toBitVec = 1#64 ∧ p.m.data.regs.rsi.toBitVec = 9#64 ∧
    ∃ ra : Int64, RetAddr p.m.data ra ∧
      ∀ (res : BitVec 64) (rcx r11 : UInt64) (fl : StatusFlags) (z : RegZmms),
        post ⟨⟨back p.m.data res p.m.data.dmem rcx r11 fl z, ra⟩, p.input⟩

/-- **One step of a child.** -/
def kidStep [Host] (image : Nat → Prop) (p : Proc) (post : Proc → Prop) : Prop :=
  sysStep image p post ∨ (p.m.pc = entryNew .prctl ∧ prctlCall p post)

/-- **Every run of the child from `p` comes to `os_exit`, with one of the four answers as its status, and with 0 only if
`C` holds.** -/
abbrev KidEnds [Host] (image : Nat → Prop) (C : Prop) (p : Proc) : Prop :=
  Eventually (kidStep image)
    (fun q => Exited q ∧ q.m.data.regs.rdi.toNat < 4 ∧ (q.m.data.regs.rdi.toNat = 0 → C)) p

/-- **What `os_wait4` may report of a child that ended by itself**: a status with every property that is proved of all its
runs (`ReportedStatus` of the contract). -/
def Reported [Host] (image : Nat → Prop) (p : Proc) (s : Nat) : Prop :=
  s < 256 ∧ ∀ Q : Nat → Prop,
    Eventually (kidStep image) (fun q => Exited q ∧ Q (q.m.data.regs.rdi.toNat % 256)) p → Q s

/-! ## The parent -/

/-- **`os_clone(0, 0)`**: it fails (a negative answer) and nothing changes; or the answer is a new pid, and there is one more
child: a copy of the process that has returned from the same call with the answer 0. -/
def cloneCall (s : Par) (post : Par → Prop) : Prop :=
  s.p.m.data.regs.rdi.toBitVec = 0#64 ∧ s.p.m.data.regs.rsi.toBitVec = 0#64 ∧
    ∃ ra : Int64, RetAddr s.p.m.data ra ∧
      ∀ (rcx r11 : UInt64) (fl : StatusFlags) (z : RegZmms),
        (∀ res : BitVec 64, res.msb = true →
          post ⟨⟨⟨back s.p.m.data res s.p.m.data.dmem rcx r11 fl z, ra⟩, s.p.input⟩, s.kids⟩) ∧
        (∀ pid : BitVec 64, 0 < pid.toNat → pid.toNat < 2 ^ 31 → (∀ k ∈ s.kids, k.pid ≠ pid) →
          ∀ (rcx' r11' : UInt64) (fl' : StatusFlags) (z' : RegZmms),
            post ⟨⟨⟨back s.p.m.data pid s.p.m.data.dmem rcx r11 fl z, ra⟩, s.p.input⟩,
              ⟨pid, ⟨⟨back s.p.m.data 0#64 s.p.m.data.dmem rcx' r11' fl' z', ra⟩, s.p.input⟩⟩ :: s.kids⟩)

/-- **`os_wait4(pid, status, __WALL, 0)`** for a child of the list. Any other answer than the pid: the four bytes at `status`
may hold anything. The pid: the child is gone from the list, and the four bytes hold the status word. -/
def waitCall [Host] (image : Nat → Prop) (s : Par) (post : Par → Prop) : Prop :=
  s.p.m.data.regs.rdx.toBitVec = 0x40000000#64 ∧ s.p.m.data.regs.r10.toBitVec = 0#64 ∧
    Mapped s.p.m.data.dmem s.p.m.data.regs.rsi.toBitVec 4 ∧
    ∃ (before : List Kid) (k : Kid) (rest : List Kid), s.kids = before ++ k :: rest ∧
      k.pid = s.p.m.data.regs.rdi.toBitVec ∧
      ∀ mem : DataMem, ChangedIn s.p.m.data.dmem s.p.m.data.regs.rsi.toBitVec 4 mem →
        ∃ ra : Int64, RetAddr { s.p.m.data with dmem := mem } ra ∧
          ∀ (rcx r11 : UInt64) (fl : StatusFlags) (z : RegZmms),
            (∀ res : BitVec 64, res ≠ k.pid →
              post ⟨⟨⟨back s.p.m.data res mem rcx r11 fl z, ra⟩, s.p.input⟩, s.kids⟩) ∧
            (∀ word : Nat, word < 2 ^ 32 →
              HasAt mem s.p.m.data.regs.rsi.toBitVec
                ((List.range 4).map fun i => UInt8.ofNat (word / 256 ^ i % 256)) →
              (∃ st, Reported image k.start st ∧ word = 256 * st) ∨ word % 256 ≠ 0 →
              post ⟨⟨⟨back s.p.m.data k.pid mem rcx r11 fl z, ra⟩, s.p.input⟩, before ++ rest⟩)

/-- **One step of the parent.** -/
def parentStep [Host] (image : Nat → Prop) (s : Par) (post : Par → Prop) : Prop :=
  sysStep image s.p (fun q => post ⟨q, s.kids⟩) ∨
  (s.p.m.pc = entryNew .clone ∧ cloneCall s post) ∨
  (s.p.m.pc = entryNew .wait4 ∧ waitCall image s post)

/-! ## A run of Kraken's steps is a run of the child, and of the parent -/

variable [Host] (image : Nat → Prop)

/-- A run of a single process, continued from its end states, is a run of the child. -/
theorem kid_of_sys {Q post : Proc → Prop} {p : Proc} (h : Eventually (sysStep image) Q p)
    (hQ : ∀ q, Q q → Eventually (kidStep image) post q) : Eventually (kidStep image) post p := by
  induction h with
  | done p hq => exact hQ p hq
  | step p mid ht _ ih => exact .step p mid (.inl ht) ih

/-- A run of a single process, continued from its end states, is a run of the parent; its children stay. -/
theorem parent_of_sys {Q : Proc → Prop} {post : Par → Prop} {p : Proc} {kids : List Kid}
    (h : Eventually (sysStep image) Q p)
    (hQ : ∀ q, Q q → Eventually (parentStep image) post ⟨q, kids⟩) :
    Eventually (parentStep image) post ⟨p, kids⟩ := by
  induction h with
  | done p hq => exact hQ p hq
  | step p mid ht _ ih =>
    refine .step _ (fun s => mid s.p ∧ s.kids = kids) (.inl ?_) ?_
    · have e : (fun q : Proc => mid q ∧ kids = kids) = mid :=
        funext fun _ => propext ⟨And.left, fun h => ⟨h, rfl⟩⟩
      show sysStep image p (fun q : Proc => mid q ∧ kids = kids)
      rw [e]
      exact ht
    · rintro ⟨q, _⟩ ⟨hq, rfl⟩
      exact ih q hq

/-- A run of Kraken's step that ends where runs of the child go on is a run of the child. -/
theorem kid_run (E : OsEntries) {s : MachineState} {inp : Option Input} {post : Proc → Prop}
    (h : Eventually (step1 Host.exe) (fun m => Eventually (kidStep image) post ⟨m, inp⟩) s) :
    Eventually (kidStep image) post ⟨s, inp⟩ :=
  kid_of_sys image (Q := fun q => Eventually (kidStep image) post q)
    (sys_of_step1 image E h fun _ hm => .done _ hm) fun _ hq => hq

/-- A run of Kraken's step that ends where runs of the parent go on is a run of the parent. -/
theorem parent_run (E : OsEntries) {s : MachineState} {inp : Option Input} {kids : List Kid} {post : Par → Prop}
    (h : Eventually (step1 Host.exe) (fun m => Eventually (parentStep image) post ⟨⟨m, inp⟩, kids⟩) s) :
    Eventually (parentStep image) post ⟨⟨s, inp⟩, kids⟩ :=
  parent_of_sys image (Q := fun q => Eventually (parentStep image) post ⟨q, kids⟩)
    (sys_of_step1 image E h fun _ hm => .done _ hm) fun _ hq => hq

/-- At the address of `os_prctl`, its call is a step of the child. -/
theorem kid_prctl {d : MachineData} {inp : Option Input} {post : Proc → Prop}
    (h : prctlCall ⟨⟨d, entryNew .prctl⟩, inp⟩ (Eventually (kidStep image) post)) :
    Eventually (kidStep image) post ⟨⟨d, entryNew .prctl⟩, inp⟩ :=
  .step _ _ (.inr ⟨rfl, h⟩) fun _ => id

/-- At the address of `os_clone`, its call is a step of the parent. -/
theorem parent_clone {d : MachineData} {inp : Option Input} {kids : List Kid} {post : Par → Prop}
    (h : cloneCall ⟨⟨⟨d, entryNew .clone⟩, inp⟩, kids⟩ (Eventually (parentStep image) post)) :
    Eventually (parentStep image) post ⟨⟨⟨d, entryNew .clone⟩, inp⟩, kids⟩ :=
  .step _ _ (.inr (.inl ⟨rfl, h⟩)) fun _ => id

/-- **What a reported 0 says**: when every run of the child ends with 0 only if `C` holds, and `os_wait4` may report 0, then
`C` holds. -/
theorem claim_of_reported_zero {C : Prop} {p : Proc} (h : KidEnds image C p) (h0 : Reported image p 0) : C :=
  h0.2 (fun s => s = 0 → C) (eventually_weaken _ _ _ _
    (fun q ⟨he, h4, hc⟩ => ⟨he, fun hz => hc (by omega)⟩) h) rfl

end Doppio.Par.Fork
