module

public import Doppio.Headline.Process
public import Doppio.Bytes.PlaceImage
public import Doppio.Binary.Process

open Kraken.X64

/-!
# The process over the file is the process over its code sections

`Doppio/Headline/Process.lean` says how a program file `f` runs, for the reader of the theorem: `File.fetch` finds the
instruction at an address through the file's program headers, and `step f` is one step. The proofs about the bytes
(`Doppio/Bytes/`, `Doppio/Binary/`) speak of a list of sections and of a relation `Machine.Fetch`. This file proves that
what the proofs give for the executable segments of `f`, as sections, holds of `step f`:

* `fetch_of_machine`: what the machine fetches from the sections, `File.fetch` finds;
* `step_of_procStep`, `eventually_of_procStep`: a step, and a run, of the one is a step, and a run, of the other;
* `exits_of_machine`: the end of the one is the end of the other.

Nothing here is trusted.
-/

public section

namespace Doppio

open Doppio.Bytes
open ConLecheX86.Start (OsCall Proc kernel)

/-- The executable segments of a file, as sections. -/
@[expose] def File.sections (f : File) : List Section := f.code.map fun g => g.section f

/-- The numbers of the system calls are the same in both places. -/
theorem sysNumber_eq (c : OsCall) : Machine.sysNumber c = sysNumber c := by cases c <;> rfl

/-- The address of an offset of a section, as a number. -/
theorem at_toNat {s : Section} {o : Nat} (h : s.addr + o < 2 ^ 64) : (s.at o).toBitVec.toNat = s.addr + o := by
  rw [at_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- In a list of blocks that lie one after the other, the first block that holds an address is the block that holds
it. -/
theorem find_block {a : Nat} : ∀ {l : List Segment}, l.Pairwise (fun g h => g.addr + g.filesz ≤ h.addr) →
    ∀ {g : Segment}, g ∈ l → g.addr ≤ a → a < g.addr + g.filesz →
    l.find? (fun g => g.addr ≤ a && a < g.addr + g.filesz) = some g
  | [], _, _, hg, _, _ => nomatch hg
  | h :: l, hp, g, hg, h1, h2 => by
    obtain ⟨hh, hl⟩ := List.pairwise_cons.mp hp
    rw [List.find?_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [show (decide (g.addr ≤ a) && decide (a < g.addr + g.filesz)) = true by simp [h1, h2]]
    · have := hh g hg
      rw [show (decide (h.addr ≤ a) && decide (a < h.addr + h.filesz)) = false by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega]
      exact find_block hl hg h1 h2

section

variable {f : File} (hp : f.code.Pairwise fun g h => g.addr + g.filesz ≤ h.addr)
  (hfit : ∀ g ∈ f.code, g.addr + g.filesz < 2 ^ 64)
include hp hfit

/-- **What the machine fetches from the sections is the instruction that `File.fetch` finds.** -/
theorem fetch_of_machine {pc next : Int64} {d : Decoded} (h : Machine.Fetch f.sections pc d next) :
    f.fetch pc = some (d, next) := by
  obtain ⟨s, hs, o, n, hle, rfl, rfl, hdec⟩ := h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
  have hn := (decode_pos hdec).1
  have hf := hfit g hg
  have hle' : o + n ≤ g.filesz := hle
  have ha : ((g.section f).at o).toBitVec.toNat = g.addr + o := at_toNat (s := g.section f) (by show g.addr + o < _; omega)
  have hdec' : decode (f.bytes (g.offset + (g.addr + o - g.addr)) 15) = some (d, n) := by
    rw [Nat.add_sub_cancel_left]
    exact hdec
  unfold File.fetch
  simp only [ha]
  rw [find_block hp hg (by omega) (by omega)]
  simp only [hdec']
  rw [ite_eq_left (by omega)]
  have e : (g.section f).at (o + n) = (g.section f).at o + Int64.ofNat n := by
    show Int64.ofNat (g.addr + (o + n)) = Int64.ofNat (g.addr + o) + Int64.ofNat n
    rw [← Nat.add_assoc, Int64.ofNat_add]
  rw [e]

/-- **A step of the process over the sections is a step of the process over the file.** -/
theorem step_of_procStep {p : Proc} {post : Proc → Prop} (h : Machine.procStep f.sections f.image p post) :
    step f p post := by
  obtain ⟨d, next, hf, h⟩ := h
  unfold step
  rw [fetch_of_machine hp hfit hf]
  cases d with
  | syscall =>
    obtain ⟨c, hc, hk⟩ := h
    exact ⟨c, hc.trans (sysNumber_eq c), hk⟩
  | instr i => exact h
  | jcc cc rel =>
    show post ⟨⟨p.m.data, if cc.interp p.m.data.status = true then next + rel else next⟩, p.input⟩
    have h' : Kraken.Effects.All (fun m => post ⟨m, p.input⟩)
        (if cc.interp p.m.data.status = true then .done ⟨p.m.data, next + rel⟩ else .done ⟨p.m.data, next⟩) := h
    split at h' <;> rename_i hc
    · rw [ite_eq_left hc]; exact h'
    · rw [ite_eq_right hc]; exact h'

/-- **A run of the process over the sections is a run of the process over the file.** -/
theorem eventually_of_procStep {p : Proc} {Q : Proc → Prop}
    (h : Eventually (Machine.procStep f.sections f.image) Q p) : Eventually (step f) Q p := by
  induction h with
  | done p hq => exact .done p hq
  | step p mid hs _ ih => exact .step p mid (step_of_procStep hp hfit hs) ih

/-- **The end of a run over the sections is the end of a run over the file.** -/
theorem exits_of_machine {p : Proc} {status : Nat} (h : Machine.Exits f.sections p status) :
    Exits f p (status % 256) := by
  obtain ⟨⟨next, hf⟩, hax, hdi⟩ := h
  exact ⟨⟨next, fetch_of_machine hp hfit hf⟩, hax, by rw [hdi]⟩

end

end Doppio
