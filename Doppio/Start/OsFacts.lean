module

public import Doppio.Start.Os

open Kraken.X64

/-!
# Two facts about the contract of the operating system

* `kernel_mono`: a clause that holds for `k` holds for whatever `k` implies.
* `kernel_answers`: every call that has a meaning has an answer: the contract never makes a statement about "every
  answer" true by admitting none. (Each call may fail, `write` may answer anything, `madvise` may change nothing;
  `exit` has no next state and so no meaning in `kernel`.)
-/

public section

namespace ConLecheX86.Start

variable {image : Nat → Prop} {c : OsCall} {t : MachineData} {input : Option Input}
  {k k' : BitVec 64 → DataMem → Option Input → Prop}

theorem kernel_mono (h : ∀ res mem i, k res mem i → k' res mem i) (hk : kernel image c t input k) :
    kernel image c t input k' := by
  cases c with
  | openat =>
    obtain ⟨h0, h1, h2, name, h3, h4, h5⟩ := hk
    exact ⟨h0, h1, h2, name, h3, fun r hr => h _ _ _ (h4 r hr), fun r hr => h _ _ _ (h5 r hr)⟩
  | read =>
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := hk
    exact ⟨f, h1, h2, h3, h4, fun mem hm => ⟨fun r hr => h _ _ _ ((h5 mem hm).1 r hr),
      fun bs hl hb => h _ _ _ ((h5 mem hm).2 bs hl hb)⟩⟩
  | mmap =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
    exact ⟨h1, h2, h3, h4, fun r hr => h _ _ _ (h5 r hr), fun p hp => h _ _ _ (h6 p hp)⟩
  | madvise =>
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, fun r => h _ _ _ (h2 r)⟩
    · exact Or.inr ⟨h1, fun r mem hm => h _ _ _ (h2 r mem hm)⟩
  | write => exact fun r => h _ _ _ (hk r)
  | exit => exact hk

theorem ChangedIn.refl (m : DataMem) (a : BitVec 64) (n : Nat) : ChangedIn m a n m :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩

theorem kernel_answers (hk : kernel image c t input k) : ∃ res mem i, k res mem i := by
  cases c with
  | openat =>
    obtain ⟨-, -, -, name, -, h4, -⟩ := hk
    exact ⟨_, _, _, h4 (BitVec.ofInt 64 (-1)) (by decide)⟩
  | read =>
    obtain ⟨f, -, -, -, -, h5⟩ := hk
    exact ⟨_, _, _, (h5 _ (ChangedIn.refl _ _ _)).1 (BitVec.ofInt 64 (-1)) (by decide)⟩
  | mmap =>
    obtain ⟨-, -, -, -, h5, -⟩ := hk
    exact ⟨_, _, _, h5 (BitVec.ofInt 64 (-1)) (by decide)⟩
  | madvise =>
    rcases hk with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ⟨_, _, _, h2 0⟩
    · exact ⟨_, _, _, h2 0 _ (ChangedIn.refl _ _ _)⟩
  | write => exact ⟨_, _, _, hk 0⟩
  | exit => exact hk.elim

end ConLecheX86.Start
