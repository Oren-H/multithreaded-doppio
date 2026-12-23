module

public import X86WP.Core

open Kraken.X64

@[expose] public section

open Std Std.ExtHashMap

namespace X86WP

variable [XHost]

/-- Every run of the host from `pc` in state `s` reaches a state satisfying `post`. -/
def Runs (pc : Int64) (s : MachineData) (post : MachineState → Prop) : Prop :=
  Eventually (step1C Host.exe) post ⟨s, pc⟩

theorem Runs.done {pc : Int64} {s : MachineData} {post : MachineState → Prop} (h : post ⟨s, pc⟩) :
    Runs pc s post :=
  Eventually.done _ h

theorem Runs.mono {pc : Int64} {s : MachineData} {post post' : MachineState → Prop}
    (h : Runs pc s post) (hp : ∀ st, post st → post' st) : Runs pc s post' :=
  eventually_weaken _ _ _ _ hp h

/-- A region: the fragment `p` at index `k`, its WP, and runs for its fall-through and exits. -/
theorem runs_of_wpS {p : Program} {k : Nat} (hk : XInfixAt p k)
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {m : DataMem} (hm : M m) (h : wpS p Q E s M) {post : MachineState → Prop}
    (hQ : ∀ s', Q s' → Runs (Host.addrOf (k + p.length)) s' post)
    (hE : ∀ a s', E a s' → Runs a s' post) :
    Runs (Host.addrOf k) { s with dmem := m } post :=
  eventually_trans _ _ _ _ (h m hm k hk) fun st hst => by
    rcases hst with ⟨hpc, hq⟩ | he
    · have := hQ _ hq; rw [← hpc] at this; exact this
    · exact hE _ _ he

/-- The continuation form of a region: exits continue as runs to `post`. -/
theorem runs_of_wpS_cont {p : Program} {k : Nat} (hk : XInfixAt p k)
    {s : MachineData} {M : DataMem → Prop} {m : DataMem} (hm : M m) {post : MachineState → Prop}
    (h : wpS p (fun s' => Runs (Host.addrOf (k + p.length)) s' post) (fun a s' => Runs a s' post) s M) :
    Runs (Host.addrOf k) { s with dmem := m } post :=
  runs_of_wpS hk hm h (fun _ h => h) (fun _ _ h => h)

/-- The target of a region between cuts: the end, or a cut whose measure is below `n`. -/
def CutPost {ι : Type} (addr : ι → Int64) (P : ι → MachineData → Prop) (μ : ι → MachineData → Nat)
    (post : MachineState → Prop) (n : Nat) (st : MachineState) : Prop :=
  post st ∨ ∃ j, st.pc = addr j ∧ P j st.data ∧ μ j st.data < n

theorem runs_of_cuts {ι : Type} (addr : ι → Int64) (P : ι → MachineData → Prop)
    (μ : ι → MachineData → Nat) {post : MachineState → Prop}
    (h : ∀ i s, P i s → Runs (addr i) s (CutPost addr P μ post (μ i s))) :
    ∀ i s, P i s → Runs (addr i) s post := by
  suffices H : ∀ n i s, μ i s = n → P i s → Runs (addr i) s post from
    fun i s hp => H _ i s rfl hp
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i s hμ hp
    refine eventually_trans _ _ _ _ (h i s hp) ?_
    rintro ⟨s', pc⟩ (hpost | ⟨j, hpc, hpj, hlt⟩)
    · exact Eventually.done _ hpost
    · simp only at hpc hpj hlt
      subst hpc
      exact ih _ (hμ ▸ hlt) j s' rfl hpj

/-! ## Labels -/

omit [XHost] in
theorem findIdx_label_of_nodup {p : Program} (hnd : (Kraken.Program.labels p).Nodup) {i : Nat}
    {l : String} (hi : p[i]? = some (.label l)) :
    p.findIdx? (·.isLabel l) = some i := by
  have hlt : i < p.length := by
    rcases Nat.lt_or_ge i p.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hi; cases hi
  have hpi : p[i] = .label l := by
    rw [List.getElem?_eq_getElem hlt] at hi; exact Option.some.inj hi
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hlt, by simp [hpi, Kraken.Directive.isLabel], fun j hj => ?_⟩
  intro hjl
  have hpj : p[j] = .label l := by
    have := (Kraken.Directive.isLabel_iff).mp hjl; exact this
  unfold Kraken.Program.labels at hnd
  have hpair := List.pairwise_filterMap.mp (List.nodup_iff_pairwise_ne.mp hnd)
  have := (List.pairwise_iff_getElem.mp hpair) j i (by omega) hlt hj
  rw [hpj, hpi] at this
  exact this l (by simp) l (by simp) rfl

/-- A label at position `j` of a fragment at index `k` of the host is the address of index `k + j`. -/
theorem label_addr {p : Program} {k j : Nat} (hk : XInfixAt p k) {l : String}
    (hj : p[j]? = some (.label l)) : Kraken.Labels.label! l = Host.addrOf (k + j) := by
  have hlt : j < p.length := by
    rcases Nat.lt_or_ge j p.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  have hh : Host.prog[k + j]? = some (.label l) := by
    rw [(List.isInfixAt_iff_getElem?.mp hk.1) j hlt, ← List.getElem?_eq_getElem hlt, hj]
  have hf := findIdx_label_of_nodup Host.layout.unique_labels hh
  exact Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf hf)

/-- A fragment of a fragment: `b` inside `p` at offset `j` sits at `k + j` of the host. -/
theorem infix_append_left {a b : Program} {k : Nat} (h : XInfixAt (a ++ b) k) :
    XInfixAt a k := XInfixAt.append_left h

theorem infix_append_right {a b : Program} {k : Nat} (h : XInfixAt (a ++ b) k) :
    XInfixAt b (k + a.length) := XInfixAt.append_right h

end X86WP
