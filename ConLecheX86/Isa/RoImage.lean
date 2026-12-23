import X86WP.Heap.Extra
import X86WP.Compose
import ConLecheX86.Isa.LinkV2

open Kraken.X64

namespace ConLecheX86.Engine.RoImage

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check

/-- The bytes of the data directives `ds`, the `i`-th of them at `addr (j + i)`, one after the other. -/
def runBytes [Kraken.Labels] (addr : Nat → Int64) : List Directive → Nat → List (BitVec 8)
  | [], _ => []
  | d :: ds, j => dirImage d (addr j) ++ runBytes addr ds (j + 1)

theorem runBytes_nil [Kraken.Labels] (addr : Nat → Int64) (j : Nat) : runBytes addr [] j = [] := rfl

theorem runBytes_cons [Kraken.Labels] (addr : Nat → Int64) (d : Directive) (ds : List Directive) (j : Nat) :
    runBytes addr (d :: ds) j = dirImage d (addr j) ++ runBytes addr ds (j + 1) := rfl

theorem imageFrom_nil [Kraken.Labels] (addr : Nat → Int64) (j : Nat) : imageFrom addr [] j = emp := rfl

theorem imageFrom_cons [Kraken.Labels] (addr : Nat → Int64) (d : Directive) (ds : List Directive) (j : Nat) :
    imageFrom addr (d :: ds) j =
      ((addr j).toBitVec ↦ᵣ dirImage d (addr j)) ∗ imageFrom addr ds (j + 1) := rfl

theorem textImage_eq [Host] (code ro : Program) (k0 k1 : Nat) :
    textImage code ro k0 k1 =
      imageFrom (fun i => Host.addrOf (k0 + i)) code 0 ∗ imageFrom (fun i => Host.addrOf (k1 + i)) ro 0 := rfl

/-- The directives `ds`, the `i`-th at `addr (j + i)`, sit back to back: each one's image ends where the next
begins. -/
def BackToBack [Kraken.Labels] (addr : Nat → Int64) (ds : List Directive) (j : Nat) : Prop :=
  ∀ i d, ds[i]? = some d → addr (j + i + 1) = addr (j + i) + Int64.ofNat (dirImage d (addr (j + i))).length

theorem BackToBack.tail [Kraken.Labels] {addr : Nat → Int64} {d : Directive} {ds : List Directive} {j : Nat}
    (h : BackToBack addr (d :: ds) j) : BackToBack addr ds (j + 1) := by
  intro i d' hi
  have := h (i + 1) d' (by simpa using hi)
  rw [show j + 1 + i = j + (i + 1) by omega]
  simpa [Nat.add_assoc] using this

theorem BackToBack.head [Kraken.Labels] {addr : Nat → Int64} {d : Directive} {ds : List Directive} {j : Nat}
    (h : BackToBack addr (d :: ds) j) :
    (addr (j + 1)).toBitVec = (addr j).toBitVec + BitVec.ofNat 64 (dirImage d (addr j)).length := by
  have := h 0 d rfl
  simp only [Nat.add_zero] at this
  rw [this, Int64.toBitVec_add, Int64.toBitVec_ofNat']

/-- The image of `xs ++ ys` is the image of `xs` and the image of `ys` after it. -/
theorem imageFrom_append [Kraken.Labels] (addr : Nat → Int64) :
    ∀ (xs ys : List Directive) (j : Nat),
      imageFrom addr (xs ++ ys) j = imageFrom addr xs j ∗ imageFrom addr ys (j + xs.length)
  | [], ys, j => by rw [List.nil_append, imageFrom_nil, emp_sepConj, List.length_nil, Nat.add_zero]
  | x :: xs, ys, j => by
    rw [List.cons_append, imageFrom_cons, imageFrom_cons, imageFrom_append addr xs ys (j + 1), sepConj_assoc,
      List.length_cons, show j + 1 + xs.length = j + (xs.length + 1) by omega]

/-- Directives that sit back to back have one byte list as their image. -/
theorem imageFrom_run [Kraken.Labels] (addr : Nat → Int64) :
    ∀ (run : List Directive) (j : Nat), BackToBack addr run j →
      imageFrom addr run j = ((addr j).toBitVec ↦ᵣ runBytes addr run j)
  | [], j, _ => by rw [imageFrom_nil, runBytes_nil, pointsToBytesRO_nil]
  | d :: ds, j, h => by
    rw [imageFrom_cons, runBytes_cons, pointsToBytesRO_append, imageFrom_run addr ds (j + 1) h.tail, h.head]

/-- **The image of `pre ++ run ++ post` with `run` as one byte list**, framed by the images of `pre` and `post`,
when the directives of `run` sit back to back. -/
theorem imageFrom_split [Kraken.Labels] (addr : Nat → Int64) (pre run post : List Directive) (j : Nat)
    (hrun : BackToBack addr run (j + pre.length)) :
    imageFrom addr (pre ++ run ++ post) j =
      ((addr (j + pre.length)).toBitVec ↦ᵣ runBytes addr run (j + pre.length)) ∗
        (imageFrom addr pre j ∗ imageFrom addr post (j + pre.length + run.length)) := by
  rw [imageFrom_append, imageFrom_append, imageFrom_run addr run _ hrun, List.length_append, ← Nat.add_assoc,
    sepConj_assoc, sepConj_left_comm]

/-- The `i`-th directive of a fragment placed at `k` is the host's directive at `k + i`. -/
theorem prog_getElem?_of_code [Host] {p : Program} {k i : Nat} {d : Directive} (hc : Code p k)
    (hi : p[i]? = some d) : Host.prog[k + i]? = some d := by
  have hlt : i < p.length := by
    rcases Nat.lt_or_ge i p.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hi
  rw [(List.isInfixAt_iff_getElem?.mp hc) i hlt, ← List.getElem?_eq_getElem hlt, hi]

/-- A data directive takes in the layout the number of bytes of its image. -/
theorem layout_size_data [Host] {k : Nat} {d : Directive} (hp : Host.prog[k]? = some d)
    (hd : isInstrDir d = false) (a : Int64) : Host.layout.size k = (dirImage d a).length := by
  cases d with
  | instr i => simp [isInstrDir] at hd
  | label l => simp [Kraken.Layout.size, hp, dirImage]
  | byteArray arr =>
    simp only [Kraken.Layout.size, hp]
    simp only [dirImage, List.length_map, Array.length_toList]
    rfl
  | word n e => simp [Kraken.Layout.size, hp, dirImage, Int.toBytes_length]
  | align _ _ => simp [isInstrDir] at hd
  | nop _ => simp [isInstrDir] at hd
  | nops _ => simp [isInstrDir] at hd

/-- **The directives of the `.rodata` sit back to back** in the host's layout (it holds no instruction). -/
theorem backToBack_ro [Host] {ro : Program} {k1 : Nat} (hro : Code ro k1)
    (hdata : ∀ d ∈ ro, isInstrDir d = false) (j : Nat) {run : Program} {pre post : Program}
    (hsplit : ro = pre ++ run ++ post) (hj : j = pre.length) :
    BackToBack (fun i => Host.addrOf (k1 + i)) run j := by
  intro i d hi
  subst hj
  have hro' : ro[pre.length + i]? = some d := by
    rw [hsplit, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        rcases Nat.lt_or_ge i run.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hi), hi]
  have hp := prog_getElem?_of_code hro hro'
  have hmem : d ∈ ro := List.mem_of_getElem? hro'
  have hex : Host.exe.program[k1 + (pre.length + i)]? =
      some { directive := d, size := Host.layout.size (k1 + (pre.length + i)) } := by
    unfold Host.exe
    rw [Kraken.Layout.apply_getElem?, hp]; rfl
  have hsucc : Host.addrOf (k1 + (pre.length + i) + 1) =
      Host.addrOf (k1 + (pre.length + i)) + Int64.ofNat (Host.layout.size (k1 + (pre.length + i))) := by
    unfold Host.addrOf
    exact Kraken.Executable.addrOf_succ Host.exe hex
  show Host.addrOf (k1 + (pre.length + i + 1)) = Host.addrOf (k1 + (pre.length + i)) + _
  rw [← Nat.add_assoc k1 (pre.length + i) 1, hsucc,
    layout_size_data hp (hdata d hmem) (Host.addrOf (k1 + (pre.length + i)))]

/-- A label of the `.rodata` is the address of its index. -/
theorem label_ro [Host] {ro : Program} {k1 : Nat} (hro : Code ro k1) {pre rest : Program} {l : Kraken.Label}
    (hsplit : ro = pre ++ .label l :: rest) :
    Kraken.Labels.label! l = Host.addrOf (k1 + pre.length) := by
  have hro' : ro[pre.length]? = some (.label l) := by
    rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hp := prog_getElem?_of_code hro hro'
  have hf := X86WP.findIdx_label_of_nodup Host.layout.unique_labels hp
  exact Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf hf)

/-- The text's image with a run of the `.rodata` taken out as one byte list. -/
theorem textImage_split [Host] {code ro : Program} {k0 k1 : Nat} (hro : Code ro k1)
    (hdata : ∀ d ∈ ro, isInstrDir d = false) {pre run post : Program} (hsplit : ro = pre ++ run ++ post) :
    textImage code ro k0 k1 =
      ((Host.addrOf (k1 + pre.length)).toBitVec ↦ᵣ runBytes (fun i => Host.addrOf (k1 + i)) run pre.length) ∗
        (imageFrom (fun i => Host.addrOf (k0 + i)) code 0 ∗
          imageFrom (fun i => Host.addrOf (k1 + i)) pre 0 ∗
          imageFrom (fun i => Host.addrOf (k1 + i)) post (pre.length + run.length)) := by
  have hb := backToBack_ro hro hdata (0 + pre.length) hsplit (Nat.zero_add _)
  rw [textImage_eq, hsplit, imageFrom_split _ pre run post 0 hb, Nat.zero_add, sepConj_left_comm]

/-- The bytes of a run that sits back to back are each in the image of one of its directives. -/
theorem runBytes_cover [Kraken.Labels] (addr : Nat → Int64) :
    ∀ (run : List Directive) (j : Nat), BackToBack addr run j →
      ∀ m, m < (runBytes addr run j).length → ∃ i d, run[i]? = some d ∧
        ∃ i', i' < (dirImage d (addr (j + i))).length ∧
          ((addr j).toBitVec.toNat + m) % 2 ^ 64 = ((addr (j + i)).toBitVec.toNat + i') % 2 ^ 64
  | [], _, _, m, hm => by simp [runBytes_nil] at hm
  | d :: ds, j, h, m, hm => by
    rw [runBytes_cons, List.length_append] at hm
    by_cases h0 : m < (dirImage d (addr j)).length
    · exact ⟨0, d, rfl, m, by simpa using h0, by simp⟩
    · obtain ⟨i, d', hi, i', hi', he⟩ :=
        runBytes_cover addr ds (j + 1) h.tail (m - (dirImage d (addr j)).length) (by omega)
      refine ⟨i + 1, d', by simpa using hi, i', ?_, ?_⟩
      · rw [show j + (i + 1) = j + 1 + i by omega]; exact hi'
      · rw [show j + (i + 1) = j + 1 + i by omega, ← he, h.head, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_add_mod]
        omega

/-- The first `n` bytes of a run of the `.rodata` are readable. -/
theorem rdOK_run [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData} (hro : Code ro k1)
    (hdata : ∀ d ∈ ro, isInstrDir d = false) {pre run post : Program} (hsplit : ro = pre ++ run ++ post) {n : Nat}
    (hn : n ≤ (runBytes (fun i => Host.addrOf (k1 + i)) run pre.length).length) :
    @RdOK (xhostOf code ro k0 k1 a t) (Host.addrOf (k1 + pre.length)).toBitVec n := by
  intro m hm
  have hb := backToBack_ro hro hdata pre.length hsplit rfl
  obtain ⟨i, d, hi, i', hi', he⟩ := runBytes_cover _ run pre.length hb m (by omega)
  have hro' : ro[pre.length + i]? = some d := by
    rw [hsplit, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        rcases Nat.lt_or_ge i run.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hi), hi]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pre.length + i, d, hro', i', hi', he⟩)))

end ConLecheX86.Engine.RoImage
