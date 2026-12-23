import X86WP.Heap.Lend
import ConLecheX86.Isa.RoImage
import ConLecheX86.Compose.QuadBytes
import ConLecheX86.Hand.Own.PinConst

open Kraken.X64

namespace ConLecheX86.Hand.Own.PinCarve

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open ConLecheX86.Compose.Value (quadBytes quadBytes_length dirImage_quad)
open ConLecheX86.Hand.Own.Weak (pnA)
open ConLecheX86.Hand.Own.PinConst (pnLen pnLenA)

/-- A read-only part `D` of an assertion `P` may be taken without spending `P`. -/
theorem keep_of_split {D P X : SepProp} (hD : ROPlain D) (h : P = D ∗ X) : P ⊢ D ∗ P := by
  rw [h, ← sepConj_assoc]
  exact sepConj_mono_left (Lend.dup hD)

/-- **The first `n` bytes of a run of the `.rodata` are in the text's image set.** -/
theorem run_imageSet [Host] {code ro : Program} {k0 k1 : Nat} (hro : Code ro k1)
    (hdata : ∀ d ∈ ro, isInstrDir d = false) {pre run post : Program} (hsplit : ro = pre ++ run ++ post) {n : Nat}
    (hn : n ≤ (runBytes (fun i => Host.addrOf (k1 + i)) run pre.length).length) :
    ∀ m, m < n → ConLecheX86.Check.V2.ImageSet code ro k0 k1
      (((Host.addrOf (k1 + pre.length)).toBitVec.toNat + m) % 2 ^ 64) := by
  intro m hm
  have hb := backToBack_ro hro hdata pre.length hsplit rfl
  obtain ⟨i, d, hi, i', hi', he⟩ := runBytes_cover _ run pre.length hb m (by omega)
  have hro' : ro[pre.length + i]? = some d := by
    rw [hsplit, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        rcases Nat.lt_or_ge i run.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hi), hi]
  exact Or.inr ⟨pre.length + i, d, hro', i', hi', he⟩

/-- A `.quad` directive of a literal word. -/
def quadDir (w : Int64) : Directive := .word 8 (.int64 w)

/-- **The pin block's directives**: the label `pn_data__len`, the word `pnLen`, the label `pn_data__bytes`, then
the words `ws`. -/
def blockDirs (ws : List Int64) : Program :=
  .label "pn_data__len" :: quadDir (Int64.ofNat pnLen) :: .label "pn_data__bytes" :: ws.map quadDir

/-- The bytes of the pin block's words. -/
def wordBytes (ws : List Int64) : List (BitVec 8) := ws.flatMap quadBytes

theorem wordBytes_length (ws : List Int64) : (wordBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordBytes, List.flatMap_cons, List.length_append, quadBytes_length, List.length_cons] at ih ⊢
    rw [ih]; omega

/-- A run of `.quad` literals has the bytes of its words, at every addressing function. -/
theorem runBytes_quads [Kraken.Labels] (addr : Nat → Int64) :
    ∀ (ws : List Int64) (j : Nat), runBytes addr (ws.map quadDir) j = wordBytes ws
  | [], _ => rfl
  | w :: ws, j => by
    rw [List.map_cons, runBytes_cons, quadDir, dirImage_quad, runBytes_quads addr ws (j + 1)]
    rfl

/-- The block's bytes, back to back: the length word's eight, then the words'. -/
theorem runBytes_block [Kraken.Labels] (addr : Nat → Int64) (ws : List Int64) (j : Nat) :
    runBytes addr (blockDirs ws) j = quadBytes (Int64.ofNat pnLen) ++ wordBytes ws := by
  rw [blockDirs, runBytes_cons, runBytes_cons, runBytes_cons, quadDir, dirImage_quad,
    runBytes_quads addr ws (j + 1 + 1 + 1)]
  rfl

/-- The length word's eight bytes are the 64-bit cell `pnLen`. -/
theorem quadBytes_pnLen : quadBytes (Int64.ofNat pnLen) = unpack64 (BitVec.ofNat 64 pnLen) := by
  decide +kernel

section Host

variable [Host] {code ro : Program} {k0 k1 : Nat} {pre post : Program} {ws : List Int64}

/-- The label `pn_data__len` is the address of the block's first directive. -/
theorem lenA_eq (hro : Code ro k1) (hsplit : ro = pre ++ blockDirs ws ++ post) :
    Kraken.Labels.label! "pn_data__len" = Host.addrOf (k1 + pre.length) :=
  label_ro hro (rest := (blockDirs ws).tail ++ post) (by rw [hsplit, List.append_assoc]; rfl)

/-- The label `pn_data__bytes` is the address of the block's third directive. -/
theorem bytesA_eq (hro : Code ro k1) (hsplit : ro = pre ++ blockDirs ws ++ post) :
    Kraken.Labels.label! "pn_data__bytes" = Host.addrOf (k1 + (pre.length + 2)) := by
  have h := label_ro hro (pre := pre ++ [.label "pn_data__len", quadDir (Int64.ofNat pnLen)])
    (rest := ws.map quadDir ++ post) (l := "pn_data__bytes") (by
      rw [hsplit, blockDirs]; simp)
  rw [h, List.length_append]
  rfl

/-- The address of the pin bytes is eight bytes after the length word's. -/
theorem pnA_eq (hro : Code ro k1) (hdata : ∀ d ∈ ro, isInstrDir d = false)
    (hsplit : ro = pre ++ blockDirs ws ++ post) : pnA = pnLenA + 8#64 := by
  have hb := backToBack_ro hro hdata pre.length hsplit rfl
  have h1 : Host.addrOf (k1 + (pre.length + 1)) = Host.addrOf (k1 + pre.length) +
      Int64.ofNat (dirImage (.label "pn_data__len") (Host.addrOf (k1 + pre.length))).length := hb 0 _ rfl
  have h2 : Host.addrOf (k1 + (pre.length + 1 + 1)) = Host.addrOf (k1 + (pre.length + 1)) +
      Int64.ofNat (dirImage (quadDir (Int64.ofNat pnLen)) (Host.addrOf (k1 + (pre.length + 1)))).length :=
    hb 1 _ rfl
  have e0 : (dirImage (.label "pn_data__len") (Host.addrOf (k1 + pre.length))).length = 0 := rfl
  rw [quadDir, dirImage_quad, quadBytes_length] at h2
  rw [e0] at h1
  show (Kraken.Labels.label! "pn_data__bytes").toBitVec = (Kraken.Labels.label! "pn_data__len").toBitVec + 8#64
  rw [bytesA_eq hro hsplit, lenA_eq hro hsplit, show pre.length + 2 = pre.length + 1 + 1 by omega, h2, h1]
  rw [Int64.toBitVec_add, Int64.toBitVec_add, Int64.toBitVec_ofNat', Int64.toBitVec_ofNat']
  simp

/-- **The text's image with the pin block taken out**: the length word at `pnLenA`, the words' bytes at `pnA`, and
the rest of the image as the frame. -/
theorem image_eq (hro : Code ro k1) (hdata : ∀ d ∈ ro, isInstrDir d = false)
    (hsplit : ro = pre ++ blockDirs ws ++ post) :
    ∃ X, textImage code ro k0 k1 = ((pnLenA ↦₆₄ᵣ BitVec.ofNat 64 pnLen) ∗ (pnA ↦ᵣ wordBytes ws)) ∗ X := by
  have h := textImage_split (code := code) (k0 := k0) hro hdata hsplit
  rw [runBytes_block, pointsToBytesRO_append, quadBytes_length, quadBytes_pnLen,
    ← pointsTo64RO_eq_pointsToBytesRO, ← lenA_eq hro hsplit] at h
  rw [show (Kraken.Labels.label! "pn_data__len").toBitVec + BitVec.ofNat 64 8 = pnA from
    (pnA_eq hro hdata hsplit).symm] at h
  exact ⟨_, h⟩

/-- The words' bytes, the first `n` of them and the rest. -/
theorem image_eq_take (hro : Code ro k1) (hdata : ∀ d ∈ ro, isInstrDir d = false)
    (hsplit : ro = pre ++ blockDirs ws ++ post) (n : Nat) (hn : n ≤ (wordBytes ws).length) :
    ∃ X, textImage code ro k0 k1 =
      ((pnLenA ↦₆₄ᵣ BitVec.ofNat 64 pnLen) ∗ (pnA ↦ᵣ (wordBytes ws).take n)) ∗ X := by
  obtain ⟨X, hX⟩ := image_eq (code := code) (k0 := k0) hro hdata hsplit
  refine ⟨((pnA + BitVec.ofNat 64 n) ↦ᵣ (wordBytes ws).drop n) ∗ X, ?_⟩
  rw [hX]
  conv => lhs; rw [← List.take_append_drop n (wordBytes ws), pointsToBytesRO_append,
    List.length_take_of_le hn]
  ac_rfl

/-- **The length word, taken without spending the image.** -/
theorem len_keep (hro : Code ro k1) (hdata : ∀ d ∈ ro, isInstrDir d = false)
    (hsplit : ro = pre ++ blockDirs ws ++ post) :
    textImage code ro k0 k1 ⊢ (pnLenA ↦₆₄ᵣ BitVec.ofNat 64 pnLen) ∗ textImage code ro k0 k1 := by
  obtain ⟨X, hX⟩ := image_eq (code := code) (k0 := k0) hro hdata hsplit
  exact keep_of_split (ROPlain.pointsTo64RO _ _) (X := (pnA ↦ᵣ wordBytes ws) ∗ X) (by rw [hX, sepConj_assoc])

/-- **The first `n` bytes of the words, taken without spending the image.** -/
theorem pins_keep (hro : Code ro k1) (hdata : ∀ d ∈ ro, isInstrDir d = false)
    (hsplit : ro = pre ++ blockDirs ws ++ post) (n : Nat) (hn : n ≤ (wordBytes ws).length) :
    textImage code ro k0 k1 ⊢ (pnA ↦ᵣ (wordBytes ws).take n) ∗ textImage code ro k0 k1 := by
  obtain ⟨X, hX⟩ := image_eq_take (code := code) (k0 := k0) hro hdata hsplit n hn
  exact keep_of_split (ROPlain.pointsToBytesRO _ _) (X := (pnLenA ↦₆₄ᵣ BitVec.ofNat 64 pnLen) ∗ X)
    (by rw [hX, sepConj_assoc, sepConj_left_comm])

omit [Host] in
/-- The block as a run of `ro` after its first three directives: the words alone. -/
theorem split_words (hsplit : ro = pre ++ blockDirs ws ++ post) :
    ro = (pre ++ [.label "pn_data__len", quadDir (Int64.ofNat pnLen), .label "pn_data__bytes"]) ++
      ws.map quadDir ++ post := by
  rw [hsplit, blockDirs]; simp

omit [Host] in
/-- The block as a run of `ro` after its first directive: the length word alone. -/
theorem split_len (hsplit : ro = pre ++ blockDirs ws ++ post) :
    ro = (pre ++ [.label "pn_data__len"]) ++ [quadDir (Int64.ofNat pnLen)] ++
      (.label "pn_data__bytes" :: ws.map quadDir ++ post) := by
  rw [hsplit, blockDirs]; simp

/-- **The length word's eight bytes are in the text's image set.** -/
theorem len_imageSet (hro : Code ro k1) (hdata : ∀ d ∈ ro, isInstrDir d = false)
    (hsplit : ro = pre ++ blockDirs ws ++ post) :
    ∀ m, m < 8 → ConLecheX86.Check.V2.ImageSet code ro k0 k1 ((pnLenA.toNat + m) % 2 ^ 64) := by
  intro m hm
  have h := run_imageSet (code := code) (k0 := k0) hro hdata
    (split_len hsplit) (n := 8) (by
      rw [runBytes_cons, quadDir, dirImage_quad, runBytes_nil, List.append_nil, quadBytes_length]
      exact Nat.le_refl 8) m hm
  have hA : pnLenA = (Host.addrOf (k1 + (pre ++ [Kraken.Directive.label "pn_data__len"]).length)).toBitVec := by
    have hb := backToBack_ro hro hdata pre.length hsplit rfl
    have h1 : Host.addrOf (k1 + (pre.length + 0 + 1)) = Host.addrOf (k1 + (pre.length + 0)) +
        Int64.ofNat (dirImage (.label "pn_data__len") (Host.addrOf (k1 + (pre.length + 0)))).length :=
      hb 0 _ rfl
    have hl : (pre ++ [Kraken.Directive.label "pn_data__len"]).length = pre.length + 0 + 1 := by simp
    show (Kraken.Labels.label! "pn_data__len").toBitVec = _
    rw [lenA_eq hro hsplit, hl, h1]
    simp [dirImage]
  rw [hA]; exact h

/-- **The first `n` bytes of the words are in the text's image set.** -/
theorem pins_imageSet (hro : Code ro k1) (hdata : ∀ d ∈ ro, isInstrDir d = false)
    (hsplit : ro = pre ++ blockDirs ws ++ post) (n : Nat) (hn : n ≤ (wordBytes ws).length) :
    ∀ m, m < n → ConLecheX86.Check.V2.ImageSet code ro k0 k1 ((pnA.toNat + m) % 2 ^ 64) := by
  intro m hm
  have h := run_imageSet (code := code) (k0 := k0) hro hdata
    (split_words hsplit) (n := n) (by rw [runBytes_quads]; exact hn) m hm
  have hA : pnA = (Host.addrOf (k1 + (pre ++ [Kraken.Directive.label "pn_data__len", quadDir (Int64.ofNat pnLen),
      Kraken.Directive.label "pn_data__bytes"]).length)).toBitVec := by
    have hb := backToBack_ro hro hdata pre.length hsplit rfl
    have h3 : Host.addrOf (k1 + (pre.length + 2 + 1)) = Host.addrOf (k1 + (pre.length + 2)) +
        Int64.ofNat (dirImage (.label "pn_data__bytes") (Host.addrOf (k1 + (pre.length + 2)))).length :=
      hb 2 _ rfl
    have hl : (pre ++ [Kraken.Directive.label "pn_data__len", quadDir (Int64.ofNat pnLen),
        Kraken.Directive.label "pn_data__bytes"]).length = pre.length + 2 + 1 := by simp
    show (Kraken.Labels.label! "pn_data__bytes").toBitVec = _
    rw [bytesA_eq hro hsplit, hl, h3]
    simp [dirImage]
  rw [hA]; exact h

/-- **The length word is readable at a call's host** (the image set is in the read set). -/
theorem len_rdOK (hro : Code ro k1) (hdata : ∀ d ∈ ro, isInstrDir d = false)
    (hsplit : ro = pre ++ blockDirs ws ++ post) {a : CallArgs} {t : MachineData} :
    @RdOK (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) pnLenA 8 := fun j hj =>
  Or.inr (Or.inr (Or.inr (len_imageSet hro hdata hsplit j hj)))

end Host

end ConLecheX86.Hand.Own.PinCarve
