import ConLecheX86.Hand.Kept.FlushKeep
import ConLecheX86.Hand.Lp.Walk
import ConLecheX86.Hand.Lp.Used2Keep
import ConLecheX86.Hand.Lp.Used2Grow
import ConLecheX86.M3k.Model
import ConLecheX86.M4a.Env
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.Cap16.ZeroSide.Defs
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.Kept.MemoTable (FlushKeep)
open ConLecheX86.Hand.Lp

namespace ConLecheX86.Hand.Kept.FrLpu

/-! ## 1. Places and sizes -/

/-- The dictionary's byte offset from `S` (R0 `W_LPUD`). -/
def dictOff : Nat := 276824064

/-- The dictionary's 32-bit words (names at indices `0 .. 62`; the 64th is never written). -/
def dictWords : Nat := 64

/-- The count word's byte offset from `S` (R0 `W_LPUD + LPUD_N`). -/
def cntOff : Nat := 276824320

/-- The table's byte offset from `S` (R0 `W_LPU`; 2^20 slots). The stack-room form: `1073741824`. -/
def tblOff : Nat := 281018368

/-- The table's 64-bit words, two per slot (R0 `C_LPU_BYTES / 8`; 2^20 slots). The stack-room form: `8388608`. -/
def tblWords : Nat := 2097152

/-- The second dictionary's byte offset from `S` (R0 `W_LPUD + LPUD2`). -/
def dict2Off : Nat := 276824576

/-- The second dictionary's 32-bit words (names at indices `0 .. 62`). -/
def dict2Words : Nat := 64

/-- The second count word's byte offset from `S` (R0 `W_LPUD + LPUD2_N`). -/
def cnt2Off : Nat := 276824832

/-- The side table's byte offset from `S` (R0 `W_LPU2`; 2^17 slots of four words). -/
def tbl2Off : Nat := 297795584

/-- The side table's 64-bit words (R0 `C_LPU2_BYTES / 8`). -/
def tbl2Words : Nat := 524288

/-- The free range's window the tenant lies in: `3 * 2^20` words from `S + dictOff` (264 MiB to 288 MiB). -/
def winWords : Nat := 3 * 2 ^ 20

/-- The names a dictionary holds (R0 `LPU_NAMES`, `LPU2_NAMES`). -/
def maxNames : Nat := 63

/-! ## 2. The image, its cells, its decoding -/

structure Img where
  /-- the dictionary's words at `S + dictOff` -/
  dw : List (BitVec 32)
  /-- the count word at `S + cntOff` (the count is its low 32 bits) -/
  cw : BitVec 64
  /-- the table's words at `S + tblOff` -/
  ws : List (BitVec 64)
  /-- the second dictionary's words at `S + dict2Off` -/
  dw2 : List (BitVec 32)
  /-- the second count word at `S + cnt2Off` (the count is its low 32 bits) -/
  cw2 : BitVec 64
  /-- the side table's words at `S + tbl2Off` -/
  ws2 : List (BitVec 64)
  deriving Inhabited

/-- The first tier's cells: the dictionary, the count word, the table. -/
def cells1 (S : BitVec 64) (f : Img) : SepProp :=
  ((S + BitVec.ofNat 64 dictOff) ↦₃₂* f.dw) ∗ ((S + BitVec.ofNat 64 cntOff) ↦₆₄ f.cw) ∗
    ((S + BitVec.ofNat 64 tblOff) ↦₆₄* f.ws)

/-- The second tier's cells: the second dictionary, its count word, the side table. -/
def cells2 (S : BitVec 64) (f : Img) : SepProp :=
  ((S + BitVec.ofNat 64 dict2Off) ↦₃₂* f.dw2) ∗ ((S + BitVec.ofNat 64 cnt2Off) ↦₆₄ f.cw2) ∗
    ((S + BitVec.ofNat 64 tbl2Off) ↦₆₄* f.ws2)

/-- The tenant's cells: both tiers. -/
def cells (S : BitVec 64) (f : Img) : SepProp := cells1 S f ∗ cells2 S f

theorem words32_noro (a : BitVec 64) (vs : List (BitVec 32)) : (a ↦₃₂* vs).NoRO := by
  induction vs generalizing a with
  | nil => exact NoRO.emp
  | cons v vs ih => exact NoRO.sepConj (NoRO.pointsTo32 a v) (ih (a + 4#64))

theorem cells1_noro (S : BitVec 64) (f : Img) : (cells1 S f).NoRO :=
  NoRO.sepConj (words32_noro _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _))

theorem cells2_noro (S : BitVec 64) (f : Img) : (cells2 S f).NoRO :=
  NoRO.sepConj (words32_noro _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _))

theorem cells_noro (S : BitVec 64) (f : Img) : (cells S f).NoRO :=
  NoRO.sepConj (cells1_noro S f) (cells2_noro S f)

/-- The dictionary's count: the low 32 bits of the count word (the code's `movl LPUD_N(%rbx)`). -/
def count (f : Img) : Nat := f.cw.toNat % 2 ^ 32

/-- The dictionary: the names at the indices below the count. -/
def dict (f : Img) : List Handle := (List.range (count f)).map fun j => (f.dw.getD j 0#32).toNat

theorem dict_length (f : Img) : (dict f).length = count f := by simp [dict]

theorem dict_getElem (f : Img) {j : Nat} (hj : j < (dict f).length) :
    (dict f)[j] = (f.dw.getD j 0#32).toNat := by simp [dict]

/-- The dictionary words hold the dictionary (`ConLecheX86.Hand.Lp.DictOK`). -/
theorem dictOK (f : Img) (hl : f.dw.length = dictWords) : DictOK (dict f) f.dw :=
  ⟨hl, fun _ hj => (dict_getElem f hj).symm⟩

/-- A count word's count: its low 32 bits. -/
def count2W (cw2 : BitVec 64) : Nat := cw2.toNat % 2 ^ 32

/-- The dictionary that the words `dw2` and the count word `cw2` hold. -/
def dict2W (dw2 : List (BitVec 32)) (cw2 : BitVec 64) : List Handle :=
  (List.range (count2W cw2)).map fun j => (dw2.getD j 0#32).toNat

/-- The second dictionary's count: the low 32 bits of the second count word. -/
def count2 (f : Img) : Nat := count2W f.cw2

/-- The second dictionary: the names at the indices below its count. -/
def dict2 (f : Img) : List Handle := dict2W f.dw2 f.cw2

theorem dict2_length (f : Img) : (dict2 f).length = count2 f := by simp [dict2, dict2W, count2]

theorem dict2_getElem (f : Img) {j : Nat} (hj : j < (dict2 f).length) :
    (dict2 f)[j] = (f.dw2.getD j 0#32).toNat := by simp [dict2, dict2W]

/-- The second dictionary's words hold it. -/
theorem dict2OK (f : Img) (hl : f.dw2.length = dict2Words) : DictOK (dict2 f) f.dw2 :=
  ⟨hl, fun _ hj => (dict2_getElem f hj).symm⟩

/-! ## 3. What a knot call keeps, the clause, the zero and entry images -/

/-- A knot call keeps the sizes (the places are constants). -/
def Same (a b : Img) : Prop :=
  a.dw.length = b.dw.length ∧ a.ws.length = b.ws.length ∧ a.dw2.length = b.dw2.length ∧
    a.ws2.length = b.ws2.length

/-- **The tenant's clause**: the sizes, short dictionaries, and (for a well-formed store) each table's invariant
with the store's own used names: the first table's over the first dictionary, the side table's over both. -/
def OK (_fe : EnvV) (σ : RState) (f : Img) : Prop :=
  f.dw.length = dictWords ∧ f.ws.length = tblWords ∧ count f ≤ maxNames ∧
    (σ.store.WF → LpInvU σ.store (usedN σ.store) (dict f) f.ws) ∧
  f.dw2.length = dict2Words ∧ f.ws2.length = tbl2Words ∧ count2W f.cw2 ≤ maxNames ∧
    (σ.store.WF → LpInv2 σ.store (usedN σ.store) (dict f) (dict2W f.dw2 f.cw2) f.ws2)

theorem OK.dwLen {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : f.dw.length = dictWords := h.1
theorem OK.wsLen {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : f.ws.length = tblWords := h.2.1
theorem OK.cnt {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : count f ≤ maxNames := h.2.2.1
theorem OK.inv {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) (hwf : σ.store.WF) :
    LpInvU σ.store (usedN σ.store) (dict f) f.ws := h.2.2.2.1 hwf
theorem OK.dw2Len {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : f.dw2.length = dict2Words := h.2.2.2.2.1
theorem OK.ws2Len {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : f.ws2.length = tbl2Words :=
  h.2.2.2.2.2.1
theorem OK.cnt2 {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : count2 f ≤ maxNames := h.2.2.2.2.2.2.1
theorem OK.inv2 {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) (hwf : σ.store.WF) :
    LpInv2 σ.store (usedN σ.store) (dict f) (dict2 f) f.ws2 := h.2.2.2.2.2.2.2 hwf

/-- The flush's zero side: both count words 0, every word of both tables 0 (the dictionaries' words unchanged). -/
def zero (f : Img) : Img :=
  ⟨f.dw, 0#64, List.replicate f.ws.length 0#64, f.dw2, 0#64, List.replicate f.ws2.length 0#64⟩

/-- The entry's image: every word 0. -/
def entry : Img :=
  ⟨List.replicate dictWords 0#32, 0#64, List.replicate tblWords 0#64, List.replicate dict2Words 0#32, 0#64,
    List.replicate tbl2Words 0#64⟩

theorem count_zero (f : Img) : count (zero f) = 0 := rfl

theorem dict_zero (f : Img) : dict (zero f) = [] := by simp [dict, count_zero]

theorem dict2W_zero (dw2 : List (BitVec 32)) : dict2W dw2 0#64 = [] := rfl

theorem Same.refl (f : Img) : Same f f := ⟨rfl, rfl, rfl, rfl⟩

theorem Same.trans {a b c : Img} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem Same.zero (f : Img) : Same f (FrLpu.zero f) :=
  ⟨rfl, by simp [FrLpu.zero], rfl, by simp [FrLpu.zero]⟩

/-- The zero clause: sizes right, both counts 0, every word of both tables 0. -/
theorem OK.of_zero {fe : EnvV} {σ : RState} {f : Img} (hd : f.dw.length = dictWords)
    (hw : f.ws.length = tblWords) (hd2 : f.dw2.length = dict2Words) (hw2 : f.ws2.length = tbl2Words) :
    OK fe σ (FrLpu.zero f) := by
  refine ⟨hd, by simp [FrLpu.zero, hw], by rw [count_zero]; decide, fun _ => ?_,
    hd2, by simp [FrLpu.zero, hw2], by show count2W 0#64 ≤ maxNames; decide, fun _ => ?_⟩
  · rw [dict_zero]
    exact LpInvU.zero (by decide) List.nodup_nil _
  · show LpInv2 _ _ _ (dict2W f.dw2 0#64) _
    rw [dict2W_zero]
    exact LpInv2.zero (by decide) List.nodup_nil _

/-- The flush: the zero side empties the tenant, so the clause holds at any new state (nothing of `FlushKeep` is
read). -/
theorem OK.flush {fe fe' : EnvV} {σ σ' : RState} {f : Img} {P Z : Nat} (h : OK fe σ f)
    (_hk : FlushKeep σ.store σ'.store P Z) : OK fe' σ' (FrLpu.zero f) :=
  OK.of_zero h.dwLen h.wsLen h.dw2Len h.ws2Len

theorem OK.entry (fe : EnvV) (σ : RState) : OK fe σ FrLpu.entry := by
  have h : OK fe σ (FrLpu.zero FrLpu.entry) :=
    OK.of_zero (by simp [FrLpu.entry]) (by simp [FrLpu.entry]) (by simp [FrLpu.entry]) (by simp [FrLpu.entry])
  have e : FrLpu.zero FrLpu.entry = FrLpu.entry := by simp [FrLpu.zero, FrLpu.entry]
  rwa [e] at h

/-- A store step of the knot (growth of the well-formed store) keeps the clause (the name words are not read). -/
theorem OK.ext {fe : EnvV} {σ : RState} {st' : Store} {f : Img} (h : OK fe σ f) (hwf : σ.store.WF)
    (hx : Ext σ.store st') (_hd : st'.decl = σ.store.decl) : OK fe { σ with store := st' } f :=
  ⟨h.dwLen, h.wsLen, h.cnt, fun _ => LpInvU.extN (h.inv hwf) hwf hx,
    h.dw2Len, h.ws2Len, h.cnt2, fun _ => LpInv2.extN (h.inv2 hwf) hwf hx⟩

/-- A store whose name words were written is well formed when the written one is (`setDecl` touches `decl`
only; `setDecl_WF` read backwards). -/
theorem wf_of_setDecl {st : Store} {n : Handle} {d : Nat} (hwf : (st.setDecl n d).WF) : st.WF := by
  have hX := (ConLecheX86.Link.setDecl_ext st n d).2
  exact
    { top_pos := hwf.top_pos, top_le := hwf.top_le, cap_le := hwf.cap_le, span := hwf.span,
      apart := hwf.apart, decodes := fun g ent he => ConLecheX86.Link.decodes_ext hX (hwf.decodes g ent he),
      fits := hwf.fits,
      hdr := fun g ent he => (hwf.hdr g ent he).trans (ConLecheX86.Link.hdrOf_congr (fun _ _ => rfl)),
      index := hwf.index }

/-- An install of one constant (its name not declared before) keeps the clause: the store step writes one name
word (`setDecl`), which the clause does not read. -/
theorem OK.install {fe : EnvV} {σ : RState} {f : Img} {c : CInfoH} (h : OK fe σ f)
    (_hn : σ.store.declOf c.cv.name = 0) :
    OK { fe with base := (EnvT.pushConst σ.store fe.base c).2 }
      { σ with store := (EnvT.pushConst σ.store fe.base c).1 } f := by
  refine ⟨h.dwLen, h.wsLen, h.cnt, fun hwf' => ?_, h.dw2Len, h.ws2Len, h.cnt2, fun hwf' => ?_⟩
  · have hwf : σ.store.WF := wf_of_setDecl (n := c.cv.name) (d := fe.base.consts.size + 1) hwf'
    exact LpInvU.extN (h.inv hwf) hwf (ConLecheX86.Link.setDecl_ext σ.store c.cv.name _).1
  · have hwf : σ.store.WF := wf_of_setDecl (n := c.cv.name) (d := fe.base.consts.size + 1) hwf'
    exact LpInv2.extN (h.inv2 hwf) hwf (ConLecheX86.Link.setDecl_ext σ.store c.cv.name _).1

/-- A change of the overlay (the base unchanged) keeps the clause: the clause reads no env view. -/
theorem OK.view {fe fe' : EnvV} {σ : RState} {f : Img} (_hb : fe'.base = fe.base) (h : OK fe σ f) :
    OK fe' σ f := h

/-- An append of projection tables to the base keeps the clause (the clause reads no environment field). -/
theorem OK.tables {fe : EnvV} {σ : RState} {f : Img} (Q : List ProjTableH) (h : OK fe σ f) :
    OK { fe with base := { fe.base with tables := fe.base.tables ++ Q.toArray } } σ f := h

/-- A bump of the local generation keeps the clause (the clause reads only the store). -/
theorem OK.bumpLgen {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) :
    OK fe { σ with lgen := σ.lgen + 1 } f := h

/-- A retop keeps the clause. -/
theorem OK.retop {fe : EnvV} {σ : RState} {f : Img} (t c : Nat) (hwf : σ.store.WF) (h : OK fe σ f) :
    OK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } f := by
  have hag : ∀ x : Handle, σ.store.nodes[x]? ≠ none →
      (σ.store.restrict (fun g => decide (g < σ.store.top)) t c).nodes[x]? = σ.store.nodes[x]? := by
    intro x hx
    rw [ConLecheX86.Link.restrict_nodes]
    obtain ⟨ent, he⟩ := Option.ne_none_iff_exists'.mp hx
    simp only [decide_eq_true_eq, hwf.lt_top he, ite_true]
  exact ⟨h.dwLen, h.wsLen, h.cnt, fun _ => LpInvU.keepN (h.inv hwf) hwf hag,
    h.dw2Len, h.ws2Len, h.cnt2, fun _ => LpInv2.keepN (h.inv2 hwf) hwf hag⟩

/-- The clause says nothing of what is open now. -/
theorem OK.withCtx {fe : EnvV} {σ : RState} {f : Img} (hwf : σ.store.WF) (h : OK fe σ f) (G : List Handle) :
    OK fe { σ with store := σ.store.withCtx G } f :=
  ⟨h.dwLen, h.wsLen, h.cnt, fun _ => LpInvU.keepN (h.inv hwf) hwf fun _ _ => rfl,
    h.dw2Len, h.ws2Len, h.cnt2, fun _ => LpInv2.keepN (h.inv2 hwf) hwf fun _ _ => rfl⟩

/-! ## 4. The code's stores and reads -/

/-! ## 5. The entry: the tenant's cells out of the carved window -/

/-- Zero 64-bit words are zero 32-bit words, two per word. -/
theorem words64_zero_halves (a : BitVec 64) (n : Nat) :
    (a ↦₆₄* List.replicate n 0#64) = (a ↦₃₂* List.replicate (2 * n) 0#32) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have e3 : a + 4#64 + 4#64 = a + 8#64 := by rw [BitVec.add_assoc]; rfl
    rw [List.replicate_succ, pointsToWords64_cons, ih, pointsTo64_halves,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.replicate_succ, List.replicate_succ,
      pointsToWords32_cons, pointsToWords32_cons, ← sepConj_assoc, e3]
    rfl

def tagWords (S : BitVec 64) : SepProp :=
  ((S + 276828160#64) ↦₆₄* List.replicate 65536 0#64) ∗ ((S + 277352448#64) ↦₆₄* List.replicate 32768 0#64) ∗
    ((S + 278921216#64) ↦₆₄* List.replicate 262144 0#64)

def ctxWords (S : BitVec 64) : SepProp := (S + 277872640#64) ↦₆₄* List.replicate 131072 0#64

/-- The window's hole gives these words. -/
theorem hole_tags {S X : BitVec 64} (hX : X = S + 276824840#64) :
    (X ↦₆₄* List.replicate 524191 0#64) ⊢ (tagWords S ∗ ctxWords S) ∗ anyHeap := by
  subst hX
  have hsplit : List.replicate 524191 0#64 =
      List.replicate 415 0#64 ++ (List.replicate 65536 0#64 ++ (List.replicate 32768 0#64 ++
        (List.replicate 32256 0#64 ++ (List.replicate 131072 0#64 ++ List.replicate 262144 0#64)))) := by
    simp only [List.replicate_append_replicate]
  rw [hsplit, WordList.words_append, WordList.words_append, WordList.words_append, WordList.words_append, WordList.words_append]
  simp only [List.length_replicate]
  have b1 : S + 276824840#64 + BitVec.ofNat 64 (8 * 415) = S + 276828160#64 := by
    rw [BitVec.add_assoc]; rfl
  have b2 : S + 276828160#64 + BitVec.ofNat 64 (8 * 65536) = S + 277352448#64 := by
    rw [BitVec.add_assoc]; rfl
  have b3 : S + 277352448#64 + BitVec.ofNat 64 (8 * 32768) + BitVec.ofNat 64 (8 * 32256) = S + 277872640#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have b4 : S + 277872640#64 + BitVec.ofNat 64 (8 * 131072) = S + 278921216#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [b1, b2, b3, b4]
  unfold tagWords ctxWords
  refine entails_trans (sepConj_mono_left (entails_anyHeap _)) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))) ?_
  exact entails_trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_right (entails_anyHeap (anyHeap ∗ anyHeap)))

/-- **The entry's cells from the carved window**: the window's zero words give the tenant's zero image (the
dictionary's 64 words, the count word, the second dictionary's 64 words, its count word, the table, the side table),
the zero words of its hole (the tags, the numbered walk's table, the open context), and the rest of the window. -/
theorem cells_entry_ctx (S : BitVec 64) :
    ((S + BitVec.ofNat 64 dictOff) ↦₆₄* List.replicate winWords 0#64) ⊢
      (cells S FrLpu.entry ∗ tagWords S ∗ ctxWords S) ∗ anyHeap := by
  have hsplit : List.replicate winWords 0#64 =
      List.replicate 32 0#64 ++ (List.replicate 1 0#64 ++ (List.replicate 31 0#64 ++
        (List.replicate 32 0#64 ++ (List.replicate 1 0#64 ++ (List.replicate 524191 0#64 ++
          (List.replicate tblWords 0#64 ++ List.replicate tbl2Words 0#64)))))) := by
    simp only [List.replicate_append_replicate]
    rfl
  rw [hsplit, WordList.words_append, WordList.words_append, WordList.words_append, WordList.words_append,
    WordList.words_append, WordList.words_append, WordList.words_append]
  simp only [List.length_replicate]
  have a1 : S + BitVec.ofNat 64 dictOff + BitVec.ofNat 64 (8 * 32) = S + BitVec.ofNat 64 cntOff := by
    rw [BitVec.add_assoc]; rfl
  have a2 : S + BitVec.ofNat 64 dictOff + BitVec.ofNat 64 (8 * 32) + BitVec.ofNat 64 (8 * 1) +
      BitVec.ofNat 64 (8 * 31) = S + BitVec.ofNat 64 dict2Off := by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have a3 : S + BitVec.ofNat 64 dictOff + BitVec.ofNat 64 (8 * 32) + BitVec.ofNat 64 (8 * 1) +
      BitVec.ofNat 64 (8 * 31) + BitVec.ofNat 64 (8 * 32) = S + BitVec.ofNat 64 cnt2Off := by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have a4 : S + BitVec.ofNat 64 dictOff + BitVec.ofNat 64 (8 * 32) + BitVec.ofNat 64 (8 * 1) +
      BitVec.ofNat 64 (8 * 31) + BitVec.ofNat 64 (8 * 32) + BitVec.ofNat 64 (8 * 1) +
      BitVec.ofNat 64 (8 * 524191) = S + BitVec.ofNat 64 tblOff := by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]; rfl
  have a5 : S + BitVec.ofNat 64 dictOff + BitVec.ofNat 64 (8 * 32) + BitVec.ofNat 64 (8 * 1) +
      BitVec.ofNat 64 (8 * 31) + BitVec.ofNat 64 (8 * 32) + BitVec.ofNat 64 (8 * 1) +
      BitVec.ofNat 64 (8 * 524191) + BitVec.ofNat 64 (8 * tblWords) = S + BitVec.ofNat 64 tbl2Off := by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [a5, a4, a3, a2, a1, words64_zero_halves,
    words64_zero_halves (S + BitVec.ofNat 64 dict2Off) 32]
  show _ ⊢ (((((S + BitVec.ofNat 64 dictOff) ↦₃₂* List.replicate 64 0#32) ∗
    ((S + BitVec.ofNat 64 cntOff) ↦₆₄ 0#64) ∗ ((S + BitVec.ofNat 64 tblOff) ↦₆₄* List.replicate tblWords 0#64)) ∗
    (((S + BitVec.ofNat 64 dict2Off) ↦₃₂* List.replicate 64 0#32) ∗
    ((S + BitVec.ofNat 64 cnt2Off) ↦₆₄ 0#64) ∗
      ((S + BitVec.ofNat 64 tbl2Off) ↦₆₄* List.replicate tbl2Words 0#64))) ∗ tagWords S ∗ ctxWords S) ∗ anyHeap
  rw [show List.replicate 1 0#64 = [0#64] from rfl, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
    pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, show 2 * 32 = 64 from rfl]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _)))) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (hole_tags (S := S) (by rw [BitVec.add_assoc]; rfl)))))))) ?_
  exact entails_trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_right (entails_anyHeap (anyHeap ∗ anyHeap)))

open ConLecheX86.Prove.Cap16.ZeroSide (Area) in
def tblArea (S : BitVec 64) (f : Img) : Area := ⟨S + BitVec.ofNat 64 tblOff, f.ws⟩

open ConLecheX86.Prove.Cap16.ZeroSide (Area) in
def tbl2Area (S : BitVec 64) (f : Img) : Area := ⟨S + BitVec.ofNat 64 tbl2Off, f.ws2⟩

/-- The dictionary's words: the part of the first tier the zero side does not touch. -/
abbrev dictCells (S : BitVec 64) (f : Img) : SepProp := (S + BitVec.ofNat 64 dictOff) ↦₃₂* f.dw

/-- The second dictionary's words: the part of the second tier the zero side does not touch. -/
abbrev dict2Cells (S : BitVec 64) (f : Img) : SepProp := (S + BitVec.ofNat 64 dict2Off) ↦₃₂* f.dw2

/-- The count word's address in `zsCE7`'s form (`S + oLpudN`). -/
theorem cnt_addr (S : BitVec 64) : S + 276824320#64 = S + BitVec.ofNat 64 cntOff := rfl

/-- The table's address in `zsCE7`'s form (`S + oLpuTbl`). -/
theorem tbl_addr (S : BitVec 64) : S + 281018368#64 = S + BitVec.ofNat 64 tblOff := rfl

theorem tbl2_addr (S : BitVec 64) : S + 297795584#64 = S + BitVec.ofNat 64 tbl2Off := rfl

theorem cells_tiers (S : BitVec 64) (f : Img) : cells S f = cells1 S f ∗ cells2 S f := rfl

theorem tblArea_n (S : BitVec 64) {f : Img} (hw : f.ws.length = tblWords) : (tblArea S f).n = 16777216 := by
  simp [tblArea, ConLecheX86.Prove.Cap16.ZeroSide.Area.n, hw, tblWords]

theorem tbl2Area_n (S : BitVec 64) {f : Img} (hw : f.ws2.length = tbl2Words) : (tbl2Area S f).n = 4194304 := by
  simp [tbl2Area, ConLecheX86.Prove.Cap16.ZeroSide.Area.n, hw, tbl2Words]

/-- What `cap_zero_words` needs of the table (`Area.OK`), from an 8-aligned state block whose free range does
not wrap. -/
theorem tblArea_OK {S : BitVec 64} {f : Img} (hw : f.ws.length = tblWords) (hS : S.toNat % 8 = 0)
    (hb : S.toNat + tblOff + 8 * tblWords ≤ 2 ^ 64) : (tblArea S f).OK := by
  have hp : (tblArea S f).p.toNat = S.toNat + tblOff := by
    show (S + BitVec.ofNat 64 tblOff).toNat = S.toNat + tblOff
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold tblOff tblWords at hb
    unfold tblOff
    omega
  have hn : (tblArea S f).n = 8 * tblWords := by
    show 8 * f.ws.length = 8 * tblWords
    rw [hw]
  refine ⟨?_, ⟨262144, by decide, ?_⟩, ?_⟩
  · rw [hp]; unfold tblOff; omega
  · show f.ws.length = 8 * 262144
    rw [hw]; rfl
  · rw [hp, hn]; exact hb

/-- What `cap_zero_words` needs of the side table (`Area.OK`), from an 8-aligned state block whose window does not
wrap. -/
theorem tbl2Area_OK {S : BitVec 64} {f : Img} (hw : f.ws2.length = tbl2Words) (hS : S.toNat % 8 = 0)
    (hb : S.toNat + tbl2Off + 8 * tbl2Words ≤ 2 ^ 64) : (tbl2Area S f).OK := by
  have hp : (tbl2Area S f).p.toNat = S.toNat + tbl2Off := by
    show (S + BitVec.ofNat 64 tbl2Off).toNat = S.toNat + tbl2Off
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold tbl2Off tbl2Words at hb
    unfold tbl2Off
    omega
  have hn : (tbl2Area S f).n = 8 * tbl2Words := by
    show 8 * f.ws2.length = 8 * tbl2Words
    rw [hw]
  refine ⟨?_, ⟨65536, by decide, ?_⟩, ?_⟩
  · rw [hp]; unfold tbl2Off; omega
  · show f.ws2.length = 8 * 65536
    rw [hw]; rfl
  · rw [hp, hn]; exact hb

/-! ## 7. Access facts -/

variable [XHost]

/-- The tenant's access facts at `S`: its six areas are writable, the table does not wrap past `2 ^ 64`
(`lpu_go`'s `UArgsOK` asks it of the table's place), `S` is 8-aligned (`cap_zero_words`'s `Area.OK` for the
tables, at the flush), and the side table does not wrap (`lpu2_go`'s `U2ArgsOK` asks it of the side table's place).
-/
def Acc (S : BitVec 64) (f : Img) : Prop :=
  WrOK (S + BitVec.ofNat 64 dictOff) (4 * f.dw.length) ∧ WrOK (S + BitVec.ofNat 64 cntOff) 8 ∧
    WrOK (S + BitVec.ofNat 64 tblOff) (8 * f.ws.length) ∧ S.toNat + tblOff + 8 * tblWords ≤ 2 ^ 64 ∧
    S.toNat % 8 = 0 ∧
  WrOK (S + BitVec.ofNat 64 dict2Off) (4 * f.dw2.length) ∧ WrOK (S + BitVec.ofNat 64 cnt2Off) 8 ∧
    WrOK (S + BitVec.ofNat 64 tbl2Off) (8 * f.ws2.length) ∧ S.toNat + tbl2Off + 8 * tbl2Words ≤ 2 ^ 64

theorem Acc.tbl {S : BitVec 64} {f : Img} (h : Acc S f) : WrOK (tblArea S f).p (tblArea S f).n := h.2.2.1

/-- The table's place does not wrap. -/
theorem Acc.fit {S : BitVec 64} {f : Img} (h : Acc S f) : S.toNat + tblOff + 8 * tblWords ≤ 2 ^ 64 := h.2.2.2.1

/-- The state block is 8-aligned. -/
theorem Acc.al {S : BitVec 64} {f : Img} (h : Acc S f) : S.toNat % 8 = 0 := h.2.2.2.2.1

theorem Acc.tblOK {fe : EnvV} {σ : RState} {S : BitVec 64} {f : Img} (h : Acc S f) (hok : OK fe σ f) :
    (tblArea S f).OK :=
  tblArea_OK hok.wsLen h.al h.fit

theorem Acc.cnt {S : BitVec 64} {f : Img} (h : Acc S f) : WrOK (S + BitVec.ofNat 64 cntOff) 8 := h.2.1

/-- The second dictionary's words are writable. -/
theorem Acc.dict2 {S : BitVec 64} {f : Img} (h : Acc S f) :
    WrOK (S + BitVec.ofNat 64 dict2Off) (4 * f.dw2.length) := h.2.2.2.2.2.1

theorem Acc.cnt2 {S : BitVec 64} {f : Img} (h : Acc S f) : WrOK (S + BitVec.ofNat 64 cnt2Off) 8 :=
  h.2.2.2.2.2.2.1

theorem Acc.tbl2 {S : BitVec 64} {f : Img} (h : Acc S f) : WrOK (tbl2Area S f).p (tbl2Area S f).n :=
  h.2.2.2.2.2.2.2.1

/-- The side table's place does not wrap. -/
theorem Acc.fit2 {S : BitVec 64} {f : Img} (h : Acc S f) : S.toNat + tbl2Off + 8 * tbl2Words ≤ 2 ^ 64 :=
  h.2.2.2.2.2.2.2.2

theorem Acc.tbl2OK {fe : EnvV} {σ : RState} {S : BitVec 64} {f : Img} (h : Acc S f) (hok : OK fe σ f) :
    (tbl2Area S f).OK :=
  tbl2Area_OK hok.ws2Len h.al h.fit2

theorem Acc.same {S : BitVec 64} {a b : Img} (hs : Same a b) (h : Acc S a) : Acc S b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨by rw [← hs.1]; exact h1, h2, by rw [← hs.2.1]; exact h3, h4, h5, by rw [← hs.2.2.1]; exact h6, h7,
    by rw [← hs.2.2.2]; exact h8, h9⟩

/-- The entry's access facts, from the work region's (the six areas lie in `[S, S + tbl2Off + 8 tbl2Words)`, which
does not wrap). -/
theorem Acc.entry {S : BitVec 64} (hw : WrOK S (tbl2Off + 8 * tbl2Words))
    (hb : S.toNat + tbl2Off + 8 * tbl2Words ≤ 2 ^ 64) (hal : S.toNat % 8 = 0) : Acc S FrLpu.entry := by
  refine ⟨?_, ?_, ?_, by unfold tbl2Off tbl2Words at hb; unfold tblOff tblWords; omega, hal, ?_, ?_, ?_, hb⟩
  · simp only [FrLpu.entry, List.length_replicate]
    exact WrOK.sub hw dictOff (4 * dictWords) (by decide)
  · exact WrOK.sub hw cntOff 8 (by decide)
  · simp only [FrLpu.entry, List.length_replicate]
    exact WrOK.sub hw tblOff (8 * tblWords) (by decide)
  · simp only [FrLpu.entry, List.length_replicate]
    exact WrOK.sub hw dict2Off (4 * dict2Words) (by decide)
  · exact WrOK.sub hw cnt2Off 8 (by decide)
  · simp only [FrLpu.entry, List.length_replicate]
    exact WrOK.sub hw tbl2Off (8 * tbl2Words) (Nat.le_refl _)

end ConLecheX86.Hand.Kept.FrLpu
