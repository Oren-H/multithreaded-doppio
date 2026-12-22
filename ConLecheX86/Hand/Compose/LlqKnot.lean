import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Hand.Prove.Lvl.LlqLaw

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Prove.Lvl.LvlC (LsRel)
open ConLecheX86.Hand.Prove.Lvl.LlqT (LlqI LsAt)
open ConLecheX86.Hand.Prove.Lvl.LeqLlq (llqBase)

namespace ConLecheX86.Hand.Compose.LlqKnot

variable [XHost]

/-- The kept tables with the LLQ tenant's image `f` in place of theirs. -/
def withLlq (k : KeptW) (f : ConLecheX86.Hand.Kept.FrLlq.Img) : KeptW :=
  { k with mem := { k.mem with fr := { k.mem.fr with llq := f } } }

/-- `irTailW` without the LLQ tenant's cells: the `irK48` word, the memo code's cells, the zero side's mask word and
the other four tenants' cells. -/
def irTailNoLlq (S : BitVec 64) (k : KeptW) : SepProp :=
  ((S + 3840#64) ↦₆₄ k.irK48) ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCells S k.mem ∗
    ((S + 640#64) ↦₆₄ k.mem.zmask) ∗ ConLecheX86.Hand.Kept.FrLpu.cells S k.mem.fr.lpu ∗
    ConLecheX86.Hand.Kept.FrLx.cells S k.mem.fr.lx ∗ ConLecheX86.Hand.Kept.FrWsc.cells S k.mem.fr.wsc ∗
    ConLecheX86.Hand.Kept.FrPwm.cells S k.mem.fr.pwm

/-- The LLQ tenant's cells are the table's words at `llqBase S`. -/
theorem llq_cells_eq (S : BitVec 64) (f : ConLecheX86.Hand.Kept.FrLlq.Img) :
    ConLecheX86.Hand.Kept.FrLlq.cells S f = (llqBase S ↦₆₄* f.ws) := rfl

/-- **`irTailW` is `irTailNoLlq` and the LLQ table.** -/
theorem irTailW_split (S : BitVec 64) (k : KeptW) :
    ConLecheX86.F2.Prove.View.irTailW S k = (irTailNoLlq S k ∗ (llqBase S ↦₆₄* k.mem.fr.llq.ws)) := by
  simp only [ConLecheX86.F2.Prove.View.irTailW, irTailNoLlq, ConLecheX86.F2.Prove.Kept.MemoTable.tblAll,
    ConLecheX86.F2.Prove.Kept.MemoTable.tblRest, ConLecheX86.F2.Prove.Kept.MemoTable.frCells, llq_cells_eq]
  ac_rfl

/-- **The native's LLQ facts at the entry, out of the tenant's clause**: the table has `2^21` words, every slot's
promise holds at the entry's store and image (`Hold` at a `WF` store, then `LlqLaw.llqI_of_ok`), and the entry
state has its store and the lsimp relation (`LsAt`). -/
theorem llq_entry {fe : EnvV} {σ : RState} {img : StoreImg2} {f : ConLecheX86.Hand.Kept.FrLlq.Img}
    (hok : StoreImgOK2 σ.store img) (hls : LsRel σ img.us) (hf : ConLecheX86.Hand.Kept.FrLlq.OK fe σ f) :
    f.ws.length = 2 ^ 21 ∧ LlqI σ.store img f.ws ∧ LsAt σ.store img :=
  ⟨hf.1, ConLecheX86.Hand.Prove.Lvl.LlqLaw.llqI_of_ok hok.wf hls (hf.2.ok hok.wf), ⟨σ, rfl, hls⟩⟩

/-- **The LLQ table's bytes are writable**, out of the tenant's access facts and the table's length. -/
theorem llq_acc {S : BitVec 64} {f : ConLecheX86.Hand.Kept.FrLlq.Img} (ha : ConLecheX86.Hand.Kept.FrLlq.Acc S f)
    (hlen : f.ws.length = 2 ^ 21) : WrOK (llqBase S) 16777216 := by
  have h1 : WrOK (llqBase S) (8 * f.ws.length) := ha.1
  rw [hlen] at h1
  exact h1

/-- **The LLQ tenant's clause at the return**: a table of `2^21` words whose every slot's promise holds at the new
store and image is true at the new state (`LlqLaw.ok_of_llqI`), and so it holds there (`FrLlq.Hold.of_ok`). -/
theorem llqOK_of_post {fe : EnvV} {σ' : RState} {img' : StoreImg2} {q : List (BitVec 64)}
    (hok : StoreImgOK2 σ'.store img') (hls : LsRel σ' img'.us) (hlen : q.length = 2 ^ 21)
    (hI : LlqI σ'.store img' q) : ConLecheX86.Hand.Kept.FrLlq.OK fe σ' ⟨q⟩ :=
  ⟨hlen, ConLecheX86.Hand.Kept.FrLlq.Hold.of_ok (ConLecheX86.Hand.LlqReplay.LvInv.of_lsRel hok.wf hls)
    (ConLecheX86.Hand.Prove.Lvl.LlqLaw.ok_of_llqI hlen hls hI)⟩

/-- **The kept memo field's place after a level call**: T12 and the LLQ tenant's words are new, the table's length
is kept. -/
theorem memSame_withLlq (k : KeptW) (t : ConLecheX86.Prove.Kept.DImg) (f : ConLecheX86.Hand.Kept.FrLlq.Img)
    (hl : k.mem.fr.llq.ws.length = f.ws.length) :
    ConLecheX86.F2.Prove.Kept.MemoTable.MemSame k.mem (withLlq { k with leqv := t } f).mem :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ConLecheX86.Hand.Kept.FrLpu.Same.refl _,
    ConLecheX86.Hand.Kept.FrLx.Same.refl _, ConLecheX86.Hand.Kept.FrWsc.Same.refl _, hl,
    ConLecheX86.Hand.Kept.FrPwm.Same.refl _⟩

/-- **The whole view's kept state with a new LLQ image**: the LLQ tenant's clause is the only part of `keptOKW`
that reads the tenant's image. -/
theorem keptOKW_withLlq {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : KeptW} {σ : RState}
    {f : ConLecheX86.Hand.Kept.FrLlq.Img} (h : ConLecheX86.F2.Prove.View.keptOKW L2 fe img k σ)
    (hf : ConLecheX86.Hand.Kept.FrLlq.OK fe σ f) :
    ConLecheX86.F2.Prove.View.keptOKW L2 fe img (withLlq k f) σ :=
  ⟨{ h.1 with }, { h.2 with mem := ⟨h.2.mem.1, h.2.mem.2.1, h.2.mem.2.2.1, h.2.mem.2.2.2.1, hf, h.2.mem.2.2.2.2.2⟩ }⟩

end ConLecheX86.Hand.Compose.LlqKnot
