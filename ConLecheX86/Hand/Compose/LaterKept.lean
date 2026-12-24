import ConLecheX86.Hand.Compose.LpuLend

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Prove.Kept.MemoTable
open ConLecheX86.F2.Prove.View (KeptW irTailW)

namespace ConLecheX86.Hand.Compose.LaterKept

/-- **The kept image with another list.** -/
def keptL (k : KeptW) (l : FrLater.Img) : KeptW := { k with mem := k.mem.setLater l }

theorem later_keptL (k : KeptW) (l : FrLater.Img) : (keptL k l).mem.fr.later = l := rfl

theorem lpu_keptL (k : KeptW) (l : FrLater.Img) : (keptL k l).mem.fr.lpu = k.mem.fr.lpu := rfl

/-- The last atom of the kept cells but the walk's tables and the list. -/
def irTailUL (S : BitVec 64) (k : KeptW) : SepProp :=
  ((S + 3840#64) ↦₆₄ k.irK48) ∗ tblCells S k.mem ∗ ((S + 640#64) ↦₆₄ k.mem.zmask) ∗ FrLx.cells S k.mem.fr.lx ∗
    FrWsc.cells S k.mem.fr.wsc ∗ FrLlq.cells S k.mem.fr.llq ∗ FrPwm.cells S k.mem.fr.pwm ∗
    FrXs.cells S k.mem.fr.xs ∗ FrCtx.cells S k.mem.fr.ctx ∗ FrAsk.cells S k.mem.fr.ask ∗ FrHome.cells S k.mem.fr.home ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)

/-- **The list's cells apart** in the last atom without the walk's tables. -/
theorem irTailU_later (S : BitVec 64) (k : KeptW) : LpuKept.irTailU S k = (irTailUL S k ∗ FrLater.cells S k.mem.fr.later) := by
  unfold LpuKept.irTailU irTailUL
  ac_rfl

/-- **The list's cells apart** in the whole last atom. -/
theorem irTailW_later (S : BitVec 64) (k : KeptW) : irTailW S k = (irTailUL S k ∗ FrLpu.cells S k.mem.fr.lpu ∗ FrLater.cells S k.mem.fr.later) := by
  rw [LpuKept.irTailW_split, irTailU_later]
  ac_rfl

theorem irTailUL_keptL (S : BitVec 64) (k : KeptW) (l : FrLater.Img) : irTailUL S (keptL k l) = irTailUL S k := rfl

theorem irTailUL_keptU (S : BitVec 64) (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) (f : FrLpu.Img) : irTailUL S (LpuKept.keptU k g ws f) = irTailUL S k := rfl

variable {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState} {S B : BitVec 64} {l : FrLater.Img}

/-- The list's clause out of the kept clause over the map. -/
theorem ok_later (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) : FrLater.Holds σ.store k.mem.fr.later := h.2.mem.2.2.2.2.2.2.2.2.2

/-- **The kept clause over the map with another list.** -/
theorem keptOK_L (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (hl : FrLater.Holds σ.store l) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (keptL k l) σ :=
  ⟨{ h.1 with }, { h.2 with mem := ⟨h.2.mem.1, h.2.mem.2.1, h.2.mem.2.2.1, h.2.mem.2.2.2.1, h.2.mem.2.2.2.2.1, h.2.mem.2.2.2.2.2.1, h.2.mem.2.2.2.2.2.2.1, h.2.mem.2.2.2.2.2.2.2.1, h.2.mem.2.2.2.2.2.2.2.2.1, hl⟩ }⟩

/-- **The kept memo field with another list is in its place.** -/
theorem memSame_L (hl : FrLater.Same k.mem.fr.later l) : MemSame k.mem (keptL k l).mem := MemSame.setLater k.mem hl

/-- The list's access facts out of the kept tables' over the map. -/
theorem acc_later [XHost] (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) : FrLater.Acc S k.mem.fr.later := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ha⟩ := h
  exact ha.2.2.2.2.2.2.2.2.2.2

/-- **The kept tables' access facts over the map with another list** of the same room. -/
theorem keptAccW_L [XHost] (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) (hs : FrLater.Same k.mem.fr.later l) :
    ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B (keptL k l) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := h
  exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, MemAcc.same (memSame_L hs) k14⟩

section
variable [XHost] {L2 : Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)

/-- The layout `g` with another list. -/
def gL (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O) (l : FrLater.Img) : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O :=
  { g with w := { g.w with kept := keptL g.w.kept l } }

end

end ConLecheX86.Hand.Compose.LaterKept
