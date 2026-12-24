import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2

open Kraken.X64

open X86WP
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Again

/-- **The state block, the whole arena and the three hot tables may be written.** -/
def WideAcc [XHost] (B S : BitVec 64) (img : StoreImg2) : Prop :=
  WrOK S 4096 ∧ WrOK B (4 * img.us.length) ∧ WrOK img.tapp.base (4 * img.tapp.n) ∧ WrOK img.tlam.base (4 * img.tlam.n) ∧ WrOK img.tpi.base (4 * img.tpi.n)

/-- **Where the whole arena may be written, the store's access facts hold**, whatever the image says of its floor. -/
theorem WideAcc.acc [XHost] {B S : BitVec 64} {img : StoreImg2} (h : WideAcc B S img) (hf : img.fl ≤ img.us.length)
    (ho : ∀ (g : Handle) (v : Node), img.old.node? g = some v → g + v.units ≤ img.us.length) : StoreAcc2 B S img := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, RdOK.of_wr h2, h3, h4, h5, h2.sub _ _ (by omega), fun q v hv => ?_⟩
  have hs := ho q v hv
  have hu := units_long v
  have w : ∀ o n, o + n ≤ 4 * v.units → WrOK (B + BitVec.ofNat 64 (4 * q + o)) n := fun o n ho => h2.sub _ _ (by simp only [Handle] at *; omega)
  cases v with
  | e x => cases x <;> first | exact w 1 1 (by simp only at hu; omega) | exact ⟨w 1 1 (by simp only at hu; omega), w 16 _ (by simp only at hu; omega)⟩
  | l x => exact w 16 4 (by simp only at hu; omega)
  | n x => exact w 16 4 (by simp only at hu; omega)
  | _ => trivial

variable {st : Store} {img img0 : StoreImg2} {g g0 : GenImg}

/-- The image with the floor 0. -/
def wide (st : Store) (img : StoreImg2) : StoreImg2 := { img with fl := 0, old := st }

/-- The image `img` with the floor of `img0`. -/
def unwide (img0 img : StoreImg2) : StoreImg2 := { img with fl := img0.fl, old := img0.old }

/-- **At the floor 0** nothing more is asked than that the image stands for the store. -/
theorem wide_acc [XHost] {B S : BitVec 64} (h : WideAcc B S img) (hok : StoreImgOK2 st img) : StoreAcc2 B S (wide st img) :=
  WideAcc.acc (img := wide st img) h (Nat.zero_le _) fun q v hv => by
    obtain ⟨ent, he, rfl⟩ := node?_eq_some hv
    have hs := (hok.wf2.span q ent he).2
    have ht := hok.wf2.top_le
    have hl := hok.arena.len
    show q + ent.node.units ≤ img.us.length
    simp only [Handle] at *
    omega

theorem wide_img (h : StoreImgOK2 st img) : StoreImgOK2 st (wide st img) :=
  { wf2 := h.wf2, arena := h.arena, top := h.top, limit := h.limit, tapp := h.tapp, tlam := h.tlam, tpi := h.tpi, behind := h.behind, floor := Nat.zero_le _,
    tie := fun _ _ _ hl => absurd hl (Nat.not_lt_zero _) }

theorem wide_imgs (h : GenImgsOK2 st img g) : GenImgsOK2 st (wide st img) g := ⟨wide_img h.1, h.2⟩

/-- **The caller's floor again**, behind a step that only grew the image. -/
theorem unwide_imgs (h0 : GenImgsOK2 st img0 g0) (h : GenImgsOK2 st img g) (hg : Grow2 (wide st img0) img) : GenImgsOK2 st (unwide img0 img) g ∧ Grow2 img0 (unwide img0 img) :=
  ⟨⟨{ wf2 := h.1.wf2, arena := h.1.arena, top := h.1.top, limit := h.1.limit, tapp := h.1.tapp, tlam := h.1.tlam, tpi := h.1.tpi, behind := h.1.behind, floor := Nat.le_trans h0.1.floor hg.top,
      tie := h0.1.tie }, h.2⟩, { len := hg.len, old := hg.old, top := hg.top, tabs := hg.tabs, keep := ⟨rfl, rfl⟩ }⟩

end ConLecheX86.F2.Again
