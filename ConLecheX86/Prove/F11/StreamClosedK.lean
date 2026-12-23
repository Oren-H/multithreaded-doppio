import ConLecheX86.Prove.F11.StreamClosed
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Compose.Bridge.KeptLbv

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F5.Read
open ConLecheX86.Compose.Bridge.Kept (KeptKRel KeptLbv)

namespace ConLecheX86.Prove.F11.StreamClosedK

/-! ## The consequence rule with the inner contract's `res` in the post step -/

open Std Std.ExtHashMap in
/-- **`Contract.Meets.refine` with `res` in the post step**: as `refine`, but the memory step of the return may use
the inner contract's `res` at that return. -/
theorem meets_refine_res [XHost] {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-! ## The frame: the knot's cells besides the reader's -/

/-- The store's cells besides the arena words (`StoreCells` without its first part). -/
def storeRest (S : BitVec 64) (img : StoreImg) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗
    HotCells S 128#64 136#64 144#64 152#64 160#64 img.tapp ∗
    HotCells S 192#64 200#64 208#64 216#64 224#64 img.tlam ∗
    HotCells S 256#64 264#64 272#64 280#64 288#64 img.tpi

/-- The knot image's cells besides the store's (`KCells` without its first part). -/
def kRest (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

/-! ## The bridge -/

theorem kgeom_refl (V : KView) (x : KImg V) : KGeom V x x :=
  ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩

variable [XHost]

end ConLecheX86.Prove.F11.StreamClosedK
