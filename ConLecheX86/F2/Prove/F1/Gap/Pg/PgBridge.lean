import ConLecheX86.F2.Prove.F1.Gap.PgCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl (W)

namespace ConLecheX86.F2.Prove.F1.Gap.PgL

/-- The package of a parse state's image and what stands beside it. -/
def packOf {V : Tables2} {W : RestView} (q : ConLecheX86.F2.Prove.F1.PsView.PImg V W) (k : FarS) : PImg V W :=
  ⟨q.img, q.vi, ⟨q.ids, k.m, k.r, k.g, k.cs, k.F, k.fs⟩, q.wi⟩

/-- The parse state's image out of the package. -/
def PImg.st {V : Tables2} {W : RestView} (q : PImg V W) : ConLecheX86.F2.Prove.F1.PsView.PImg V W := ⟨q.img, q.vi, q.ids.toIdImg, q.wi⟩

/-- What stands beside it. -/
def GIds.far (i : GIds) : FarS := ⟨i.m, i.r, i.g, i.cs, i.F, i.fs⟩

theorem pcells_pack {V : Tables2} {W : RestView} (B S : BitVec 64) (q : ConLecheX86.F2.Prove.F1.PsView.PImg V W) (k : FarS) : PCellsG V W B S q k = PCells V W B S (packOf q k) := by
  simp only [PCells, PCellsG, packOf, ConLecheX86.F2.Prove.F1.PsView.PCells, IdCells, GCells]
  ac_rfl

theorem pcells_unpack {V : Tables2} {W : RestView} (B S : BitVec 64) (q : PImg V W) : PCells V W B S q = PCellsG V W B S q.st q.ids.far := by
  rw [pcells_pack]; rfl

theorem pok_pack {V : Tables2} {W : RestView} {p : PState} {q : ConLecheX86.F2.Prove.F1.PsView.PImg V W} {k : FarS} (h : POKG V W p k q) : POK V W p (packOf q k) :=
  ⟨⟨h.1, h.2.2.2⟩, h.2.1, h.2.2.1⟩

theorem pok_unpack {V : Tables2} {W : RestView} {p : PState} {q : PImg V W} (h : POK V W p q) : POKG V W p q.ids.far q.st :=
  ⟨h.1.1, h.2.1, h.2.2, h.1.2⟩

variable [XHost]

theorem pacc_pack {V : Tables2} {W : RestView} {B S : BitVec 64} {q : ConLecheX86.F2.Prove.F1.PsView.PImg V W} {k : FarS} (h : PAccG V W B S q k) : PAcc V W B S (packOf q k) :=
  ⟨h.1.1, h.1.2.1, ⟨h.1.2.2.1, h.2.1, h.2.2.1⟩, h.1.2.2.2, h.2.2.2⟩

theorem pacc_unpack {V : Tables2} {W : RestView} {B S : BitVec 64} {q : PImg V W} (h : PAcc V W B S q) : PAccG V W B S q.st q.ids.far :=
  ⟨⟨h.1, h.2.1, h.2.2.1.1, h.2.2.2.1⟩, h.2.2.1.2.1, h.2.2.1.2.2, h.2.2.2.2⟩

/-- **`pgLineG` from the contract over the package.** -/
theorem pgLineG_of {V : Tables2} {cap : Nat} {pre : Array DeclH} {room : Room} {d : Nat} {e : Int64} (h : (pgLineRT V cap pre room).Meets d e) :
    (pgLineG V (W cap pre) room).Meets d e :=
  Contract.Meets.refine h fun y t m R hargs hacc _ =>
    ⟨⟨y.p, packOf y.q y.k, y.base, y.L, y.first⟩, emp, by
      rw [sepConj_emp]
      simp only [pgLineG, pgLineRT, pcells_pack]
      exact entails_refl _, ⟨hargs.1, hargs.2.1, hargs.2.2.1, pok_pack hargs.2.2.2.1, hargs.2.2.2.2⟩, ⟨hacc.1, pacc_pack hacc.2⟩, fun s => by
      rw [sepConj_emp]
      simp only [pgLineG, pgLineRT]
      refine sepExists_elim fun p' => sepExists_elim fun q' => Entails.sepExists_right p' (Entails.sepExists_right q'.ids.far (Entails.sepExists_right q'.st ?_))
      refine pure_elim fun ⟨a1, a2, a3, a4, a5, a6⟩ => Entails.pure_right ⟨a1, pok_unpack a2, pacc_unpack a3, a4, a5, a6.1, a6.2⟩ ?_
      rw [pcells_unpack]
      exact entails_refl _,
      fun _ h => h, fun _ _ h => h⟩

end ConLecheX86.F2.Prove.F1.Gap.PgL
