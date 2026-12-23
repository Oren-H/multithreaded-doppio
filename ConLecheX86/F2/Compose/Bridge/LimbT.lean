import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Nat.NatEntries
import ConLecheX86.Prove.F1.PaNatVal
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.FromDecV
import ConLecheX86.Compose.Bridge.LimbT

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-- **The view `V` with the limb space**: the image adds the limb words; `nl` of them, writable at `lb S`. -/
def limbT (V : Tables2) (lb : BitVec 64 → BitVec 64) (nl : Nat) : Tables2 where
  Img := V.Img × List (BitVec 64)
  cells S i := V.cells S i.1 ∗ ConLecheX86.Compose.Bridge.LimbAt S (lb S) i.2
  ok st img i := V.ok st img i.1 ∧ i.2.length = nl
  acc S i := V.acc S i.1 ∧ WrOK (lb S) (8 * i.2.length)
  noro S i := SepProp.NoRO.sepConj (V.noro S i.1) (ConLecheX86.Compose.Bridge.limbAt_noro _ _ _)

/-- **The hot makers keep `limbT V`** (they write no limb word). -/
theorem limbT_keep {V : Tables2} (hk : TablesKeep2 V) (lb : BitVec 64 → BitVec 64) (nl : Nat) :
    TablesKeep2 (limbT V lb nl) where
  app := fun hmk hok hok' hgr hv => ⟨hk.app hmk hok hok' hgr hv.1, hv.2⟩
  lam := fun hmk hok hok' hgr hv => ⟨hk.lam hmk hok hok' hgr hv.1, hv.2⟩
  pi := fun hmk hok hok' hgr hv => ⟨hk.pi hmk hok hok' hgr hv.1, hv.2⟩

/-- **The T_GEN part of `limbT V`**, from `V`'s: the limb space joins the frame. -/
def genPartL {V : Tables2} (G : B11.GenPart V) (lb : BitVec 64 → BitVec 64) (nl : Nat) :
    B11.GenPart (limbT V lb nl) where
  gen i := G.gen i.1
  fr S i := G.fr S i.1 ∗ ConLecheX86.Compose.Bridge.LimbAt S (lb S) i.2
  cells S i := by
    show V.cells S i.1 ∗ ConLecheX86.Compose.Bridge.LimbAt S (lb S) i.2 ⊢
      GenCells S (G.gen i.1) ∗ (G.fr S i.1 ∗ ConLecheX86.Compose.Bridge.LimbAt S (lb S) i.2)
    rw [← sepConj_assoc]
    exact sepConj_mono_left (G.cells S i.1)
  ok h := G.ok h.1
  acc h := G.acc h.1
  upd i g := (G.upd i.1 g, i.2)
  upd_cells S i g := by
    show GenCells S g ∗ (G.fr S i.1 ∗ ConLecheX86.Compose.Bridge.LimbAt S (lb S) i.2) ⊢
      V.cells S (G.upd i.1 g) ∗ ConLecheX86.Compose.Bridge.LimbAt S (lb S) i.2
    rw [← sepConj_assoc]
    exact sepConj_mono_left (G.upd_cells S i.1 g)
  made hok hso hv hint hso' hgo hpo hgr hgb hgl hpz :=
    ⟨G.made hok.1 hso hv hint hso' hgo hpo hgr hgb hgl hpz, hok.2⟩
  upd_acc hacc hgb hgl := ⟨G.upd_acc hacc.1 hgb hgl, hacc.2⟩

/-- **The limb part of `limbT V`**: the limb words at `lb S`, the rest `V`'s T_GEN frame; a
T_GEN make keeps the count of limb words. -/
def limbPartL {V : Tables2} (G : B11.GenPart V) (lb : BitVec 64 → BitVec 64) (nl : Nat) (hnl : nl < 2 ^ 53) :
    B11.LimbPartT (limbT V lb nl) (genPartL G lb nl) where
  base S _ := lb S
  lsp i := i.2
  rest S i := G.fr S i.1
  cells S i := by
    show G.fr S i.1 ∗ ConLecheX86.Compose.Bridge.LimbAt S (lb S) i.2 ⊢
      ConLecheX86.Compose.Bridge.LimbAt S (lb S) i.2 ∗ G.fr S i.1
    rw [sepConj_comm]
    exact entails_refl _
  ok h := h.2 ▸ hnl
  acc _ h := h.2
  upd i g l := (G.upd i.1 g, l)
  upd_cells S i g l := by
    show GenCells S g ∗ (ConLecheX86.Compose.Bridge.LimbAt S (lb S) l ∗ G.fr S i.1) ⊢
      V.cells S (G.upd i.1 g) ∗ ConLecheX86.Compose.Bridge.LimbAt S (lb S) l
    rw [sepConj_left_comm, sepConj_comm (V.cells S (G.upd i.1 g))]
    exact sepConj_mono_right (G.upd_cells S i.1 g)
  made hok hso hv hint hso' hgo hpo hgr hgb hgl hl hpz :=
    ⟨G.made hok.1 hso hv hint hso' hgo hpo hgr hgb hgl hpz, hl.trans hok.2⟩
  upd_acc {_ _ S i g l} _ hacc hgb hgl hl := by
    refine ⟨G.upd_acc hacc.1 hgb hgl, ?_⟩
    show WrOK (lb S) (8 * l.length)
    rw [hl]
    exact hacc.2

end ConLecheX86.F2.Compose.Bridge
