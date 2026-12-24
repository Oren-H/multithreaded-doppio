import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.Compose.Values.PinsCIGeo
import ConLecheX86.F2.Compose.Bridge.KeptNum

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.PinsC (QX QCells cacheWordsQ2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St St.rs fvW)
open ConLecheX86.F2.Prove.View (KeptW keptGeomW wTGeom)

namespace ConLecheX86.F2.Compose.Values.PinsCIGeo

/-! ## Pure facts -/

/-- The helpers' cells see only the cell fields of the ghost. -/
theorem qcells_congr {T : Tables2} {x y : QX T} (hS : x.S = y.S) (hB : x.B = y.B) (himg : x.img = y.img)
    (htv : x.tv = y.tv) (he : x.e = y.e) (hf : x.f = y.f) (hlim : x.lim = y.lim) (hhs : x.hs = y.hs)
    (hgen : x.gen = y.gen) (hwb : x.wb = y.wb) (hws : x.ws = y.ws)
    (hlr : x.lr = y.lr) (hnum : x.num = y.num) : QCells x = QCells y := by
  unfold QCells
  rw [hS, hB, himg, htv, he, hf, hlim, hhs, hgen, hwb, hws, hlr, hnum]

theorem cacheWordsQ_eq (n : Node) : cacheWordsQ2 n = ConLecheX86.F2.Prove.F7.cacheWords2 n := by
  unfold cacheWordsQ2 ConLecheX86.F2.Prove.F7.cacheWords2
  rw [ConLecheX86.Compose.Values.PinsCIGeo.cacheWordsQ_eq]

/-- Two layouts with the geometry `i0` have each other's (the layer's `wTGeom`). -/
theorem wTGeom_two {i0 a b : StoreTImg} (h1 : wTGeom i0 a) (h2 : wTGeom i0 b) : wTGeom a b :=
  ⟨h2.1.trans h1.1.symm, h2.2.1.trans h1.2.1.symm, h2.2.2.trans h1.2.2.symm⟩

def keptW' (k : KeptW) (gen : BitVec 32) (ws : List (BitVec 64)) (num : ConLecheX86.F2.Prove.Walk.Wn.NumK) : KeptW :=
  ConLecheX86.F2.Compose.Bridge.KeptNum.setNum { k with gen := gen, walk := ws } num.1 num.2

theorem keptGeom_walk {k : KeptW} {gen : BitVec 32} {ws : List (BitVec 64)} {num : ConLecheX86.F2.Prove.Walk.Wn.NumK} (hl : ws.length = k.walk.length) :
    keptGeomW k (keptW' k gen ws num) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩

variable [XHost]

abbrev TG (i0 : StoreTImg) : Tables2 := ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)

section View

variable {L2 : Lim2} (O : Outer L2)

/-- A declaration-level state with another store. -/
def withStW (σ : St L2) (st : Store) : St L2 := { σ with core := { σ.core with store := st } }

/-- **The helpers' ghost read off a layout**. -/
def qxOf (i0 : StoreTImg) (S B : BitVec 64) (σ : St L2) (g : DG O) (env : Env) (lo : BitVec 64) : QX (TG i0) where
  S := S
  B := B
  st := σ.rs.store
  img := g.w.img
  tv := g.w.tv
  V := fvW σ
  env := env
  e := g.w.env
  hs := g.w.hs
  f := g.phi
  lim := g.lim
  gen := g.w.kept.gen
  wb := g.w.kept.wb
  ws := g.w.kept.walk
  lo := lo
  lr := g.w.kept.lr
  num := g.w.kept.mem.num

/-- A layout after a step: the store image, the tables image, the walk memo, the fuel word and the outer areas'
ghost given; the environment image, the other kept tables, the H area and the limit word kept. -/
def gNext (g : DG O) (img : StoreImg2) (tv : StoreTImg) (gen : BitVec 32) (ws : List (BitVec 64)) (f : Nat)
    (o : O.O) (num : ConLecheX86.F2.Prove.Walk.Wn.NumK) : DG O :=
  ⟨⟨img, tv, g.w.env, keptW' g.w.kept gen ws num, g.w.hs⟩, g.lim, f, o⟩

end View

end ConLecheX86.F2.Compose.Values.PinsCIGeo
