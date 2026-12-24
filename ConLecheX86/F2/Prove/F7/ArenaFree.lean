import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Nat.LimbsPlace
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Store.BigPlace (limb0)
open ConLecheX86.F2.Prove.Store.MkBigNat (InPlace)
open ConLecheX86.F2.Prove.Nat.View (putUs putUs_length putUs_old inPlace_put)

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

section Free

variable {V : KView}

/-- The image with other units. -/
def KImg.up (x : KImg V) (us1 : List (BitVec 32)) : KImg V := { x with img := { x.img with us := us1 } }

/-- **The other tables' predicate does not speak about the units from the top on.** -/
def TFree [XHost] (V : KView) : Prop :=
  ∀ {st : Store} {img : StoreImg2} {tv : V.T.Img} {us1 : List (BitVec 32)}, StoreImgOK2 st img → V.T.ok st img tv → us1.length = img.us.length →
    (∀ j, j < st.top → us1.getD j 0 = img.us.getD j 0) → V.T.ok st { img with us := us1 } tv

/-- **The image with other units from the top on stands for the same state.** -/
theorem krep_up [XHost] (hT : TFree V) {fe : EnvV} {x : KImg V} {σ : RState} (h : KRep V fe x σ) {us1 : List (BitVec 32)} (hlen : us1.length = x.img.us.length)
    (hag : ∀ j, j < σ.store.top → us1.getD j 0 = x.img.us.getD j 0) : KRep V fe (x.up us1) σ := by
  obtain ⟨hso, ht, he, hh, hk⟩ := h
  have hp : ∀ top : Nat, placeU top (.e (.app 0 0)) = top := fun _ => rfl
  have hso' : StoreImgOK2 σ.store { x.img with us := us1 } :=
    ConLecheX86.F2.Prove.Store.GenChunkMk.StoreImgOK2.pad (.e (.app 0 0)) hso us1 hlen (fun j hj => hag j (by rw [← hso.top]; exact hj))
      (by rw [hp]; exact hso.wf2.top_le) (fun hlt => absurd hlt (by rw [hp]; exact Nat.lt_irrefl _))
  have hst : StoreStep2 σ.store σ.store x.img { x.img with us := us1 } := by
    refine StoreStep2.mk' ⟨hlen, fun j hj => hag j (by rw [← hso.top]; exact hj), Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ ?_ rfl rfl rfl
      (ConLecheX86.Prove.View.StoreStepR.refl σ.store)
    intro h ent h1 h2
    rw [h1] at h2; cases h2
  exact ⟨hso', hT hso ht hlen hag, V.env_step he hso (Store.Ext.refl _) hst, hh, V.kept_step hk hso (Store.Ext.refl _) hst⟩

theorem kgeom_up (x : KImg V) {us1 : List (BitVec 32)} (hlen : us1.length = x.img.us.length) : KGeom V x (x.up us1) :=
  ⟨⟨hlen, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩

theorem kpads_up {st st' : Store} {x : KImg V} {us1 : List (BitVec 32)} {img' : StoreImg2} (hag : ∀ j, j < st.top → us1.getD j 0 = x.img.us.getD j 0)
    (h : KPadsKept st st' (x.up us1).img img') : KPadsKept st st' x.img img' := fun u hu hp => (h u hu hp).trans (hag u hu)

/-! ## Words at the next big number's place -/

/-- The image with the words `ws` at the place of the next big number's limbs. -/
def KImg.putAt (x : KImg V) (ws : List (BitVec 64)) : KImg V := x.up (putUs x.img.us (limb0 x.img) ws)

theorem top_le_limb0 (img : StoreImg2) : img.top ≤ limb0 img := by unfold limb0; omega

theorem krep_put [XHost] (hT : TFree V) {fe : EnvV} {x : KImg V} {σ : RState} (h : KRep V fe x σ) {ws : List (BitVec 64)}
    (hl : limb0 x.img + 2 * ws.length ≤ x.img.us.length) : KRep V fe (x.putAt ws) σ :=
  krep_up hT h (putUs_length hl) fun j hj => putUs_old hl (Nat.lt_of_lt_of_le (by rw [h.1.top]; exact hj) (top_le_limb0 x.img))

theorem kgeom_put (x : KImg V) {ws : List (BitVec 64)} (hl : limb0 x.img + 2 * ws.length ≤ x.img.us.length) : KGeom V x (x.putAt ws) :=
  kgeom_up x (putUs_length hl)

theorem kpads_put {st st' : Store} {x : KImg V} {ws : List (BitVec 64)} {img' : StoreImg2} (ht : x.img.top = st.top) (hl : limb0 x.img + 2 * ws.length ≤ x.img.us.length)
    (h : KPadsKept st st' (x.putAt ws).img img') : KPadsKept st st' x.img img' :=
  kpads_up (fun j hj => putUs_old hl (Nat.lt_of_lt_of_le (by rw [ht]; exact hj) (top_le_limb0 x.img))) h

theorem inPlace_putAt {x : KImg V} {B a : BitVec 64} {ws : List (BitVec 64)} {r : Nat} (ha : a = B + BitVec.ofNat 64 (limb0 x.img) * 4#64)
    (hlim : x.img.limit = x.img.us.length) (hl : limb0 x.img + 2 * ws.length ≤ x.img.us.length) (hr : r ≤ ws.length) :
    InPlace (x.putAt ws).img (ws.take r) B a := inPlace_put ha hlim hl hr

end Free

/-! ## `st_mk_bignat` for limbs in their place -/

section Placed

variable [XHost] (V : KView)

/-- `st_mk_bignat(rdi buf, rsi k)`, the `k` limbs in the arena, at the place where it puts them. -/
structure BNP where
  B : BitVec 64
  buf : BitVec 64
  ls : List (BitVec 64)

def BNP.regs (_ : RState) (x : BNP) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.buf ∧ t.regs.rsi.toBitVec.toNat = x.ls.length ∧ t.regs.r15.toBitVec = x.B

/-- Its signature: no cells beside the view's. -/
def bigPlacedSig (nd : Nat) : ConLecheX86.Prove.F7.KSig BNP Handle where
  regs := BNP.regs
  res := ConLecheX86.Prove.F7.resH
  xcells _ := emp
  «xacc» _ := True
  need := nd

/-- **`st_mk_bignat` in the knot form for limbs in their place**: the model of `mkBigNatK`. -/
def mkBigNatPlacedK (nd : Nat) : Contract (KArgs V BNP) :=
  rmCX V (bigPlacedSig nd) (fun a x => InPlace x.img a.ls a.B a.buf) (fun x _ _ => ConLecheX86.Model.M3c.mkNatLitHMkF2 (limbVal x.ls)) ConLecheX86.Prove.F7.fuelTop

end Placed

end ConLecheX86.F2.Prove.F7
