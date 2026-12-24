import ConLecheX86.F2.Again.Head
import ConLecheX86.F2.Again.MayWrite
import ConLecheX86.F2.Compose.HostPartText
import ConLecheX86.F2.Again.AtReading
import ConLecheX86.Isa.Carve

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (small smArenaLimit)
open ConLecheX86.F2.Model.Layout (W_ARENA_SM W_TAPP_SM W_TLAM_SM W_TPI_SM W_TGEN_SM W_INST_SM C_TAPP_MAXLOG_SM C_TLAM_MAXLOG_SM C_TPI_MAXLOG_SM C_TGEN_MAXLOG_SM)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT2 (FrontAt viewImg)
open ConLecheX86.F2.Flush.Rehash (ZeroOK2)
open ConLecheX86.Isa.OutKeep (SameOut)
open ConLecheX86.Check.V2.DomKeep (SameKeys)

namespace ConLecheX86.F2.Again

/-- The bytes found at the give-up in the stretches that the restart works on. -/
structure Found where
  /-- the state block -/
  vs : List (BitVec 64)
  /-- the arena -/
  us : List (BitVec 32)
  /-- the four tables' slots -/
  sa : List (BitVec 32)
  sl : List (BitVec 32)
  sp : List (BitVec 32)
  sg : List (BitVec 64)

/-- An image with other units and other slots at the same places. -/
def refill (img : StoreImg2) (f : Found) : StoreImg2 :=
  { img with us := f.us, tapp := { img.tapp with slots := f.sa }, tlam := { img.tlam with slots := f.sl }, tpi := { img.tpi with slots := f.sp } }

/-- The bytes of the instantiation memo by its mask word. -/
def memoBytes (im : BitVec 64) : Nat := (((im >>> 4) + 1#64) <<< 4).toNat

variable [XHost]

/-- **What `cl_again` finds**: the view's places and sizes, the copy's words `ws`, the bytes found. -/
noncomputable def headOf (a : CallArgs) (q : FrontGhost (MMi a).I) (ws : List (BitVec 64)) (w : Saved) (v : BitVec 64) (f : Found) (Rst : SepProp) : HeadArgs where
  S := Wof a
  B := ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a
  ws := ws
  st := storeAt a q
  img0 := imgAt a q
  g0 := genAt a q
  img := refill (imgAt a q) f
  g := { genAt a q with slots := f.sg }
  tb := Wof a + BitVec.ofNat 64 bvarOff
  p0 := ws.getD 263 0#64
  s0 := ws.getD 256 0#64
  ib := ws.getD 115 0#64
  im := ws.getD 80 0#64
  n := memoBytes (ws.getD 80 0#64)
  Rst := Rst
  vs := f.vs
  v := v
  w := w
  top := ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a

/-- **What is given of the two memories.** `W`: what the first fold may write, all of it in the call's work region; `hF`: the frame of the first fold beside the region from
`Wof a` on, which need not name every byte outside. -/
structure GaveUp (a : CallArgs) (E : (MMi a).I.G → Prop) (q : FrontGhost (MMi a).I) (ws : List (BitVec 64)) (w : Saved) (v : BitVec 64) (W : Nat → Prop) (hF : Heap) (m0 mg : DataMem) : Prop where
  boot : BootOK a
  el : ElOK a
  slice : SliceOk a.work a.wlen
  /-- the view behind the reading -/
  front : m0 ⊨ FrontAt (MMi a).I E a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64) q ∗ anyHeap
  /-- the state block's words -/
  len : ws.length = 512
  block : m0 ⊨ (Wof a ↦₆₄* ws) ∗ anyHeap
  /-- the block's words with the stack's top and with the arena's place -/
  wtop : ws.getD 152 0#64 = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a
  warena : ws.getD 268 0#64 = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a
  region : m0 ⊨ memRegion (Wof a) (Lof a) ∗ exactly hF
  keys : SameKeys m0 mg
  out : SameOut W m0 mg
  /-- the first fold writes the call's work region alone, so outside it `m0` and `mg` agree; of the pad in front of the aligned base `Wof a` nothing is said -/
  inside : ∀ x : BitVec 64, W x.toNat → InRegion a.work a.wlen x
  may : MayWrite (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (storeAt a q) W
  /-- the frame of the first fold -/
  frame : hF.KMatches mg
  copy : mg ⊨ ((Wof a + 57737216#64) ↦₆₄* ws) ∗ anyHeap
  flag : mg ⊨ Flag (Wof a) v ∗ anyHeap
  vEq : v = ws.getD 273 0#64
  vne : v ≠ 0#64
  saved : mg ⊨ ExitCells (Wof a) w ∗ anyHeap

/-- **The facts that speak of no memory but the units at the give-up.** -/
structure HeadPure (a : CallArgs) (q : FrontGhost (MMi a).I) (ws : List (BitVec 64)) (mg : DataMem) : Prop where
  /-- the flag is set on the small map alone (`GaveUp.vEq`, `GaveUp.vne`) -/
  small : mapOf a = small (Lof a)
  /-- the places of the tables, by the small map -/
  tapp : (imgAt a q).tapp.base = Wof a + BitVec.ofNat 64 W_TAPP_SM ∧ (imgAt a q).tapp.lg ≤ C_TAPP_MAXLOG_SM
  tlam : (imgAt a q).tlam.base = Wof a + BitVec.ofNat 64 W_TLAM_SM ∧ (imgAt a q).tlam.lg ≤ C_TLAM_MAXLOG_SM
  tpi : (imgAt a q).tpi.base = Wof a + BitVec.ofNat 64 W_TPI_SM ∧ (imgAt a q).tpi.lg ≤ C_TPI_MAXLOG_SM
  tgen : (genAt a q).base = Wof a + BitVec.ofNat 64 W_TGEN_SM ∧ (genAt a q).lg ≤ C_TGEN_MAXLOG_SM
  bvar : (viewImg a q.g0).tv.bv.base = Wof a + BitVec.ofNat 64 bvarOff
  units : (imgAt a q).us.length ≤ smArenaLimit (Lof a)
  /-- the instantiation memo: its place and its bytes, by the block's words `S + 920` and `S + 640` -/
  memo : ws.getD 115 0#64 = Wof a + BitVec.ofNat 64 W_INST_SM
  memo64 : memoBytes (ws.getD 80 0#64) % 64 = 0
  memoPos : 64 ≤ memoBytes (ws.getD 80 0#64)
  memoLe : memoBytes (ws.getD 80 0#64) ≤ 16777216
  /-- the store behind the reading and its image -/
  imgs : GenImgsOK2 (storeAt a q) (imgAt a q) (genAt a q)
  zero : ZeroOK2 (imgAt a q) (genAt a q)
  tiled : TiledTo2 (storeAt a q) (imgAt a q).us (storeAt a q).top
  marks : ConLecheX86.F2.Compose.FrPost.FrontMarked.FrontMarks (storeAt a q)
  halves : HalvesZero (storeAt a q) (imgAt a q).us
  /-- the units at the give-up -/
  same : ∀ us, us.length = (imgAt a q).us.length → mg ⊨ X86WP.Heap.pointsToWords32 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) us ∗ anyHeap →
    SameBut (storeAt a q) (storeAt a q).top (imgAt a q).us us

/-- **From the give-up to the head of `cl_again`**, at the host that may write the whole work region: what `again_runs` asks, and the memory is what `cl_again` works on beside all its other bytes. -/
def GiveUpHead (a : CallArgs) : Prop :=
  ∀ (E : (MMi a).I.G → Prop) (q : FrontGhost (MMi a).I) (ws : List (BitVec 64)) (w : Saved) (v : BitVec 64) (W : Nat → Prop) (hF : Heap) (m0 mg : DataMem) (t : MachineData),
    GaveUp a E q ws w v W hF m0 mg → HeadPure a q ws mg → WrOK (Wof a) (Lof a) → RdOK w.ersp 8 →
    t.regs.r14.toBitVec = Wof a → t.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a → t.df = false →
    ∃ (f : Found) (Rst : SepProp) (hX : Heap), (headOf a q ws w v f Rst).OK t ∧ (headOf a q ws w v f Rst).mem.holds hX ∧ hX.KMatches mg ∧
      (∀ x, hX.phys x ≠ none → InRegion (Wof a) (Lof a) x) ∧ mg ⊨ (headOf a q ws w v f Rst).mem ∗ exactly (hX.outside mg) ∧
      ∃ r : Heap, Rst = exactly r

end ConLecheX86.F2.Again
