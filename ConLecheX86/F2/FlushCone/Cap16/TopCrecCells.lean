import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.FlushCone.Cap16.TopIndCells
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.FlushCone.Cap16.TopCrecCells

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopCrec

open ConLecheX86.Prove.Cap16.Top (code Cut mapCv TabRow IsMapH isMapH_mapH not_isMapH_mapCv not_isMapH_id c5Of_setHalves_out frame Saved)
open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue (sat_open4 wpS_open4 addr20 rsp40 rsp48)
open_if_ns ConLecheX86.F2.Prove.Cap16.TopValue

variable [XHost]

def faO {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) (off : Nat) (h : BitVec 32) : FieldArgs V :=
  { src := x.st, sus := gh.sc, st := gh.st, img := gh.img, vi := gh.vi, sb := x.sb, lim := x.lim,
    lo := x.lo, lr := x.lr, a := gh.e.eb + BitVec.ofNat 64 (8 * gh.i), off := off, h := h }

/-- What a field call at half `j` does not touch. -/
def FrO {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (j : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    (EnvHole t.regs.r14.toBitVec gh.e j 1 ∗ PromoTopCell t.regs.r14.toBitVec x.P ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ R)

/-- **The cells at a field call**: `Top.Mem` is the callee's `pre` at half `j`, its return cell, and the
frame. -/
theorem call_memO {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (off j : Nat) (hj : j < 2 * gh.e.ews.length)
    (ha : gh.e.eb + BitVec.ofNat 64 (4 * j) = gh.e.eb + BitVec.ofNat 64 (8 * gh.i) + BitVec.ofNat 64 off)
    (hlim : gh.img.limit = x.pl) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    Spat x R ra t gh ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        ((faO x gh off ((halves gh.e.ews).getD j 0)).toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec
            gh.img gh.vi (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) ∗
          (((faO x gh off ((halves gh.e.ews).getD j 0)).a +
            BitVec.ofNat 64 (faO x gh off ((halves gh.e.ews).getD j 0)).off) ↦₃₂
              (faO x gh off ((halves gh.e.ews).getD j 0)).h)) ∗ FrO x R ra t gh j := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by lia)
  have h48 := rsp48 t.regs.rsp.toBitVec (by lia)
  simp only [Spat, FrO, faO, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, ConLecheX86.F2.Prove.Cap16.Top.Mem, ZoneCells, ConLecheX86.Prove.F5c.StackCells, hlim]
  rw [env_carve1 _ gh.e j hj, ha,
    memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; lia), h48]
  xent

/-- **The cells after a field call**: the callee's post cells, its return cell and the frame are `Top.Mem` at
any ghost `gh'` with the callee's images and the ENV cells of the half written back. -/
theorem ret_memO {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (off j : Nat) (h0 : BitVec 32) (gh' : Ghost V) (img' : StoreImg2) (vi' : V.Img) (h' : BitVec 32)
    (hj : j < 2 * gh.e.ews.length)
    (ha : gh.e.eb + BitVec.ofNat 64 (4 * j) = gh.e.eb + BitVec.ofNat 64 (8 * gh.i) + BitVec.ofNat 64 off)
    (hlim : gh.img.limit = x.pl) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (himg : gh'.img = img') (hvi : gh'.vi = vi')
    (he : EnvCells t.regs.r14.toBitVec (gh.e.setHalves j [h']) = EnvCells t.regs.r14.toBitVec gh'.e)
    (hsc : gh'.sc = gh.sc := by rfl) :
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        ((faO x gh off h0).toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi'
            (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) ∗
          (((faO x gh off h0).a + BitVec.ofNat 64 (faO x gh off h0).off) ↦₃₂ h')) ∗ FrO x R ra t gh j ⊢
      Spat x R ra t gh' := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by lia)
  have h48 := rsp48 t.regs.rsp.toBitVec (by lia)
  simp only [Spat, FrO, faO, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, ConLecheX86.F2.Prove.Cap16.Top.Mem, ZoneCells, ConLecheX86.Prove.F5c.StackCells, hlim, himg,
    hvi, hsc]
  rw [← he, ← env_fill1 _ gh.e j h' hj, ha,
    memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; lia), h48]
  xent

/-! ## The end test's read -/

/-- `Spat` without the `S_ENV_TOP` word. -/
def HoleT {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img ∗ V.cells t.regs.r14.toBitVec gh.vi ∗
      LitCell t.regs.r14.toBitVec x.lr ∗ ConLecheX86.Prove.Env.EnvCellsR t.regs.r14.toBitVec gh.e ∗
      PromoTopCell t.regs.r14.toBitVec x.P ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
      ConLecheX86.Prove.F5c.StackCells x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗
      ScratchCells2 t.regs.r15.toBitVec x.pl (gh.sc.cur gh.vi)) ∗ R)

/-- **The `S_ENV_TOP` word in front** (the end test's `cmpq 1256(%r14), %r12`). -/
theorem frontT {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) :
    Spat x R ra t gh =
      (((t.regs.r14.toBitVec + 1256#64) ↦₆₄ (gh.e.eb + BitVec.ofNat 64 (8 * gh.e.et))) ∗
        HoleT x R ra t gh) := by
  simp only [Spat, ConLecheX86.F2.Prove.Cap16.Top.Mem, HoleT]
  rw [ConLecheX86.Prove.Env.EnvCells_top]
  apply SepProp.Entails.antisymm <;> xent

def Hole0 {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img ∗ V.cells t.regs.r14.toBitVec gh.vi ∗
      LitCell t.regs.r14.toBitVec x.lr ∗
      (ConLecheX86.Prove.Cap16.TopCrec.EnvRestT t.regs.r14.toBitVec gh.e ∗
        (ConLecheX86.Prove.Store.pointsToWords32 gh.e.eb ((halves gh.e.ews).take (2 * gh.i)) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (gh.e.eb + BitVec.ofNat 64 (4 * (2 * gh.i + 2)))
            ((halves gh.e.ews).drop (2 * gh.i + 2)))) ∗
      PromoTopCell t.regs.r14.toBitVec x.P ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
      ConLecheX86.Prove.F5c.StackCells x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗
      ScratchCells2 t.regs.r15.toBitVec x.pl (gh.sc.cur gh.vi)) ∗ R)

theorem front0 {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (hj : 2 * gh.i + 2 ≤ 2 * gh.e.ews.length) :
    Spat x R ra t gh =
      (((t.regs.r14.toBitVec + 1256#64) ↦₆₄ (gh.e.eb + BitVec.ofNat 64 (8 * gh.e.et))) ∗
        ((gh.e.eb + BitVec.ofNat 64 (8 * gh.i)) ↦₃₂ (halves gh.e.ews).getD (2 * gh.i) 0) ∗
        ((gh.e.eb + BitVec.ofNat 64 (8 * gh.i) + 4#64) ↦₃₂ (halves gh.e.ews).getD (2 * gh.i + 1) 0) ∗
        Hole0 x R ra t gh) := by
  have hl := length_halves gh.e.ews
  have ha : gh.e.eb + BitVec.ofNat 64 (4 * (2 * gh.i)) = gh.e.eb + BitVec.ofNat 64 (8 * gh.i) := by
    congr 2; lia
  simp only [Spat, ConLecheX86.F2.Prove.Cap16.Top.Mem, Hole0]
  rw [env_carve _ gh.e (2 * gh.i) 2 hj, ConLecheX86.Prove.Cap16.TopCrec.extract_two _ _ (by lia)]
  unfold EnvHole
  rw [ConLecheX86.Prove.Cap16.TopCrec.envRest_top, ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons,
    ConLecheX86.Prove.Store.pointsToWords32_nil, ha]
  apply SepProp.Entails.antisymm <;> xent

def Hole3 {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img ∗ V.cells t.regs.r14.toBitVec gh.vi ∗
      LitCell t.regs.r14.toBitVec x.lr ∗ EnvHole t.regs.r14.toBitVec gh.e (2 * gh.i + 3) 1 ∗
      PromoTopCell t.regs.r14.toBitVec x.P ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
      ConLecheX86.Prove.F5c.StackCells x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗
      ScratchCells2 t.regs.r15.toBitVec x.pl (gh.sc.cur gh.vi)) ∗ R)

theorem front3 {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (hj : 2 * gh.i + 3 < 2 * gh.e.ews.length) :
    Spat x R ra t gh =
      (((gh.e.eb + BitVec.ofNat 64 (8 * gh.i) + 12#64) ↦₃₂ (halves gh.e.ews).getD (2 * gh.i + 3) 0) ∗
        Hole3 x R ra t gh) := by
  have ha : gh.e.eb + BitVec.ofNat 64 (4 * (2 * gh.i + 3)) = gh.e.eb + BitVec.ofNat 64 (8 * gh.i) + 12#64 := by
    rw [BitVec.add_assoc]; congr 1
    change BitVec.ofNat 64 (4 * (2 * gh.i + 3)) = BitVec.ofNat 64 (8 * gh.i) + BitVec.ofNat 64 12
    rw [BitVec.ofNat_add_ofNat]; congr 1; lia
  simp only [Spat, ConLecheX86.F2.Prove.Cap16.Top.Mem, Hole3]
  rw [env_carve1 _ gh.e (2 * gh.i + 3) hj, ha]
  apply SepProp.Entails.antisymm <;> xent

end ConLecheX86.F2.Prove.Cap16.TopCrec
