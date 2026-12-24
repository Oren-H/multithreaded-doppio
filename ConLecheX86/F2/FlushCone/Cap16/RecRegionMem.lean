import ConLecheX86.FlushCone.Cap16.RecRegionMem
import ConLecheX86.F2.FlushCone.Cap16.RecRegionPure
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvAcc CRecOK crecSize kindOf KindAt u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.RecRegion118
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecRegion118
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.RecInv ConLecheX86.Prove.Cap16.RecMem
open_if_ns ConLecheX86.F2.Prove.Cap16.RecInv ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho
open ConLecheX86.Prove.Cap16.TopValue (rsp40 rsp48)
open ConLecheX86.F2.Prove.Cap16.TopValue (Spat)

variable [X86WP.XHost]

/-! ## ENV's cells without the base word -/

/-! ## The two reads -/

/-- `Top.Mem`'s memory with the header word's two halves out of ENV. -/
def Read0 {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img ∗ V.cells t.regs.r14.toBitVec gh.vi ∗
      LitCell t.regs.r14.toBitVec x.lr ∗ EnvHole t.regs.r14.toBitVec gh.e (2 * (gh.i + 4)) 2 ∗
      PromoTopCell t.regs.r14.toBitVec x.P ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
      ConLecheX86.Prove.F5c.StackCells x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗
      ScratchCells2 t.regs.r15.toBitVec x.pl (gh.sc.cur gh.vi)) ∗ R)

theorem read_out {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (B : BitVec 64) (hB : B = gh.e.eb + BitVec.ofNat 64 (8 * gh.i)) (h6 : gh.i + 5 ≤ gh.e.ews.length) :
    Spat x R ra t gh ⊢
      ((B + 36#64) ↦₃₂ (halves gh.e.ews).getD (2 * (gh.i + 4) + 1) 0) ∗
        ((B + 32#64) ↦₃₂ (halves gh.e.ews).getD (2 * (gh.i + 4)) 0) ∗ Read0 x R ra t gh := by
  have hl := length_halves gh.e.ews
  simp only [Spat, Read0, Top.Mem]
  rw [env_carve _ gh.e (2 * (gh.i + 4)) 2 (by lia), extract_two _ _ (by lia),
    ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons,
    ConLecheX86.Prove.Store.pointsToWords32_nil, addr36, addr32, hB]
  xent

/-- **And back.** -/
theorem read_in {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (B : BitVec 64) (hB : B = gh.e.eb + BitVec.ofNat 64 (8 * gh.i)) (h6 : gh.i + 5 ≤ gh.e.ews.length) :
    ((B + 36#64) ↦₃₂ (halves gh.e.ews).getD (2 * (gh.i + 4) + 1) 0) ∗
        ((B + 32#64) ↦₃₂ (halves gh.e.ews).getD (2 * (gh.i + 4)) 0) ∗ Read0 x R ra t gh ⊢
      Spat x R ra t gh := by
  have hl := length_halves gh.e.ews
  simp only [Spat, Read0, Top.Mem]
  rw [env_carve _ gh.e (2 * (gh.i + 4)) 2 (by lia), extract_two _ _ (by lia),
    ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons,
    ConLecheX86.Prove.Store.pointsToWords32_nil, addr36, addr32, hB]
  xent

/-! ## The call's ghost, its cells and its frame -/

def rA {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) : RulesArgs V :=
  { src := x.st, sus := gh.sc, st := gh.st, img := gh.img, vi := gh.vi, sb := x.sb, lim := x.lim,
    lo := x.lo, lr := x.lr, eb := gh.e.eb, off := pOf gh.e.ews gh.i,
    rs := rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i),
    fire := (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1,
    endA := gh.e.eb + BitVec.ofNat 64 (8 * (gh.i + crecSize gh.e.ews gh.i)) }

/-- What the call does not touch: the return cell and the saved words of the entry, ENV's rest `H`, the zone's
top and limit words, the scan word, and the caller's frame. -/
def FrR {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (H : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    (H ∗ PromoTopCell t.regs.r14.toBitVec x.P ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ R)

/-- **The cells at the call**: `Top.Mem` is the callee's `pre` (with the ENV cells `C`), its return cell and
the frame, whenever ENV's cells are the base word, `C` and the rest `H`. -/
theorem call_memR {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (C H : SepProp)
    (hE : EnvCells t.regs.r14.toBitVec gh.e = (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ gh.e.eb) ∗ (C ∗ H)))
    (hlim : gh.img.limit = x.pl) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    Spat x R ra t gh ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        (((rA x gh).toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img gh.vi
            (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) ∗
          ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ gh.e.eb) ∗ C) ∗ FrR x R ra t H) := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by lia)
  have h48 := rsp48 t.regs.rsp.toBitVec (by lia)
  simp only [Spat, FrR, rA, CallArgs.cells, Top.Mem, ZoneCells, ConLecheX86.Prove.F5c.StackCells, hlim,
    show BitVec.ofNat 64 O_ENV_BASE = 1248#64 from rfl]
  rw [hE, memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; lia), h48]
  xent

/-- **The cells after the call**: the callee's post cells (with the ENV cells `C'`), its return cell and the
frame are `Top.Mem` at a ghost `gh'` of the callee's images and of the ENV image `e'` the split fills. -/
theorem ret_memR {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh gh' : Ghost V)
    (C' H : SepProp) (img' : StoreImg2) (vi' : V.Img)
    (hE' : (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ gh.e.eb) ∗ (C' ∗ H)) = EnvCells t.regs.r14.toBitVec gh'.e)
    (himg : gh'.img = img') (hvi : gh'.vi = vi')
    (hlim : gh.img.limit = x.pl) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hsc : gh'.sc = gh.sc := by rfl) :
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        (((rA x gh).toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi'
            (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) ∗
          ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ gh.e.eb) ∗ C') ∗ FrR x R ra t H) ⊢
      Spat x R ra t gh' := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by lia)
  have h48 := rsp48 t.regs.rsp.toBitVec (by lia)
  simp only [Spat, FrR, rA, CallArgs.cells, Top.Mem, ZoneCells, ConLecheX86.Prove.F5c.StackCells, hlim,
    himg, hvi, hsc, show BitVec.ofNat 64 O_ENV_BASE = 1248#64 from rfl]
  rw [← hE', memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; lia), h48]
  xent

/-! ## The zero path's cells -/

/-- What the zero path does not touch: all of `Top.Mem` but the callee's return cell. -/
def FrZ {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img ∗ V.cells t.regs.r14.toBitVec gh.vi ∗
      LitCell t.regs.r14.toBitVec x.lr ∗ EnvCells t.regs.r14.toBitVec gh.e ∗
      PromoTopCell t.regs.r14.toBitVec x.P ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64).toNat - x.lo.toNat) ∗
      ScratchCells2 t.regs.r15.toBitVec x.pl (gh.sc.cur gh.vi)) ∗ R)

theorem call_memZ {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    Spat x R ra t gh ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗ (SepProp.emp ∗ FrZ x R ra t gh) := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by lia)
  have h48 := rsp48 t.regs.rsp.toBitVec (by lia)
  simp only [Spat, FrZ, Top.Mem, ConLecheX86.Prove.F5c.StackCells]
  rw [memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; lia), h48]
  xent

theorem ret_memZ {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh gh' : Ghost V)
    (himg : gh'.img = gh.img) (hvi : gh'.vi = gh.vi) (he : gh'.e = gh.e)
    (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hsc : gh'.sc = gh.sc := by rfl) :
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗ (SepProp.emp ∗ FrZ x R ra t gh) ⊢
      Spat x R ra t gh' := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by lia)
  have h48 := rsp48 t.regs.rsp.toBitVec (by lia)
  simp only [Spat, FrZ, Top.Mem, ConLecheX86.Prove.F5c.StackCells, himg, hvi, hsc, he]
  rw [memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; lia), h48]
  xent

/-! ## ENV's three splits -/

end ConLecheX86.F2.Prove.Cap16.RecRegion118
