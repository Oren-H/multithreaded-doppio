import ConLecheX86.F2.FlushCone.Cap16.TopIndStep
import ConLecheX86.F2.FlushCone.Cap16.TopIndZ
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.TopListRen
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.PromoteZero
import ConLecheX86.F2.FlushCone.Cap16.TopIndPhase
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
import ConLecheX86.FlushCone.Cap16.TopIndMem

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16.Top (frame Saved)
open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.TopValue (Spat)
open ConLecheX86.Prove.Cap16.TopValue (rsp40 rsp48)

/-! ## Halves as `u32At` reads them -/

/-! ## The header reads -/

/-! ## The list's hole -/

/-! ## The list call -/

variable [XHost]

/-- **What a list call does not touch**: the return cell and the saved words of the entry, `ListHole`, the
zone's top and limit words, the scan word, and the caller's frame. -/
def FrL {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (off : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    (ConLecheX86.Prove.Cap16.TopInd.ListHole t.regs.r14.toBitVec gh.e off (u32At gh.e.ews off 0) ∗ PromoTopCell t.regs.r14.toBitVec x.P ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ R)

/-- The cells of `listC`'s `pre` (at `hs`) or `post` (at `hs'`, `img'`, `vi'`), at the arm's ghost. -/
abbrev LCells {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) (off : Nat) (B S r : BitVec 64) (img : StoreImg2)
    (vi : V.Img) (hs : List (BitVec 32)) : SepProp :=
  (listArgs x gh off).toRunArgs.toGoArgs.cells B S img vi r ∗
    ((S + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ (listArgs x gh off).eb) ∗
    (((listArgs x gh off).eb + BitVec.ofNat 64 (8 * (listArgs x gh off).off)) ↦₃₂
      BitVec.ofNat 32 (listArgs x gh off).hs.length) ∗
    ConLecheX86.Prove.Store.pointsToWords32
      ((listArgs x gh off).eb + BitVec.ofNat 64 (8 * (listArgs x gh off).off + 4)) hs

/-- **The cells at a list call**: `Top.Mem` at the ghost is `listC`'s `pre` at `listArgs` (the callee's
`rsp` is the arm's less 8), the callee's return cell, and `FrL`. -/
theorem call_mem_list {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData)
    (gh : Ghost V) (off : Nat) (hb : 2 * off + 1 + u32At gh.e.ews off 0 ≤ 2 * gh.e.ews.length)
    (hlim : gh.img.limit = x.pl) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    Spat x R ra t gh ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        (LCells x gh off t.regs.r15.toBitVec t.regs.r14.toBitVec
            (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) gh.img gh.vi (listHs gh.e.ews off) ∗
          FrL x R ra t gh off) := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by omega)
  have h48 := rsp48 t.regs.rsp.toBitVec (by omega)
  simp only [Spat, FrL, LCells, listArgs, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, ConLecheX86.F2.Prove.Cap16.Top.Mem, ZoneCells,
    ConLecheX86.Prove.F5c.StackCells, hlim, O_ENV_BASE]
  rw [env_carve _ gh.e (2 * off + 1) (u32At gh.e.ews off 0) (by omega),
    ConLecheX86.Prove.Cap16.TopInd.hole_list _ gh.e off _ hb, ConLecheX86.Prove.Cap16.TopInd.cnt_eq gh.e.ews off hb, ConLecheX86.Prove.Cap16.TopInd.addr_hs,
    memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; omega), h48]
  unfold listHs
  xent

/-- **The cells after a list call**: the callee's post cells at `img'`, `vi'` with the handles `hs'`, its return
cell and `FrL` are `Top.Mem` at `afterList`. -/
theorem ret_mem_list {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData)
    (gh : Ghost V) (k0 : Nat) (row : (Handle → Handle) → CInfoH) (off : Nat)
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (hs' : List (BitVec 32))
    (hb : 2 * off + 1 + u32At gh.e.ews off 0 ≤ 2 * gh.e.ews.length)
    (hlen : hs'.length = u32At gh.e.ews off 0)
    (hlim : gh.img.limit = x.pl) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        (LCells x gh off t.regs.r15.toBitVec t.regs.r14.toBitVec
            (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) img' vi' hs' ∗
          FrL x R ra t gh off) ⊢
      Spat x R ra t (afterList gh k0 row off st' img' vi' hs') := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by omega)
  have h48 := rsp48 t.regs.rsp.toBitVec (by omega)
  have hb' : 2 * off + 1 + hs'.length ≤ 2 * gh.e.ews.length := by rw [hlen]; exact hb
  simp only [Spat, FrL, LCells, afterList, listArgs, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, ConLecheX86.F2.Prove.Cap16.Top.Mem, ZoneCells,
    ConLecheX86.Prove.F5c.StackCells, hlim, O_ENV_BASE]
  rw [← env_fill _ gh.e (2 * off + 1) hs' hb', hlen, ConLecheX86.Prove.Cap16.TopInd.hole_list _ gh.e off _ hb, ConLecheX86.Prove.Cap16.TopInd.cnt_eq gh.e.ews off hb,
    ConLecheX86.Prove.Cap16.TopInd.addr_hs,
    memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; omega), h48]
  xent

end ConLecheX86.F2.Prove.Cap16.TopInd
