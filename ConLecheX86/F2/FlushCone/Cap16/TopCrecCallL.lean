import ConLecheX86.F2.FlushCone.Cap16.TopCrecCells
import ConLecheX86.F2.FlushCone.Cap16.TopCrecList
import ConLecheX86.F2.FlushCone.Cap16.TopIndStep
import ConLecheX86.F2.FlushCone.Cap16.TopCrecHdr
import ConLecheX86.F2.FlushCone.Cap16.TopListRen
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.TopCanon
import ConLecheX86.F2.FlushCone.Cap16.TopIndPhase
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.FlushCone.Cap16.TopCrecCallL

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At ListAt listWords)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

open ConLecheX86.Prove.Cap16.Top (frame Saved)
open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.F2.Prove.Cap16.TopValue

variable [XHost]

/-- What a list call at offset `off` with `n` handles does not touch. -/
def FrL {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (off n : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    ((ConLecheX86.Prove.Cap16.TopCrec.EnvRestB t.regs.r14.toBitVec gh.e ∗
      (ConLecheX86.Prove.Store.pointsToWords32 gh.e.eb ((halves gh.e.ews).take (2 * off)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (gh.e.eb + BitVec.ofNat 64 (4 * (2 * off + (1 + n))))
          ((halves gh.e.ews).drop (2 * off + (1 + n))))) ∗
      PromoTopCell t.regs.r14.toBitVec x.P ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ R)

/-- **The cells at the list call**: `Top.Mem` is the callee's `pre` at `TopInd.listArgs`, its return cell, and
the frame. -/
theorem call_memL {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (off : Nat) (hj : 2 * off + 1 + u32At gh.e.ews off 0 ≤ 2 * gh.e.ews.length)
    (hlim : gh.img.limit = x.pl) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    ConLecheX86.F2.Prove.Cap16.TopValue.Spat x R ra t gh ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        ((ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).toRunArgs.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec
            gh.img gh.vi (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) ∗
          ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ (ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).eb) ∗
          (((ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).eb + BitVec.ofNat 64 (8 * (ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).off)) ↦₃₂
            BitVec.ofNat 32 (ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).hs.length) ∗
          (ConLecheX86.Prove.Store.pointsToWords32
            ((ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).eb + BitVec.ofNat 64 (8 * (ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).off + 4))
            (ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).hs)) ∗
        FrL x R ra t gh off (u32At gh.e.ews off 0) := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by lia)
  have h48 := rsp48 t.regs.rsp.toBitVec (by lia)
  have hn := ConLecheX86.Prove.Cap16.TopCrec.listHs_length gh.e.ews off hj
  simp only [ConLecheX86.F2.Prove.Cap16.TopInd.listArgs]
  rw [hn, ConLecheX86.Prove.Cap16.TopCrec.count_half]
  simp only [ConLecheX86.F2.Prove.Cap16.TopValue.Spat, FrL, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, ConLecheX86.F2.Prove.Cap16.Top.Mem, ZoneCells, ConLecheX86.Prove.F5c.StackCells, hlim,
    TopInd.listHs, O_ENV_BASE]
  rw [env_carve_list _ gh.e off (u32At gh.e.ews off 0) hj]
  unfold EnvHole
  rw [ConLecheX86.Prove.Cap16.TopCrec.envRest_base,
    memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; lia), h48]
  xent

/-- **The cells after the list call**: the callee's post cells, its return cell and the frame are `Top.Mem` at
any ghost `gh'` with the callee's images and ENV with the handle halves rewritten. -/
theorem ret_memL {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (off : Nat) (gh' : Ghost V) (img' : StoreImg2) (vi' : V.Img) (hs' : List (BitVec 32))
    (hj : 2 * off + 1 + u32At gh.e.ews off 0 ≤ 2 * gh.e.ews.length)
    (hlen' : hs'.length = u32At gh.e.ews off 0)
    (hlim : gh.img.limit = x.pl) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (himg : gh'.img = img') (hvi : gh'.vi = vi') (he : gh'.e = gh.e.setHalves (2 * off + 1) hs')
    (hsc : gh'.sc = gh.sc := by rfl) :
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        ((ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).toRunArgs.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec
            img' vi' (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) ∗
          ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ (ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).eb) ∗
          (((ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).eb + BitVec.ofNat 64 (8 * (ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).off)) ↦₃₂
            BitVec.ofNat 32 (ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).hs.length) ∗
          (ConLecheX86.Prove.Store.pointsToWords32
            ((ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).eb + BitVec.ofNat 64 (8 * (ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x gh off).off + 4)) hs')) ∗
        FrL x R ra t gh off (u32At gh.e.ews off 0) ⊢
      ConLecheX86.F2.Prove.Cap16.TopValue.Spat x R ra t gh' := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by lia)
  have h48 := rsp48 t.regs.rsp.toBitVec (by lia)
  have hn := ConLecheX86.Prove.Cap16.TopCrec.listHs_length gh.e.ews off hj
  simp only [ConLecheX86.F2.Prove.Cap16.TopInd.listArgs]
  rw [hn, ConLecheX86.Prove.Cap16.TopCrec.count_half]
  simp only [ConLecheX86.F2.Prove.Cap16.TopValue.Spat, FrL, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, ConLecheX86.F2.Prove.Cap16.Top.Mem, ZoneCells, ConLecheX86.Prove.F5c.StackCells, hlim, himg, hvi, hsc, he,
    O_ENV_BASE]
  rw [← ConLecheX86.Prove.Cap16.TopCrec.envImg_setHalves_cons_self _ _ _ (by lia), ← env_fill_list _ gh.e off hs' (by lia)]
  unfold EnvHole
  rw [ConLecheX86.Prove.Cap16.TopCrec.envRest_base, hlen',
    memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; lia), h48]
  xent

/-! ## What the registers read, as the model reads it -/

/-- The level list's offset, as `movl 12(%rbx)` reads it: half `2 o + 3`. -/
theorem lpsOff_half {V : Tables2} (gh : Ghost V) :
    lpsOff gh = ((halves gh.e.ews).getD (2 * gh.i + 3) 0).toNat := by
  unfold lpsOff; rw [getD_halves _ (gh.i + 1), TopValue.fld_hi, show 2 * (gh.i + 1) + 1 = 2 * gh.i + 3 by lia]

theorem list_hdr {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtType x gh)
    {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i)
    (hp0 : lpsOff gh = 0 → c.cv.lps = []) {vs : List (BitVec 32)} (hlenL : vs.length = c.cv.lps.length)
    (q : Nat) (hq : q < gh.i + 6) :
    (setHalves gh.e.ews (lpsJ gh) vs).getD q 0 = gh.e.ews.getD q 0 := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (rowT gh.rho c) := by rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  have htl := hinv.tails k0 _ gh.i hrow ho
  have hlps : (rowT gh.rho c).cv.lps = c.cv.lps := by simp [rowT]
  have hLA : ListAt gh.e.ews gh.e.et (lpsOff gh) c.cv.lps := by
    have := hcrec.2.2.1; rw [hlps] at this; exact this
  have hIT : InTile gh.e.ews gh.i (lpsOff gh) (listWords c.cv.lps.length) := by
    have := htl.2.1; rw [hlps] at this; exact this
  have hj : lpsJ gh + vs.length ≤ 2 * gh.e.ews.length := by
    have h1 := hLA.1; have h2 := hinv.rep.et_le
    simp only [lpsJ, listWords] at h1 ⊢; lia
  by_cases he : c.cv.lps = []
  · have hv0 : vs = [] := List.eq_nil_of_length_eq_zero (by simp [hlenL, he])
    subst hv0
    exact ConLecheX86.Prove.Cap16.TopCrec.setHalves_nil_getD _ _ (by simpa using hj) q
  · have hne : lpsOff gh ≠ 0 := fun h0 => he (hp0 h0)
    have h6 : gh.i + 6 ≤ lpsOff gh := by
      rcases hIT with h | ⟨h, _⟩ | h
      · unfold listWords at h; lia
      · exact absurd h hne
      · exact h.1
    refine getD_setHalves_out _ _ _ hj q ?_
    simp only [lpsJ]; lia

end ConLecheX86.F2.Prove.Cap16.TopCrec
