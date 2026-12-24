import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.FlushCone.Cap16.PromoteTopEntry
import ConLecheX86.Prove.F11.Tac

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells u32At kindOf crecSize)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)

namespace ConLecheX86.F2.Prove.Cap16.Top.Entry

open ConLecheX86.Prove.Cap16 (O_PROMO_TOP O_PROMO_LIMIT O_SCR_BASE O_ENV_SCAN PromoTopCell ZoneCells ScanCell
  promoNeed)
open ConLecheX86.Prove.Cap16.Top (code Cut Saved frame)
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open ConLecheX86.F2.Prove.Cap16.TopValue (sat_close_body Spat)

variable [XHost]

def entryGhost {V : Tables2} (x : PromoArgs2 V) (sc : Scr V) : Ghost V where
  st := { x.stc with cap := x.pl }
  img := zoneImg x
  vi := x.vi
  e := x.e
  V := x.fe.base
  rho := id
  i := x.ss
  sc := sc

/-- **The entry image's units, cut at the zone's end**: the makers' arena and the scratch tier beside it. -/
theorem arena_split {V : Tables2} (B : BitVec 64) (x : PromoArgs2 V)
    (hpl : x.pl ≤ x.img.us.length) :
    X86WP.Heap.pointsToWords32 B x.img.us =
      X86WP.Heap.pointsToWords32 B (zoneImg x).us ∗ ScratchCells2 B x.pl (scrW x) := by
  show _ = X86WP.Heap.pointsToWords32 B (x.img.us.take x.pl) ∗
    X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * x.pl)) (x.img.us.drop x.pl)
  have hlen : (x.img.us.take x.pl).length = x.pl := by
    rw [List.length_take]; lia
  have key := X86WP.Heap.WordList.words32_append B (x.img.us.take x.pl) (x.img.us.drop x.pl)
  rw [List.take_append_drop, hlen] at key
  exact key

/-- **The store cells at the entry, with the arena split off.** The two header words still hold the ENTRY
image's top and limit -- the block writes the zone's over them -- so this is the form the stepping starts
from, not the form the cut asks for. -/
theorem store_split {V : Tables2} (B S : BitVec 64) (x : PromoArgs2 V)
    (hpl : x.pl ≤ x.img.us.length) :
    StoreCells2 B S x.img = ScratchCells2 B x.pl (scrW x) ∗
      (X86WP.Heap.pointsToWords32 B (zoneImg x).us ∗ ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
        ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
        HotCellsApp2 S x.img.tapp ∗
        HotCellsLam2 S x.img.tlam ∗
        HotCellsPi2 S x.img.tpi) := by
  simp only [StoreCells2]
  rw [arena_split B x hpl]
  ac_rfl

/-- **The store cells at the cut**: the same units with the zone's top and limit in the two header words.
`zoneImg`'s three table images are the entry's, so the hot cells are untouched. -/
theorem store_zone {V : Tables2} (B S : BitVec 64) (x : PromoArgs2 V) :
    StoreCells2 B S (zoneImg x) =
      X86WP.Heap.pointsToWords32 B (zoneImg x).us ∗ ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.P) ∗
        ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.pl) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.pl - 3)) ∗
        HotCellsApp2 S x.img.tapp ∗
        HotCellsLam2 S x.img.tlam ∗
        HotCellsPi2 S x.img.tpi := rfl

/-! ## The model side, as one premised obligation -/

def EntryInv {V : Tables2} (x : PromoArgs2 V) (sc : Scr V) : Prop :=
  SrcIs V x.st x.sb sc → sc.old = scrW x →
  (∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us) →
    AfterRehash2 x → BeforeRehash2 x → ZoneOK2 x → EnvAtBoundary2 x → CutStoreOK2 x →
      ArenaOK2 x.st x.img.us → PayloadOK2 x.st x.img.us → LitResOK x.st x.lr →
        Inv x (entryGhost x sc) (fun _ c => c) (fun _ => [])

/-! ## The region -/

set_option maxHeartbeats 4000000 in
theorem entry_region (V : Tables2)
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (hinv0 : ∀ (x : PromoArgs2 V) (sc : Scr V), EntryInv x sc) : EntryRegion V := by
  intro x hsrc R ra t
  obtain ⟨sc, hsc, hold, hcur⟩ := hsrc
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargs, hacc, hal⟩ := id hpre
  obtain ⟨hafter, hbefore, hzone, henv, hcut, harena0, hpay0, hlr, hfit⟩ := id hargs
  obtain ⟨hsacc, hvacc, henvacc, harea⟩ := id hacc
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hbx : s.regs.rbx = t.regs.rbx := by rw [hregs]
  have hbp : s.regs.rbp = t.regs.rbp := by rw [hregs]
  have h12 : s.regs.r12 = t.regs.r12 := by rw [hregs]
  have h13 : s.regs.r13 = t.regs.r13 := by rw [hregs]
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have h15 : s.regs.r15 = t.regs.r15 := by rw [hregs]
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by
    have := hfit.2; simp only [promoNeed] at this; rw [hsp]; exact Nat.le_trans (by lia) this
  have hrlt := s.regs.rsp.toBitVec.isLt
  have harea' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact harea
  have hsw : WrOK x.lo (s.regs.rsp.toBitVec.toNat + 8 - x.lo.toNat) := harea'.2.2
  have hpl : x.pl ≤ x.img.us.length := by
    rw [harena0.len]
    exact hzone.zone_cap
  simp only [ConLecheX86.F2.Prove.Cap16.Top.EntMem, PromoTopCell, ZoneCells, ScanCell, O_PROMO_LIMIT,
    O_SCR_BASE, O_ENV_SCAN]
  rw [← h14, ← h15, ← hsp, store_split s.regs.r15.toBitVec s.regs.r14.toBitVec x hpl,
    ConLecheX86.Prove.Cap16.Top.Entry.area_frame40 h40]
  have hsacc' : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := hsacc
  rw [← h14, ← h15] at hsacc'
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hsacc'.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hsacc'.1
  have hpl32 : x.pl ≤ 2 ^ 32 := by
    have := harena0.len; have := hbefore.imgs.1.wf2.cap_le; lia
  have h88 : BitVec.ofNat 64 x.pl - 3#64 = BitVec.ofNat 64 (x.pl - 3) := by
    have h3 := hzone.app
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  xrun hk
  xcut Cut.crec
  · refine ⟨by xn h14, by xn h15, by xnormt; rw [hsp]; rfl, by xn hdf, hal, ?_, hargs, hacc⟩
    exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
  · refine sat_close_body (entryGhost x sc)
      ⟨hinv0 x sc hsc hold hP hafter hbefore hzone henv hcut harena0 hpay0 hlr, by xnormt; rfl, trivial, hvacc⟩ ?_
    simp only [Spat, entryGhost, ConLecheX86.F2.Prove.Cap16.Top.Mem, Saved, frame, PromoTopCell, ZoneCells,
      ScanCell, O_PROMO_LIMIT, O_SCR_BASE, O_ENV_SCAN, store_zone, hcur]
    rw [← h14, ← h15, ← hsp, ← hbx, ← hbp, ← h12, ← h13]
    rw [h88] at hm
    xnormt
    xsep hm
  ·
    show ConLecheX86.F2.Prove.Cap16.Top.Cut.meas x Cut.crec _ <
      ConLecheX86.F2.Prove.Cap16.Top.Cut.meas x Cut.entry _
    simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, ConLecheX86.F2.Prove.Cap16.Top.bytesLeft]
    have hfits := henv.env_fits
    have hss := hzone.scan
    have e : (x.e.eb + BitVec.ofNat 64 (8 * x.ss)).toNat = x.e.eb.toNat + 8 * x.ss := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    rw [e]
    lia

end ConLecheX86.F2.Prove.Cap16.Top.Entry
