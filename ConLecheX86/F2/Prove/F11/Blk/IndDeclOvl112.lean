import ConLecheX86.Prove.F11.TierLendXW
import ConLecheX86.Prove.F11.Blk.IndDeclSmall
import ConLecheX86.Prove.F11.Blk.IndDeclForms
import ConLecheX86.Prove.F11.Blk.Install
import ConLecheX86.Prove.F11.Blk.InstallOvl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.InstallFlagsX
import ConLecheX86.F2.Prove.F11.Blk.InstallLemmas
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells COVL)

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

/-! ## (A) The cell out of the environment's cells -/

/-- ENV's cells WITHOUT the overlay-count cell `S_OVL_N` (`S + 536`): the two top cells of `envCells_split` and `envRest` minus that one cell. -/
def envNoOvl (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

theorem envCells_ovl (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = (((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ envNoOvl S e) := by
  rw [IPfx.envCells_split]
  simp only [IPfx.envRest, envNoOvl]
  ac_rfl

/-! ## (B) The cell out of the tier's cells and out of the caller's assertion -/

section Tier

variable {W : ConLecheX86.F2.Prove.F7.KView} {Kn : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK Kn I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

/-- The overlay's constant count of a knot image at the tier `Drv.tierE`. -/
def ovlOf (x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V) : Nat := (x.env : EnvImg).n

variable (W Kn I hI hN) in
/-- The tier's cells WITHOUT the overlay-count cell: `KCells` with `envNoOvl` in
place of the environment's cells (at `Drv.tierE` the view's `envCells` is `EnvCells`, by `rfl`). -/
def kCellsNoOvl (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V) : SepProp :=
  StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V.T.cells S x.tv ∗ envNoOvl S (x.env : EnvImg) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V.keptCells S B x.kept

theorem kCells_ovl (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V) :
    F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V S B x =
      (((S + 536#64) ↦₆₄ BitVec.ofNat 64 (ovlOf x)) ∗ kCellsNoOvl W Kn I hI hN S B x) := by
  have h : EnvCells S (x.env : EnvImg) =
      (((S + 536#64) ↦₆₄ BitVec.ofNat 64 (x.env : EnvImg).n) ∗ envNoOvl S (x.env : EnvImg)) :=
    envCells_ovl S (x.env : EnvImg)
  have h2 := congrArg (fun E => StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V.T.cells S x.tv ∗ E ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V.keptCells S B x.kept) h
  refine Eq.trans h2 ?_
  show _ = (((S + 536#64) ↦₆₄ BitVec.ofNat 64 (x.env : EnvImg).n) ∗ (StoreCells2 B S x.img ∗
    (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V.T.cells S x.tv ∗ envNoOvl S (x.env : EnvImg) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V.keptCells S B x.kept))
  ac_rfl

/-- **The caller's assertion with `S_OVL_N` carved out**: `IAt` with
`kCellsNoOvl` in place of `KCells`; the channel `xc` and the frame `F` are parameters, untouched. This is
`tail4`'s / `tail5`'s `P`. -/
def IAtOvl {β : Type} (y : IArgs (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) β) (x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V) (φ : Nat)
    (rt : BitVec 64) (xc : SepProp) (r : BitVec 64) (F : SepProp) : SepProp :=
  kCellsNoOvl W Kn I hI hN y.S y.B x ∗ KnotWords y.S y.lim φ false ∗ IbRoom y.S y.rb rt y.rl ∗ xc ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗ F

/-- **(B) at the caller's assertion**, an equality: `IAt = S_OVL_N ∗ IAtOvl`. -/
theorem iat_ovl {β : Type} (y : IArgs (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) β) (x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V)
    (φ : Nat) (rt : BitVec 64) (xc : SepProp) (r : BitVec 64) (F : SepProp) :
    IAt (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) y x φ rt xc r F =
      (((y.S + 536#64) ↦₆₄ BitVec.ofNat 64 (ovlOf x)) ∗ IAtOvl y x φ rt xc r F) := by
  have h := congrArg (fun K => K ∗ KnotWords y.S y.lim φ false ∗ IbRoom y.S y.rb rt y.rl ∗ xc ∗
      memRegion y.lo (r.toNat - y.lo.toNat) ∗ F) (kCells_ovl y.S y.B x)
  refine Eq.trans h ?_
  show _ = (((y.S + 536#64) ↦₆₄ BitVec.ofNat 64 (ovlOf x)) ∗ (kCellsNoOvl W Kn I hI hN y.S y.B x ∗
    KnotWords y.S y.lim φ false ∗ IbRoom y.S y.rb rt y.rl ∗ xc ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F))
  ac_rfl

/-- **`tail4`'s / `tail5`'s `hmem`** with `P := IAtOvl ..`: the cell at `r14 + 536` with the count, beside the
rest, is the caller's assertion. -/
theorem iat_ovl_put {β : Type} {y : IArgs (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) β} {x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V}
    {φ : Nat} {rt : BitVec 64} {xc : SepProp} {r : BitVec 64} {F : SepProp} {r14 ovlN : BitVec 64}
    (h14 : r14 = y.S) (hv : ovlN = BitVec.ofNat 64 (ovlOf x)) :
    (((r14 + 536#64) ↦₆₄ ovlN) ∗ IAtOvl y x φ rt xc r F) ⊢ IAt (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) y x φ rt xc r F := by
  subst h14 hv
  rw [iat_ovl]
  exact entails_refl _

/-- **The carve, as an entailment** (left to right of `iat_ovl`). -/
theorem iat_ovl_take {β : Type} {y : IArgs (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) β} {x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V}
    {φ : Nat} {rt : BitVec 64} {xc : SepProp} {r : BitVec 64} {F : SepProp} :
    IAt (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN) y x φ rt xc r F ⊢
      (((y.S + 536#64) ↦₆₄ BitVec.ofNat 64 (ovlOf x)) ∗ IAtOvl y x φ rt xc r F) := by
  rw [iat_ovl]
  exact entails_refl _

/-! ## The count arithmetic -/

/-- The view's `EnvRep` at a represented image. -/
theorem envRep_of {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V} {σ : RState}
    (hrep : KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe x σ) :
    F2.Prove.Env.EnvRep σ.store fe x.img (x.env : EnvImg) :=
  (hrep.2.2.1 : EnvOKW fe σ.store x.img x.env).rep

/-- The count is at most `COVL = 2^20`. -/
theorem ovl_le {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V} {σ : RState}
    (hrep : KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe x σ) : ovlOf x ≤ COVL :=
  (envRep_of hrep).n_le

/-- The count read as a word is the count (`tail5`'s `hj0` once `j0 := ovlOf x`). -/
theorem ovl_toNat {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V} {σ : RState}
    (hrep : KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe x σ) : (BitVec.ofNat 64 (ovlOf x)).toNat = ovlOf x := by
  have h := ovl_le hrep
  unfold COVL at h
  rw [BitVec.toNat_ofNat]
  omega

/-- The count is the length of the view's overlay. -/
theorem ovl_len {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V} {σ : RState}
    (hrep : KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe x σ) : fe.ovl.length = ovlOf x :=
  (envRep_of hrep).ovl_len

/-- After the install (`ib_install` answers at the view `fe.pushAll cs`) the count is the old one plus `|cs|`. -/
theorem ovl_after {fe : EnvV} {cs : List CInfoH} {x x' : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V} {σ σ' : RState}
    (hrep : KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe x σ)
    (hrep' : KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V (EnvV.pushAll cs fe) x' σ') :
    ovlOf x' = ovlOf x + cs.length := by
  have h1 := ovl_len hrep
  have h2 := ovl_len hrep'
  rw [iovl_pushAll_ovl, List.length_append, List.length_reverse] at h2
  omega

/-- **`tail5`'s `hn`**: the count after the install minus the count before it, as words, is `|cs|`. -/
theorem ovl_sub {fe : EnvV} {cs : List CInfoH} {x x' : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V} {σ σ' : RState}
    (hrep : KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V fe x σ)
    (hrep' : KRep (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V (EnvV.pushAll cs fe) x' σ') :
    (BitVec.ofNat 64 (ovlOf x') - BitVec.ofNat 64 (ovlOf x)).toNat = cs.length := by
  have ha := ovl_after hrep hrep'
  have hl := ovl_le hrep'
  unfold COVL at hl
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha]
  omega

end Tier

/-! ## (C) The cell is readable -/

/-- **(C)** `S_OVL_N` is readable at every knot view, from the store's access facts (`WrOK S 4096`). -/
theorem rd536 {V : ConLecheX86.F2.Prove.F7.KView} {S B : BitVec 64} {x : KImg V} (h : KAcc V S B x) : RdOK (S + 536#64) 8 :=
  RdOK.of_wr (h.1.1.sub 536 8 (by decide))

theorem rd536_of_acc (W : ConLecheX86.F2.Prove.F7.KView) (Kn : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK Kn I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) {S B : BitVec 64}
    {x : KImg (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V} (hacc : KAcc (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V S B x) : RdOK (S + 536#64) 8 :=
  rd536 hacc

/-! ## (D) The side conditions across `afterCall` -/

section After

variable (s s' : MachineData)

theorem rsp_afterCall : (afterCall s s').regs.rsp = s.regs.rsp := rfl

variable {s s'}

end After

end ConLecheX86.F2.Prove.F11.Blk
