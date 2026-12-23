import ConLecheX86.F2.Prove.F11.TierLendXW
import ConLecheX86.F2.Prove.F11.TierLendXWP
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.Prove.F11.IbRoomPos
import ConLecheX86.Prove.F11.Blk.IndDeclSmall
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Blk.InstallLendF
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

/-- A word record owns no read-only cell. -/
theorem wrCells_noRO : ∀ W : WR, SepProp.NoRO (WRCells W)
  | [] => SepProp.NoRO.emp
  | _ :: W => (SepProp.NoRO.pointsToWords64 _ _).sepConj (wrCells_noRO W)

/-- **`ib_install`'s writable channel**: the table words `q ↦₆₄* qws`, which `Lends` cannot carry (`Lends Own Lent`
asks `Lent` to hold on the READ-ONLY image of `Own`). -/
def inWr (T : TierI) (a : IArgs T InA) : SepProp := a.a.q ↦₆₄* a.a.qws

theorem inWr_noRO (T : TierI) (a : IArgs T InA) : SepProp.NoRO (inWr T a) :=
  SepProp.NoRO.pointsToWords64 _ _

theorem inWr_xcells (T : TierI) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T InA) :
    (inSig FA nd).xcells a.a ⊢ inWr T a ∗ anyHeap := by
  simp only [inSig, inWr]
  refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap (ROCells a.a.R ∗ a.a.b.cells)))
  xent

/-- **`ib_install_prefix`'s writable channel**: the DL words and the word record the descriptors' lists live in. -/
def ipWr (T : TierI) (a : IArgs T IpA) : SepProp := (a.a.dl ↦₆₄* a.a.dws) ∗ WRCells a.a.W

theorem ipWr_noRO (T : TierI) (a : IArgs T IpA) : SepProp.NoRO (ipWr T a) :=
  (SepProp.NoRO.pointsToWords64 _ _).sepConj (wrCells_noRO _)

theorem ipWr_xcells (T : TierI) (nd : Nat) (a : IArgs T IpA) :
    (ipSig nd).xcells a.a ⊢ ipWr T a ∗ anyHeap := by
  simp only [ipSig, ipWr]
  refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap (ROCells a.a.R ∗ a.a.b.cells)))
  xent

/-- The read-only chunks are a read-only plain assertion. -/
theorem roCells_roPlain : ∀ R : RO, ROPlain (ROCells R)
  | [] => ROPlain.emp
  | _ :: R => ROPlain.sepConj (ROPlain.pointsToWords64RO _ _) (roCells_roPlain R)

/-- **The lent channel**: owning the words of a chunk list lends their read-only view. -/
theorem roCells_lends : ∀ R : RO, Lends (WRCells R) (ROCells R)
  | [] => by simp only [WRCells, ROCells]; exact Lends.emp
  | _ :: R => Lends.sepConj (Lends.pointsToWords64 _ _) (roCells_lends R)

/-- **BLOCK is named twice and that is free.** Every signature of the family names `b.cells` BESIDE the chunk list,
while `Blk.rbR` already carries BLOCK as its fifth chunk, so a caller that lends the chunks must produce a second
`b.cells` out of them. Read-only cells duplicate, so a chunk list that names BLOCK gives it: this is what lets the
duplicated channel `X` stay `emp` at `ib_install` and `ib_install_prefix` instead of carrying BLOCK by hand. -/
theorem roCells_blk_dup : ∀ (R : RO) (b : Blk), (b.bb, b.bw) ∈ R → ROCells R ⊢ ROCells R ∗ b.cells
  | c :: R, b, h => by
    simp only [ROCells, Blk.cells]
    rcases List.mem_cons.1 h with hc | hr
    · subst hc
      refine entails_trans (sepConj_mono_left (Lend.dup (ROPlain.pointsToWords64RO _ _))) ?_
      xent
    · refine entails_trans (sepConj_mono_right (roCells_blk_dup R b hr)) ?_
      simp only [Blk.cells]
      xent

/-- `IAt` is a separating conjunction with the handed-over cells as one conjunct, so it follows them. -/
theorem IAt_mono (T : TierI) {β : Type} {y : IArgs T β} {x : KImg T.V} {φ : Nat} {rt : BitVec 64}
    {xc xc' : SepProp} {r : BitVec 64} {F : SepProp} (h : xc ⊢ xc') :
    IAt T y x φ rt xc r F ⊢ IAt T y x φ rt xc' r F := by
  simp only [IAt]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h)))

theorem installRun_split (T : TierI) {p : BlockShape} {σ σ' : RState} {cs : List CInfoH}
    (hm : ((do
        let cs ← @blockConstantsF2 RState T.I p
        @bumpLGenN RState T.I cs.length
        pure cs) : AM RState (List CInfoH)) σ = .ok (cs, σ')) :
    ∃ s0, (@blockConstantsF2 RState T.I p : AM RState (List CInfoH)) σ = .ok (cs, s0) ∧
      σ' = Nat.repeat (@IndCtx.bumpGen RState T.I) cs.length s0 := by
  revert hm
  rcases h : (@blockConstantsF2 RState T.I p : AM RState (List CInfoH)) σ with e | ⟨cs0, s0⟩
  · intro hm
    simp only [bind, StateT.bind, Except.bind, h] at hm
    cases hm
  · intro hm
    simp only [bind, StateT.bind, Except.bind, h] at hm
    cases hm
    exact ⟨s0, rfl, rfl⟩

theorem wpS_callInstall (T : TierI) {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {CR : T.V.Env → BitVec 64 → CInfoH → Prop} {FA : RO → BitVec 64 → BlockShape → Prop} {nd : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (installIC T CR FA nd).Meets 0 f) (y : IArgs T InA)
    (hblk : (y.a.b.bb, y.a.b.bw) ∈ y.a.R)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (WRCells y.a.R ∗ inWr T y) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : InA.regs FA y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl)
    (hxacc : ROAcc y.a.R ∧ y.a.b.acc ∧ RdOK y.a.q (8 * y.a.qws.length))
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (cs : List CInfoH) (s0 σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      @blockConstantsF2 RState T.I y.a.p y.σ = .ok (cs, s0) →
      σ' = Nat.repeat (@IndCtx.bumpGen RState T.I) cs.length s0 →
      KRep T.V (EnvV.pushAll cs y.fe) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      (∃ recs : List (BitVec 64), recs.length = cs.length ∧
        ∀ j (h1 : j < recs.length) (h2 : j < cs.length), CR x'.env recs[j] cs[j]) →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt'
          (WRCells y.a.R ∗ (inWr T y ∗ inOutL σ' y.a cs (afterCall s s').noMem y.rt rt'))
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_callIX_lendF T (inWr_noRO T) (inWr_xcells T FA nd) htgt hc y
    (WRCells y.a.R) (ROCells y.a.R) emp (roCells_lends _) ?_ (Lend.dup ROPlain.emp) ?_
    h14 h15 hregs hrep htop hlo hneed hroom hacc hracc hxacc harea hal hdf ?_ hend
  ·
    simp only [inSig, inWr]
    refine entails_trans (sepConj_mono_left (roCells_blk_dup y.a.R y.a.b hblk)) ?_
    xent
  ·
    exact entails_trans hmem (IAt_mono T (by xent))
  ·
    intro s' cs σ' x' φ' rt' hm _ hrep' hgeo hacc' hext hφ hext_pk hrt hroom' hxp
    obtain ⟨s0, hbc, hσ⟩ := installRun_split T hm
    refine wpS_conseq (fun _ hmm => SepProp.Satisfies.mono (IAt_mono T (by xent)) hmm) ?_
    exact hret s' cs s0 σ' x' φ' rt' hbc hσ hrep' hgeo hacc' hext hφ hext_pk hrt hroom' hxp

/-- **THE CALL OF `ib_install_prefix`**: `wpS_callIW_lendXW` with all four channel obligations discharged. -/
theorem wpS_callInstallPrefix (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {nd : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (installPrefixIC W K I hI hN nd).Meets 0 f) (y : IArgs (envTier W K I hI hN) IpA)
    (hblk : (y.a.b.bb, y.a.b.bw) ∈ y.a.R)
    (hmem : P ⊢ IAt (envTier W K I hI hN) y y.x y.φ y.rt
      (WRCells y.a.R ∗ ipWr (envTier W K I hI hN) y) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : IpA.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep (envTier W K I hI hN).V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hview : y.fe = EnvV.pushAll y.a.cs (EnvV.ofT y.a.E y.a.wk))
    (hfresh : ConLecheX86.Prove.Env.Block.Fresh y.σ.store y.a.cs)
    (hews : (y.x.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32)
    (hacc : KAcc (envTier W K I hI hN).V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl)
    (hxacc : ROAcc y.a.R ∧ y.a.b.acc ∧ RdOK y.a.dl (8 * y.a.dws.length) ∧ WRAcc y.a.W)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (E' : EnvT) (σ' : RState) (x' : KImg (envTier W K I hI hN).V) (φ' : Nat)
        (rt' : BitVec 64),
      ipModel y.a y.fe (Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I)
          (if y.fe.ovl.isEmpty then 0 else 1) y.σ) = .ok (E', σ') →
      KRep (envTier W K I hI hN).V (EnvV.ofT E' y.a.wk) x' σ' → IGeom (envTier W K I hI hN) y.x x' →
      KAcc (envTier W K I hI hN).V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      ipFireOut W K I hI hN y x' →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt (envTier W K I hI hN) y x' φ' rt'
          (WRCells y.a.R ∗ (ipWr (envTier W K I hI hN) y ∗
            (ipSig nd).out y.a E' (afterCall s s').noMem y.rt rt')) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_callIWF_lendXW (envTier W K I hI hN) (pf := fun a _ _ x' => ipFireOut W K I hI hN a x')
    (ipOut_noRO nd) (ipWr_noRO _) (ipWr_xcells _ nd) htgt hc y
    (WRCells y.a.R) (ROCells y.a.R) emp (roCells_lends _) ?_ (Lend.dup ROPlain.emp) ?_
    h14 h15 hregs hrep htop hlo hneed hroom ⟨hview, hfresh, hews⟩ hacc hracc hxacc harea hal hdf ?_ hend
  ·
    simp only [ipSig, ipWr]
    refine entails_trans (sepConj_mono_left (roCells_blk_dup y.a.R y.a.b hblk)) ?_
    xent
  ·
    exact entails_trans hmem (IAt_mono _ (by xent))
  ·
    intro s' E' σ' x' φ' rt' hm _ hrep' hgeo hacc' hext hφ hext_pk hrt hroom' hpf
    refine wpS_conseq (fun _ hmm => SepProp.Satisfies.mono (IAt_mono _ (by xent)) hmm) ?_
    exact hret s' E' σ' x' φ' rt' ((ipStep_run _ _ _ _).symm.trans hm) hrep' hgeo hacc' hext hφ hext_pk hrt hroom' hpf

end ConLecheX86.F2.Prove.F11.Blk
