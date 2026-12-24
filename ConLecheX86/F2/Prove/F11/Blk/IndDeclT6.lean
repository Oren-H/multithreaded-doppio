import ConLecheX86.F2.Prove.F11.Blk.IndDeclT5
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
import ConLecheX86.F2.Prove.F11.Blk.InstallLendF
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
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
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendXW
import ConLecheX86.F2.Prove.F11.TierLendXWP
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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  fun m hm => h m (SepProp.Satisfies.mono he hm)

/-- **The three popped slots back inside the stack region.**  The arm's three saved registers sit in the cells
`r`, `r + 8` and `r + 16`, which were carved out of the stack area for the pops; after the pops the caller does
not look at them again, and the arm's return wants the area as ONE region up to its entry `rsp`.  This gives the cells back. -/
theorem slotsBack {lo r : BitVec 64} {a b c : BitVec 64} (hlo : lo.toNat ≤ r.toNat)
    (hr : r.toNat + 24 < 2 ^ 64) :
    (r ↦₆₄ a) ∗ ((r + 8#64) ↦₆₄ b) ∗ ((r + 16#64) ↦₆₄ c) ∗ memRegion lo (r.toNat - lo.toNat) ⊢
      memRegion lo ((r + 24#64).toNat - lo.toNat) := by
  have hrl := r.isLt
  have h24 : (r + 24#64).toNat = r.toNat + 24 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hsplit : memRegion lo (r.toNat + 24 - lo.toNat)
      = memRegion lo (r.toNat - lo.toNat) ∗ memRegion r 24 := by
    rw [show r.toNat + 24 - lo.toNat = (r.toNat - lo.toNat) + 24 from by lia,
      memRegion_split lo (r.toNat - lo.toNat) 24 (by lia),
      show lo + BitVec.ofNat 64 (r.toNat - lo.toNat) = r from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [h24, hsplit, show (24 : Nat) = 8 + (8 + 8) from rfl, memRegion_split _ 8 _ (by decide),
    memRegion_split _ 8 8 (by decide),
    show r + BitVec.ofNat 64 8 = r + 8#64 from rfl,
    show r + 8#64 + BitVec.ofNat 64 8 = r + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
    (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

/-- **Call 6 of `ib_check_ind_decl`**, with the three pops and the return.

`y` is the ghost of `ib_install_prefix`. Beside what `wpS_callInstallPrefix` asks for, the arm owes the four stack
cells above the callee's area (`r12v`, `rbpv`, `rbxv`, the return address `rav`) and that they are readable
(`hrdsl`). `hfin` is the arm's own return. -/
theorem tail6 (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    {nd : Nat} {code : Program} {k : Nat}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {F : SepProp}
    (hk : XInfixAt code k)
    (hc : (installPrefixIC W K I hI hN nd).Meets 0 (Kraken.label! "ib_install_prefix"))
    (y : IArgs (envTier W K I hI hN) IpA)
    (r12v rbpv rbxv : BitVec 64) (rav : Int64)
    (hblk : (y.a.b.bb, y.a.b.bw) ∈ y.a.R)
    (hrdsl : RdOK s.regs.rsp.toBitVec 32)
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
    (hslo : y.lo.toNat ≤ s.regs.rsp.toBitVec.toNat) (hsfit : s.regs.rsp.toBitVec.toNat + 24 < 2 ^ 64)
    (hfin : ∀ (t : MachineData) (E' : EnvT) (σ' : RState) (x' : KImg (envTier W K I hI hN).V) (φ' : Nat)
        (rt' : BitVec 64),
      ipModel y.a y.fe (Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I)
          (if y.fe.ovl.isEmpty then 0 else 1) y.σ) = .ok (E', σ') →
      KRep (envTier W K I hI hN).V (EnvV.ofT E' y.a.wk) x' σ' → IGeom (envTier W K I hI hN) y.x x' →
      KAcc (envTier W K I hI hN).V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      ipFireOut W K I hI hN y x' →
      t.regs.r12.toBitVec = r12v → t.regs.rbp.toBitVec = rbpv → t.regs.rbx.toBitVec = rbxv →
      t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 32#64 →
      t.regs.r13 = s.regs.r13 → t.regs.r14 = s.regs.r14 → t.regs.r15 = s.regs.r15 → t.df = false →
      X86WP.Mech.keptC 0 = 0 → X86WP.Mech.keptC 1 = 0 → X86WP.Mech.keptC 2 = 0 → X86WP.Mech.keptC 3 = 0 →
      (t.dmem ⊨ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ rav.toBitVec) ∗
        IAt (envTier W K I hI hN) y x' φ' rt'
          (WRCells y.a.R ∗ ipWr (envTier W K I hI hN) y ∗ ⌜rt' = y.rt⌝)
          (s.regs.rsp.toBitVec + 24#64) F) →
      E rav t)
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗
        (((s.regs.rsp.toBitVec ↦₆₄ r12v) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ rbpv) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ rbxv) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ rav.toBitVec)) ∗ F)) →
      E a' s') :
    wpS ⸨prog|
      callq ib_install_prefix
      popq %r12
      popq %rbp
      popq %rbx
      ret⸩ Q E s
      (SepProp.Satisfies (IAt (envTier W K I hI hN) y y.x y.φ y.rt
        (WRCells y.a.R ∗ ipWr (envTier W K I hI hN) y) s.regs.rsp.toBitVec
        (((s.regs.rsp.toBitVec ↦₆₄ r12v) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ rbpv) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ rbxv) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ rav.toBitVec)) ∗ F))) := by
  refine wpS_callInstallPrefix W K I hI hN (by xtgt) hc y hblk (SepProp.entails_refl _) h14 h15 hregs
    hrep htop hlo hneed hroom hview hfresh hews hacc hracc hxacc harea hal hdf ?hret hend
  case hret =>
    intro s' E' σ' x' φ' rt' hM hrep' hgeo hacc' hext hφ hext_pk hrt hroom' hpf
    refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ r12v) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ rbpv) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ rbxv) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ rav.toBitVec) ∗
      IAt (envTier W K I hI hN) y x' φ' rt'
        (WRCells y.a.R ∗ ipWr (envTier W K I hI hN) y ∗
          (ipSig nd).out y.a E' (afterCall s s').noMem y.rt rt')
        s.regs.rsp.toBitVec F) (by simp only [IAt]; xent) ?_
    xrun hk
    all_goals try xacc
    intro m hm
    refine hfin _ E' σ' x' φ' rt' hM hrep' hgeo hacc' hext hφ hext_pk hrt hroom' hpf rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl ?_
    refine SepProp.Satisfies.mono ?_ hm
    simp only [IAt, ipSig]
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (slotsBack (a := r12v) (b := rbpv) (c := rbxv) hslo hsfit)))))))
    xent

end ConLecheX86.F2.Prove.F11.Blk
