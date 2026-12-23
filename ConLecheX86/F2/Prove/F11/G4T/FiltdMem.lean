import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FiltdMem

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.Filtd
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd

/-- **The region's memory at the fall-through**, in the stepping tactic's shape (see the section note). -/
def JoinOpen [XHost] (T : TierI) (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T)
    (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (b : BitVec 64) (K W : SepProp) (v64 v72 v80 v104 : BitVec 64)
    (cw nw : List (BitVec 64)) (j0 : Nat) (aj : BitVec 64) (e0 : NestCtorNf) : SepProp :=
  ((b + 152#64) ↦₆₄ ra.toBitVec) ∗ ((b + 144#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 136#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 128#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 120#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((b + 48#64) ↦₆₄ (tmCtors Fl.tm + BitVec.ofNat 64 (24 * J.ys.length))) ∗ ((b + 56#64) ↦₆₄ Fl.E) ∗
    ((b + 64#64) ↦₆₄ v64) ∗ ((b + 72#64) ↦₆₄ v72) ∗ ((b + 80#64) ↦₆₄ v80) ∗
    memRegion (b + 88#64) 16 ∗ ((b + 104#64) ↦₆₄ v104) ∗ memRegion (b + 112#64) 8 ∗
    (b ↦₆₄ a.a.pa) ∗ ((b + 8#64) ↦₆₄ a.a.ft) ∗ ((b + 16#64) ↦₆₄ a.a.rda) ∗ ((b + 24#64) ↦₆₄ a.a.msa) ∗
    ((b + 32#64) ↦₆₄ BitVec.ofNat 64 a.a.ms.length) ∗ ((b + 40#64) ↦₆₄ a.rt) ∗
    memRegion a.lo (b.toNat - a.lo.toNat) ∗
    K ∗
    ⌜RdOK a.a.rda 16 ∧ RdOK a.a.SA (24 * a.a.rd.slots.length)⌝ ∗
    ShapeRO a.a.pa a.a.hdr a.a.mws ∗ HsRO a.a.ft a.a.formerTys ∗
    MinorSlot.RdRO a.a.rda a.a.rd a.a.ncls a.a.SA a.a.RC a.a.Ps ∗ minorPayloadsRO a.a.rd.slots a.a.Ps ∗
    msROc a.a.E a.a.msa (a.a.ms.take G.cw.length) ∗
    ⌜TmOK J.M Fl.tm ∧ RdOK (a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) 64⌝ ∗
    ((a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) ↦₆₄ᵣ* Fl.tm) ∗
    HsRO (tmDs Fl.tm) J.M.ds ∗ HsRO (tmPfvs Fl.tm) J.M.pfvs ∗
    ⌜CsRep J.M.ctors cw ∧ CsLps (LocOf a.a.E J.M) J.M.ctors cw ∧
      RdOK (tmCtors Fl.tm) (8 * cw.length)⌝ ∗ (tmCtors Fl.tm ↦₆₄ᵣ* cw) ∗
    ⌜Fl.as.length = J.M.nfs.length ∧ RdOK (tmNfs Fl.tm) (8 * Fl.as.length)⌝ ∗
    (tmNfs Fl.tm ↦₆₄ᵣ* Fl.as) ∗
    nfsCellsRO (Fl.as.take j0) (J.M.nfs.take j0) ∗
    ⌜NfsOK e0 nw ∧ RdOK aj 40⌝ ∗ (aj ↦₆₄ᵣ* nw) ∗ HsRO (nw.getD 2 0#64) e0.ds ∗
    nfsCellsRO (Fl.as.drop (j0 + 1)) (J.M.nfs.drop (j0 + 1)) ∗
    msROc a.a.E (a.a.msa + BitVec.ofNat 64 (64 * (G.cw.length + 1))) (a.a.ms.drop (G.cw.length + 1)) ∗
    ConLecheX86.Prove.F11.G4T.ClassesCtors.CtorsPart a.rt a.a.ms.length (G.cw ++ [J.L]) ∗
    RoomRecs (a.rt + BitVec.ofNat 64 (8 * a.a.ms.length)) J.L G.rs ∗ (J.L ↦₆₄* J.lw) ∗
    memRegion (J.L + BitVec.ofNat 64 (8 * J.lw.length)) (8 + 24 * J.M.ctors.length - 8 * J.lw.length) ∗
    RoomRecs (J.L + BitVec.ofNat 64 (8 + 24 * J.M.ctors.length)) Fl.E J.rs2 ∗
    (Fl.E ↦₆₄ aj) ∗ ((Fl.E + 8#64) ↦₆₄* Fl.ew.tail) ∗
    memRegion (Fl.E + BitVec.ofNat 64 (8 * Fl.ew.length)) (8 + 8 * J.M.nfs.length - 8 * Fl.ew.length) ∗
    W ∗ R

/-- **The whole memory of the JOIN**: the region's opened memory at the fall-through entails `JoinMem`, with
every read-only view closed again, the es list and the NFS table folded back and the four written slots in
`JoinMem`'s `BitVec.ofNat` form. The pure facts of the three closings are read off the left side itself, so
they are not hypotheses. -/
theorem joinMem_of [XHost] {T : TierI} {a : IArgs T Cc} {R : SepProp} {ra : Int64} {t : MachineData}
    {G : Gc T} {g : Rc T} {J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj} {Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf} {O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go} {b : BitVec 64} {K W : SepProp}
    {v64 v72 v80 v104 : BitVec 64} {cw nw : List (BitVec 64)} {j0 : Nat} {aj : BitVec 64}
    {e0 : NestCtorNf}
    (hK : K ⊢ CcKnot T a g)
    (hW : W ⊢ RoomWith (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)) g.rt O.F (4 * O.fvs.length)
      (IbList O.F (O.fvs.map (BitVec.ofNat 32))))
    (hv64 : v64.toNat = Fl.ew.length) (hv72 : v72 = O.P) (hv80 : v80 = BitVec.ofNat 64 O.ihs.length)
    (hv104 : v104.toNat = O.e0.ty)
    (hasj : Fl.as[j0]? = some aj) (hesj : J.M.nfs[j0]? = some e0)
    (hewne : Fl.ew ≠ []) (hhead : Fl.ew.getD 0 0#64 = aj) :
    JoinOpen T a R ra t G J Fl b K W v64 v72 v80 v104 cw nw j0 aj e0 ⊢
      JoinMem T a R ra t G g J Fl O b := by
  simp only [JoinOpen, JoinMem, ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC, Slots0, ConLecheX86.Prove.F11.G4T.ClassesCtors.CcCellsOpen, CtorRoom, ConLecheX86.Prove.F11.G4T.ClassesCtors.EsList, sepConj_assoc]
  rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd.ofNat_of_toNat hv64, hv72, hv80, ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd.ofNat_of_toNat hv104,
    ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd.nfsCellsRO_split' hasj hesj, ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd.pointsToWords64_head hewne,
    show Fl.ew.head! = aj from by rw [← ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd.getD_zero_eq_head! hewne]; exact hhead]
  simp only [sepConj_assoc]
  repeat' apply sepConj_mono_right
  refine sepConj_mono hK ?_
  repeat' apply sepConj_mono_right
  refine Entails.pure_left fun hcs => ?_
  refine sepConj_mono (ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd.csRO_close hcs.1 hcs.2.1 hcs.2.2) ?_
  repeat' apply sepConj_mono_right
  refine Entails.pure_left fun hnf => ?_
  rw [← sepConj_assoc]
  refine sepConj_mono (ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd.nfsRO_close hnf.1 hnf.2) ?_
  repeat' apply sepConj_mono_right
  exact sepConj_mono hW (Entails.refl _)

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.Filtd
