import ConLecheX86.F2.Compose.Bridge.AllF7FieldsM
import ConLecheX86.F2.Compose.Bridge.AbsKnot
import ConLecheX86.F2.Prove.F7.LeafGuardBC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept

namespace ConLecheX86.F2.Compose.Bridge.LeafGuardBKM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost]

def LFrameM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (img : StoreImg2) (tv : StoreTImg)
    (env : ConLecheX86.Prove.Env.EnvImg) (hs : List (BitVec 32)) (k : ConLecheX86.F2.Prove.View.KeptW) (φ : Nat)
    (e : Bool) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi ∗
    ConLecheX86.F2.Prove.View.wT.cells S tv ∗ ConLecheX86.F2.Prove.View.wEnvCells S B env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs ∗
    ConLecheX86.F2.Prove.View.WholeM.keptRestW M S k ∗ ConLecheX86.Prove.F7.FuelCell S φ ∗
    ConLecheX86.Prove.F7.TowerCell S e

theorem leaf_guard_b_meetsM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (nd : Nat)
    (hn : ConLecheX86.F2.Prove.F7.IotaB.LeafB.leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard_b")) :
    (ConLecheX86.F2.Prove.F7.IotaB.leafGuardK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "leaf_guard_b") := by
  refine Contract.Meets.refine hn ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hla, hlb⟩, hrep, _hφn, _hφtop, hslack, _hneed⟩ := hargs
  obtain ⟨⟨hsacc, _htacc, _henvacc, _hhacc, hkacc⟩, _, hstk⟩ := hacc
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hk : ConLecheX86.F2.Prove.View.KeptOKW L2 y.fe y.x.img y.x.kept y.σ := hrep.2.2.2.2.1
  have hm : ConLecheX86.F2.Prove.View.WholeM.KeptMore M y.fe y.x.kept y.σ := hrep.2.2.2.2.2
  have hwacc : WrOK (ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept)
      (8 * (ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept).length) := hkacc.2.2.2.2.2.1
  refine ⟨⟨y.σ.store, y.x.img, y.lim, ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept,
      ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept, ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept, y.lo⟩,
    LFrameM M y.S y.B y.x.img y.x.tv y.x.env y.x.hs y.x.kept y.φ y.e, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  ·
    show ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B y.x ∗
        KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.x.img.us) ∗
        ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells t.regs.r14.toBitVec y.lim
          (ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept) (ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept)
          (ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept) ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
      LFrameM M y.S y.B y.x.img y.x.tv y.x.env y.x.hs y.x.kept y.φ y.e
    rw [h14', h15']
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell,
      ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells, LFrameM, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.KeptW.lbvI,
      ConLecheX86.F2.Prove.View.WholeM.keptRestW]
    xent
  ·
    refine ⟨hrep.1, ?_, ?_, hk.walkLen, hk.stamps, hm.wfit, ?_⟩
    · show (y.σ.store.viewE? t.regs.rdi.toBitVec.toNat).isSome = true
      rw [show t.regs.rdi.toBitVec.toNat = y.a.a from hdi]; exact hla
    · show (y.σ.store.viewE? t.regs.rsi.toBitVec.toNat).isSome = true
      rw [show t.regs.rsi.toBitVec.toNat = y.a.b from hsi]; exact hlb
    · show y.lo.toNat + 32 ≤ y.lim.toNat
      unfold cStackSlack at hslack; lia
  ·
    show RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
      WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧
      WrOK (ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept) (8 * ConLecheX86.Prove.Walk.aWords) ∧
      StackArea y.lo t.regs.rsp.toBitVec
    rw [h14', h15']
    refine ⟨hsacc.2.1, RdOK.of_wr (hsacc.1.sub 56 8 (by decide)),
      hsacc.1.sub 532 4 (by decide), RdOK.of_wr (hsacc.1.sub 928 8 (by decide)), ?_, hstk⟩
    rw [← hk.walkLen]; exact hwacc
  ·
    intro s
    show (∃∗ r : Bool × BitVec 32 × List (BitVec 64),
        ⌜ConLecheX86.F2.Prove.F7.IotaB.LeafB.GuardPost ⟨y.σ.store, y.x.img, y.lim,
          ConLecheX86.F2.Prove.View.KeptW.gen y.x.kept, ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept,
          ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept, y.lo⟩ t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
          s.regs.rax.toBitVec r.1 r.2.1 r.2.2⌝ ∗
        ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.x.img.us) ∗
          ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells t.regs.r14.toBitVec y.lim r.2.1
            (ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept) r.2.2 ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat))) ∗
        LFrameM M y.S y.B y.x.img y.x.tv y.x.env y.x.hs y.x.kept y.φ y.e ⊢ _
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun r => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun hg => ?_
    obtain ⟨hv, hrax, hlen', hst', -, -⟩ := hg
    rw [show t.regs.rdi.toBitVec.toNat = y.a.a from hdi, show t.regs.rsi.toBitVec.toNat = y.a.b from hsi] at hv
    let x' : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
      ⟨y.x.img, y.x.tv, y.x.env, ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA y.x.kept r.2.1 r.2.2, y.x.hs⟩
    have hk' : ConLecheX86.F2.Prove.View.KeptOKW L2 y.fe y.x.img
        (ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA y.x.kept r.2.1 r.2.2) y.σ :=
      ⟨hk.krel, hk.t89, hk.t11, hk.side, hk.leqvVals, hk.inst, hlen', hst', hk.lrel, hk.lbound, hk.hbound, hk.lbvLen,
        hk.lbvFit, hk.lbvOK, hk.geom⟩
    refine Entails.sepExists_right r.1 (Entails.sepExists_right y.σ (Entails.sepExists_right x'
      (Entails.sepExists_right y.φ (Entails.pure_right ⟨?_, hrax, ?_, ?_, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_))))
    · show Red.readS (fun st => leafGuardS st y.a.a y.a.b) y.σ = .ok (r.1, y.σ)
      simp only [Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
        StateT.pure, Except.pure, Except.bind]
    · exact ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hk', { hm with }⟩
    · refine ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
      show r.2.2.length = (ConLecheX86.F2.Prove.View.KeptW.walk y.x.kept).length
      rw [hlen', hk.walkLen]
    · show ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.x.img.us) ∗
          ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells t.regs.r14.toBitVec y.lim r.2.1
            (ConLecheX86.F2.Prove.View.KeptW.wb y.x.kept) r.2.2 ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
          LFrameM M y.S y.B y.x.img y.x.tv y.x.env y.x.hs y.x.kept y.φ y.e ⊢
        ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B x' ∗
          KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      rw [h14', h15']
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell,
        ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells, LFrameM, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
        ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.KeptW.lbvI,
        ConLecheX86.F2.Prove.View.WholeM.keptRestW, ConLecheX86.F2.Prove.View.irTailW,
        ConLecheX86.F2.Compose.Bridge.AbsKnot.keptOfA, x']
      xent

end ConLecheX86.F2.Compose.Bridge.LeafGuardBKM
