import ConLecheX86.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F10.TwinC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost]

/-! ## The loop invariant at the twin -/

def LoopRegsT (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (k : Nat) (p : PState)
    (q : PImg V W) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbp.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧
  s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls k) ∧
  k ≤ x.ls.length ∧ linesM room x.p (x.ls.take k) = .ok p ∧ POK V W p q ∧
  PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q ∧ Grow2 x.q.img q.img ∧ W.keep x.q.wi q.wi ∧
  Twin.IdKeep x.q.ids q.ids ∧
  LinesAt x.ls x.L ∧ RdOK x.base x.L.length ∧ RdOK PfNat.nilAddr 16 ∧
  StackAt (dc + 64) t.regs.rsp.toBitVec ∧ dc + 72 < 2 ^ 64 ∧
  ConLecheX86.Hand.Prove.F1.PsLinesPred627.Pred s.regs.r12.toBitVec s.regs.r13.toBitVec

theorem ps_endT {room : Room} {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
    Kept.trans' hkept hends.2.2.2.2⟩, hm⟩

theorem ps_retT {room : Room} {dc : Nat} (hdc : dc + 72 < 2 ^ 64) {x : LsArgs V W} {R : SepProp} {ra : Int64}
    {t st : MachineData} {r : BitVec 64} (p' : PState) (q' : PImg V W)
    (hr : t.regs.rsp.toBitVec = r + 56#64) (hrsp : st.regs.rsp.toBitVec = r + 64#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : linesM room x.p x.ls = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧
      Twin.IdKeep x.q.ids q'.ids)
    (hm : st.dmem ⊨ LoopMem dc x R ra t q' r) :
    (ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; bv_omega, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  rw [hr, grant_frame r dc (by omega)]
  simp only [ConLecheX86.F2.Prove.Twin.psLinesCT, MachineData.noMem]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (Entails.sepExists_right p' (Entails.sepExists_right q' (SepProp.pure_intro hres)))))) ?_
  simp only [LoopMem] at hm
  have e : r + 56#64 + 8#64 - 8#64 = r + 56#64 := by bv_omega
  refine Satisfies.mono ?_ hm
  simp only [sepConj_assoc]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (ConLecheX86.Hand.Prove.F1.PsLinesPred2.p2Cells_memRegion _) (entails_refl _))))))

/-! ## The cut table at the twin -/

def cutsT (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V W) where
  lab
    | .entry => "ps_lines"
    | .next .. => "ps_lines__next"
    | .gen .. => "ps_lines__gen"
    | .app .. => "ps_lines__app"
    | .ie .. => "ps_lines__ie"
    | .pi .. => "ps_lines__pi"
    | .lbody .. => "ps_lines__lbody"
    | .pbody .. => "ps_lines__pbody"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ConLecheX86.F2.Prove.Twin.psLinesCT V W room).args x s ∧
        (ConLecheX86.F2.Prove.Twin.psLinesCT V W room).acc x s ∧
        StackAt (dc + 64) s.regs.rsp.toBitVec ∧ dc + 72 < 2 ^ 64
    | .next k p q => fun s => LoopRegsT room dc x t k p q s
    | .gen k p q => fun s => LoopRegsT room dc x t k p q s ∧ k < x.ls.length
    | .app k p q => fun s => LoopRegsT room dc x t k p q s ∧ k < x.ls.length ∧ (D x k).take 8 = appHead
    | .ie k p q => fun s => LoopRegsT room dc x t k p q s ∧ k < x.ls.length ∧ (D x k).take 4 = ieHead
    | .pi k p q => fun s => LoopRegsT room dc x t k p q s ∧ k < x.ls.length ∧ (D x k).take 8 = piHead
    | .lbody k p q sI i bi => fun s => LoopRegsT room dc x t k p q s ∧ k < x.ls.length ∧
        (D x k).take (lamPre sI bi).length = lamPre sI bi ∧ ConLeche.Json.NumberText sI (i : Int) ∧ i < 10 ^ 19 ∧
        s.regs.r10.toBitVec = BitVec.ofNat 64 i ∧
        s.regs.rdx.toBitVec = s.regs.rbx.toBitVec + BitVec.ofNat 64 (lamPre sI bi).length
    | .pbody k p q bi => fun s => LoopRegsT room dc x t k p q s ∧ k < x.ls.length ∧
        (D x k).take (piPre bi).length = piPre bi ∧
        s.regs.rdx.toBitVec = s.regs.rbx.toBitVec + BitVec.ofNat 64 (piPre bi).length
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 64)) (dc + 64) ∗
          ((ConLecheX86.F2.Prove.Twin.psLinesCT V W room).pre x t.noMem ∗ R))
    | .next _ _ q | .gen _ _ q | .app _ _ q | .ie _ _ q | .pi _ _ q | .lbody _ _ q _ _ _ | .pbody _ _ q _ =>
        fun s => Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 10 * x.ls.length + 20
    | .next k _ _ => fun _ => 10 * (x.ls.length - k) + 9
    | .app k _ _ | .ie k _ _ | .pi k _ _ => fun _ => 10 * (x.ls.length - k) + 8
    | .lbody k _ _ _ _ _ | .pbody k _ _ _ => fun _ => 10 * (x.ls.length - k) + 7
    | .gen k _ _ => fun _ => 10 * (x.ls.length - k) + 6

end ConLecheX86.F2.Prove.F1.PsLines
