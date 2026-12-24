import ConLecheX86.Plain.F2.Prove.F1.Gap.PsDefs
import ConLecheX86.Plain.F2.Prove.F1.Gap.PsGapsCode
import ConLecheX86.Plain.F2.Prove.F1.PsLines2WipeB

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Lines (enc)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.RenumLines (linesR)
open ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2 _root_.ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost] {V : Tables2} {W : RestView}

/-- **What the call hands back** behind the last line. -/
structure Res (room : Room) (x : LsArgsG V (withTab W)) (t : MachineData) (pm : PState × FarS) (q : PImg V (withTab W)) : Prop where
  lines : linesR (applyLineMF2 room) (x.p, x.k.m) x.ls = .ok (pm.1, pm.2.m)
  ok : POKG V (withTab W) pm.1 pm.2 q
  acc : PAccG V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec q pm.2
  grow : Grow2 x.q.img q.img
  keep : W.keep x.q.wi q.wi
  ids : ConLecheX86.Prove.Twin.IdKeepW x.q.ids q.ids
  far : x.k.keep pm.2

/-- What holds while the tables are emptied: the frame and the result; the reader's state is only memory now. -/
def GWipeRegs (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (t : MachineData) (w : Tb) (j : Nat) (pm : PState × FarS)
    (q : PImg V (withTab W)) (g : Rd) (rest : List (BitVec 64)) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  Res room x t pm q ∧ StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64 ∧
  g.vn.length = 8192 ∧ g.vm.length = 2048 ∧ g.vl.length = 2048 ∧
  s.regs.rax.toBitVec = 0#64 ∧ j < wLen w ∧ rest.length = 8 * (wLen w - j) ∧ WipeKeys w j g rest ∧
  s.regs.rcx.toBitVec = s.regs.r14.toBitVec + BitVec.ofNat 64 (wOff w + 64 * j) ∧
  s.regs.rdx.toBitVec = s.regs.r14.toBitVec + BitVec.ofNat 64 (wOff w + 64 * wLen w)

/-- What holds behind the last line. -/
def DoneRegs (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (t : MachineData) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd)
    (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  Res room x t pm q ∧ StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64 ∧ RdShape g

inductive GCut (V : Tables2) (W : RestView) where
  | loop (j : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd)
  | done (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd)
  | wipe (w : Tb) (j : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) (rest : List (BitVec 64))

def gcuts (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (GCut V W) where
  lab
    | .loop .. => "ps_plain__gaps"
    | .done .. => "ps_plain__done"
    | .wipe .num .. => "ps_plain__wipe"
    | .wipe .nam .. => "ps_plain__wipe_namt"
    | .wipe .lst .. => "ps_plain__wipe_lstt"
  pre
    | .loop j pm q g => fun s => GapsRegs room dc x t j pm q g s
    | .done pm q g => fun s => DoneRegs room dc x t pm q g s
    | .wipe w j pm q g rest => fun s => GWipeRegs room dc x t w j pm q g rest s
  mem
    | .loop _ pm q g | .done pm q g | .wipe _ _ pm q g _ => fun s => Satisfies (LoopMem dc (gapArgs pm.2.g x) R ra t (gapImg pm.2.F q) g s.regs.rsp.toBitVec)
  meas
    | .loop j _ _ _ => fun _ => (x.ls.length - j) + 1001
    | .done .. => fun _ => 1000
    | .wipe w j _ _ _ _ => fun _ => 150 * wRest w + (wLen w - j)

/-- The parse state's cells of the loop's memory: those over `W`, the word `S_GAPS`, the list. -/
theorem cells_gap (B S : BitVec 64) (z : BitVec 32) (cs : Chunks) (F : FarImg) (q : PImg V (withTab W)) :
    PCells V (farView z cs W) B S (toW (gapImg F q)) = (PCells V W B S (toW q) ∗ ((S + 3696#64) ↦₃₂ z) ∗ FarCells S F) := PCells_gap B S _

/-- **A return of `ps_plain`**: what the contract's outcome asks, from the loop's memory at the cut's `rsp` `r` when the tables are clean. -/
theorem gaps_ret {room : Room} {dc : Nat} (hdc : dc + 88 < 2 ^ 64) {x : LsArgsG V (withTab W)} {R : SepProp} {ra : Int64}
    {t st : MachineData} {r : BitVec 64} (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) (hg : RdClean g)
    (hr : t.regs.rsp.toBitVec = r + 72#64) (hrsp : st.regs.rsp.toBitVec = r + 80#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : Res room x t pm q)
    (hm : st.dmem ⊨ LoopMem dc (gapArgs pm.2.g x) R ra t (gapImg pm.2.F q) g r) :
    (psLinesG V (withTab W) room).Outcome (dc + 80) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  rw [hr, grant_frame2 r dc (by lia)]
  simp only [psLinesG, MachineData.noMem]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (Entails.sepExists_right pm.1 (Entails.sepExists_right pm.2 (Entails.sepExists_right q
      (SepProp.pure_intro ⟨hres.lines, hres.ok, hres.acc, hres.grow, hres.keep, hres.ids, hres.far⟩))))))) ?_
  simp only [LoopMem] at hm
  refine Satisfies.mono ?_ hm
  rw [cells_gap]
  unfold PCellsG
  rw [PCells_withTab, hres.far.1]
  show _ ⊢ _ ∗ _ ∗ ((x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ (_ ∗ _) ∗ _) ∗ R
  refine entails_trans ?_ (Entails.of_eq (show ((memRegion (r + 72#64) 8) ∗ memRegion (r + 64#64) 8 ∗ memRegion (r + 56#64) 8 ∗ memRegion (r + 48#64) 8 ∗
    memRegion (r + 40#64) 8 ∗ memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 4 ∗ memRegion (r + 20#64) 4 ∗ memRegion (r + 24#64) 8 ∗
    memRegion (r + 32#64) 8 ∗ memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗ (((x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (W.ro ∗ chunkCells x.k.cs) ∗
      (PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec (toW q) ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord pm.2.g) ∗ FarCells t.regs.r14.toBitVec pm.2.F) ∗
      RdTab t.regs.r14.toBitVec) ∗ R)) = _ by ac_rfl))
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pts4 _ _)
        (sepConj_mono (pts4 _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (rdCells_tab hg))))))))))))))))))

end ConLecheX86.F2.Prove.F1.Gap

end ConLecheX86.Plain
