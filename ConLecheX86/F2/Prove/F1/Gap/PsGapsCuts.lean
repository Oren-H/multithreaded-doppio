import ConLecheX86.F2.Prove.F1.Gap.PsDefs
import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.F2.Prove.F1.PsLines2GenB
import ConLecheX86.F2.Prove.F1.Gap.PsGapsCode
import ConLecheX86.F2.Prove.F1.PsLines2WipeB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Lines (enc)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.RenumLines (linesR)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost] {V : Tables2} {W : RestView}

/-- What holds while the tables are emptied: the frame and the result; the reader's state is only memory now. -/
def GWipeRegs (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (t : MachineData) (w : Tb) (j i : Nat) (pm : PState × FarS)
    (q : PImg V (withTab W)) (g : Rd) (rest : List (BitVec 64)) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  Res room x t i pm q ∧ StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64 ∧
  g.vn.length = 8192 ∧ g.vm.length = 2048 ∧ g.vl.length = 2048 ∧ (g.mn.length = 4096 ∧ g.ml.length = 1024) ∧
  s.regs.rax.toBitVec = 0#64 ∧ j < wLen w ∧ rest.length = 8 * (wLen w - j) ∧ WipeKeys w j g rest ∧
  s.regs.rcx.toBitVec = s.regs.r14.toBitVec + BitVec.ofNat 64 (wOff w + 64 * j) ∧
  s.regs.rdx.toBitVec = s.regs.r14.toBitVec + BitVec.ofNat 64 (wOff w + 64 * wLen w) ∧
  s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls i)

def DoneRegs (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (t : MachineData) (i : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd)
    (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  Res room x t i pm q ∧ StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64 ∧ RdShape g ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls i)

def OutRegs (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (t : MachineData) (i : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd)
    (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  Res room x t i pm q ∧ StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64 ∧ RdClean g ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls i)

inductive GCut (V : Tables2) (W : RestView) where
  | loop (j : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd)
  | done (i : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd)
  | wipe (w : Tb) (j i : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) (rest : List (BitVec 64))
  | out (i : Nat) (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd)

def gcuts (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (GCut V W) where
  lab
    | .loop .. => "ps_lines__gaps"
    | .done .. => "ps_lines__done"
    | .wipe .num .. => "ps_lines__wipe"
    | .wipe .nam .. => "ps_lines__wipe_namt"
    | .wipe .lst .. => "ps_lines__wipe_lstt"
    | .out .. => "ps_lines__out"
  pre
    | .loop j pm q g => fun s => GapsRegs room dc x t j pm q g s
    | .done i pm q g => fun s => DoneRegs room dc x t i pm q g s
    | .wipe w j i pm q g rest => fun s => GWipeRegs room dc x t w j i pm q g rest s
    | .out i pm q g => fun s => OutRegs room dc x t i pm q g s
  mem
    | .loop _ pm q g | .done _ pm q g | .wipe _ _ _ pm q g _ | .out _ pm q g => fun s => Satisfies (LoopMem dc (gapArgs pm.2.g x) R ra t (gapImg pm.2.F q) g s.regs.rsp.toBitVec)
  meas
    | .loop j _ _ _ => fun _ => (x.ls.length - j) + 1001
    | .done .. => fun _ => 1000
    | .wipe w j _ _ _ _ _ => fun _ => 150 * wRest w + (wLen w - j)
    | .out .. => fun _ => 0

/-- The parse state's cells of the loop's memory: those over `W`, the word `S_GAPS`, the list. -/
theorem cells_gap (B S : BitVec 64) (z : BitVec 32) (cs : Chunks) (F : FarImg) (q : PImg V (withTab W)) :
    PCells V (farView z cs W) B S (toW (gapImg F q)) = (PCells V W B S (toW q) ∗ ((S + 3696#64) ↦₃₂ z) ∗ FarCells S F) := PCells_gap B S _

/-- The loop's memory but for the reader's tables, over the view with the word `S_GAPS` and the list. -/
theorem loopF_gap (dc : Nat) (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (b : Bool) (F : FarImg) (q : PImg V (withTab W)) (g : Rd) (r : BitVec 64) :
    LoopF dc (gapArgs b x) R ra t (gapImg F q) g r = (
      ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (r ↦₆₄ g.fn) ∗ ((r + 8#64) ↦₆₄ g.ie) ∗ ((r + 16#64) ↦₃₂ g.off) ∗
      ((r + 20#64) ↦₃₂ g.w20) ∗ ((r + 24#64) ↦₆₄ g.cnt) ∗
      ((r + 32#64) ↦₆₄ (x.base + BitVec.ofNat 64 (enc x.ls).length)) ∗
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
      (x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (W.ro ∗ chunkCells x.k.cs) ∗
      (PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec (toW q) ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord b) ∗ FarCells t.regs.r14.toBitVec F) ∗ R) := by
  unfold LoopF
  rw [cells_gap]; rfl

/-- What a callee with the two words of the line lent gives back: its result, and one of the words with some value. -/
theorem wpS_open3S {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {S : BitVec 64}
    {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → ∀ v : BitVec 32, wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ ((((S + 4032#64) ↦₃₂ v) ∗ memRegion (S + 4040#64) 8) ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ (((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ ConLecheX86.Prove.F1.Apply.MaskScr S) ∗ F))) := by
  rw [sepConj_assoc (∃∗ a, _)]
  refine wpS_open3 fun a b c hφ m hm => ?_
  obtain ⟨v, hv⟩ := open4 (a := S + 4032#64) (F := memRegion (S + 4040#64) 8 ∗ (A ∗ B ∗ (C a b c ∗ F)))
    (Satisfies.mono (Entails.of_eq (by unfold ConLecheX86.Prove.F1.Apply.MaskScr; ac_rfl)) hm)
  exact h a b c hφ v m (Satisfies.mono (Entails.of_eq (by ac_rfl)) hv)

/-- **A return of `ps_lines`**: what the contract's outcome asks, from the loop's memory at the cut's `rsp` `r` when the tables are clean. -/
theorem gaps_ret {room : Room} {dc : Nat} (hdc : dc + 88 < 2 ^ 64) {x : LsArgsG V (withTab W)} {R : SepProp} {ra : Int64}
    {t st : MachineData} {r : BitVec 64} (pm : PState × FarS) (q : PImg V (withTab W)) (g : Rd) (hg : RdClean g)
    (hr : t.regs.rsp.toBitVec = r + 72#64) (hrsp : st.regs.rsp.toBitVec = r + 80#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : Res room x t x.ls.length pm q)
    (hm : st.dmem ⊨ LoopMem dc (gapArgs pm.2.g x) R ra t (gapImg pm.2.F q) g r) :
    (psLinesN V (withTab W) room).Outcome (dc + 80) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  rw [hr, grant_frame2 r dc (by lia)]
  simp only [psLinesN, MachineData.noMem]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (Entails.sepExists_right pm.1 (Entails.sepExists_right pm.2 (Entails.sepExists_right q
      (SepProp.pure_intro ⟨by have h := hres.lines; rwa [List.take_length] at h, hres.ok, hres.acc, hres.grow, hres.keep, hres.ids, hres.far⟩))))))) ?_
  simp only [LoopMem] at hm
  refine Satisfies.mono ?_ hm
  rw [cells_gap]
  unfold PCellsN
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
