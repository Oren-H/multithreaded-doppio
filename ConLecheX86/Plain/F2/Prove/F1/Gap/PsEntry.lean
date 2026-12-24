import ConLecheX86.Plain.F2.Prove.F1.Gap.PsDefs
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Entry
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Words

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

open ConLecheX86.F2.Prove.F1.PsLines2 _root_.ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove.F1.PsLines (off off_zero)

namespace ConLecheX86.F2.Prove.F1.Gap
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}

def c_sm0 : Program := ⸨prog|
ps_plain__small:
  movq %rcx, 2424888(%r14)
  movq $1, 2097152(%r14)
  movq $1, 2162688(%r14)
  movq $1, 2359296(%r14)
  movq $0, 2424832(%r14)
  movq $0, 2424840(%r14)
  movl $-6, 2424848(%r14)
  movl $99, 2425088(%r14)
  movabsq $72057594037927936, %rax
  movq %rax, 2425096(%r14)
  movabsq $4179340454199820288, %rax
  movq %rax, 2425104(%r14)
  movabsq $-720294465402568704, %rax
  movq %rax, 2425112(%r14)
  movabsq $8536140394893047414, %rax
  movq %rax, 2425128(%r14)
  movabsq $-9187201950435737472, %rax
  movq %rax, 2425136(%r14)
  movabsq $71777214294589695, %rax
  movq %rax, 2425144(%r14)
  movabsq $281470681808895, %rax
  movq %rax, 2425152(%r14)
  movabsq $42949672960001, %rax
  movq %rax, 2425160(%r14)
  movabsq $2481606957173770877, %rax
  movq %rax, 2425168(%r14)
  movabsq $4189024344361564986, %rax
  movq %rax, 2425176(%r14)
  movabsq $3472339232258138668, %rax
  movq %rax, 2425184(%r14)
  movabsq $3472328338946549282, %rax
  movq %rax, 2425192(%r14)
  movabsq $3472328296394550886, %rax
  movq %rax, 2425200(%r14)
  movabsq $3472328296228332142, %rax
  movq %rax, 2425208(%r14)
  movabsq $3472328296227682850, %rax
  movq %rax, 2425216(%r14)
  movabsq $3472328296227680314, %rax
  movq %rax, 2425224(%r14)
  movabsq $3472328296227680304, %rax
  movq %rax, 2425232(%r14)⸩

def c_sm2 : Program := ⸨prog|
  cmpl $0, 3696(%r14)
  jne ps_plain__gaps
  jmp ps_plain__next⸩

/-- The block `ps_plain__small` in the code. -/
theorem at_small {k : Nat} (hk : XInfixAt PsLines2.code k) : XInfixAt c_small (k + List.length c_entry) := by
  unfold PsLines2.code at hk
  iterate 165 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk rfl

/-- What the entry leaves at `ps_plain__gaps`: the frame, `rbx` = the first line's first byte. -/
def Ent0 {A : RestView} (x : LsArgs V (withTab A)) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    s.regs.rbx.toBitVec = x.base

/-- A run from `ps_plain__gaps` behind the entry reaches `T`. -/
def Gaps0H {A : RestView} (dc : Nat) (x : LsArgs V (withTab A)) (R : SepProp) (ra : Int64) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (s : MachineData), Ent0 x t s → RdShape g → Satisfies (LoopMem dc x R ra t x.q g s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_plain__gaps") s T

/-- The entry's cut: `encuts` without what is said of the parse state. -/
def encutsG {A : RestView} (room : Room) (dc : Nat) (x : LsArgs V (withTab A)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ENCut where
  lab
    | .entry => "ps_plain"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (s.regs.rdi.toBitVec = x.base ∧ s.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧ LinesAt x.ls x.L) ∧
        (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab A) room).acc x s ∧ StackAt (dc + 80) s.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64
  mem := (encuts room dc x R ra t).mem
  meas := (encuts room dc x R ra t).meas

set_option maxHeartbeats 4000000 in
theorem r_entryG {z : BitVec 32} {cs : Chunks} {k : Nat} (hk : XInfixAt PsLines2.code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab (farView z cs W))) (R : SepProp) (ra : Int64) (t : MachineData) (hPart14 : RdLoopAcc t.regs.r14.toBitVec)
    {T : MachineState → Prop} (hok0 : z = 0#32 → POK V (withTab (farView z cs W)) x.p x.q) (hx0 : z = 0#32 → x.q.ids.xl ≤ x.p.exprs.size)
    (hnext : z = 0#32 → NextH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t 0 x.p x.q T)
    (hgaps : z ≠ 0#32 → Gaps0H dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t T) :
    (encutsG room dc x (RdKt t.regs.r14.toBitVec ∗ R) ra t).Region (fun st => Runs st.pc st.data T) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hLA⟩, ⟨hrL, hrN, hacc⟩, ⟨hsr, hsw⟩, hdc⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hwT : RdTabAcc s.regs.r14.toBitVec := hacc.2.2.2.2
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1.state
  have w1 : WrOK (s.regs.r14.toBitVec + 2097152#64) 8 := rdTab_wr hwT 2097152 8 (by decide) (by decide)
  have w2 : WrOK (s.regs.r14.toBitVec + 2162688#64) 8 := rdTab_wr hwT 2162688 8 (by decide) (by decide)
  have w3 : WrOK (s.regs.r14.toBitVec + 2359296#64) 8 := rdTab_wr hwT 2359296 8 (by decide) (by decide)
  have w4 : WrOK (s.regs.r14.toBitVec + 2424832#64) 8 := rdTab_wr hwT 2424832 8 (by decide) (by decide)
  have w5 : WrOK (s.regs.r14.toBitVec + 2424840#64) 8 := rdTab_wr hwT 2424840 8 (by decide) (by decide)
  have w6 : WrOK (s.regs.r14.toBitVec + 2424848#64) 4 := rdTab_wr hwT 2424848 4 (by decide) (by decide)
  have w7 : WrOK (s.regs.r14.toBitVec + 2424888#64) 8 := rdTab_wr hwT 2424888 8 (by decide) (by decide)
  have hW14' : WrOK (s.regs.r14.toBitVec + 2425088#64) 152 := by rw [h14]; exact hPart14.1
  have a1 : WrOK (s.regs.r14.toBitVec + 2425240#64) 208 := by rw [h14]; exact hPart14.2.1
  have a2 : WrOK (s.regs.r14.toBitVec + 2425560#64) 8 := by rw [h14]; exact hPart14.2.2.1
  have a3 : WrOK (s.regs.r14.toBitVec + 2428928#64) 49152 := by rw [h14]; exact hPart14.2.2.2
  have u88 : WrOK (s.regs.r14.toBitVec + 2425088#64) 4 := lp_wr hW14' 2425088 4 (by decide) (by decide)
  have u96 : WrOK (s.regs.r14.toBitVec + 2425096#64) 8 := lp_wr hW14' 2425096 8 (by decide) (by decide)
  have u104 : WrOK (s.regs.r14.toBitVec + 2425104#64) 8 := lp_wr hW14' 2425104 8 (by decide) (by decide)
  have u112 : WrOK (s.regs.r14.toBitVec + 2425112#64) 8 := lp_wr hW14' 2425112 8 (by decide) (by decide)
  have u128 : WrOK (s.regs.r14.toBitVec + 2425128#64) 8 := lp_wr hW14' 2425128 8 (by decide) (by decide)
  have u136 : WrOK (s.regs.r14.toBitVec + 2425136#64) 8 := lp_wr hW14' 2425136 8 (by decide) (by decide)
  have u144 : WrOK (s.regs.r14.toBitVec + 2425144#64) 8 := lp_wr hW14' 2425144 8 (by decide) (by decide)
  have u152 : WrOK (s.regs.r14.toBitVec + 2425152#64) 8 := lp_wr hW14' 2425152 8 (by decide) (by decide)
  have u160 : WrOK (s.regs.r14.toBitVec + 2425160#64) 8 := lp_wr hW14' 2425160 8 (by decide) (by decide)
  have u168 : WrOK (s.regs.r14.toBitVec + 2425168#64) 8 := lp_wr hW14' 2425168 8 (by decide) (by decide)
  have u176 : WrOK (s.regs.r14.toBitVec + 2425176#64) 8 := lp_wr hW14' 2425176 8 (by decide) (by decide)
  have u184 : WrOK (s.regs.r14.toBitVec + 2425184#64) 8 := lp_wr hW14' 2425184 8 (by decide) (by decide)
  have u192 : WrOK (s.regs.r14.toBitVec + 2425192#64) 8 := lp_wr hW14' 2425192 8 (by decide) (by decide)
  have u200 : WrOK (s.regs.r14.toBitVec + 2425200#64) 8 := lp_wr hW14' 2425200 8 (by decide) (by decide)
  have u208 : WrOK (s.regs.r14.toBitVec + 2425208#64) 8 := lp_wr hW14' 2425208 8 (by decide) (by decide)
  have u216 : WrOK (s.regs.r14.toBitVec + 2425216#64) 8 := lp_wr hW14' 2425216 8 (by decide) (by decide)
  have u224 : WrOK (s.regs.r14.toBitVec + 2425224#64) 8 := lp_wr hW14' 2425224 8 (by decide) (by decide)
  have u232 : WrOK (s.regs.r14.toBitVec + 2425232#64) 8 := lp_wr hW14' 2425232 8 (by decide) (by decide)
  clear hW14' hPart14
  refine wpS_rdTab s.regs.r14.toBitVec ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80)) (dc + 80) ∗ (x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ (farView z cs W).ro ∗
    PCells V (farView z cs W) s.regs.r15.toBitVec s.regs.r14.toBitVec (toW x.q) ∗ (memRegion (s.regs.r14.toBitVec + 2425088#64) 152 ∗ (RdKt s.regs.r14.toBitVec ∗ R))) ?_ ?_
  · simp only [ConLecheX86.F2.Prove.Twin.psLinesCT, MachineData.noMem]
    rw [PCells_withTab, ← h14, ← h15]
    show _ ∗ _ ∗ ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ (farView z cs W).ro ∗ _) ∗ (_ ∗ (_ ∗ R)) ⊢ _
    xent
  intro z1 z2 vn vm vl w v hz1 hz2 l1 l2 l3
  rw [grant_entry2 _ _ (by lia), lpRaw_split]
  generalize hF : RdK s.regs.r14.toBitVec z1 z2 vn vm vl w v = K
  refine wpS_open8 (s.regs.r14.toBitVec + 2425120#64) (RdKt s.regs.r14.toBitVec ∗ RdW s.regs.r14.toBitVec ∗ K ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 72#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 56#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 52#64) 4 ∗
    memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 dc) dc) ∗
    (memRegion (s.regs.r14.toBitVec + 2425088#64) 4 ∗ memRegion (s.regs.r14.toBitVec + 2425092#64) 4 ∗ memRegion (s.regs.r14.toBitVec + 2425096#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425104#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425112#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425128#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425136#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425144#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425152#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425160#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425168#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425176#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425184#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425192#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425200#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425208#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425216#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425224#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425232#64) 8) ∗
    ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ (farView z cs W).ro ∗ PCells V (farView z cs W) s.regs.r15.toBitVec s.regs.r14.toBitVec (toW x.q) ∗ R)) (by xent) ?_
  intro v0
  generalize hG : ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ (farView z cs W).ro ∗
    PCells V (farView z cs W) s.regs.r15.toBitVec s.regs.r14.toBitVec (toW x.q) ∗ R) = G
  generalize hJ : memRegion (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 dc) dc = J
  refine wpS_open4 (s.regs.rsp.toBitVec - 52#64) (RdKt s.regs.r14.toBitVec ∗ RdW s.regs.r14.toBitVec ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 56#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗ ((s.regs.r14.toBitVec + 2425120#64) ↦₆₄ v0) ∗ memRegion (s.regs.r14.toBitVec + 2425088#64) 4 ∗ memRegion (s.regs.r14.toBitVec + 2425092#64) 4 ∗ memRegion (s.regs.r14.toBitVec + 2425096#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425104#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425112#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425128#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425136#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425144#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425152#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425160#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425168#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425176#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425184#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425192#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425200#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425208#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425216#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425224#64) 8 ∗ memRegion (s.regs.r14.toBitVec + 2425232#64) 8 ∗ (K ∗ J ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ G)) (by xent) ?_
  intro w20
  rw [SepProp.sepConj_left_comm]
  unfold RdW
  generalize hH : (K ∗ J ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ G) = H
  clear hmem hwT
  have hR : z = 0#32 → ∀ (s' : MachineData) (lim : BitVec 64), (lim = 0#64 ∨ lim = 8#64) →
      s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false →
      Kept t s' → s'.regs.rbx = s.regs.rdi → s'.regs.rbp.toBitVec = ieW 255#8 → s'.regs.r12.toBitVec = 0#64 → s'.regs.r13.toBitVec = 0#64 →
      LoopRegs LG room dc x t 0 x.p x.q (gFresh vn vm vl w20 w v lim) s' := by
    intro hz0 s' lim hl e1 e2 e3 e4 e5 e6 e7 e8 e9
    refine ⟨⟨by rw [e1, ← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by rw [e1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), e2.trans h14, e3.trans h15, e4, e5, e7, Nat.zero_le _, rfl, hok0 hz0,
      by rw [← h14, ← h15]; exact hacc, Grow2.refl _, (withTab (farView z cs W)).keep_refl _, ⟨ConLecheX86.Prove.Twin.IdKeepW.refl' _, hx0 hz0⟩, hLA, hrL, hrN,
      by rw [← hsp]; exact ⟨hsr, hsw⟩, hdc, gFresh_ok _ _ l1 l2 l3 _ _ _ hl⟩, ?_, ?_, ?_⟩
    · rw [e6, hdi, off_zero]; simp
    · intro h; exact absurd e8 h
    · rw [e8, e9]; exact PredSt.reset _
  have hM : ∀ (m' : DataMem) (lim : BitVec 64), (m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec - 72#64) ↦₆₄ 18446526518288327212#64) ∗
      ((s.regs.rsp.toBitVec - 64#64) ↦₆₄ 18391049847271730301#64) ∗ ((s.regs.rsp.toBitVec - 56#64) ↦₃₂ 0#32) ∗
      ((s.regs.rsp.toBitVec - 52#64) ↦₃₂ w20) ∗ ((s.regs.rsp.toBitVec - 48#64) ↦₆₄ 0#64) ∗
      ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗ J ∗ G ∗ KtCells s.regs.r14.toBitVec ∗
      (((s.regs.r14.toBitVec + 2425088#64) ↦₃₂ 99#32) ∗ memRegion (s.regs.r14.toBitVec + 2425092#64) 4 ∗ ((s.regs.r14.toBitVec + 2425120#64) ↦₆₄ v0) ∗ ((s.regs.r14.toBitVec + 2425096#64) ↦₆₄ 72057594037927936#64) ∗ ((s.regs.r14.toBitVec + 2425104#64) ↦₆₄ 4179340454199820288#64) ∗ ((s.regs.r14.toBitVec + 2425112#64) ↦₆₄ 17726449608306982912#64) ∗ ((s.regs.r14.toBitVec + 2425128#64) ↦₆₄ 8536140394893047414#64) ∗ ((s.regs.r14.toBitVec + 2425136#64) ↦₆₄ 9259542123273814144#64) ∗ ((s.regs.r14.toBitVec + 2425144#64) ↦₆₄ 71777214294589695#64) ∗ ((s.regs.r14.toBitVec + 2425152#64) ↦₆₄ 281470681808895#64) ∗ ((s.regs.r14.toBitVec + 2425160#64) ↦₆₄ 42949672960001#64) ∗ ((s.regs.r14.toBitVec + 2425168#64) ↦₆₄ 2481606957173770877#64) ∗ ((s.regs.r14.toBitVec + 2425176#64) ↦₆₄ 4189024344361564986#64) ∗ ((s.regs.r14.toBitVec + 2425184#64) ↦₆₄ 3472339232258138668#64) ∗ ((s.regs.r14.toBitVec + 2425192#64) ↦₆₄ 3472328338946549282#64) ∗ ((s.regs.r14.toBitVec + 2425200#64) ↦₆₄ 3472328296394550886#64) ∗ ((s.regs.r14.toBitVec + 2425208#64) ↦₆₄ 3472328296228332142#64) ∗ ((s.regs.r14.toBitVec + 2425216#64) ↦₆₄ 3472328296227682850#64) ∗ ((s.regs.r14.toBitVec + 2425224#64) ↦₆₄ 3472328296227680314#64) ∗ ((s.regs.r14.toBitVec + 2425232#64) ↦₆₄ 3472328296227680304#64)) ∗
      ((s.regs.r14.toBitVec + 2097152#64) ↦₆₄ 1#64) ∗ ((s.regs.r14.toBitVec + 2162688#64) ↦₆₄ 1#64) ∗
      ((s.regs.r14.toBitVec + 2359296#64) ↦₆₄ 1#64) ∗
      ((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ 0#64) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ 0#64) ∗
      ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ 4294967290#32) ∗ ((s.regs.r14.toBitVec + 2424888#64) ↦₆₄ lim) ∗ K) →
      m' ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t x.q (gFresh vn vm vl w20 w v lim) (s.regs.rsp.toBitVec - 72#64) := by
    intro m' lim hm
    refine lp_mem0 (v := v0) ?_
    rw [loopMem_entry, ← h14, ← h15, lp_entry, fresh_cells _ hz1 hz2, hJ, hF, ← hbx, ← hbp, ← h12, ← h13, ← hsi,
      show (gFresh vn vm vl w20 w v lim).fn = 18446526518288327212#64 by show fnW _ _ = _; decide,
      show (gFresh vn vm vl w20 w v lim).ie = 18391049847271730301#64 by show ieW _ = _; decide]
    subst hG
    refine Satisfies.mono ?_ hm
    show _ ⊢ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (_ ↦₃₂ 0#32) ∗ (_ ↦₃₂ w20) ∗ (_ ↦₆₄ 0#64) ∗ _
    xent
  have hE : ∀ (s' : MachineData), s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false →
      Kept t s' → s'.regs.rbx = s.regs.rdi → Ent0 x t s' := by
    intro s' e1 e2 e3 e4 e5 e6
    exact ⟨by rw [e1, ← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by rw [e1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), e2.trans h14, e3.trans h15, e4, e5, by rw [e6, hdi]⟩
  have hSh : ∀ lim : BitVec 64, RdShape (gFresh vn vm vl w20 w v lim) := fun lim =>
    ⟨(List.length_set ..).trans (List.length_replicate ..),
      (List.length_set ..).trans (List.length_replicate ..),
      (List.length_set ..).trans (List.length_replicate ..), l1, l2, l3, fun _ => ⟨⟨_, set0 4095 _ _⟩, ⟨_, set0 1023 _ _⟩, ⟨_, set0 1023 _ _⟩, l1, l2, l3⟩⟩
  have hG' : G = ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ (farView z cs W).ro ∗
      (PCells V W s.regs.r15.toBitVec s.regs.r14.toBitVec (unGap (toW x.q)) ∗ ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ z) ∗
        ConLecheX86.Hand.Prove.F1.Far.FarCells s.regs.r14.toBitVec (toW x.q).wi.2) ∗ R) := by
    rw [← hG, PCells_gap]
  have tail : ∀ (Q : MachineData → Prop) (s' : MachineData) (lim : BitVec 64), (lim = 0#64 ∨ lim = 8#64) →
      s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false →
      Kept t s' → s'.regs.rbx = s.regs.rdi → s'.regs.rbp.toBitVec = ieW 255#8 → s'.regs.r12.toBitVec = 0#64 → s'.regs.r13.toBitVec = 0#64 →
      wpS (c_kt ++ c_sm2) Q (fun a s' => Runs a s' ((encutsG room dc x (RdKt t.regs.r14.toBitVec ∗ R) ra t).Tgt (fun st => Runs st.pc st.data T) 1)) s'
        (Satisfies (RdKt s.regs.r14.toBitVec ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec - 72#64) ↦₆₄ 18446526518288327212#64) ∗
      ((s.regs.rsp.toBitVec - 64#64) ↦₆₄ 18391049847271730301#64) ∗ ((s.regs.rsp.toBitVec - 56#64) ↦₃₂ 0#32) ∗
      ((s.regs.rsp.toBitVec - 52#64) ↦₃₂ w20) ∗ ((s.regs.rsp.toBitVec - 48#64) ↦₆₄ 0#64) ∗
      ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗ J ∗ G ∗
      (((s.regs.r14.toBitVec + 2425088#64) ↦₃₂ 99#32) ∗ memRegion (s.regs.r14.toBitVec + 2425092#64) 4 ∗ ((s.regs.r14.toBitVec + 2425120#64) ↦₆₄ v0) ∗ ((s.regs.r14.toBitVec + 2425096#64) ↦₆₄ 72057594037927936#64) ∗ ((s.regs.r14.toBitVec + 2425104#64) ↦₆₄ 4179340454199820288#64) ∗ ((s.regs.r14.toBitVec + 2425112#64) ↦₆₄ 17726449608306982912#64) ∗ ((s.regs.r14.toBitVec + 2425128#64) ↦₆₄ 8536140394893047414#64) ∗ ((s.regs.r14.toBitVec + 2425136#64) ↦₆₄ 9259542123273814144#64) ∗ ((s.regs.r14.toBitVec + 2425144#64) ↦₆₄ 71777214294589695#64) ∗ ((s.regs.r14.toBitVec + 2425152#64) ↦₆₄ 281470681808895#64) ∗ ((s.regs.r14.toBitVec + 2425160#64) ↦₆₄ 42949672960001#64) ∗ ((s.regs.r14.toBitVec + 2425168#64) ↦₆₄ 2481606957173770877#64) ∗ ((s.regs.r14.toBitVec + 2425176#64) ↦₆₄ 4189024344361564986#64) ∗ ((s.regs.r14.toBitVec + 2425184#64) ↦₆₄ 3472339232258138668#64) ∗ ((s.regs.r14.toBitVec + 2425192#64) ↦₆₄ 3472328338946549282#64) ∗ ((s.regs.r14.toBitVec + 2425200#64) ↦₆₄ 3472328296394550886#64) ∗ ((s.regs.r14.toBitVec + 2425208#64) ↦₆₄ 3472328296228332142#64) ∗ ((s.regs.r14.toBitVec + 2425216#64) ↦₆₄ 3472328296227682850#64) ∗ ((s.regs.r14.toBitVec + 2425224#64) ↦₆₄ 3472328296227680314#64) ∗ ((s.regs.r14.toBitVec + 2425232#64) ↦₆₄ 3472328296227680304#64)) ∗
      ((s.regs.r14.toBitVec + 2097152#64) ↦₆₄ 1#64) ∗ ((s.regs.r14.toBitVec + 2162688#64) ↦₆₄ 1#64) ∗
      ((s.regs.r14.toBitVec + 2359296#64) ↦₆₄ 1#64) ∗
      ((s.regs.r14.toBitVec + 2424832#64) ↦₆₄ 0#64) ∗ ((s.regs.r14.toBitVec + 2424840#64) ↦₆₄ 0#64) ∗
      ((s.regs.r14.toBitVec + 2424848#64) ↦₃₂ 4294967290#32) ∗ ((s.regs.r14.toBitVec + 2424888#64) ↦₆₄ lim) ∗ K))) := by
    intro Q s' lim hl e1 e2 e3 e4 e5 e6 e7 e8 e9
    refine kt_entry (S := s.regs.r14.toBitVec) (rest := c_sm2) (by rw [e2]) a1 a2 a3 fun a => ?_
    have hw : RdOK (s'.regs.r14.toBitVec + 3696#64) 4 := by rw [e2]; exact RdOK.within_wr hS (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    rw [hG', ← e2]
    unfold c_sm2
    xrun hk stops ["ps_plain__next", "ps_plain__gaps"]
    · rename_i hz
      refine exit_end fun m hm => hgaps (by simpa using hz) (gFresh vn vm vl w20 w v lim) _ (hE _ e1 e2 e3 e4 e5 e6) (hSh _) ?_
      have hm2 := hM m lim (by rw [hG', ← e2]; xsep hm)
      rw [← e1] at hm2
      exact hm2
    · rename_i hz
      refine exit_end fun m hm => hnext hz (gFresh vn vm vl w20 w v lim) _ (hR hz _ lim hl e1 e2 e3 e4 e5 e6 e7 e8 e9) (CntOK.zero ..) ?_
      have hm2 := hM m lim (by rw [hG', ← e2]; xsep hm)
      rw [← e1] at hm2
      exact hm2
  subst hH
  have hie : (18391049847271730301#64 : BitVec 64) = ieW 255#8 := by decide
  xrun hk stops ["ps_plain__small"]
  · refine X86WP.Loop.exit_goto_at (at_small hk) (X86WP.Loop.label_head (at_small hk) rfl) rfl ?_
    show wpS (c_sm0 ++ (c_kt ++ c_sm2)) _ _ _ _
    unfold c_sm0
    simp only [List.cons_append, List.nil_append]
    xstep 43
    refine X86WP.wpS_conseq ?_ (tail _ _ 0#64 (Or.inl rfl) rfl rfl rfl hdf hkept rfl hie rfl rfl)
    intro m hm
    xsep hm
  · refine X86WP.Loop.exit_goto_at (at_small hk) (X86WP.Loop.label_head (at_small hk) rfl) rfl ?_
    show wpS (c_sm0 ++ (c_kt ++ c_sm2)) _ _ _ _
    unfold c_sm0
    simp only [List.cons_append, List.nil_append]
    xstep 43
    refine X86WP.wpS_conseq ?_ (tail _ _ 8#64 (Or.inr rfl) rfl rfl rfl hdf hkept rfl hie rfl rfl)
    intro m hm
    xsep hm

end ConLecheX86.F2.Prove.F1.Gap

end ConLecheX86.Plain
