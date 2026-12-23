import ConLecheX86.F2.Prove.F7.LitIface
import ConLecheX86.F2.Store.LitView2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7.LitOk

namespace ConLecheX86.F2.Prove.F7.LitC.Stored

/-- `lit_stored:` (4 instructions). -/
def b0 : Program := ⸨prog|
lit_stored:
  cmpl $0, 12(%r15,%rdi,4)
  jne lit_stored__byte
  movl $2, %edi
  jmp lit_ok⸩

/-- `lit_stored__byte:` (2 instructions). -/
def b1 : Program := ⸨prog|
lit_stored__byte:
  movl $4, %edi
  jmp lit_ok⸩

def code : Program := b0 ++ b1

inductive Cut | entry

variable [XHost]

def cuts (h w : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lit_stored"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (litStoredX h w).args x s.noMem ∧ (litStoredX h w).acc x s.noMem ∧
        StackOK 16 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 ∗
          (Cells s.regs.r15.toBitVec s.regs.r14.toBitVec x x.f ∗ R))
  meas
    | .entry => fun _ => 0

omit [XHost] in
/-- The jump state is a call state of `lit_ok`, with the same reservation. -/
theorem call16_of_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 ∗ P) :
    Kraken.X64.SysV.Call 16 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm' => sat_split_region (by decide) hm') (sat_split_retCell hm)

/-- **The jump to `lit_ok`** at the mask `m` of the literal's kind. -/
theorem jump {m h w : Nat} (hm124 : m = 1 ∨ m = 2 ∨ m = 4)
    (hflag : ∀ x : Args, found x.st x.V x.hs (slotsOf m) = litFlagAt (flags x.st x.V x.hs) w)
    (hlit : (litOkX m).Meets 16 (Kraken.Labels.label! "lit_ok")) {x : Args} {R : SepProp} {ra : Int64}
    {t s : MachineData} (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hrep : Rep x)
    (hnames : NamesAt x.st x.hs (slotsOf m)) (hdi : s.regs.rdi.toBitVec.toNat % 2 ^ 32 = m)
    (hacc : Acc s.regs.r15.toBitVec s.regs.r14.toBitVec x) (hstk : StackOK 16 s)
    (hmem : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 ∗
      (Cells s.regs.r15.toBitVec s.regs.r14.toBitVec x x.f ∗ R))
    {Q : MachineState → Prop} (hQ : ∀ st, (litStoredX h w).Outcome 16 x R ra t st → Q st) :
    Runs (Kraken.Labels.label! "lit_ok") s Q := by
  refine Contract.Meets.use hlit (x := x) (R := R) (ra := ra) (call16_of_sat hal hdf hmem)
    ⟨hrep, hm124, hdi, hnames⟩ hacc hstk (fun st hst => Eventually.done _ (hQ st ?_))
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases hst with ⟨hpc, ⟨hrsp, hdf', hsv, hmem'⟩, hk, hres⟩ | ⟨⟨he, hlab⟩, hany⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf', ?_, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, ?_⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · have e : (litStoredX h w).post x t.noMem st.data.noMem = (litOkX m).post x s.noMem st.data.noMem := by
        simp only [litStoredX, litOkX, MachineData.noMem]
        rw [h14, h15]
      rw [e, ← hsp]
      exact hmem'
    · show st.data.regs.rax.toBitVec = _
      rw [← hflag x]
      exact hres
  · exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans he h14 h15 hkept, hlab⟩, hany⟩

omit [XHost] in
/-- The names of a byte array literal are among a string literal's. -/
theorem names4 {st : Store} {hs : List (BitVec 32)} (h : NamesAt st hs (slotsOf 2)) : NamesAt st hs (slotsOf 4) := by
  have e : ∀ p, p ∈ slotsOf 4 → p ∈ slotsOf 2 := by
    intro p hp
    rw [slotsOf_four] at hp
    rw [slotsOf_two]
    exact List.mem_append_left _ hp
  intro p hp
  exact h p (e p hp)

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (h2 : (litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (h4 : (litOkX 4).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (h w : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts h w x R ra t).Region ((litStoredX h w).Outcome 16 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hrep, hnode, hdi, hnames⟩, hacc, hstk⟩ := hpre
  have hok := hrep.1
  have hv : x.st.viewE? h = some (.strLit w) := by
    unfold Store.viewE?; rw [hnode]
  obtain ⟨-, -, hw33⟩ := ConLecheX86.F2.Store.lit_bounds hok.wf2 hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnode
  have hF := (hok.arena.node h ent hent).2
  rw [hev] at hF
  have hhi := ConLecheX86.F2.Store.lit_hi hF hw33
  have hspan := (hok.wf2.span h ent hent).2
  have hunits : 6 ≤ ent.node.units := by rw [hev]; exact Nat.le_refl 6
  have htop := hok.wf2.top_le
  have hlen := hok.arena.len
  have hdi' : s.regs.rdi.toBitVec.toNat = h := hdi
  have hi : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by
    simp only [Handle] at *; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hacc.1.2.1
  simp only [Cells, StoreCells2]
  xrun hk
  ·
    rename_i hz
    rw [hdi', show h + 3 = h + 2 + 1 from rfl, hhi] at hz
    have hw : w < byteMark := by
      by_cases hlt : w < byteMark
      · exact hlt
      · rw [ite_eq_right hlt] at hz; exact absurd hz (by decide)
    refine exit_runs (fun m hm => ?_)
    refine jump (m := 2) (h := h) (w := w) (Or.inr (Or.inl rfl)) (fun x => ?_) h2 ?_ ?_ ?_ ?_ ?_ hrep hnames ?_
      ?_ ?_ ?_ (fun st hst => Or.inl hst)
    · simp only [litFlagAt, flags, ite_eq_left hw]
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hkept
    · exact hal
    · rfl
    · exact hacc
    · exact hstk
    · simp only [Cells, StoreCells2]; exact hm
  ·
    rename_i hz
    rw [hdi', show h + 3 = h + 2 + 1 from rfl, hhi] at hz
    have hw : ¬ w < byteMark := by
      intro hlt
      rw [ite_eq_left hlt] at hz; exact absurd hz (by decide)
    refine exit_runs (fun m hm => ?_)
    refine jump (m := 4) (h := h) (w := w) (Or.inr (Or.inr rfl)) (fun x => ?_) h4 ?_ ?_ ?_ ?_ ?_ hrep (names4 hnames) ?_
      ?_ ?_ ?_ (fun st hst => Or.inl hst)
    · simp only [litFlagAt, flags, ite_eq_right hw]
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hkept
    · exact hal
    · rfl
    · exact hacc
    · exact hstk
    · simp only [Cells, StoreCells2]; exact hm

/-- **`lit_stored` meets its contract** at every placement `k` of its code, when `lit_ok` meets its own at the masks of the
two kinds of literals. -/
theorem lit_stored_meets_code {k : Nat} (hk : XInfixAt code k)
    (h2 : (litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (h4 : (litOkX 4).Meets 16 (Kraken.Labels.label! "lit_ok")) (h w : Nat) :
    (litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts h w x R ra t).runs_label (fun | .entry => r_entry hk h2 h4 h w x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F7.LitC.Stored
