import ConLecheX86Text.Version14
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86Text.F2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.GenFix2
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Store.GenFix0

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.Mk0

/-- The ghost values of a call, second form: the abstract store, its arena image (`StoreImg2`), the T_GEN image. -/
structure Args where
  st : Store
  img : StoreImg2
  g : GenImg

variable [XHost]

def mk0C (v : Node) : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x _ := GenImgsOK2 x.st x.img x.g
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.intern2 v) x.img x.g (freshW v) s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

/-- The contract of `st_mk_nanon`, second form. -/
abbrev mkNAnonC : Contract Args := mk0C (.n .anonymous)
/-- The contract of `st_mk_lzero`, second form. -/
abbrev mkLZeroC : Contract Args := mk0C (.l .zero)

/-- `st_gen_fix`'s second-form ghost value at the fixed node `v`. -/
abbrev Args.fix (x : Args) (v : Node) : ConLecheX86.F2.Prove.Store.GenFix.Args := ⟨x.st, x.img, x.g, v⟩

/-- `GenMadePost2` depends on the entry state only through `r14` and `r15`. -/
theorem genMadePost_entry {m : Option (Handle × Store)} {img : StoreImg2} {g : GenImg} {fw : List Nat} {p : Nat}
    {t t' s : MachineData} (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) :
    GenMadePost2 m img g fw p t' s = GenMadePost2 m img g fw p t s := by
  simp only [GenMadePost2, h14, h15]

/-- **The tail jump**: an outcome of `st_gen_fix` (second form) entered at the jump state `s` is an outcome of the
maker entered at `t`, when `s` keeps `t`'s stack pointer, callee-saved registers and machine constants. -/
theorem tail_out {v : Node} {x : Args} {R : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (h : ConLecheX86.F2.Prove.Store.GenFix.genFixC.Outcome 0 (x.fix v) R ra s st) :
    (mk0C v).Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨⟨⟨hg, h14', h15', hdf', hk'⟩, ha, hsp'⟩, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, trivial⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · simp only [ConLecheX86.F2.Prove.Store.GenFix.genFixC, mk0C] at hm ⊢
      rw [genMadePost_entry (t' := s.noMem) (t := t.noMem) h14 h15, hsp] at hm
      exact hm
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · refine Or.inr ⟨⟨⟨hg, ?_, ?_, hdf', ?_⟩, ha, ?_⟩, hm⟩
    · simp only [MachineData.noMem] at h14' ⊢; rw [h14', h14]
    · simp only [MachineData.noMem] at h15' ⊢; rw [h15', h15]
    · obtain ⟨k1, k2, k3, k4⟩ := hk'
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
    · simp only [MachineData.noMem] at hsp' ⊢; rw [hsp', hsp]

/-! ## `st_mk_nanon` -/

def nanonCode : Program := ⸨prog|
st_mk_nanon:
  movl $1048, %edi
  xorl %esi, %esi
  xorl %edx, %edx
  movl $6, %r8d
  xorl %r9d, %r9d
  jmp st_gen_fix⸩

inductive Cut | entry

/-- The one cut of a maker: its entry. -/
def cuts (lab : String) (v : Node) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => lab
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mk0C v).args x s ∧ (mk0C v).acc x s ∧ StackOK 0 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((mk0C v).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

theorem fixRegs0 {st : Store} {us : List (BitVec 32)} {v : Node} {t : MachineData} {hdr : Nat}
    (hlt : hdr < 2 ^ 32)
    (hh : HdrOK (BitVec.ofNat 64 hdr) v (hdrOf st v) (st.resOf v)) (hn : NatBitOK (BitVec.ofNat 64 hdr) v)
    (hfv : FvrW (BitVec.ofNat 64 hdr) us v)
    (h1 : genW1 v = 0#64) (h3 : genW3 v = 0#64) (hw : v.units = 6) (hk : genKey3 v = false)
    (hdi : t.regs.rdi.toBitVec = BitVec.ofNat 64 hdr) (hsi : t.regs.rsi.toBitVec = 0#64)
    (hdx : t.regs.rdx.toBitVec = 0#64) (h8 : t.regs.r8.toBitVec = 6#64) (h9 : t.regs.r9.toBitVec = 0#64) :
    ConLecheX86.F2.Prove.Store.GenFix.FixRegs st us v t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdi, BitVec.toNat_ofNat]; omega
  · rw [hdi]; exact hh
  · rw [hdi]; exact hn
  · rw [hdi]; exact hfv
  · rw [hsi, h1]
  · rw [hdx, h3]
  · rw [h8, hw]; rfl
  · rw [h9, hk]; rfl

/-- The register facts `st_gen_fix0`'s contract asks at the jump of a childless maker whose node has word 3 zero
and no key: `fixRegs0` without the `rdx` and `r9` registers. -/
theorem fixRegs0z {st : Store} {us : List (BitVec 32)} {v : Node} {t : MachineData} {hdr : Nat}
    (hlt : hdr < 2 ^ 32)
    (hh : HdrOK (BitVec.ofNat 64 hdr) v (hdrOf st v) (st.resOf v)) (hn : NatBitOK (BitVec.ofNat 64 hdr) v)
    (hfv : FvrW (BitVec.ofNat 64 hdr) us v)
    (h1 : genW1 v = 0#64) (h3 : genW3 v = 0#64) (hw : v.units = 6) (hk : genKey3 v = false)
    (hdi : t.regs.rdi.toBitVec = BitVec.ofNat 64 hdr) (hsi : t.regs.rsi.toBitVec = 0#64)
    (h8 : t.regs.r8.toBitVec = 6#64) :
    ConLecheX86.F2.Prove.Store.GenFix0.FixRegs0 st us v t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, h3, ?_, hk⟩
  · rw [hdi, BitVec.toNat_ofNat]; omega
  · rw [hdi]; exact hh
  · rw [hdi]; exact hn
  · rw [hdi]; exact hfv
  · rw [hsi, h1]
  · rw [h8, hw]; rfl

theorem r_nanon {k : Nat} (hk : XInfixAt nanonCode k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts "st_mk_nanon" (.n .anonymous) x R ra t).Region ((mk0C (.n .anonymous)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hg, hp⟩, hacc, hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  xrun hk
  refine exit_runs (fun m hm => ?_)
  refine Contract.Meets.use hgf (x := x.fix (.n .anonymous)) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
  · refine ConLecheX86.Prove.F10.Mk0.call0_of_sat hal hdf ?_
    simp only [ConLecheX86.F2.Prove.Store.GenFix.genFixC, mk0C, MachineData.noMem] at hm ⊢
    rw [h14, h15]
    exact hm
  · refine ⟨hok, hg, hp, trivial, rfl, rfl, fixRegs0 (by decide) (ConLecheX86.Prove.F10.Mk0.hdr_nanon _) trivial trivial
      rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  · simp only [ConLecheX86.F2.Prove.Store.GenFix.genFixC, mk0C, MachineData.noMem] at hacc ⊢
    simp only [h14, h15] at hacc ⊢
    exact hacc
  · exact hstk
  · intro st hst
    exact Eventually.done _ (Or.inl (tail_out hsp hsaved hkept hst))

/-- **`st_mk_nanon` meets its contract** (second form) at every placement `k`, given `st_gen_fix`'s. -/
theorem nanon_meets_code {k : Nat} (hk : XInfixAt nanonCode k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts "st_mk_nanon" (.n .anonymous) x R ra t).runs_label (fun | .entry => r_nanon hk hgf x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-! ## `st_mk_lzero` -/

def lzeroCode : Program := ⸨prog|
st_mk_lzero:
  movl $1040, %edi
  xorl %esi, %esi
  movl $6, %r8d
  jmp st_gen_fix0⸩

theorem r_lzero {k : Nat} (hk : XInfixAt lzeroCode k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts "st_mk_lzero" (.l .zero) x R ra t).Region ((mk0C (.l .zero)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hg, hp⟩, hacc, hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  xrun hk
  refine exit_runs (fun m hm => ?_)
  refine Contract.Meets.use hgf (x := x.fix (.l .zero)) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
  · refine ConLecheX86.Prove.F10.Mk0.call0_of_sat hal hdf ?_
    simp only [ConLecheX86.F2.Prove.Store.GenFix0.genFix0C, mk0C, MachineData.noMem] at hm ⊢
    rw [h14, h15]
    exact hm
  · refine ⟨hok, hg, hp, trivial, rfl, rfl, fixRegs0z (by decide) (ConLecheX86.Prove.F10.Mk0.hdr_lzero _) trivial trivial
      rfl rfl rfl rfl rfl rfl rfl⟩
  · simp only [ConLecheX86.F2.Prove.Store.GenFix0.genFix0C, mk0C, MachineData.noMem] at hacc ⊢
    simp only [h14, h15] at hacc ⊢
    exact hacc
  · exact hstk
  · intro st hst
    exact Eventually.done _ (Or.inl (tail_out hsp hsaved hkept hst))

/-- **`st_mk_lzero` meets its contract** (second form) at every placement `k`, given `st_gen_fix`'s. -/
theorem lzero_meets_code {k : Nat} (hk : XInfixAt lzeroCode k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts "st_mk_lzero" (.l .zero) x R ra t).runs_label (fun | .entry => r_lzero hk hgf x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

omit [XHost] in
theorem nanon_eq_text : nanonCode = ConLecheX86.Text.F2.fn.st_mk_nanon := by rfl

omit [XHost] in
theorem lzero_eq_text : lzeroCode = ConLecheX86.Text.Version14.fn.st_mk_lzero := by rfl

theorem st_mk_nanon_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_nanon k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")) :
    mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon") :=
  nanon_meets_code (nanon_eq_text ▸ hk) hgf

theorem st_mk_lzero_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lzero k)
    (hgf : ConLecheX86.F2.Prove.Store.GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") :=
  lzero_meets_code (lzero_eq_text ▸ hk) hgf

end ConLecheX86.F2.Prove.F10.Mk0
