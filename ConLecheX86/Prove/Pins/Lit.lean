import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Pins.Lit

open ConLecheX86.Prove.F1

def b0 : Program := ⸨prog|
pn_lit:
  movq %rsi, %rax
  subq %rdi, %rax
  cmpq %rcx, %rax
  jb cl_exhausted
  xorl %r8d, %r8d
  jmp pn_lit__test⸩

def b1 : Program := ⸨prog|
pn_lit__loop:
  movzbl (%rdi,%r8), %r9d
  cmpb (%rdx,%r8), %r9b
  jne cl_exhausted
  addq $1, %r8⸩

def b2 : Program := ⸨prog|
pn_lit__test:
  cmpq %rcx, %r8
  jb pn_lit__loop
  leaq (%rdi,%rcx), %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-- The ghost values of a call: the cursor and the bytes up to the end, the literal's address and bytes. -/
structure Args where
  pos : BitVec 64
  D : List (BitVec 8)
  lit : BitVec 64
  T : List (BitVec 8)

variable [XHost]

def litC : Contract Args where
  pre x _ := (x.pos ↦ᵣ x.D) ∗ (x.lit ↦ᵣ x.T)
  args x t := t.regs.rdi.toBitVec = x.pos ∧ t.regs.rsi.toBitVec = x.pos + BitVec.ofNat 64 x.D.length ∧
    x.D.length < 2 ^ 64 ∧ t.regs.rdx.toBitVec = x.lit ∧ t.regs.rcx.toNat = x.T.length ∧ x.T.length < 2 ^ 32
  post x _ _ := (x.pos ↦ᵣ x.D) ∗ (x.lit ↦ᵣ x.T)
  res x t s := x.T <+: x.D ∧ s.regs.rax.toBitVec = x.pos + BitVec.ofNat 64 x.T.length ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧
    s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.pos x.D.length ∧ X86WP.RdOK x.lit x.T.length

inductive Cut | entry | loop

/-- The access facts at the cuts, at the registers that hold the buffers. -/
def Acc (x : Args) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec x.D.length ∧ X86WP.RdOK s.regs.rdx.toBitVec x.T.length ∧
    X86WP.RdOK s.regs.rsp.toBitVec 8

/-- The registers the call keeps, as at the entry `t`. -/
def Keep (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧
    s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- The loop's registers at `pn_lit__test`: `r8 = i ≤ |T|`, the first `i` bytes of `T` and `D` equal. -/
def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  Keep t s ∧ litC.args x s ∧ Acc x s ∧ x.T.length ≤ x.D.length ∧ s.regs.r8.toBitVec.toNat ≤ x.T.length ∧
    x.T.take s.regs.r8.toBitVec.toNat = x.D.take s.regs.r8.toBitVec.toNat

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pn_lit" | .loop => "pn_lit__test"
  pre
    | .entry => fun s => Keep t s ∧ litC.args x s ∧ litC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (litC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => x.T.length - s.regs.r8.toBitVec.toNat

/-! ## Values -/

omit [XHost] in
theorem ofNat_toNat64 (r : UInt64) : BitVec.ofNat 64 r.toNat = r.toBitVec := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt r.toBitVec.isLt

omit [XHost] in
/-- Two loaded bytes equal: the one-byte lists equal. -/
theorem byte_eq {D T : List (BitVec 8)} {i : Nat} (hD : i < D.length) (hT : i < T.length)
    (h : wordOfBytes .W8 ((D.drop i).take 1) = wordOfBytes .W8 ((T.drop i).take 1)) :
    (D.drop i).take 1 = (T.drop i).take 1 := by
  have e := congrArg BitVec.toNat h
  rw [wob8_at hD, wob8_at hT] at e
  rw [take1_of_lt hD, take1_of_lt hT, BitVec.eq_of_toNat_eq e]

omit [XHost] in
/-- One more equal byte: the equal prefixes grow by one. -/
theorem take_succ_eq {D T : List (BitVec 8)} {i : Nat} (h : T.take i = D.take i)
    (hb : (D.drop i).take 1 = (T.drop i).take 1) : T.take (i + 1) = D.take (i + 1) := by
  rw [List.take_add, List.take_add, h, hb]

/-! ## The two ways out -/

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem lit_rej {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A : SepProp}
    (hm : st.dmem ⊨ A ∗ litC.pre x t.noMem ∗ R)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) :
    litC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `pn_lit`: what the contract's outcome asks, from the result and the memory. -/
theorem lit_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : litC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (litC.pre x t.noMem ∗ R)) :
    litC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  replace hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (litC.pre x t.noMem ∗ R) := by
    rw [memRegion_zero, SepProp.emp_sepConj]; exact hm
  apply sysv_ret_mem (by omega)
  simp only [litC, BitVec.sub_zero] at hm ⊢
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (litC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi0, hsi0, hdx0, hcx0, h100, h110⟩,
    ⟨hdi, hsi, hD64, hdx, hcx, hT32⟩, ⟨hrD, hrT, hrS⟩, hTD, hi, htk⟩ := hpre
  have hcx' : s.regs.rcx.toBitVec.toNat = x.T.length := hcx
  xrun hk
  ·
    have hge : s.regs.r8.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    xend
    have hn : s.regs.r8.toBitVec.toNat = x.T.length := by
      have : ¬ s.regs.r8.toBitVec.toNat < s.regs.rcx.toBitVec.toNat := by simpa [BitVec.ult] using hge
      omega
    refine lit_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · refine ⟨?_, ?_, hdi0, hsi0, hdx0, hcx0, h100, h110⟩
      · rw [hn, List.take_length] at htk; rw [htk]; exact List.take_prefix _ _
      · show s.regs.rdi.toBitVec + s.regs.rcx.toBitVec = _
        rw [hdi, ← hcx, ofNat_toNat64]
    · rw [hsp] at hm; exact hm
  ·
    have hlt : s.regs.r8.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have hlt' : s.regs.r8.toBitVec.toNat < x.T.length := by
      have : s.regs.r8.toBitVec.toNat < s.regs.rcx.toBitVec.toNat := by simpa [BitVec.ult] using hlt
      omega
    have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
        litC.pre x t.noMem ∗ R) (a := x.pos) (L := x.D) (addr := s.regs.rdi.toBitVec + s.regs.r8.toBitVec)
      s.regs.r8.toBitVec.toNat .W8
      (by simp only [litC]; xent) (by simp only [Width.bytes]; omega) (by rw [hdi, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have r1 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
        litC.pre x t.noMem ∗ R) (a := x.lit) (L := x.T) (addr := s.regs.rdx.toBitVec + s.regs.r8.toBitVec)
      s.regs.r8.toBitVec.toNat .W8
      (by simp only [litC]; xent) (by simp only [Width.bytes]; omega) (by rw [hdx, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    xrun hk
    ·
      xend; exact lit_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
    ·
      have he : wordOfBytes .W8 ((x.D.drop s.regs.r8.toBitVec.toNat).take 1) =
          wordOfBytes .W8 ((x.T.drop s.regs.r8.toBitVec.toNat).take 1) := by assumption
      have h1 : (s.regs.r8.toBitVec + 1#64).toNat = s.regs.r8.toBitVec.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi0, hsi0, hdx0, hcx0, h100, h110⟩,
          ⟨hdi, hsi, hD64, hdx, hcx, hT32⟩, ⟨hrD, hrT, hrS⟩, hTD, ?_, ?_⟩
        · show (s.regs.r8.toBitVec + 1#64).toNat ≤ _
          rw [h1]; omega
        · show x.T.take (s.regs.r8.toBitVec + 1#64).toNat = x.D.take (s.regs.r8.toBitVec + 1#64).toNat
          rw [h1]; exact take_succ_eq htk (byte_eq (by omega) hlt' he)
      · exact hm
      · show x.T.length - (s.regs.r8.toBitVec + 1#64).toNat < x.T.length - s.regs.r8.toBitVec.toNat
        rw [h1]; omega

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (litC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi0, hsi0, hdx0, hcx0, h100, h110⟩,
    ⟨hdi, hsi, hD64, hdx, hcx, hT32⟩, ⟨hrD, hrT⟩, hrS⟩ := hpre
  have hrD' : X86WP.RdOK s.regs.rdi.toBitVec x.D.length := hdi ▸ hrD
  have hrT' : X86WP.RdOK s.regs.rdx.toBitVec x.T.length := hdx ▸ hrT
  have hroom : s.regs.rsi.toBitVec - s.regs.rdi.toBitVec = BitVec.ofNat 64 x.D.length := by
    rw [hsi, hdi, X86WP.bv_add_sub_cancel_left]
  have hcx' : s.regs.rcx.toBitVec.toNat = x.T.length := hcx
  xrun hk
  ·
    xend; exact lit_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · have hge : BitVec.ult (s.regs.rsi.toBitVec - s.regs.rdi.toBitVec) s.regs.rcx.toBitVec = false := by
      assumption
    have hTD : x.T.length ≤ x.D.length := by
      rw [hroom] at hge
      have : ¬ (BitVec.ofNat 64 x.D.length).toNat < s.regs.rcx.toBitVec.toNat := by
        simpa [BitVec.ult] using hge
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hD64] at this
      omega
    xcut .loop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi0, hsi0, hdx0, hcx0, h100, h110⟩,
        ⟨hdi, hsi, hD64, hdx, hcx, hT32⟩, ⟨hrD', hrT', hrS⟩, hTD, Nat.zero_le _, rfl⟩
    · exact hm
    · show x.T.length - (0#64 : BitVec 64).toNat < 2 ^ 64
      omega

/-- **`pn_lit` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pn_lit_meets_code {k : Nat} (hk : XInfixAt code k) :
    litC.Meets 0 (Kraken.Labels.label! "pn_lit") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hargs, hacc, hstk.ret (by decide)⟩ hmem

omit [XHost] in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Pins1b.fn.pn_lit := by rfl

/-- **`pn_lit`, the pinned text.** The code the reader reads from the pinned text of `pn_lit`,
placed anywhere in any host program, meets `litC`: for every cursor `pos` with the bytes `D` up to `end = rsi`
and every literal `T` at `lit = rdx` (`len = rcx < 2^32`), both lent read-only and readable, every caller's frame
and return address, the call either returns (System V registers kept, `D` and `T` unchanged) and then `T` is a
prefix of `D`, `rax = pos + |T|` and `rdi`, `rsi`, `rdx`, `rcx`, `r10`, `r11` are kept; or it ends at
`cl_exhausted` with `r14`, `r15` and the machine constants as at the call and DF clear (`F1.GiveUpAt`). -/
theorem pn_lit_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Pins1b.fn.pn_lit k) :
    litC.Meets 0 (Kraken.Labels.label! "pn_lit") :=
  pn_lit_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Pins.Lit
