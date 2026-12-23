import ConLecheX86Text.Version14
import X86WP.Loop.Tactic
import ConLecheX86Text.F1Ind
import ConLecheX86.Prove.F1.Line
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLeche.Json.Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1

def b0 : Program := ⸨prog|
pi_bool:
  movl (%rdi), %eax
  cmpl $0x65757274, %eax
  je pi_bool__true
  cmpl $0x736c6166, %eax
  jne cl_reject
  cmpb $101, 4(%rdi)
  jne cl_reject
  leaq 5(%rdi), %rdx
  xorl %eax, %eax
  retq⸩

def b1 : Program := ⸨prog|
pi_bool__true:
  leaq 4(%rdi), %rdx
  movl $1, %eax
  retq⸩

def code : Program := b0 ++ b1

/-- What a normal return of `pi_bool` gives: `rdx = p + n`, `rax = b`, and the `n` bytes at `p` are the JSON
literal of `b` (con-leche's grammar), with no line feed among them. -/
def BoolRes (x : LineArgs) (rax rdx : BitVec 64) : Prop :=
  ∃ n b, rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 b.toNat ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ ConLeche.Json.ValueText (bytesU (x.L.take n)) (.bool b)

/-! ## Bytes of a loaded word -/

theorem wob32_toNat (a b c d : BitVec 8) :
    (wordOfBytes .W32 [a, b, c, d]).toNat =
      a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat := by
  unfold wordOfBytes Int.ofBytes
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Width.bits]
  rw [BitVec.toNat_ofInt]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  simp only [UInt8.toNat_ofBitVec, Int.zero_mul, Int.zero_add]
  omega

theorem byte_of_toNat {a : BitVec 8} {n : Nat} (h : a.toNat = n) (_hn : n < 256 := by decide) :
    a = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat]; omega

/-- The 4-byte load read `"true"`. -/
theorem take4_true {L : List (BitVec 8)} (h4 : 4 ≤ L.length)
    (hv : wordOfBytes .W32 ((L.drop 0).take 4) = 1702195828#32) :
    L.take 4 = [0x74#8, 0x72#8, 0x75#8, 0x65#8] := by
  match L, h4 with
  | a :: b :: c :: d :: rest, _ =>
    simp only [List.drop_zero, List.take_succ_cons, List.take_zero] at hv ⊢
    have e : a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat = 1702195828 := by
      rw [← wob32_toNat, hv]; rfl
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
    rw [byte_of_toNat (a := a) (n := 0x74) (by omega), byte_of_toNat (a := b) (n := 0x72) (by omega),
      byte_of_toNat (a := c) (n := 0x75) (by omega), byte_of_toNat (a := d) (n := 0x65) (by omega)]

/-- The 4-byte load read `"fals"` and the byte after it `e`. -/
theorem take5_false {L : List (BitVec 8)} (h5 : 5 ≤ L.length)
    (hv : wordOfBytes .W32 ((L.drop 0).take 4) = 1936482662#32)
    (hw : wordOfBytes .W8 ((L.drop 4).take 1) = 101#8) :
    L.take 5 = [0x66#8, 0x61#8, 0x6c#8, 0x73#8, 0x65#8] := by
  match L, h5 with
  | a :: b :: c :: d :: f :: rest, _ =>
    simp only [List.drop_zero, List.take_succ_cons, List.take_zero, List.drop_succ_cons] at hv hw ⊢
    have e : a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat = 1936482662 := by
      rw [← wob32_toNat, hv]; rfl
    have e' : f.toNat = 101 := by rw [← wob8_toNat, hw]; rfl
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
    rw [byte_of_toNat (a := a) (n := 0x66) (by omega), byte_of_toNat (a := b) (n := 0x61) (by omega),
      byte_of_toNat (a := c) (n := 0x6c) (by omega), byte_of_toNat (a := d) (n := 0x73) (by omega),
      byte_of_toNat (a := f) (n := 0x65) (by omega)]

theorem res_true (x : LineArgs) (h4 : 4 ≤ x.L.length)
    (hv : wordOfBytes .W32 ((x.L.drop 0).take 4) = 1702195828#32) :
    BoolRes x (BitVec.ofNat 64 1) (x.p + 4#64) := by
  refine ⟨4, true, rfl, rfl, h4, ?_, ?_⟩ <;> rw [take4_true h4 hv]
  · decide
  · exact ConLeche.Json.ValueText.true

theorem res_false (x : LineArgs) (h5 : 5 ≤ x.L.length)
    (hv : wordOfBytes .W32 ((x.L.drop 0).take 4) = 1936482662#32)
    (hw : wordOfBytes .W8 ((x.L.drop 4).take 1) = 101#8) :
    BoolRes x 0#64 (x.p + 5#64) := by
  refine ⟨5, false, rfl, rfl, h5, ?_, ?_⟩ <;> rw [take5_false h5 hv hw]
  · decide
  · exact ConLeche.Json.ValueText.false

variable [XHost]

def piBoolC : Contract LineArgs where
  pre x _ := x.p ↦ᵣ x.L
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L
  post x _ _ := x.p ↦ᵣ x.L
  acc x _ := X86WP.RdOK x.p x.L.length
  res x _ s := BoolRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec
  ends _ t a s := (a = Kraken.Labels.label! "cl_decline" ∨ a = Kraken.Labels.label! "cl_reject" ∨
      a = Kraken.Labels.label! "cl_exhausted") ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

inductive Cut | entry

def cuts (x : LineArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pi_bool"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        piBoolC.args x s ∧ piBoolC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (piBoolC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 1

/-- A jump to one of the three exits: the contract's end, the caller's frame unchanged. -/
theorem pb_rej {x : LineArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {A B : SepProp}
    (hm : st.dmem ⊨ A ∗ B ∗ piBoolC.pre x t.noMem ∗ R)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st)
    (ha : a = Kraken.Labels.label! "cl_decline" ∨ a = Kraken.Labels.label! "cl_reject" ∨
      a = Kraken.Labels.label! "cl_exhausted" := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    piBoolC.Outcome 0 x R ra t ⟨st, a⟩ := by
  refine Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc, ← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `pi_bool`: what the contract's outcome asks, from the result and the memory. -/
theorem pb_ret {x : LineArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : BoolRes x st.regs.rax.toBitVec st.regs.rdx.toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((x.p ↦ᵣ x.L) ∗ R)) :
    piBoolC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [piBoolC, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (piBoolC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, ⟨e, he, hlen⟩, -⟩, hacc, hrS⟩ := hpre
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec x.L.length := hdi ▸ hacc
  simp only [piBoolC] at hmem
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      piBoolC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec) 0 .W32 (by simp only [piBoolC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; simp)
  have r4 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      piBoolC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 4#64) 4 .W8 (by simp only [piBoolC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi])
  have h5 : 5 ≤ x.L.length := by omega
  xrun hk
  · xend; exact pb_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact pb_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i _ hv hw _
    xend
    rw [hsp] at hm
    refine pb_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    show BoolRes x 0#64 (s.regs.rdi.toBitVec + 5#64)
    rw [hdi]; exact res_false x h5 hv hw
  ·
    rename_i hv
    xend
    rw [hsp] at hm
    refine pb_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    show BoolRes x 1#64 (s.regs.rdi.toBitVec + 4#64)
    rw [hdi]; exact res_true x (by omega) hv

/-- **`pi_bool` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem piBool_meets_code {k : Nat} (hk : XInfixAt code k) :
    piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

omit [XHost] in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pi_bool := by rfl

/-- **`pi_bool` meets its contract**: the code the reader reads from the pinned text of `pi_bool`, placed anywhere in any
host program. -/
theorem pi_bool_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pi_bool k) :
    piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool") :=
  piBool_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1
