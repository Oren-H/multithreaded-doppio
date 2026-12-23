import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F1.Line
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1 (rd_at)

namespace ConLecheX86.Prove.F1.Rn.RnFront

/-- `rn_front:` the test on the length and the counters. -/
def b0 : Program := ⸨prog|
rn_front:
  cmpq $16777216, %rsi
  ja rn_front__dense
  movl $1, %r8d
  movl $1, %r9d
  xorl %r10d, %r10d
  xorl %ecx, %ecx⸩

/-- `rn_front__byte:` one byte. -/
def b1 : Program := ⸨prog|
rn_front__byte:
  cmpq %rsi, %rcx
  jae rn_front__dense
  movzbl (%rdi,%rcx), %eax
  addq $1, %rcx
  cmpl $34, %eax
  jne rn_front__byte
  leaq 4(%rcx), %rdx
  cmpq %rsi, %rdx
  jae rn_front__dense
  movl (%rdi,%rcx), %eax
  movl %eax, %edx
  andl $65535, %edx
  cmpl $30044, %edx
  je rn_front__gaps
  cmpl $23657, %edx
  je rn_front__gaps
  andl $16777215, %eax
  cmpl $2256489, %eax
  je rn_front__key
  cmpl $2255977, %eax
  je rn_front__key
  cmpl $2254185, %eax
  je rn_front__key
  jmp rn_front__byte⸩

/-- `rn_front__key:` an index key was read. -/
def b2 : Program := ⸨prog|
rn_front__key:
  addq $3, %rcx⸩

/-- `rn_front__ws1:` a blank or the colon after the key. -/
def b3 : Program := ⸨prog|
rn_front__ws1:
  cmpq %rsi, %rcx
  jae rn_front__dense
  movzbl (%rdi,%rcx), %edx
  addq $1, %rcx
  cmpl $58, %edx
  je rn_front__ws2
  cmpl $32, %edx
  je rn_front__ws1
  cmpl $9, %edx
  je rn_front__ws1
  cmpl $13, %edx
  je rn_front__ws1
  jmp rn_front__byte⸩

/-- `rn_front__ws2:` a blank after the colon. -/
def b4 : Program := ⸨prog|
rn_front__ws2:
  cmpq %rsi, %rcx
  jae rn_front__dense
  movzbl (%rdi,%rcx), %edx
  addq $1, %rcx
  cmpl $32, %edx
  je rn_front__ws2
  cmpl $9, %edx
  je rn_front__ws2
  cmpl $13, %edx
  je rn_front__ws2
  xorl %r11d, %r11d⸩

/-- `rn_front__dig:` one digit of the index. -/
def b5 : Program := ⸨prog|
rn_front__dig:
  subl $48, %edx
  cmpl $9, %edx
  ja rn_front__val
  leaq (%r11,%r11,4), %r11
  leaq (%rdx,%r11,2), %r11
  cmpq %rsi, %rcx
  jae rn_front__dense
  movzbl (%rdi,%rcx), %edx
  addq $1, %rcx
  jmp rn_front__dig⸩

/-- `rn_front__val:` the index is read. -/
def b6 : Program := ⸨prog|
rn_front__val:
  cmpl $2256489, %eax
  je rn_front__name
  cmpl $2255977, %eax
  je rn_front__level
  cmpq %r10, %r11
  jne rn_front__gaps
  addq $1, %r10
  jmp rn_front__byte⸩

/-- `rn_front__name:` a name index. -/
def b7 : Program := ⸨prog|
rn_front__name:
  cmpq %r8, %r11
  jne rn_front__gaps
  addq $1, %r8
  jmp rn_front__byte⸩

/-- `rn_front__level:` a level index. -/
def b8 : Program := ⸨prog|
rn_front__level:
  cmpq %r9, %r11
  jne rn_front__gaps
  addq $1, %r9
  jmp rn_front__byte⸩

/-- `rn_front__dense:` on to the parse of consecutive indices. -/
def b9 : Program := ⸨prog|
rn_front__dense:
  jmp fr_parse⸩

/-- `rn_front__gaps:` on to the parse that renumbers. -/
def b10 : Program := ⸨prog|
rn_front__gaps:
  jmp rn_parse⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10

/-- Two states with the same flag `df` and the same registers but `rax`, `rcx`, `rdx`, `r8` to `r11`. -/
structure Same (t s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  rdi : s.regs.rdi = t.regs.rdi
  rsi : s.regs.rsi = t.regs.rsi
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = t.df

variable [XHost]

/-- Where a run of `rn_front` from `t` arrives: at one of the two parses, at `rn_parse` only with an input of at least one
byte and at most 16 MiB (`n` is the number of bytes); nothing kept changed, `Q` in memory. -/
def At (Q : SepProp) (n : Nat) (t : MachineData) (st : MachineState) : Prop :=
  (st.pc = Kraken.Labels.label! "fr_parse" ∨ (st.pc = Kraken.Labels.label! "rn_parse" ∧ 0 < n ∧ n ≤ 16777216)) ∧ Same t st.data ∧
    st.data.dmem ⊨ Q

inductive Cut | entry | byte | ws1 | ws2 | dig

/-- The facts at every loop head: the call's registers, the input's bound, the cursor inside the input. -/
def Regs (p : BitVec 64) (B : List (BitVec 8)) (t s : MachineData) : Prop :=
  Same t s ∧ s.regs.rdi.toBitVec = p ∧ s.regs.rsi.toBitVec.toNat = B.length ∧ B.length ≤ 16777216 ∧
    RdOK p B.length ∧ s.regs.rcx.toBitVec.toNat ≤ B.length

def cuts (p : BitVec 64) (B : List (BitVec 8)) (F : SepProp) (t : MachineData) : Cuts Cut where
  lab | .entry => "rn_front" | .byte => "rn_front__byte" | .ws1 => "rn_front__ws1" | .ws2 => "rn_front__ws2"
      | .dig => "rn_front__dig"
  pre
    | .entry => fun s => Same t s ∧ s.regs.rdi.toBitVec = p ∧ s.regs.rsi.toBitVec.toNat = B.length ∧ RdOK p B.length
    | .byte => fun s => Regs p B t s
    | .ws1 => fun s => Regs p B t s
    | .ws2 => fun s => Regs p B t s
    | .dig => fun s => Regs p B t s ∧ 0 < B.length
  mem
    | .entry => fun _ => SepProp.Satisfies ((p ↦ᵣ B) ∗ F)
    | .byte => fun _ => SepProp.Satisfies ((p ↦ᵣ B) ∗ F)
    | .ws1 => fun _ => SepProp.Satisfies ((p ↦ᵣ B) ∗ F)
    | .ws2 => fun _ => SepProp.Satisfies ((p ↦ᵣ B) ∗ F)
    | .dig => fun _ => SepProp.Satisfies ((p ↦ᵣ B) ∗ F)
  meas
    | .entry => fun _ => 2 ^ 64
    | .byte => fun s => 2 * (B.length - s.regs.rcx.toBitVec.toNat)
    | .ws1 => fun s => 2 * (B.length - s.regs.rcx.toBitVec.toNat)
    | .ws2 => fun s => 2 * (B.length - s.regs.rcx.toBitVec.toNat)
    | .dig => fun s => 2 * (B.length - s.regs.rcx.toBitVec.toNat) + 1

/-! ## Reads inside the input -/

omit [XHost] in
theorem ult_lt {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h

omit [XHost] in
/-- The cursor `c + j` as a number, for a cursor inside the input. -/
theorem add_toNat' {c : BitVec 64} {j n : Nat} (hc : c.toNat ≤ n) (hn : n ≤ 16777216) (hj : j < 256) :
    (c + BitVec.ofNat 64 j).toNat = c.toNat + j := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem addr_at (p a : BitVec 64) : p + a = p + BitVec.ofNat 64 a.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A load of width `w` at `p + a`, inside the input: its value and its access. -/
theorem rd_in {p a : BitVec 64} {B : List (BitVec 8)} {F : SepProp} (w : Width) (hrd : RdOK p B.length)
    (h : a.toNat + w.bytes ≤ B.length) :
    X86WP.MemRd (SepProp.Satisfies ((p ↦ᵣ B) ∗ F)) (p + a) w (wordOfBytes w ((B.drop a.toNat).take w.bytes)) ∧
      RdOK (p + a) w.bytes := by
  refine ⟨rd_at a.toNat w (SepProp.entails_refl _) h (addr_at p a), hrd.within ?_⟩
  rw [BitVec.add_comm, BitVec.add_sub_cancel]; omega

theorem r_entry {k : Nat} (hk : XInfixAt code k) (p : BitVec 64) (B : List (BitVec 8)) (F : SepProp)
    (t : MachineData) : (cuts p B F t).Region (At ((p ↦ᵣ B) ∗ F) B.length t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hsv, hdf⟩, hp, hlen, hrd⟩ := hpre
  xrun hk
  · rename_i h16 _ _
    have hB : B.length ≤ 16777216 := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h16; omega
    xcut .byte
    · exact ⟨⟨hsp, hdi, hsi, hsv, hdf⟩, hp, hlen, hB, hrd, by (try dsimp only); exact Nat.zero_le _⟩
    · exact hm
    · (try dsimp only); omega
  · xend
    exact ⟨Or.inl rfl, ⟨hsp, hdi, hsi, hsv, hdf⟩, hm⟩

/-- Closes an exit of a region: a jump to one of the two parses, or to the loop head `c`. -/
macro "front_end " c:term : tactic => `(tactic|
  first
    | (xend
       first
         | exact ⟨Or.inl rfl, ⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩, by assumption⟩
         | exact ⟨Or.inr ⟨rfl, by omega, by omega⟩, ⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩, by assumption⟩)
    | (xcut $c
       · first
         | exact ⟨⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩, rfl, by assumption,
               by assumption, by assumption, by (try dsimp only); omega⟩
         | exact ⟨⟨⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩, rfl, by assumption,
               by assumption, by assumption, by (try dsimp only); omega⟩, by omega⟩
       · assumption
       · (try dsimp only); omega))

theorem r_byte {k : Nat} (hk : XInfixAt code k) (p : BitVec 64) (B : List (BitVec 8)) (F : SepProp)
    (t : MachineData) : (cuts p B F t).Region (At ((p ↦ᵣ B) ∗ F) B.length t) .byte := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hsv, hdf⟩, hp, hlen, hB, hrd, hc⟩ := hpre
  subst hp
  have e1 := add_toNat' (j := 1) hc hB (by omega)
  have e4 := add_toNat' (j := 4) hc hB (by omega)
  have e5 := add_toNat' (j := 5) hc hB (by omega)
  xrun hk
  · rename_i h0
    have h0' := ult_lt h0
    obtain ⟨r0, a0⟩ := rd_in (a := s.regs.rcx.toBitVec) (F := F) .W8 hrd (by simp only [Width.bytes]; omega)
    simp only [Width.bytes] at a0
    xrun hk
    · front_end .byte
    · rename_i h1
      have h1' := ult_lt h1
      obtain ⟨r1, a1⟩ := rd_in (a := s.regs.rcx.toBitVec + 1#64) (F := F) .W32 hrd (by simp only [Width.bytes]; omega)
      simp only [Width.bytes] at a1
      xrun hk
      all_goals first | front_end .byte | front_end .ws1
    · front_end .byte
  · front_end .byte

theorem r_ws1 {k : Nat} (hk : XInfixAt code k) (p : BitVec 64) (B : List (BitVec 8)) (F : SepProp)
    (t : MachineData) : (cuts p B F t).Region (At ((p ↦ᵣ B) ∗ F) B.length t) .ws1 := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hsv, hdf⟩, hp, hlen, hB, hrd, hc⟩ := hpre
  subst hp
  have e1 := add_toNat' (j := 1) hc hB (by omega)
  xrun hk
  · rename_i h0
    have h0' := ult_lt h0
    obtain ⟨r0, a0⟩ := rd_in (a := s.regs.rcx.toBitVec) (F := F) .W8 hrd (by simp only [Width.bytes]; omega)
    simp only [Width.bytes] at a0
    xrun hk
    all_goals first | front_end .byte | front_end .ws1 | front_end .ws2
  · front_end .byte

theorem r_ws2 {k : Nat} (hk : XInfixAt code k) (p : BitVec 64) (B : List (BitVec 8)) (F : SepProp)
    (t : MachineData) : (cuts p B F t).Region (At ((p ↦ᵣ B) ∗ F) B.length t) .ws2 := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hsv, hdf⟩, hp, hlen, hB, hrd, hc⟩ := hpre
  subst hp
  have e1 := add_toNat' (j := 1) hc hB (by omega)
  xrun hk
  · rename_i h0
    have h0' := ult_lt h0
    obtain ⟨r0, a0⟩ := rd_in (a := s.regs.rcx.toBitVec) (F := F) .W8 hrd (by simp only [Width.bytes]; omega)
    simp only [Width.bytes] at a0
    xrun hk
    all_goals first | front_end .ws2 | front_end .dig
  · front_end .byte

theorem r_dig {k : Nat} (hk : XInfixAt code k) (p : BitVec 64) (B : List (BitVec 8)) (F : SepProp)
    (t : MachineData) : (cuts p B F t).Region (At ((p ↦ᵣ B) ∗ F) B.length t) .dig := by
  xenter hk
  obtain ⟨⟨⟨hsp, hdi, hsi, hsv, hdf⟩, hp, hlen, hB, hrd, hc⟩, hpos⟩ := hpre
  subst hp
  have e1 := add_toNat' (j := 1) hc hB (by omega)
  xrun hk
  all_goals first
    | front_end .byte
    | (rename_i h0
       have h0' := ult_lt h0
       obtain ⟨r0, a0⟩ := rd_in (a := s.regs.rcx.toBitVec) (F := F) .W8 hrd (by simp only [Width.bytes]; omega)
       simp only [Width.bytes] at a0
       xrun hk
       front_end .dig)
   

theorem runs_front {k : Nat} (hk : XInfixAt code k) {B : List (BitVec 8)} {F : SepProp} {t : MachineData}
    (hm : t.dmem ⊨ (t.regs.rdi.toBitVec ↦ᵣ B) ∗ F) (hlen : t.regs.rsi.toBitVec.toNat = B.length)
    (hrd : RdOK t.regs.rdi.toBitVec B.length) :
    Runs (Kraken.Labels.label! "rn_front") t (At ((t.regs.rdi.toBitVec ↦ᵣ B) ∗ F) B.length t) :=
  (cuts t.regs.rdi.toBitVec B F t).runs_label
    (fun | .entry => r_entry hk _ B F t | .byte => r_byte hk _ B F t | .ws1 => r_ws1 hk _ B F t
         | .ws2 => r_ws2 hk _ B F t | .dig => r_dig hk _ B F t)
    .entry rfl ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, hlen, hrd⟩ hm

/-- A contract that reads the entry state only through the registers `rn_front` keeps. -/
structure ReadsSame {α : Type} (c : Contract α) : Prop where
  pre : ∀ {x t u}, Same t u → c.pre x u = c.pre x t
  args : ∀ {x t u}, Same t u → c.args x t → c.args x u
  acc : ∀ {x t u}, Same t u → c.acc x t → c.acc x u
  post : ∀ {x t u s}, Same t u → c.post x u s = c.post x t s
  res : ∀ {x t u s}, Same t u → c.res x u s → c.res x t s
  ends : ∀ {x t u a s}, Same t u → c.ends x u a s → c.ends x t a s

/-- A contract that lends the input's bytes: `rsi` readable bytes at `rdi`. -/
def LendsInput {α : Type} (c : Contract α) : Prop :=
  ∀ x t, c.args x t → c.acc x t → ∃ (B : List (BitVec 8)) (F : SepProp),
    c.pre x t = ((t.regs.rdi.toBitVec ↦ᵣ B) ∗ F) ∧ t.regs.rsi.toBitVec.toNat = B.length ∧
      RdOK t.regs.rdi.toBitVec B.length

omit [XHost] in
theorem Same.noMem {t s : MachineData} (h : Same t s) : Same t.noMem s.noMem := ⟨h.rsp, h.rdi, h.rsi, h.saved, h.df⟩

/-- **`rn_front` meets every contract that `fr_parse` and `rn_parse` both meet**, if the contract lends the input and
reads the entry state through the kept registers only: the code above, placed anywhere in any host program. `rn_parse`
need meet it only for an input of at least one byte and at most 16 MiB (`args'`). -/
theorem rn_front_meets_code {α : Type} {c : Contract α} {d : Nat} (hd : d ≤ 2 ^ 64) (hs : ReadsSame c) (hl : LendsInput c)
    {args' : α → MachineData → Prop}
    (ha : ∀ x t, c.args x t → 0 < t.regs.rsi.toBitVec.toNat → t.regs.rsi.toBitVec.toNat ≤ 16777216 → args' x t)
    (hfr : c.Meets d (Kraken.Labels.label! "fr_parse"))
    (hrn : ({ c with args := args' } : Contract α).Meets d (Kraken.Labels.label! "rn_parse"))
    {k : Nat} (hk : XInfixAt code k) : c.Meets d (Kraken.Labels.label! "rn_front") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨B, F, hpre, hlen, hrd⟩ := hl x t.noMem hargs hacc
  have hmem := sysv_call_heap hd hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hin : t.dmem ⊨ (t.regs.rdi.toBitVec ↦ᵣ B) ∗ (F ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ R) := by
    rw [hpre] at hmem
    xsep hmem
  refine runs_trans (runs_front hk hin hlen hrd) ?_
  rintro ⟨u, pc⟩ ⟨hpc, hsame, hm⟩
  have hsn := hsame.noMem
  have hrsp : u.regs.rsp = t.regs.rsp := hsame.rsp
  have hcall' : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x u.noMem ∗ R)) ra u := by
    refine ⟨?_, hsame.df.trans hdf, ?_⟩
    · have := hal
      simp only [Kraken.X64.Stack.EntryAligned] at this ⊢
      rw [hrsp]; exact this
    · have h1 : u.dmem ⊨ (u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          (memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x u.noMem ∗ R)) := by
        rw [hs.pre hsn, hpre, hrsp]
        have hm' : u.dmem ⊨ _ := hm
        xsep hm'
      have h2 := X86WP.Heap.sat_split_retCell h1
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => X86WP.Heap.sat_split_region hd h) h2
  have hstk' : StackOK d u := by unfold StackOK; rw [hrsp]; exact hstk
  have hout : ∀ st, c.Outcome d x R ra u st → c.Outcome d x R ra t st := by
    rintro st (⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨h1, ⟨by rw [h2, hrsp], h3, ?_, ?_⟩, Kept.intro, hs.res hsn h7⟩
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h4
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsame.saved
        exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6⟩
      · rw [hs.post hsn, hrsp] at h5; exact h5
    · exact Or.inr ⟨hs.ends hsn h1, h2⟩
  rcases hpc with h | ⟨h, h0, h16⟩
  · cases h
    exact hfr.use hcall' (hs.args hsn hargs) (hs.acc hsn hacc) hstk' fun st h => Eventually.done _ (hout st h)
  · cases h
    have e : u.noMem.regs.rsi = t.regs.rsi := hsame.rsi
    have hu : args' x u.noMem := ha x u.noMem (hs.args hsn hargs) (by rw [e, hlen]; exact h0)
      (by rw [e, hlen]; exact h16)
    exact hrn.use (c := { c with args := args' }) hcall' hu (hs.acc hsn hacc) hstk'
      fun st h => Eventually.done _ (hout st h)

end ConLecheX86.Prove.F1.Rn.RnFront
