import ConLecheX86.F2.Prove.F9.Sg.Iface
import ConLecheX86.F2.Prove.F9.Sg.StoresStringH
import ConLecheX86.Prove.F9.BlkMember
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclRd DeclCells RecAt DeclAt BlockAt MemberAt CVAt declTag ciWords
  membersWords)
open ConLecheX86.Prove.F9.BlkMember (nTC nTC_lt memW rd_word rd_hi ult_ofNat eq_ofNat ne_ofNat hdr_fields blockAt_memW
  blockAt_reads addr_hi nTC_eq_of_hdr)
open ConLecheX86.Prove.F9.Decl (DeclShape)

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

/-! ## The contract -/

section
variable [XHost] (A : ArmsIR)

/-- **`decl_stores_string(rdi = k) -> eax`**: whether DECL record `k` stores a constant named `String`. -/
def storesA : Contract (AArgsR A RecK) :=
  amCR A { regs := regsKR A, res := resZ, need := 0 } (fun x => .ok (storesStringH (fvxR A x).wk x.a.r, x.σ))

end

namespace DeclStores

/-! ## The code -/

def b0 : Program := ⸨prog|
decl_stores_string:
  shlq $5, %rdi
  addq 1080(%r14), %rdi
  movzbl (%rdi), %eax
  cmpl $6, %eax
  je decl_stores_string__ind
  cmpl $5, %eax
  je decl_stores_string__no
  movl 8(%rdi), %eax
  cmpl 8256(%r14), %eax
  je decl_stores_string__yes⸩

def b1 : Program := ⸨prog|
decl_stores_string__no:
  xorl %eax, %eax
  retq⸩

def b2 : Program := ⸨prog|
decl_stores_string__yes:
  movl $1, %eax
  retq⸩

def b3 : Program := ⸨prog|
decl_stores_string__ind:
  movq 24(%rdi), %rax
  movq 1112(%r14), %rcx
  leaq (%rcx,%rax,8), %rcx
  movq (%rcx), %rax
  movzwl %ax, %r8d
  movq %rax, %rdx
  shrq $16, %rdx
  movzwl %dx, %edx
  addq %rdx, %r8
  shrq $32, %rax
  movzwl %ax, %edi
  addq %r8, %rdi
  addq $8, %rcx
  xorl %edx, %edx⸩

def b4 : Program := ⸨prog|
decl_stores_string__m:
  cmpq %rdi, %rdx
  je decl_stores_string__no
  movl 8(%rcx), %eax
  cmpl 8256(%r14), %eax
  je decl_stores_string__yes
  cmpq %r8, %rdx
  jb decl_stores_string__step
  movl 20(%rcx), %eax
  shlq $4, %rax
  addq %rax, %rcx⸩

def b5 : Program := ⸨prog|
decl_stores_string__step:
  addq $32, %rcx
  addq $1, %rdx
  jmp decl_stores_string__m⸩

/-- The function's directives. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-! ## What the walk reads -/

/-- The word index of member `i` of the block whose header is word `o`. -/
abbrev memP (o : Nat) (block : List CInfoH) (i : Nat) : Nat := o + 1 + membersWords (block.take i)

/-- A member's name handle is the low half of its word 1. -/
theorem memberAt_name {ws : List (BitVec 64)} {top p : Nat} {m : CInfoH} (h : MemberAt ws top p m) :
    (ws.getD (p + 1) 0#64).toNat % 2 ^ 32 = m.cv.name := by
  cases m with
  | indInfo cv caps => exact h.2.2.1.1
  | ctorInfo cv nP nF T => exact h.2.1.1
  | recInfo cv major pre isK rules => exact h.2.1.1
  | axiomInfo _ => exact h.elim
  | defnInfo _ _ _ => exact h.elim
  | thmInfo _ => exact h.elim

/-- **Member `i` of a BLOCK**: it lies in the word list, its name, and where the next member starts. -/
theorem member_facts {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH} (hb : BlockAt bw top o block)
    (htop : top ≤ bw.length) {i : Nat} (hi : i < block.length) :
    memP o block i + 4 ≤ bw.length ∧
      (bw.getD (memP o block i + 1) 0#64).toNat % 2 ^ 32 = (block[i]).cv.name ∧
      memP o block (i + 1) = memP o block i + 4 +
        (if nTC bw o ≤ i then 2 * ((bw.getD (memP o block i + 2) 0#64).toNat / 2 ^ 32) else 0) := by
  have e0 : memW bw o i = memP o block i := blockAt_memW hb (by lia)
  have e1 : memW bw o (i + 1) = memP o block (i + 1) := blockAt_memW hb (by lia)
  refine ⟨?_, ?_, ?_⟩
  · rw [← e0]; exact (blockAt_reads hb htop (n := block.length) (Nat.le_refl _)).2 i hi
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hms⟩ := hb
    exact memberAt_name (ConLecheX86.Prove.F9.BlkMember.MembersAt.get hi hms)
  · rw [← e0, ← e1]; rfl

/-- The header of a BLOCK gives the number of its members. -/
theorem hdr_len {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH} (hb : BlockAt bw top o block) :
    block.length = nTC bw o + (bw.getD o 0#64).toNat / 2 ^ 32 % 2 ^ 16 := by
  obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hhdr, -⟩ := hb
  rw [nTC_eq_of_hdr hT hC hhdr, hlen, hhdr]
  lia

/-- The count the code leaves in `rdi`: the header's three 16-bit fields summed. -/
theorem cnt_val (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 16))) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 w)) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 32))) =
    BitVec.ofNat 64 (w.toNat % 2 ^ 16 + w.toNat / 2 ^ 16 % 2 ^ 16 + w.toNat / 2 ^ 32 % 2 ^ 16) := by
  have hi : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 32))) =
      BitVec.ofNat 64 (w.toNat / 2 ^ 32 % 2 ^ 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    lia
  rw [hdr_fields, hi, BitVec.ofNat_add_ofNat]

theorem rec_addr {rdi db : BitVec 64} {k : Nat} (hdi : rdi = BitVec.ofNat 64 k) :
    db + rdi <<< 5 = db + BitVec.ofNat 64 (8 * (4 * k)) := by
  subst hdi
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  lia

/-- The kind byte of a record is its tag. -/
theorem byte_tag {d : DeclImg} {k : Nat} {r : DeclH} (h : RecAt d.dw d.bw d.top k r) :
    ((d.dw.getD (4 * k) 0#64).setWidth 8 : BitVec 8) = BitVec.ofNat 8 (declTag r) := by
  have ht := ConLecheX86.Prove.F1.Decl.DeclAt.tag h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [ht]
  cases r <;> rfl

/-! ## The regions -/

section Machine
variable [XHost] (A : ArmsIR)

/-- The cells of a call: DECL and BLOCK, the H area, the rest of the view, the stack area, the caller's frame. -/
def Mem0 (x : AArgsR A RecK) (hs : List (BitVec 32)) (F R : SepProp) (ra : Int64) (rsp : BitVec 64) : SepProp :=
  (rsp ↦₆₄ ra.toBitVec) ∗ DeclCells x.S x.d ∗ ((x.S + 8192#64) ↦₃₂* hs) ∗ F ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat) ∗ R

inductive Cut | entry | loop (block : List CInfoH) (nP : Nat)

/-- The word index of the BLOCK header of an IND record. -/
abbrev oB (x : AArgsR A RecK) : Nat := (x.d.dw.getD (4 * x.a.k + 3) 0#64).toNat

def LoopPre (x : AArgsR A RecK) (t s : MachineData) (block : List CInfoH) (nP : Nat) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    x.a.r = .indDecl block nP ∧ BlockAt x.d.bw x.d.top (oB A x) block ∧
    s.regs.rdi.toBitVec = BitVec.ofNat 64 block.length ∧
    s.regs.r8.toBitVec = BitVec.ofNat 64 (nTC x.d.bw (oB A x)) ∧
    s.regs.rdx.toBitVec.toNat ≤ block.length ∧
    s.regs.rcx.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * memP (oB A x) block s.regs.rdx.toBitVec.toNat) ∧
    ∀ j (h : j < block.length), j < s.regs.rdx.toBitVec.toNat →
      nameIs (fvxR A x).wk (block[j]).cv.name .stringName = false

def cuts (x : AArgsR A RecK) (hs : List (BitVec 32)) (F R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "decl_stores_string" | .loop _ _ => "decl_stores_string__m"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi
    | .loop block nP => fun s => LoopPre A x t s block nP
  mem
    | .entry => fun s => SepProp.Satisfies (Mem0 A x hs F R ra s.regs.rsp.toBitVec)
    | .loop _ _ => fun s => SepProp.Satisfies (Mem0 A x hs F R ra s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop block _ => fun s => block.length - s.regs.rdx.toBitVec.toNat

variable {A}

/-- The facts of a call that both regions use. -/
structure Facts (x : AArgsR A RecK) (hs : List (BitVec 32)) (F : SepProp) (t : MachineData) : Prop where
  s14 : t.regs.r14.toBitVec = x.S
  rdi : t.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.k
  kn : x.a.k < x.d.n
  shape : DeclShape x.d
  recAt : RecAt x.d.dw x.d.bw x.d.top x.a.k x.a.r
  view : A.V x.S x.B x.σ x.g = ((x.S + 8192#64) ↦₃₂* hs) ∗ F
  hok : HOK (fvxR A x).wk hs
  rdH : RdOK (x.S + 8192#64) (4 * hs.length)
  accD : DeclRd x.S x.d
  area : StackArea x.lo t.regs.rsp.toBitVec

/-- **A return** of `decl_stores_string` with the answer `b`. -/
theorem ds_ret {x : AArgsR A RecK} {hs : List (BitVec 32)} {F R : SepProp} {ra : Int64} {t st : MachineData} {b : Bool}
    (hF : Facts x hs F t) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hv : storesStringH (fvxR A x).wk x.a.r = b) (hres : (st.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true)
    (hm : st.dmem ⊨ Mem0 A x hs F R ra t.regs.rsp.toBitVec) :
    (storesA A).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine amC_retR A (v := b) (σ' := x.σ) (g' := x.g) hrsp hdf hsaved hkept (by rw [hv]) hres (A.grows_refl _ _) ?_
  unfold Mem0 at hm
  unfold ACellsR
  rw [hF.view]
  exact Satisfies.mono (by xent) hm

omit [XHost] in
/-- The compare of a name's handle with the slot of `String` is the test. -/
theorem name_test {wk : Wk} {hs : List (BitVec 32)} (hok : HOK wk hs) {w : BitVec 64} {n : Handle}
    (hn : w.toNat % 2 ^ 32 = n) : nameIs wk n .stringName = (w.setWidth 32 == hs.getD 16 0#32) := by
  have h16 : (hs.getD 16 0#32).toNat = wk.get .stringName := (hok .stringName).2
  have hw : (w.setWidth 32).toNat = n := by rw [BitVec.toNat_setWidth]; exact hn
  unfold nameIs
  rw [← h16, ← hw, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩

omit [XHost] in
/-- A read of a word list inside the cells of a call. -/
theorem rdw {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hj : j < ws.length) (hea : ea = a + BitVec.ofNat 64 (8 * j)) :
    MemRd (Satisfies P) ea .W64 (ws.getD j 0#64) ∧ MemRd (Satisfies P) ea .W32 ((ws.getD j 0#64).setWidth 32) ∧
      MemRd (Satisfies P) ea .W8 ((ws.getD j 0#64).setWidth 8) := by
  have h64 := MemRd.of_words64_word (w := .W64) (o := 0) h (by decide) hj
  have h32 := MemRd.of_words64_word (w := .W32) (o := 0) h (by decide) hj
  have h8 := MemRd.of_words64_word (w := .W8) (o := 0) h (by decide) hj
  simp only [BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at h64 h32 h8
  rw [hea]; exact ⟨h64, h32, h8⟩

/-- The three reads of a DECL record (kind byte, name half, BLOCK word) as facts of the memory at the current point
of a WP judgement. -/
theorem wpS_rec3 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} (h : P ⊢ (a ↦₆₄* ws) ∗ F) {j : Nat}
    (hj : j + 3 < ws.length) (hea : ea = a + BitVec.ofNat 64 (8 * j))
    (k : MemRd (Satisfies P) ea .W8 ((ws.getD j 0#64).setWidth 8) →
      MemRd (Satisfies P) (ea + 8#64) .W32 ((ws.getD (j + 1) 0#64).setWidth 32) →
      MemRd (Satisfies P) (ea + 24#64) .W64 (ws.getD (j + 3) 0#64) → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  refine k (rdw h (by lia) hea).2.2 (rdw h (by lia) ?_).2.1 (rdw h (by lia) ?_).1 <;>
  · rw [hea]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-- The two reads of a member record (name half, rule count) as facts of the memory at the current point. -/
theorem wpS_memb {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} (h : P ⊢ (a ↦₆₄* ws) ∗ F) {p : Nat}
    (hp : p + 2 < ws.length) (hea : ea = a + BitVec.ofNat 64 (8 * p))
    (k : MemRd (Satisfies P) (ea + 8#64) .W32 ((ws.getD (p + 1) 0#64).setWidth 32) →
      MemRd (Satisfies P) (ea + 20#64) .W32 ((ws.getD (p + 2) 0#64 >>> 32).setWidth 32) →
      wpS pr Q E s (Satisfies P)) : wpS pr Q E s (Satisfies P) := by
  refine k (rdw h (by lia) ?_).2.1 (rd_hi h ?_ hp)
  · rw [hea]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  · rw [hea, addr_hi]

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {x : AArgsR A RecK} {hs : List (BitVec 32)} {F R : SepProp}
    {ra : Int64} {t : MachineData} (hF : Facts x hs F t) :
    (cuts A x hs F R ra t).Region ((storesA A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact hF.s14
  have hdi' : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.k := by rw [hdi]; exact hF.rdi
  obtain ⟨hnc, hdl, hc58, hbl, htl, hbb, hdb⟩ := hF.shape
  have hkn := hF.kn
  have hlen : 4 * x.a.k + 3 < x.d.dw.length := by lia
  obtain ⟨hwS, hwD, hwB⟩ := hF.accD
  have hrS : RdOK (s.regs.r14.toBitVec) 4096 := by rw [h14]; exact .of_wr hwS
  have h16 : 16 < hs.length := (hF.hok .stringName).1
  have hrH : RdOK (s.regs.r14.toBitVec + 8256#64) 4 := by
    rw [h14]; exact hF.rdH.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrs : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret (d := 0) (hF.area.guard (by have := hF.area.1; lia)) (by decide)
  have hra : x.d.db + s.regs.rdi.toBitVec <<< 5 = x.d.db + BitVec.ofNat 64 (8 * (4 * x.a.k)) := rec_addr hdi'
  have hrR : RdOK (x.d.db + s.regs.rdi.toBitVec <<< 5) 32 := by
    rw [hra]; exact hwD.sub (8 * (4 * x.a.k)) 32 (by lia)
  simp only [Mem0, DeclCells]
  rw [← h14]
  xstep 3
  refine wpS_rec3 (a := x.d.db) (ws := x.d.dw) (j := 4 * x.a.k) (by xent) hlen hra (fun hb0 hb1 hb3 => ?_)
  rw [byte_tag hF.recAt] at hb0
  have hrec := hF.recAt
  unfold RecAt at hrec
  have done : ∀ {st : MachineData} {b : Bool}, st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 → st.df = false →
      Kraken.X64.SysV.SavedRegs t st → Kept t st → storesStringH (fvxR A x).wk x.a.r = b →
      ((st.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true) →
      (st.dmem ⊨ Mem0 A x hs F R ra s.regs.rsp.toBitVec) → (storesA A).Outcome 0 x R ra t ⟨st, ra⟩ :=
    fun h1 h2 h3 h4 h5 h6 h7 => ds_ret hF (by rw [h1, hsp]) h2 h3 h4 h5 h6 (by rw [← hsp]; exact h7)
  cases hr : x.a.r with
  | quotDecl qk cv =>
    rw [hr] at hb0
    simp only [declTag] at hb0
    xrun hk
    xend
    exact done rfl hdf hsaved hkept (b := false) (by rw [hr]; rfl) (by simp)
      (Satisfies.mono (by simp only [Mem0, DeclCells]; rw [← h14]; xent) hm)
  | axiomDecl cv | defnDecl cv _ _ | thmDecl cv _ | opaqueDecl cv _ =>
    rw [hr] at hb0 hrec
    simp only [declTag] at hb0
    have hv : storesStringH (fvxR A x).wk x.a.r =
        ((x.d.dw.getD (4 * x.a.k + 1) 0#64).setWidth 32 == hs.getD 16 0#32) := by
      rw [hr]; exact name_test hF.hok hrec.2.1.1
    xrun hk
    · rename_i heq
      xend
      exact done rfl hdf hsaved hkept (b := true) (by rw [hv, heq, beq_self_eq_true]) (by simp)
        (Satisfies.mono (by simp only [Mem0, DeclCells]; rw [← h14]; xent) hm)
    · rename_i hne _
      xend
      exact done rfl hdf hsaved hkept (b := false) (by rw [hv]; exact hne) (by simp)
        (Satisfies.mono (by simp only [Mem0, DeclCells]; rw [← h14]; xent) hm)
  | indDecl block nP =>
    rw [hr] at hb0 hrec
    simp only [declTag] at hb0
    have hb : BlockAt x.d.bw x.d.top (oB A x) block := hrec.2.2.1
    have ho : oB A x < x.d.bw.length :=
      (blockAt_reads hb htl (n := 0) (Nat.zero_le _)).1
    have hea : x.d.bb + x.d.dw.getD (4 * x.a.k + 3) 0#64 * 8#64 = x.d.bb + BitVec.ofNat 64 (8 * oB A x) := by
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [oB, BitVec.toNat_mul, BitVec.toNat_ofNat]
      lia
    have hrH2 : RdOK (x.d.bb + x.d.dw.getD (4 * x.a.k + 3) 0#64 * 8#64) 8 := by
      rw [hea]; exact hwB.sub _ _ (by lia)
    xrun hk
    have hlen2 := hdr_len hb
    xcut (.loop block nP)
    · show LoopPre A x t _ block nP
      refine ⟨hsp, hsaved, hdf, hkept, hr, hb, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlen2]; exact cnt_val _
      · exact hdr_fields _
      · exact Nat.zero_le _
      · show x.d.bb + x.d.dw.getD (4 * x.a.k + 3) 0#64 * 8#64 + 8#64 =
          x.d.bb + BitVec.ofNat 64 (8 * memP (oB A x) block 0)
        rw [hea, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [memP, List.take_zero, membersWords, BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      · intro j _ hj; exact absurd hj (Nat.not_lt_zero _)
    · exact Satisfies.mono (by simp only [Mem0, DeclCells]; rw [← h14]; xent) hm
    · have := hdr_len hb
      have := nTC_lt x.d.bw (oB A x)
      show block.length - (0#64 : BitVec 64).toNat < 2 ^ 64
      lia

set_option maxHeartbeats 1000000 in
/-- The walk: member `i`'s name against `String`, then member `i + 1`. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) {x : AArgsR A RecK} {hs : List (BitVec 32)} {F R : SepProp}
    {ra : Int64} {t : MachineData} (hF : Facts x hs F t) (block : List CInfoH) (nP : Nat) :
    (cuts A x hs F R ra t).Region ((storesA A).Outcome 0 x R ra t) (.loop block nP) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hr, hb, hdi, h8, hle, hcx, hno⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact hF.s14
  obtain ⟨hnc, hdl, hc58, hbl, htl, hbb, hdb⟩ := hF.shape
  obtain ⟨hwS, hwD, hwB⟩ := hF.accD
  have h16 : 16 < hs.length := (hF.hok .stringName).1
  have hrH : RdOK (s.regs.r14.toBitVec + 8256#64) 4 := by
    rw [h14]; exact hF.rdH.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrs : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]; exact StackOK.ret (d := 0) (hF.area.guard (by have := hF.area.1; lia)) (by decide)
  have hntc := nTC_lt x.d.bw (oB A x)
  have hlen2 := hdr_len hb
  have hmod : (x.d.bw.getD (oB A x) 0#64).toNat / 2 ^ 32 % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hv : storesStringH (fvxR A x).wk x.a.r =
      block.any fun ci => nameIs (fvxR A x).wk ci.cv.name .stringName := by rw [hr]; rfl
  have done : ∀ {st : MachineData} {b : Bool}, st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 → st.df = false →
      Kraken.X64.SysV.SavedRegs t st → Kept t st → storesStringH (fvxR A x).wk x.a.r = b →
      ((st.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true) →
      (st.dmem ⊨ Mem0 A x hs F R ra s.regs.rsp.toBitVec) → (storesA A).Outcome 0 x R ra t ⟨st, ra⟩ :=
    fun h1 h2 h3 h4 h5 h6 h7 => ds_ret hF (by rw [h1, hsp]) h2 h3 h4 h5 h6 (by rw [← hsp]; exact h7)
  simp only [Mem0, DeclCells]
  rw [← h14]
  xrun hk
  ·
    rename_i hne
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    rw [hdi] at hne
    have hlt : s.regs.rdx.toBitVec.toNat < block.length := by
      have := ne_ofNat (by lia) hne; lia
    obtain ⟨hin, hnm, hnext⟩ := member_facts hb htl hlt
    have hrM : RdOK s.regs.rcx.toBitVec 32 := by
      rw [hcx]; exact hwB.sub _ _ (by lia)
    have hi1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have htest := name_test hF.hok hnm
    refine wpS_memb (a := x.d.bb) (ws := x.d.bw) (p := memP (oB A x) block s.regs.rdx.toBitVec.toNat) (by xent)
      (by lia) hcx (fun hr1 hr2 => ?_)
    have next : ∀ {st : MachineData}, st.regs.rsp = s.regs.rsp → Kraken.X64.SysV.SavedRegs t st → st.df = false →
        Kept t st → st.regs.rdi = s.regs.rdi → st.regs.r8 = s.regs.r8 →
        st.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 1#64 →
        st.regs.rcx.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * memP (oB A x) block (s.regs.rdx.toBitVec.toNat + 1)) →
        nameIs (fvxR A x).wk (block[s.regs.rdx.toBitVec.toNat]).cv.name .stringName = false →
        LoopPre A x t st block nP := by
      intro st e1 e2 e3 e4 e5 e6 e7 e8 e9
      refine ⟨by rw [e1, hsp], e2, e3, e4, hr, hb, by rw [e5]; exact hdi, by rw [e6]; exact h8, ?_, ?_, ?_⟩
      · rw [e7, hi1]; lia
      · rw [e7, hi1]; exact e8
      · rw [e7, hi1]
        intro j hj hj1
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj1 with h | h
        · exact hno j hj h
        · subst h; exact e9
    xrun hk
    ·
      rename_i heq
      xend
      refine done rfl hdf hsaved hkept (b := true) ?_ (by simp)
        (Satisfies.mono (by simp only [Mem0, DeclCells]; rw [← h14]; xent) hm)
      rw [hv, List.any_eq_true]
      exact ⟨_, List.getElem_mem hlt, by rw [htest, heq, beq_self_eq_true]⟩
    ·
      rename_i hne2 hult
      rw [h8, ult_ofNat _ (by lia)] at hult
      simp only [decide_eq_true_eq] at hult
      xcut (.loop block nP)
      · show LoopPre A x t _ block nP
        refine next rfl hsaved hdf hkept rfl rfl rfl ?_ (by rw [htest]; exact hne2)
        show s.regs.rcx.toBitVec + 32#64 = _
        rw [hnext, ite_eq_right (by lia), hcx, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      · exact Satisfies.mono (by simp only [Mem0, DeclCells]; rw [← h14]; xent) hm
      · show block.length - (s.regs.rdx.toBitVec + 1#64).toNat < block.length - s.regs.rdx.toBitVec.toNat
        rw [hi1]; lia
    ·
      rename_i hne2 hult _ _
      rw [h8, ult_ofNat _ (by lia)] at hult
      simp only [decide_eq_false_iff_not, Nat.not_lt] at hult
      xcut (.loop block nP)
      · show LoopPre A x t _ block nP
        refine next rfl hsaved hdf hkept rfl rfl rfl ?_ (by rw [htest]; exact hne2)
        show BitVec.setWidth 64 (BitVec.setWidth 32
            (x.d.bw.getD (memP (oB A x) block s.regs.rdx.toBitVec.toNat + 2) 0#64 >>> 32)) <<< 4 +
            s.regs.rcx.toBitVec + 32#64 = _
        rw [hnext, ite_eq_left hult, hcx]
        generalize x.d.bw.getD (memP (oB A x) block s.regs.rdx.toBitVec.toNat + 2) 0#64 = w
        generalize memP (oB A x) block s.regs.rdx.toBitVec.toNat = mi
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
          BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]
        have := w.isLt
        lia
      · exact Satisfies.mono (by simp only [Mem0, DeclCells]; rw [← h14]; xent) hm
      · show block.length - (s.regs.rdx.toBitVec + 1#64).toNat < block.length - s.regs.rdx.toBitVec.toNat
        rw [hi1]; lia
  ·
    rename_i heq _
    have he : s.regs.rdx.toBitVec.toNat = block.length := by
      rw [heq, hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    xend
    refine done rfl hdf hsaved hkept (b := false) ?_ (by simp)
      (Satisfies.mono (by simp only [Mem0, DeclCells]; rw [← h14]; xent) hm)
    rw [hv, List.any_eq_false]
    intro ci hci
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hci
    rw [hno j hj (by lia)]
    exact Bool.false_ne_true

end Machine

end DeclStores

/-- **`decl_stores_string` meets its contract**, on every host that holds its code, at every placement. -/
theorem declStoresString_meets [XHost] {A : ArmsIR} {k : Nat} (hk : XInfixAt DeclStores.code k) :
    (storesA A).Meets 0 (Kraken.Labels.label! "decl_stores_string") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨h14, -, ⟨hdi, -, hkn, hsh, hrec, -⟩, -, -⟩ := hargs
  obtain ⟨⟨hA, hD⟩, hsa⟩ := hacc
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj] at hmem
  have hpre : (storesA A).pre x t.noMem =
      ACellsR A x.S x.B x.d x.σ x.g ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) := rfl
  rw [hpre] at hmem
  obtain ⟨hs, F, hV, hok, hrd⟩ := A.harea x.S x.B x.σ x.g
    ⟨t.dmem, _, Satisfies.mono (by simp only [ACellsR]; xent) hmem⟩
  have hF : DeclStores.Facts x hs F t := ⟨h14, hdi, hkn, hsh, hrec, hV, hok, hrd hA, hD, hsa⟩
  have hmem' : t.dmem ⊨ DeclStores.Mem0 A x hs F R ra t.regs.rsp.toBitVec := by
    refine Satisfies.mono ?_ hmem
    unfold ACellsR DeclStores.Mem0
    rw [hV]
    xent
  exact (DeclStores.cuts A x hs F R ra t).runs_label
    (fun | .entry => DeclStores.r_entry hk hF | .loop block nP => DeclStores.r_loop hk hF block nP) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ hmem'

end

end ConLecheX86.F2.Prove.F9.Sg
