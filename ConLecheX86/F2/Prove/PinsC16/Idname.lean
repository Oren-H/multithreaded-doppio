import ConLecheX86.F2.Prove.PinsC16.IdnameLemmas
import ConLecheX86.Prove.PinsC16.StrSpec
import ConLecheX86Text.F2
import X86WP.Rules.Window
import X86WP.Mech.Conseq
import Kraken.X64.Parser
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.PadsKeep
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.F1 ConLecheX86.Prove.PinsC16 ConLecheX86.Model.Pins
open_if_ns ConLecheX86.F2.Prove.PinsC16
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Idname
open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive DumpAcc DumpArgs DumpCells DumpCellsV DumpG DumpKeep DumpOK EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes OpArgs OpRes PinTabs PinTabsAcc ReadsOp StoreEnvOK TabDec VarArgs VarRes dumpCells_env envOK_of_dump envOf opBlock pnBlobC pnDumpC pnEntryC pnIdnameC pnOpC pnVariantC pnVariantEC pnVariantEC_meets_pnVariantC
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.F2.Prove.F10.Mk0 (mk0C)

def b0 : Program := ⸨prog|
pn_idname:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  leaq 1(%rdi), %rbx
  callq pn_str
  movq %rax, %rbp
  movq %rdx, (%rsp)
  callq st_mk_nanon
  movq %rax, %r13
  xorl %r12d, %r12d⸩

def b1 : Program := ⸨prog|
pn_idname__comp:
  cmpq %rbp, %r12
  jae cl_exhausted
  leaq pn_idname__cls(%rip), %rcx
  movzbl (%rbx,%r12), %eax
  movzbl (%rcx,%rax), %eax
  cmpl $2, %eax
  jne cl_exhausted
  movq %r12, %rsi
  addq $1, %r12⸩

def b2 : Program := ⸨prog|
pn_idname__rest:
  cmpq %rbp, %r12
  jae pn_idname__make
  movzbl (%rbx,%r12), %eax
  movzbl (%rcx,%rax), %eax
  testl %eax, %eax
  je pn_idname__make
  addq $1, %r12
  jmp pn_idname__rest⸩

def b3 : Program := ⸨prog|
pn_idname__make:
  leaq (%rbx,%rsi), %rdi
  movq %r12, %rax
  subq %rsi, %rax
  movq %rax, %rsi
  callq st_intern_str
  movq %r13, %rdi
  movq %rax, %rsi
  callq st_mk_nstr
  movq %rax, %r13
  cmpq %rbp, %r12
  jae pn_idname__done
  cmpb $46, (%rbx,%r12)
  jne cl_exhausted
  addq $1, %r12
  jmp pn_idname__comp⸩

def b4 : Program := ⸨prog|
pn_idname__done:
  movq %r13, %rax
  movq (%rsp), %rdx
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

set_option maxRecDepth 8192 in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.pn_idname := by rfl

/-! ## The string's bytes -/

theorem slot2 {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem B_len (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [F1.PsStr.toList_eq, Array.length_toList]
  rfl

theorem len_le {L : List (BitVec 8)} {n : Nat} {B : List UInt8} (h1 : 1 ≤ L.length)
    (hb : bytesU ((L.drop 1).take n) = B) (hl : B.length = n) : n + 1 ≤ L.length := by
  have := congrArg List.length hb
  rw [bytesU_length, List.length_take, List.length_drop, hl] at this
  omega

theorem byte_at {L : List (BitVec 8)} {n i : Nat} {B : List UInt8}
    (hb : bytesU ((L.drop 1).take n) = B) (hi : i < n) (hn : n + 1 ≤ L.length) :
    B.getD i 0 = UInt8.ofBitVec (L.getD (1 + i) 0#8) := by
  subst hb
  have h1 : 1 + i < L.length := by omega
  simp only [bytesU, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, List.getElem?_drop,
    List.getElem?_eq_getElem h1, hi, ↓reduceIte, Option.map_some, Option.getD_some]

theorem bs_eq {L : List (BitVec 8)} {n c j : Nat} {B : List UInt8} (hb : bytesU ((L.drop 1).take n) = B)
    (hj : j ≤ n) : (L.drop (1 + c)).take (j - c) = ((B.drop c).take (j - c)).map UInt8.toBitVec := by
  subst hb
  have e : (UInt8.toBitVec ∘ UInt8.ofBitVec) = (id : BitVec 8 → BitVec 8) := funext fun _ => rfl
  simp only [bytesU, ← List.map_drop, ← List.map_take, List.map_map, e, List.map_id, List.drop_take,
    List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega), Nat.add_comm]

theorem take_mid {B : List UInt8} {c j : Nat} (h : c ≤ j) : B.take j = B.take c ++ (B.drop c).take (j - c) := by
  conv => lhs; rw [show j = c + (j - c) by omega]
  rw [List.take_add]

theorem idOK_of {B : List UInt8} {c j : Nat} (hcj : c < j) (hj : j ≤ B.length)
    (h : ∀ i, c ≤ i → i < j → IdB (B.getD i 0)) : IdOK ((B.drop c).take (j - c)) := by
  refine ⟨?_, ?_⟩
  · intro he
    have := congrArg List.length he
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  · intro b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    simp only [List.length_take, List.length_drop] at hk
    rw [List.getElem_take, List.getElem_drop]
    have := h (c + k) (by omega) (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this

theorem idB_step {B : List UInt8} {c j : Nat} (h : ∀ i, c ≤ i → i < j → IdB (B.getD i 0))
    (hb : IdB (B.getD j 0)) : ∀ i, c ≤ i → i < j + 1 → IdB (B.getD i 0) := by
  intro i h1 h2
  rcases Nat.lt_or_ge i j with h3 | h3
  · exact h i h1 h3
  · rw [show i = j by omega]; exact hb

theorem take_dot {B : List UInt8} {ds : List (List UInt8)} {c j : Nat} (hc : B.take c = flatDot ds)
    (hcj : c ≤ j) (hj : j < B.length) (h46 : B.getD j 0 = 46) :
    B.take (j + 1) = flatDot (ds ++ [(B.drop c).take (j - c)]) := by
  have e : B[j] = 46 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h46; exact h46
  rw [flatDot_snoc, ← hc, ← take_mid hcj, List.take_add_one, List.getElem?_eq_getElem hj, e]
  rfl

theorem take_full {B : List UInt8} {ds : List (List UInt8)} {c j : Nat} (hc : B.take c = flatDot ds)
    (hcj : c ≤ j) (hj : j = B.length) : B = flatDot ds ++ (B.drop c).take (j - c) := by
  rw [← hc, ← take_mid hcj, hj, List.take_length]

theorem nameOf_snoc (ds : List (List UInt8)) (d : List UInt8) :
    nameOf (ds ++ [d]) = .str (nameOf ds) (compStr d) := by
  simp [nameOf, List.foldl_append]

theorem ascii_of {d : List UInt8} (h : IdOK d) : ∀ b ∈ d, b.toNat < 128 := fun b hb => (idB_ascii (h.2 b hb)).1

variable [XHost]

/-! ## The stack, the ends -/

omit [XHost] in
theorem call_bound {d : Nat} {P : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (h : Kraken.X64.SysV.Call d P ra t) : d < 2 ^ 64 := by
  obtain ⟨-, -, a, b, -, hdisj, ha, b1, b2, hu2, -, ⟨bs, hbs, hb1⟩, -⟩ := h
  rcases Nat.lt_or_ge d (2 ^ 64) with hlt | hge
  · exact hlt
  · exfalso
    have hr1 : t.regs.rsp.toBitVec ∈ a := by
      rw [← ha, mem_At_iff]
      refine ⟨0, ?_, by simp⟩
      simp [Int.toBytes]
    have hr2 : t.regs.rsp.toBitVec ∈ b := by
      rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
      left
      rw [← hb1, mem_At_iff]
      refine ⟨d % 2 ^ 64, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have h3 : t.regs.rsp.toBitVec ∈ a.inter b := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hr1, hr2⟩
    rw [hdisj] at h3
    exact Std.ExtHashMap.not_mem_empty h3

omit [XHost] in
/-- The reservation of `pn_idname` below the entry's return cell (`q` the frame's `rsp`, the entry's `q + 40`):
the four saved registers, the slot, a callee's return cell, the callees' reservation `Dm`. -/
theorem grantQ (q : BitVec 64) (Dm : Nat) (hD : 48 + Dm < 2 ^ 64) :
    memRegion (q + 40#64 - BitVec.ofNat 64 (48 + Dm)) (48 + Dm) =
      memRegion (q + 32#64) 8 ∗ (memRegion (q + 24#64) 8 ∗ (memRegion (q + 16#64) 8 ∗ (memRegion (q + 8#64) 8 ∗
        (memRegion q 8 ∗ (memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 Dm) Dm))))) := by
  have step : ∀ (r : BitVec 64) (d : Nat), 8 ≤ d → d < 2 ^ 64 →
      memRegion (r - BitVec.ofNat 64 d) d =
        memRegion (r - 8#64) 8 ∗ memRegion ((r - 8#64) - BitVec.ofNat 64 (d - 8)) (d - 8) :=
    fun r d h1 h2 => X86WP.region_top_split (n := 8) h1 h2
  rw [step (q + 40#64) (48 + Dm) (by omega) hD, step (q + 40#64 - 8#64) (48 + Dm - 8) (by omega) (by omega),
    step (q + 40#64 - 8#64 - 8#64) (48 + Dm - 8 - 8) (by omega) (by omega),
    step (q + 40#64 - 8#64 - 8#64 - 8#64) (48 + Dm - 8 - 8 - 8) (by omega) (by omega),
    step (q + 40#64 - 8#64 - 8#64 - 8#64 - 8#64) (48 + Dm - 8 - 8 - 8 - 8) (by omega) (by omega),
    step (q + 40#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) (48 + Dm - 8 - 8 - 8 - 8 - 8) (by omega) (by omega)]
  have e1 : q + 40#64 - 8#64 = q + 32#64 := by bv_omega
  have e2 : q + 32#64 - 8#64 = q + 24#64 := by bv_omega
  have e3 : q + 24#64 - 8#64 = q + 16#64 := by bv_omega
  have e4 : q + 16#64 - 8#64 = q + 8#64 := by bv_omega
  have e5 : q + 8#64 - 8#64 = q := by bv_omega
  have en : 48 + Dm - 8 - 8 - 8 - 8 - 8 - 8 = Dm := by omega
  rw [e1, e2, e3, e4, e5, en]

omit [XHost] in
/-- `grantQ` at the entry's `rsp` (`r`). -/
theorem grantE (r : BitVec 64) (Dm : Nat) (hD : 48 + Dm < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (48 + Dm)) (48 + Dm) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        (memRegion (r - 40#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ memRegion (r - 48#64 - BitVec.ofNat 64 Dm) Dm))))) := by
  have step : ∀ (a : BitVec 64) (d : Nat), 8 ≤ d → d < 2 ^ 64 →
      memRegion (a - BitVec.ofNat 64 d) d =
        memRegion (a - 8#64) 8 ∗ memRegion ((a - 8#64) - BitVec.ofNat 64 (d - 8)) (d - 8) :=
    fun a d h1 h2 => X86WP.region_top_split (n := 8) h1 h2
  rw [step r (48 + Dm) (by omega) hD, step (r - 8#64) (48 + Dm - 8) (by omega) (by omega),
    step (r - 8#64 - 8#64) (48 + Dm - 8 - 8) (by omega) (by omega),
    step (r - 8#64 - 8#64 - 8#64) (48 + Dm - 8 - 8 - 8) (by omega) (by omega),
    step (r - 8#64 - 8#64 - 8#64 - 8#64) (48 + Dm - 8 - 8 - 8 - 8) (by omega) (by omega),
    step (r - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) (48 + Dm - 8 - 8 - 8 - 8 - 8) (by omega) (by omega)]
  have e1 : r - 8#64 - 8#64 = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : r - 16#64 - 8#64 = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq; have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e3 : r - 24#64 - 8#64 = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq; have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e4 : r - 32#64 - 8#64 = r - 40#64 := by
    apply BitVec.eq_of_toNat_eq; have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e5 : r - 40#64 - 8#64 = r - 48#64 := by
    apply BitVec.eq_of_toNat_eq; have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have en : 48 + Dm - 8 - 8 - 8 - 8 - 8 - 8 = Dm := by omega
  rw [e1, e2, e3, e4, e5, en]

/-- A callee's stack, from the entry's: the callee is entered `48` bytes below the entry's return cell. -/
theorem stk_call {Dm : Nat} {q : BitVec 64} {t : MachineData} (h : StackOK (48 + Dm) t)
    (hq : t.regs.rsp.toBitVec = q + 40#64) : StackAt Dm (q - 8#64) := by
  have e : ((q - 8#64 - BitVec.ofNat 64 Dm) - (t.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + Dm))).toNat = 0 := by
    rw [hq]
    have : q - 8#64 - BitVec.ofNat 64 Dm = q + 40#64 - BitVec.ofNat 64 (48 + Dm) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [this, BitVec.sub_self, BitVec.toNat_zero]
  exact ⟨h.1.within (by rw [e]; omega), h.2.within (by rw [e]; omega)⟩

/-- The frame's cells may be read and written: from the callee's return cell up to the entry's return cell. -/
theorem stk_frame {Dm : Nat} {q : BitVec 64} {t : MachineData} (h : StackOK (48 + Dm) t)
    (hq : t.regs.rsp.toBitVec = q + 40#64) (hD : 48 + Dm < 2 ^ 64) : RdOK (q - 8#64) 56 ∧ WrOK (q - 8#64) 56 := by
  have e : ((q - 8#64) - (t.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + Dm))).toNat = Dm := by
    rw [hq]
    have := q.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨h.1.within (by rw [e]; omega), h.2.within (by rw [e]; omega)⟩

omit [XHost] in
theorem al_frame {q r : BitVec 64} (h : r.toNat % 16 = 8) (hq : r = q + 40#64) : q.toNat % 16 = 0 := by
  subst hq
  have := q.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

omit [XHost] in
theorem end_any {m : DataMem} {A R : SepProp} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- An end at a give-up: the contract's end, the caller's frame unchanged. -/
theorem id_end {D : Nat} {x : EntArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) : pnIdnameC.Outcome D x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
theorem kept_trans {t c s : MachineData} (h1 : Kept t c) (h2 : Kept c s) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem id_ret {Dm : Nat} {x : EntArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {q : BitVec 64}
    (st' : Store) (w' : WholeImg2) (e' : Env) (hq : t.regs.rsp.toBitVec = q + 40#64) (hD : 48 + Dm < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hok : IdRes x st' st.regs.rax.toBitVec st.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow2 x.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧ EnvOK e' ∧
      EnvKeep x.e e' ∧ Store.Ext x.st st' ∧ F2.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w' ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us))
    (hm : st.dmem ⊨ memRegion (q + 40#64) 8 ∗ memRegion (q + 32#64) 8 ∗ memRegion (q + 24#64) 8 ∗
      memRegion (q + 16#64) 8 ∗ memRegion (q + 8#64) 8 ∗ memRegion q 8 ∗ memRegion (q - 8#64) 8 ∗
      memRegion (q - 8#64 - BitVec.ofNat 64 Dm) Dm ∗
      (((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗ EnvCells t.regs.r14.toBitVec e' ∗
        ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ Tabs.idnameCls)) ∗ R)) :
    pnIdnameC.Outcome (48 + Dm) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  rw [hq, grantQ q Dm hD]
  simp only [sepConj_assoc]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left ?_))))))))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right w' (Entails.sepExists_right e'
    (SepProp.pure_intro hok)))

/-! ## Calls -/

omit [XHost] in
/-- The memory after a call whose post opens three ghost values under a pure fact. -/
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-- `wpS_open3` for a post with one more factor beside the three ghosts (`st_intern_str`'s bytes). -/
theorem wpS_open3x {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B X F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ (X ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ (((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ X) ∗ F))) := by
  rw [sepConj_assoc (∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) X F]
  exact wpS_open3 h

omit [XHost] in
theorem wob8_eq (a : BitVec 8) : wordOfBytes .W8 [a] = a :=
  BitVec.eq_of_toNat_eq (ConLecheX86.Prove.F1.wob8_toNat a)

omit [XHost] in
/-- The 1-byte load at `j` of a byte list is its byte `j`. -/
theorem load8 (L : List (BitVec 8)) (j : Nat) (hj : j < L.length) :
    wordOfBytes .W8 ((L.drop j).take 1) = L.getD j 0#8 := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  exact wob8_eq _

omit [XHost] in
theorem sw64_sw32 (b : BitVec 8) : BitVec.setWidth 64 (BitVec.setWidth 32 b) = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] <;> omega

/-- A byte read of a read-only byte list, stated at the goal. -/
theorem wpS_rd {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) {addr : BitVec 64}
    (h : P ⊢ (a ↦ᵣ L) ∗ F) (hoff : off < L.length) (haddr : addr = a + BitVec.ofNat 64 off)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W8 (L.getD off 0#8) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) := by
  apply k
  have r := rd_at off .W8 h (by simp only [Width.bytes]; omega) haddr
  rwa [show Width.W8.bytes = 1 from rfl, load8 L off hoff] at r

omit [XHost] in
theorem cls_ne0 {b : BitVec 8} (h : (BitVec.setWidth 32 (Tabs.idnameCls.getD b.toNat 0#8) == 0#32) = false) :
    IdB (UInt8.ofBitVec b) := by
  intro h0
  change Tabs.idnameCls.getD b.toNat 0#8 = 0#8 at h0
  rw [h0] at h
  exact absurd h (by decide)

omit [XHost] in
theorem cls_ne2 {b : BitVec 8} (h : BitVec.setWidth 32 (Tabs.idnameCls.getD b.toNat 0#8) = 2#32) :
    IdB (UInt8.ofBitVec b) := by
  intro h0
  change Tabs.idnameCls.getD b.toNat 0#8 = 0#8 at h0
  rw [h0] at h
  exact absurd h (by decide)

/-! ## The cuts -/

/-- The class table's address, as `leaq pn_idname__cls(%rip)` computes it. -/
abbrev clsA : BitVec 64 := (Kraken.Labels.label! "pn_idname__cls").toBitVec

structure G where
  n : Nat
  s : String
  st : Store
  w : WholeImg2
  e : Env
  h : Handle
  ds : List (List UInt8)

/-- The entry's facts that the loop keeps. -/
structure Fix (Dm : Nat) (x : EntArgs) (t : MachineData) : Prop where
  li : LineInv x.L
  rdL : RdOK x.p x.L.length
  rdC : RdOK clsA 256
  stk : StackOK (48 + Dm) t
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  hD : 48 + Dm < 2 ^ 64

/-- The facts of the ghost values: `pn_str` read `s` (M6's `rdStr`), its bytes are in the line after the quote;
the name of the components `ds` was interned by M1's `encodeN` (M6's `nameH`) to `h` and the store `st`; the
store's facts. -/
structure GOK (x : EntArgs) (t : MachineData) (g : G) : Prop where
  rd : rdStr (line x.L) = some (g.s, (line x.L).drop g.n)
  nL : g.n ≤ x.L.length
  lf : 0x0A#8 ∉ x.L.take g.n
  bytes : bytesU ((x.L.drop 1).take g.s.utf8ByteSize) = g.s.toUTF8.toList
  name : nameHMkF2 (nameOf g.ds) x.st = some (g.h, g.st)
  dec : g.st.decodeN g.h = some (nameOf g.ds)
  hlt : g.h < 2 ^ 64
  dsok : ∀ d ∈ g.ds, IdOK d
  sok : StoreOK g.st g.w x.anonH x.lzH
  senv : StoreEnvOK g.st g.w g.e
  grow : WGrow2 x.w g.w
  wacc : WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec g.w
  eok : EnvOK g.e
  ekeep : EnvKeep x.e g.e
  /-- The store extends the entry store. -/
  ext : Store.Ext x.st g.st
  /-- Every node of `g.st` that the entry store lacks has its cache words zero in `g.w.img`. -/
  fresh : F2.Compose.Bridge.FreshFrom x.st g.st g.w.img
  /-- T_GEN's base and size and the bvar table's base as at the entry. -/
  geo : WGeo x.w g.w
  /-- The pads of the entry store and its units are kept. -/
  pads : ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 g.st g.w.img.us

/-- The registers inside the frame: `rbx` the string's first byte, `rbp` its length, `r12` the index `j`, `r13`
the name's handle. -/
def Regs (x : EntArgs) (t s : MachineData) (g : G) (j : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rbx.toBitVec = x.p + 1#64 ∧
  s.regs.rbp.toBitVec = BitVec.ofNat 64 g.s.utf8ByteSize ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 j ∧
  s.regs.r13.toBitVec = BitVec.ofNat 64 g.h ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s

/-- At a component's start `j`: the bytes before it are the components read, each followed by its `.`. -/
def CompOK (g : G) (j : Nat) : Prop :=
  j ≤ g.s.utf8ByteSize ∧ g.s.toUTF8.toList.take j = flatDot g.ds

/-- Inside a component from `c`, read up to `j`: its bytes are identifier bytes. -/
def RunOK (g : G) (c j : Nat) : Prop :=
  c < j ∧ j ≤ g.s.utf8ByteSize ∧ g.s.toUTF8.toList.take c = flatDot g.ds ∧
    ∀ i, c ≤ i → i < j → IdB (g.s.toUTF8.toList.getD i 0)

/-- The memory inside the frame (`q` its `rsp`; `B`, `S` the arena base and the state block). -/
def FMem (Dm : Nat) (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q B S : BitVec 64) (g : G) :
    SepProp :=
  ((q + 40#64) ↦₆₄ ra.toBitVec) ∗ ((q + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((q + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((q + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((q + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (q ↦₆₄ (x.p + BitVec.ofNat 64 g.n)) ∗
    memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 Dm) Dm ∗
    (((x.p ↦ᵣ x.L) ∗ WholeCells2 B S g.w ∗ EnvCells S g.e ∗ (clsA ↦ᵣ Tabs.idnameCls)) ∗ R)

inductive Cut
  | entry
  /-- a component starts at byte `j` -/
  | comp (g : G) (j : Nat)
  /-- the component from `c` read up to `j` -/
  | rest (g : G) (c j : Nat)
  /-- the component `[c, j)` read -/
  | make (g : G) (c j : Nat)

def cuts2 (Dm : Nat) (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pn_idname" | .comp _ _ => "pn_idname__comp" | .rest _ _ _ => "pn_idname__rest"
    | .make _ _ _ => "pn_idname__make"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pnIdnameC.args x s ∧ pnIdnameC.acc x s ∧ StackOK (48 + Dm) s
    | .comp g j => fun s => Regs x t s g j ∧ Fix Dm x t ∧ GOK x t g ∧ CompOK g j
    | .rest g c j => fun s => Regs x t s g j ∧ s.regs.rcx.toBitVec = clsA ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 c ∧ Fix Dm x t ∧ GOK x t g ∧ RunOK g c j
    | .make g c j => fun s => Regs x t s g j ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 c ∧ Fix Dm x t ∧
        GOK x t g ∧ RunOK g c j
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + Dm)) (48 + Dm) ∗ (pnIdnameC.pre x t.noMem ∗ R))
    | .comp g _ => fun s => SepProp.Satisfies
        (FMem Dm x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g)
    | .rest g _ _ => fun s => SepProp.Satisfies
        (FMem Dm x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g)
    | .make g _ _ => fun s => SepProp.Satisfies
        (FMem Dm x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g)
  meas
    | .entry => fun _ => 2 ^ 67
    | .comp _ j => fun _ => 3 * (x.L.length - j) + 2
    | .rest _ _ j => fun _ => 3 * (x.L.length - j) + 1
    | .make _ _ j => fun _ => 3 * (x.L.length - j)

/-! ## A component's first byte -/

set_option maxHeartbeats 4000000 in
theorem r_comp {k : Nat} (hk : XInfixAt code k) (Dm : Nat) (x : EntArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G) (j : Nat) :
    (cuts2 Dm x R ra t).Region (pnIdnameC.Outcome (48 + Dm) x R ra t) (.comp g j) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hfix, hg, hj, htk⟩ := hpre
  rw [FMem]
  have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hfix.li; omega
  have hlenB := B_len g.s
  have hn1 := len_le hL1 hg.bytes hlenB
  have hL64 := hfix.li.2
  xrun hk
  · xend
    exact id_end (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by simp only [← sepConj_assoc] at hm; exact end_any hm)
  rename_i hlt
  have hjl : j < g.s.utf8ByteSize := by
    rw [h12, hbp] at hlt
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlt
    omega
  refine wpS_rd (a := x.p) (L := x.L) (1 + j) (addr := s.regs.rbx.toBitVec + s.regs.r12.toBitVec) (by xent)
    (by omega) (by rw [hbx, h12, BitVec.ofNat_add, BitVec.add_assoc]) (fun r0 => ?_)
  refine wpS_rd (a := clsA) (L := Tabs.idnameCls) (x.L.getD (1 + j) 0#8).toNat
    (addr := clsA + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (1 + j) 0#8))) (by xent)
    (by rw [Tabs.idnameCls_length]; exact BitVec.isLt _) (by rw [sw64_sw32]) (fun r1 => ?_)
  have hr0 : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec) 1 := by
    rw [hbx, h12, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfix.rdL.sub (1 + j) 1 (by omega)
  have hr1 : RdOK (clsA + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (1 + j) 0#8))) 1 := by
    rw [sw64_sw32]
    exact hfix.rdC.sub _ 1 (by have := (x.L.getD (1 + j) 0#8).isLt; omega)
  generalize hb : x.L.getD (1 + j) 0#8 = b at r0 r1 hr1
  xrun hk
  · xend
    exact id_end (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by simp only [← sepConj_assoc] at hm; exact end_any hm)
  rename_i hc2
  xcut (.rest g j (j + 1))
  · refine ⟨⟨hsp, hbx, hbp, by rw [h12, BitVec.ofNat_add], h13, h14, h15, hdf, hkept⟩, rfl, h12, hfix, hg,
      by omega, hjl, htk, idB_step (fun i h1 h2 => absurd h2 (by omega)) ?_⟩
    rw [byte_at hg.bytes hjl hn1, hb]
    exact cls_ne2 hc2
  · exact hm
  · omega

/-! ## The rest of a component -/

set_option maxHeartbeats 4000000 in
theorem r_rest {k : Nat} (hk : XInfixAt code k) (Dm : Nat) (x : EntArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G) (c j : Nat) :
    (cuts2 Dm x R ra t).Region (pnIdnameC.Outcome (48 + Dm) x R ra t) (.rest g c j) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hcx, hsi, hfix, hg, hrun⟩ := hpre
  obtain ⟨hcj, hj, htk, hids⟩ := hrun
  rw [FMem]
  have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hfix.li; omega
  have hlenB := B_len g.s
  have hn1 := len_le hL1 hg.bytes hlenB
  have hL64 := hfix.li.2
  xrun hk
  · xcut (.make g c j)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hsi, hfix, hg, hcj, hj, htk, hids⟩
    · exact hm
    · omega
  rename_i hlt
  have hjl : j < g.s.utf8ByteSize := by
    rw [h12, hbp] at hlt
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlt
    omega
  refine wpS_rd (a := x.p) (L := x.L) (1 + j) (addr := s.regs.rbx.toBitVec + s.regs.r12.toBitVec) (by xent)
    (by omega) (by rw [hbx, h12, BitVec.ofNat_add, BitVec.add_assoc]) (fun r0 => ?_)
  refine wpS_rd (a := clsA) (L := Tabs.idnameCls) (x.L.getD (1 + j) 0#8).toNat
    (addr := s.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (1 + j) 0#8))) (by xent)
    (by rw [Tabs.idnameCls_length]; exact BitVec.isLt _) (by rw [sw64_sw32, hcx]) (fun r1 => ?_)
  have hr0 : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec) 1 := by
    rw [hbx, h12, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfix.rdL.sub (1 + j) 1 (by omega)
  have hr1 : RdOK (s.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (1 + j) 0#8))) 1 := by
    rw [sw64_sw32, hcx]
    exact hfix.rdC.sub _ 1 (by have := (x.L.getD (1 + j) 0#8).isLt; omega)
  generalize hb : x.L.getD (1 + j) 0#8 = b at r0 r1 hr1
  xrun hk
  ·
    xcut (.make g c j)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hsi, hfix, hg, hcj, hj, htk, hids⟩
    · exact hm
    · omega
  ·
    rename_i _ hc0
    xcut (.rest g c (j + 1))
    · refine ⟨⟨hsp, hbx, hbp, by rw [h12, BitVec.ofNat_add], h13, h14, h15, hdf, hkept⟩, hcx, hsi, hfix, hg,
        by omega, hjl, htk, idB_step hids ?_⟩
      rw [byte_at hg.bytes hjl hn1, hb]
      exact cls_ne0 hc0
    · exact hm
    · omega

/-! ## A component made: `st_intern_str`, `st_mk_nstr`, then the `.` or the end -/

set_option maxHeartbeats 8000000 in
theorem r_make {k : Nat} (hk : XInfixAt code k) {Dm : Nat}
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets Dm (Kraken.Labels.label! "st_intern_str"))
    (hnstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets Dm (Kraken.Labels.label! "st_mk_nstr"))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c j : Nat) :
    (cuts2 Dm x R ra t).Region (pnIdnameC.Outcome (48 + Dm) x R ra t) (.make g c j) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hsi, hfix, hg, hrun⟩ := hpre
  obtain ⟨hcj, hj, htk, hids⟩ := hrun
  have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hfix.li; omega
  have hlenB := B_len g.s
  have hn1 := len_le hL1 hg.bytes hlenB
  have hL64 := hfix.li.2
  have hD := hfix.hD
  obtain ⟨hsr, hsw⟩ := stk_frame hfix.stk hsp hD
  have hidd : IdOK ((g.s.toUTF8.toList.drop c).take (j - c)) := idOK_of hcj (by omega) hids
  have hbs := bs_eq (c := c) hg.bytes hj
  have hbsl : ((x.L.drop (1 + c)).take (j - c)).length = j - c := by
    simp only [List.length_take, List.length_drop]; omega
  have ea : x.p + BitVec.ofNat 64 (1 + c) = s.regs.rbx.toBitVec + s.regs.rsi.toBitVec := by
    rw [hbx, hsi, BitVec.ofNat_add, BitVec.add_assoc]
  rw [FMem, WholeCells2, pointsToBytesRO_window x.p x.L (1 + c) (j - c) (by omega), ea]
  xrun hk
  xcallHe hint with (⟨g.st, g.w.img, g.w.g, compStr ((g.s.toUTF8.toList.drop c).take (j - c)),
      (x.L.drop (1 + c)).take (j - c)⟩ : ConLecheX86.F2.Prove.Store.InternStr.Args) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact al_frame hfix.al hsp
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨hg.sok.1.img, hg.sok.1.gen, hg.sok.1.pay⟩, ?_, ?_⟩
    · show (x.L.drop (1 + c)).take (j - c) = _
      rw [hbs, compStr, utf8Bytes_ofList _ (ascii_of hidd)]
    · show (s.regs.r12.toBitVec - s.regs.rsi.toBitVec).toNat = _
      rw [hbsl, h12, hsi, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  case hacc =>
    refine ⟨?_, hg.wacc.2.1, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec g.w.img
      rw [h14, h15]; exact hg.wacc.1
    · show RdOK (s.regs.rbx.toBitVec + s.regs.rsi.toBitVec) _
      rw [hbsl, ← ea]
      exact hfix.rdL.sub (1 + c) (j - c) (by omega)
  case hstk => exact stk_call hfix.stk hsp
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (id_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15) hends.1.2.2.2.1
      (kept_trans hkept hends.1.2.2.2.2) (by simp only [← sepConj_assoc] at hm'; exact end_any hm')))
  case hret =>
    intro s1 _
    simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, GenMadePost2]
    refine wpS_open3x (fun st1 img1 g1 hφ => ?_)
    obtain ⟨hi1, himg1, hgen1, hpay1, hgr1, hgb1, hgl1, -, hpad1⟩ := hφ
    have hpz1 : ConLecheX86.Model.Store.PadsOK2 g.st g.w.img.us → ConLecheX86.Model.Store.PadsOK2 st1 img1.us :=
      ConLecheX86.Model.Store.PadsOK2.internC2_ok hg.sok.1.img (by rfl) hi1 hgr1 hpad1
    simp only [afterCall] at hi1
    obtain ⟨hsok1, hsenv1, hgrow1, hwacc1, hX1⟩ := made_lift (v := .s _) (fw := []) hi1 (fun _ h => by cases h) trivial
      (fun ⟨_, h⟩ => by cases h) hg.sok hg.senv himg1 hgen1 hpay1 hgr1 hgb1 hgl1 (fun _ h => by cases h) hg.wacc
    obtain ⟨-, -, hdecS⟩ := ConLecheX86.Link.internSC2_spec hg.sok.1.wf hi1
    have hfresh1 : F2.Compose.Bridge.FreshFrom x.st st1 img1 :=
      F2.Compose.Bridge.FreshFrom.intern (v := .s _) hg.fresh hg.sok.1.img hi1 hgr1
        (fun _ h => by simp [ConLecheX86.F2.Prove.F7.cacheWords2, ConLecheX86.Prove.F7.cacheWords, Node.small] at h)
    have hdecN1 := ConLecheX86.Link.decodeN_ext hX1 hg.dec
    xrun hk
    xcallHe hnstr with (⟨st1, img1, g1, g.h, s1.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkNStr.Args) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact al_frame hfix.al hsp
    case hdf => rfl
    case hargs =>
      refine ⟨⟨himg1, hgen1, hpay1⟩, by rw [hdecN1]; rfl, by rw [hdecS]; rfl, ?_, rfl⟩
      show s.regs.r13.toBitVec.toNat = g.h
      rw [h13, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hg.hlt
    case hacc =>
      refine ⟨?_, hwacc1.2.1⟩
      show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1
      rw [h14, h15]; exact hwacc1.1
    case hstk => exact stk_call hfix.stk hsp
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (id_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
        hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (by simp only [← sepConj_assoc] at hm'; exact end_any hm')))
    case hret =>
      intro s2 _
      simp only [ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC, GenMadePost2]
      refine wpS_open3 (fun st2 img2 g2 hφ => ?_)
      obtain ⟨hi2, himg2, hgen2, hpay2, hgr2, hgb2, hgl2, hfr2, hpad2⟩ := hφ
      have hpz2 : ConLecheX86.Model.Store.PadsOK2 st1 img1.us → ConLecheX86.Model.Store.PadsOK2 st2 img2.us := ConLecheX86.Model.Store.PadsOK2.intern2_ok himg1 hi2 hgr2 hpad2
      simp only [afterCall] at hi2 hfr2
      obtain ⟨hsok2, hsenv2, hgrow2, hwacc2, hX2⟩ := made_lift_fixed (v := .n (.str _ _)) rfl hi2 (fun _ h => by cases h)
        ⟨by rw [hdecN1]; rfl, by rw [hdecS]; rfl⟩ (fun _ => List.mem_singleton_self 2) hsok1 hsenv1 himg2 hgen2
        hpay2 hgr2 hgb2 hgl2 hfr2 hwacc1
      obtain ⟨-, -, hdecN2⟩ := ConLecheX86.Link.mkNStr2_spec hsok1.1.wf hdecN1 hdecS hi2
      have hname2 := nameH_snoc hg.name hi1 hi2
      have hext2 : Store.Ext x.st st2 := Store.Ext.trans hg.ext (Store.Ext.trans hX1 hX2)
      have hgeo2 : WGeo x.w ⟨img2, g2, g.w.bv⟩ := ConLecheX86.F2.Prove.Pins.WGeo.trans hg.geo (ConLecheX86.F2.Prove.Pins.WGeo.trans (ConLecheX86.F2.Prove.Pins.WGeo.gen hgb1 hgl1)
        (ConLecheX86.F2.Prove.Pins.WGeo.gen (w := ⟨img1, g1, g.w.bv⟩) hgb2 hgl2))
      have hpads2 : ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st2 img2.us := fun hz => hpz2 (hpz1 (hg.pads hz))
      have hfresh2 : F2.Compose.Bridge.FreshFrom x.st st2 img2 :=
        F2.Compose.Bridge.FreshFrom.intern (v := .n (.str _ _)) hfresh1 himg1 ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hi2) hgr2 hfr2
      have hgrow : WGrow2 x.w ⟨img2, g2, g.w.bv⟩ := WGrow2.trans hg.grow (WGrow2.trans hgrow1 hgrow2)
      xrun hk
      ·
        rename_i hlt
        have hjl : j < g.s.utf8ByteSize := by
          rw [h12, hbp] at hlt
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlt
          omega
        have hjc : BitVec.ofNat 64 c + BitVec.ofNat 64 (j - c) = BitVec.ofNat 64 j := by
          rw [← BitVec.ofNat_add, Nat.add_sub_cancel' (Nat.le_of_lt hcj)]
        refine wpS_rd (a := s.regs.rbx.toBitVec + s.regs.rsi.toBitVec + BitVec.ofNat 64 (j - c))
          (L := x.L.drop (1 + c + (j - c))) 0 (addr := s.regs.rbx.toBitVec + s.regs.r12.toBitVec) (by xent)
          (by simp only [List.length_drop]; omega)
          (by rw [BitVec.add_zero, hsi, h12, BitVec.add_assoc, hjc]) (fun r0 => ?_)
        have hr0 : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec) 1 := by
          rw [hbx, h12, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hfix.rdL.sub (1 + j) 1 (by omega)
        have hbj : (x.L.drop (1 + c + (j - c))).getD 0 0#8 = x.L.getD (1 + j) 0#8 := by
          rw [show 1 + c + (j - c) = 1 + j by omega, List.getD_eq_getElem?_getD, List.getElem?_drop,
            Nat.add_zero, ← List.getD_eq_getElem?_getD]
        generalize hb : (x.L.drop (1 + c + (j - c))).getD 0 0#8 = b at r0
        xrun hk
        · xend
          exact id_end (Or.inr (Or.inr rfl)) h14 h15 rfl hkept (by simp only [← sepConj_assoc] at hm; exact end_any hm)
        · rename_i h46
          have hB46 : g.s.toUTF8.toList.getD j 0 = 46 := by
            rw [byte_at hg.bytes hjl hn1, ← hbj, hb, h46]; rfl
          xcut (.comp ⟨g.n, g.s, st2, ⟨img2, g2, g.w.bv⟩, g.e, s2.regs.rax.toBitVec.toNat,
            g.ds ++ [(g.s.toUTF8.toList.drop c).take (j - c)]⟩ (j + 1))
          · refine ⟨⟨hsp, hbx, hbp, by rw [h12, BitVec.ofNat_add], by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
              h14, h15, rfl, hkept⟩, hfix, ⟨hg.rd, hg.nL, hg.lf, hg.bytes, hname2, by rw [nameOf_snoc]; exact hdecN2,
              BitVec.isLt _, ?_, hsok2, hsenv2, hgrow, hwacc2, hg.eok, hg.ekeep, hext2, hfresh2, hgeo2, hpads2⟩,
              (by show j + 1 ≤ g.s.utf8ByteSize; omega),
              take_dot htk (Nat.le_of_lt hcj) (by show j < g.s.toUTF8.toList.length; omega) hB46⟩
            intro d hd
            rcases List.mem_append.mp hd with h | h
            · exact hg.dsok d h
            · rw [List.mem_singleton.mp h]; exact hidd
          · rw [FMem, WholeCells2, pointsToBytesRO_window x.p x.L (1 + c) (j - c) (by omega), ea]
            xsep hm
          · omega
      ·
        rename_i hge
        have hjE : j = g.s.utf8ByteSize := by
          rw [h12, hbp] at hge
          simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hge
          omega
        have hB := take_full htk (Nat.le_of_lt hcj) (by omega : j = g.s.toUTF8.toList.length)
        xend
        refine id_ret st2 ⟨img2, g2, g.w.bv⟩ g.e hsp hD
          (by show s.regs.rsp.toBitVec + 48#64 = _; rw [hsp]; bv_omega) rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨⟨g.n, g.s, nameOf (g.ds ++ [(g.s.toUTF8.toList.drop c).take (j - c)]), s2.regs.rax.toBitVec.toNat,
            hg.rd, hg.nL, hg.lf, nameOfStr_of hB hg.dsok hidd, hname2, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
            rfl⟩, hsok2, hsenv2, hgrow, hwacc2, hg.eok, hg.ekeep, hext2, hfresh2, hgeo2, hpads2⟩ ?_
        rw [pointsToBytesRO_window x.p x.L (1 + c) (j - c) (by omega), ea, ← h14, ← h15]
        simp only [WholeCells2]
        xsep hm

/-! ## The entry: `pn_str`, `st_mk_nanon` -/

set_option maxRecDepth 20000 in
theorem pre_eq (x : EntArgs) (t : MachineData) :
    pnIdnameC.pre x t.noMem = (x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
      EnvCells t.regs.r14.toBitVec x.e ∗ (clsA ↦ᵣ Tabs.idnameCls) := rfl

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {Dm : Nat}
    (hstr : ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets Dm (Kraken.Labels.label! "pn_str"))
    (hanon : (mk0C (.n .anonymous)).Meets Dm (Kraken.Labels.label! "st_mk_nanon"))
    (hD : 48 + Dm < 2 ^ 64) (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 Dm x R ra t).Region (pnIdnameC.Outcome (48 + Dm) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hLI, hstore, henv, heok⟩, ⟨hrL, hwacc, heacc, hrC⟩, hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨w0, w1, hslot⟩ := slot2 heok.2.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := heacc
  have hq : s.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64 := by rw [BitVec.sub_add_cancel]
  have e1' : s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 := by
    apply BitVec.eq_of_toNat_eq; have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e1 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := e1'
  obtain ⟨hsr, hsw⟩ := stk_frame hstk hq hD
  rw [e1'] at hsr hsw
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  rw [pre_eq, WholeCells2, EnvCells, hslot, ← h14, ← h15, grantE _ Dm hD]
  xrun hk
  xcallHe hstr with (⟨⟨x.p, x.L, s.regs.r14.toBitVec, w0, w1, x.e.sbase, x.e.sbuf⟩, x.e.cap⟩ : ConLecheX86.Prove.Pins.StrC16.Args) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC, ConLecheX86.Prove.Pins.StrC16.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [e1]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; exact al_frame hal hq
  case hdf => exact hdf
  case hargs => exact ⟨hdi, rfl, hLI, heok.2.2.1.1, heok.2.2.1.2.2, heok.2.2.1.2.1⟩
  case hacc =>
    exact ⟨hrL, a7, a5, a4, a6, RdOK.of_wr (hwacc.1.1.sub 2176 8 (by omega))⟩
  case hstk => exact stk_call hstk hq
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (id_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (by simp only [← sepConj_assoc] at hm'; exact end_any hm')))
  case hret =>
    intro s1 hres
    obtain ⟨n, str, hrd, hnL, hlf, hdx, hax, hby⟩ := hres
    simp only [afterCall] at hdx hax
    simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC, ConLecheX86.Prove.Pins.StrC16.cells]
    xrun hk
    xcallHe hanon with (⟨x.st, x.w.img, x.w.g⟩ : F2.Prove.F10.Mk0.Args) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [mk0C, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      try rw [e1]
      xent
    case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; exact al_frame hal hq
    case hdf => rfl
    case hargs => exact ⟨hstore.1.img, hstore.1.gen, hstore.1.pay⟩
    case hacc => exact ⟨hwacc.1, hwacc.2.1⟩
    case hstk => exact stk_call hstk hq
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (id_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
        hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (by simp only [← sepConj_assoc] at hm'; exact end_any hm')))
    case hret =>
      intro s2 _
      simp only [mk0C, GenMadePost2]
      refine wpS_open3 (fun st' img' g' hφ => ?_)
      obtain ⟨hi1, himg, hgen, hpay, hgr, hgb, hgl, hfr, -⟩ := hφ
      simp only [afterCall] at hi1 hfr
      obtain ⟨hsok, hsenv, hgrow, hwacc', -⟩ := made_lift_fixed (v := .n .anonymous) rfl hi1 (fun _ h => by cases h) trivial
        (fun _ => List.Mem.head _)
        hstore henv himg hgen hpay hgr hgb hgl hfr hwacc
      have hi : x.st.mkNAnon2 = some (x.anonH, x.st) := ConLecheX86.Link.InlineOK.mkNAnonF2 hstore.1.wf hstore.2
      have hi' : x.st.intern2 (.n .anonymous) = some (x.anonH, x.st) := hi
      rw [hi'] at hi1
      simp only [Option.some.injEq, Prod.mk.injEq] at hi1
      obtain ⟨hrx, rfl⟩ := hi1
      xrun hk
      xcut (.comp ⟨n, str, x.st, ⟨img', g', x.w.bv⟩, { x.e with slot := [x.p + 1#64, s1.regs.rax.toBitVec] },
        x.anonH, []⟩ 0)
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, h14, h15, rfl, hkept⟩,
          ⟨hLI, hrL, hrC, by show StackAt _ t.regs.rsp.toBitVec; rw [← hsp]; exact hstk, by rw [← hsp]; exact hal,
            hD⟩,
          ⟨hrd, hnL, hlf, hby, nameH_nil hi, hstore.2.anon, by rw [hrx]; exact BitVec.isLt _,
            (fun _ h => by cases h), hsok, hsenv, hgrow, by rw [← h14, ← h15]; exact hwacc',
            ⟨heok.1, rfl, heok.2.2.1, heok.2.2.2⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Store.Ext.refl _,
            F2.Compose.Bridge.FreshFrom.refl _ _, ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hgl,
            Pads.grow hstore.1.img hgr⟩,
          Nat.zero_le _, rfl⟩
        · rw [← hsp]
          apply BitVec.eq_of_toNat_eq; have := s.regs.rsp.toBitVec.isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show s.regs.rdi.toBitVec + 1#64 = _
          rw [hdi]
        · exact hax
        · first | rfl | (simp; done)
        · rw [hrx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · simp only [FMem, WholeCells2, EnvCells]
        rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← hdx]
        xnormt
        xsep hm
      · omega

/-! ## `pn_idname` -/

/-- `pn_idname`'s code meets `pnIdnameC` with the reservation `48 + max (max dS dI) (max dA dN)`: the four saved
registers, the slot, a callee's return cell, the largest callee's reservation. -/
theorem pn_idname_meets_code {k dS dI dA dN : Nat} (hk : XInfixAt code k)
    (hstr : ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets dI (Kraken.Labels.label! "st_intern_str"))
    (hanon : (mk0C (.n .anonymous)).Meets dA (Kraken.Labels.label! "st_mk_nanon"))
    (hnstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets dN (Kraken.Labels.label! "st_mk_nstr")) :
    pnIdnameC.Meets (48 + max (max dS dI) (max dA dN)) (Kraken.Labels.label! "pn_idname") := by
  intro x R ra t hcall hargs hacc hstk
  have hD := call_bound hcall
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hDm : max (max dS dI) (max dA dN) < 2 ^ 64 := by omega
  have hS := Contract.Meets.mono_room hstr (Nat.le_trans (Nat.le_max_left dS dI) (Nat.le_max_left _ _)) hDm
  have hI := Contract.Meets.mono_room hint (Nat.le_trans (Nat.le_max_right dS dI) (Nat.le_max_left _ _)) hDm
  have hA := Contract.Meets.mono_room hanon (Nat.le_trans (Nat.le_max_left dA dN) (Nat.le_max_right _ _)) hDm
  have hN := Contract.Meets.mono_room hnstr (Nat.le_trans (Nat.le_max_right dA dN) (Nat.le_max_right _ _)) hDm
  exact (cuts2 (max (max dS dI) (max dA dN)) x R ra t).runs_label
    (fun
      | .entry => r_entry hk hS hA hD x R ra t
      | .comp g j => r_comp hk _ x R ra t g j
      | .rest g c j => r_rest hk _ x R ra t g c j
      | .make g c j => r_make hk hI hN x R ra t g c j)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`pn_idname`, the pinned text.** The code the reader reads from the pinned text of `pn_idname`, placed
anywhere in any host program, meets `pnIdnameC` with the reservation `48 + max (max dS dI) (max dA dN)`, given the
contracts of `pn_str` (`pnStrC`), `st_intern_str` (`internStrC`), `st_mk_nanon` (`mk0C`) and `st_mk_nstr`
(`mkNStrC`): every call either returns (System V registers kept) with M6's string `rdStr` read in the same bytes,
`nameOfStr` of it a name and M1's `encodeN` of the name (M6's `nameH`) giving the handle in `rax`, or ends at a
give-up (`GiveUpAt`). -/
theorem pn_idname_meets {k dS dI dA dN : Nat}
    (hstr : ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets dI (Kraken.Labels.label! "st_intern_str"))
    (hanon : (mk0C (.n .anonymous)).Meets dA (Kraken.Labels.label! "st_mk_nanon"))
    (hnstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets dN (Kraken.Labels.label! "st_mk_nstr"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_idname k) :
    pnIdnameC.Meets (48 + max (max dS dI) (max dA dN)) (Kraken.Labels.label! "pn_idname") :=
  pn_idname_meets_code (code_eq_text2 ▸ hk) hstr hint hanon hnstr

end ConLecheX86.F2.Prove.PinsC16.Idname
