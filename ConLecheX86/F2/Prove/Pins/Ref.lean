import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.Prove.Pins.NatLemmas
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86Text.F2
import X86WP.Rules.Window
import Kraken.X64.Parser
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.F1 ConLecheX86.Prove.Pins ConLecheX86.Model.Pins
open_if_ns ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.Pins
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Pins.Ref
open_if_ns ConLecheX86.Prove

open ConLecheX86.Prove.F1.PsNat (psNatC NatRes)
open ConLecheX86.F2.Prove.F10.Mk0 (mk0C)
open ConLecheX86.Prove.Pins.Ref (getRef)

def b0 : Program := ⸨prog|
pn_ref:
  pushq %rbx
  movq %rdx, %r8
  movq %rsi, %r9
  cmpb $34, (%rdi)
  je pn_ref__word
  callq ps_nat
  cmpq %r9, %rax
  jae cl_exhausted
  movq 840(%r14), %rcx
  movq 32768(%rcx,%rax,8), %rax
  movq %rax, %rcx
  shrq $32, %rcx
  cmpq %r8, %rcx
  jne cl_exhausted
  movl %eax, %eax
  popq %rbx
  retq⸩

def b1 : Program := ⸨prog|
pn_ref__word:
  movq (%rdi), %rax
  movabsq $281474976710655, %rcx
  andq %rax, %rcx
  movabsq $37857711251746, %rdx
  cmpq %rdx, %rcx
  je pn_ref__anon
  movabsq $72057594037927935, %rcx
  andq %rax, %rcx
  movabsq $9692686327639074, %rdx
  cmpq %rdx, %rcx
  jne cl_exhausted
  cmpq $2, %r8
  jne cl_exhausted
  leaq 7(%rdi), %rbx
  callq st_mk_lzero
  movq %rbx, %rdx
  popq %rbx
  retq⸩

def b2 : Program := ⸨prog|
pn_ref__anon:
  cmpq $1, %r8
  jne cl_exhausted
  leaq 6(%rdi), %rbx
  callq st_mk_nanon
  movq %rbx, %rdx
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pn_ref := by rfl

/-! ## The bytes of a REF -/

theorem lit_anon : lit "\"anon\"" = [34, 97, 110, 111, 110, 34] := by unfold lit; decide +kernel
theorem lit_lzero : lit "\"lzero\"" = [34, 108, 122, 101, 114, 111, 34] := by unfold lit; decide +kernel

theorem strip_app (p r : List UInt8) : strip p (p ++ r) = some r := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [strip, ih]

theorem strip_none {p l : List UInt8} (hp : p.head? = some 34) (hl : l.head? ≠ some 34) : strip p l = none := by
  match p, l with
  | [], _ => simp at hp
  | a :: p, [] => rfl
  | a :: p, b :: l =>
    simp only [List.head?_cons, Option.some.injEq] at hp hl
    subst hp
    have : ((34 : UInt8) == b) = false := by
      cases h : ((34 : UInt8) == b) with
      | false => rfl
      | true => exact absurd (congrArg some (by simpa using h : (34 : UInt8) = b).symm) hl
    show (if (34 : UInt8) == b then strip p l else none) = none
    rw [this]; rfl

theorem byte0_eq {L : List (BitVec 8)} (h : 0 < L.length) : wordOfBytes .W8 (L.take 1) = L[0] := by
  apply BitVec.eq_of_toNat_eq
  have := wob8_at (L := L) (off := 0) h
  simpa using this

theorem line_head_ne {L : List (BitVec 8)} (h : 0 < L.length) (ha : L[0] ≠ 34#8) : (line L).head? ≠ some 34 := by
  match L, h, ha with
  | a :: L', _, ha =>
    simp only [line, bytesU, List.map_cons, List.takeWhile_cons]
    split
    · simp only [List.head?_cons, ne_eq, Option.some.injEq]
      intro he; apply ha
      have := congrArg UInt8.toBitVec he
      simpa using this
    · simp

theorem rdRef_nat {L : List (BitVec 8)} {n v : Nat} (h : 0 < L.length) (ha : L[0] ≠ 34#8)
    (hp : ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n)) :
    rdRef (line L) = some (.idx v, (line L).drop n) := by
  have hn := line_head_ne h ha
  unfold rdRef
  rw [strip_none (by rw [lit_anon]; rfl) hn, strip_none (by rw [lit_lzero]; rfl) hn, rdNat_of_parse hp]
  rfl

/-- The 8 bytes at the cursor as the loaded word. -/
theorem wob64_toNat (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) (rest : List (BitVec 8)) :
    (wordOfBytes .W64 ((a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest).take 8)).toNat =
      a0.toNat + 256 * (a1.toNat + 256 * (a2.toNat + 256 * (a3.toNat + 256 * (a4.toNat + 256 * (a5.toNat +
        256 * (a6.toNat + 256 * a7.toNat)))))) := by
  unfold wordOfBytes Int.ofBytes
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    Width.bits]
  rw [BitVec.toNat_ofInt]
  have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
  have := a4.isLt; have := a5.isLt; have := a6.isLt; have := a7.isLt
  simp only [UInt8.toNat_ofBitVec, Int.zero_mul, Int.zero_add]
  omega

theorem anon_bytes {a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8} {rest : List (BitVec 8)}
    (h : (281474976710655#64 &&& wordOfBytes .W64 ((a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest).take 8))
      = 37857711251746#64) :
    a0 = 34#8 ∧ a1 = 97#8 ∧ a2 = 110#8 ∧ a3 = 111#8 ∧ a4 = 110#8 ∧ a5 = 34#8 := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, wob64_toNat] at e
  have hm : (281474976710655#64).toNat = 2 ^ 48 - 1 := rfl
  rw [hm, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod] at e
  have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
  have := a4.isLt; have := a5.isLt; have := a6.isLt; have := a7.isLt
  simp only [BitVec.toNat_ofNat] at e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem lzero_bytes {a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8} {rest : List (BitVec 8)}
    (h : (72057594037927935#64 &&& wordOfBytes .W64 ((a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest).take 8))
      = 9692686327639074#64) :
    a0 = 34#8 ∧ a1 = 108#8 ∧ a2 = 122#8 ∧ a3 = 101#8 ∧ a4 = 114#8 ∧ a5 = 111#8 ∧ a6 = 34#8 := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, wob64_toNat] at e
  have hm : (72057594037927935#64).toNat = 2 ^ 56 - 1 := rfl
  rw [hm, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod] at e
  have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
  have := a4.isLt; have := a5.isLt; have := a6.isLt; have := a7.isLt
  simp only [BitVec.toNat_ofNat] at e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem line_anon (a6 a7 : BitVec 8) (rest : List (BitVec 8)) :
    line (34#8 :: 97#8 :: 110#8 :: 111#8 :: 110#8 :: 34#8 :: a6 :: a7 :: rest) =
      [34, 97, 110, 111, 110, 34] ++ line (a6 :: a7 :: rest) := rfl

theorem line_lzero (a7 : BitVec 8) (rest : List (BitVec 8)) :
    line (34#8 :: 108#8 :: 122#8 :: 101#8 :: 114#8 :: 111#8 :: 34#8 :: a7 :: rest) =
      [34, 108, 122, 101, 114, 111, 34] ++ line (a7 :: rest) := rfl

theorem rdRef_anon (a6 a7 : BitVec 8) (rest : List (BitVec 8)) :
    rdRef (line (34#8 :: 97#8 :: 110#8 :: 111#8 :: 110#8 :: 34#8 :: a6 :: a7 :: rest)) =
      some (.anon, (line (34#8 :: 97#8 :: 110#8 :: 111#8 :: 110#8 :: 34#8 :: a6 :: a7 :: rest)).drop 6) := by
  rw [line_anon]
  unfold rdRef
  rw [lit_anon, strip_app]
  rfl

theorem rdRef_lzero (a7 : BitVec 8) (rest : List (BitVec 8)) :
    rdRef (line (34#8 :: 108#8 :: 122#8 :: 101#8 :: 114#8 :: 111#8 :: 34#8 :: a7 :: rest)) =
      some (.lzero, (line (34#8 :: 108#8 :: 122#8 :: 101#8 :: 114#8 :: 111#8 :: 34#8 :: a7 :: rest)).drop 7) := by
  rw [line_lzero]
  unfold rdRef
  rw [lit_anon, lit_lzero, strip_app]
  rfl

theorem lzero_ref {L : List (BitVec 8)} (hL : 8 ≤ L.length)
    (h : (72057594037927935#64 &&& wordOfBytes .W64 (L.take 8)) = 9692686327639074#64) :
    rdRef (line L) = some (.lzero, (line L).drop 7) ∧ 0x0A#8 ∉ L.take 7 := by
  match L, hL, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, _, h =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := lzero_bytes h
    refine ⟨rdRef_lzero a7 rest, ?_⟩
    show 0x0A#8 ∉ [34#8, 108#8, 122#8, 101#8, 114#8, 111#8, 34#8]
    decide

theorem anon_ref {L : List (BitVec 8)} (hL : 8 ≤ L.length)
    (h : (281474976710655#64 &&& wordOfBytes .W64 (L.take 8)) = 37857711251746#64) :
    rdRef (line L) = some (.anon, (line L).drop 6) ∧ 0x0A#8 ∉ L.take 6 := by
  match L, hL, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, _, h =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := anon_bytes h
    refine ⟨rdRef_anon a6 a7 rest, ?_⟩
    show 0x0A#8 ∉ [34#8, 97#8, 110#8, 111#8, 110#8, 34#8]
    decide

/-! ## The entry slots -/

theorem sortOf_le (v : HVal) : sortOf v ≤ 3 := by cases v <;> simp [sortOf]

theorem pack_shr {h so : Nat} (hh : h < 2 ^ 32) (hs : so ≤ 3) : pack h so >>> 32 = BitVec.ofNat 64 so := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem pack_low {h so : Nat} (hh : h < 2 ^ 32) (_hs : so ≤ 3) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (pack h so)) = BitVec.ofNat 64 h := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem getRef_idx (anonH lzH : Handle) {tab : Array HVal} {v : Nat} (hv : v < tab.size) :
    getRef anonH lzH tab (sortOf tab[v]) (.idx v) = some (hdlOf tab[v]) := by
  have e : tab[v]? = some tab[v] := Array.getElem?_eq_getElem hv
  generalize tab[v] = y at e ⊢
  cases y <;> simp [getRef, sortOf, hdlOf, getNH, getLH, getEH, e]

variable [XHost]

/-! ## The stack -/

omit [XHost] in
/-- A reservation a caller can hand over fits the address space: the `d` bytes below the return cell do not
reach it. -/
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
/-- The `D` bytes below `r`: the top word (a call's return slot), the callee's `d` bytes, the rest. -/
theorem grant_split (r : BitVec 64) {D d : Nat} (hd : d + 8 ≤ D) (hD : D < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 D) D =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - BitVec.ofNat 64 d) d ∗
        memRegion (r - BitVec.ofNat 64 D) (D - 8 - d)) := by
  rw [memRegion_split_top (n := 8) (by omega) hD]
  have e : r - BitVec.ofNat 64 D = (r - 8#64) - BitVec.ofNat 64 (D - 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, memRegion_split_top (r := r - 8#64) (n := d) (by omega) (by omega)]

/-- The stack of a callee entered from a frame `16` bytes below the entry `r` of a function with the
reservation `D ≥ d + 16`. -/
theorem stk_callee {r : BitVec 64} {D d : Nat} (hsr : RdOK (r - BitVec.ofNat 64 D) (D + 8))
    (hsw : WrOK (r - BitVec.ofNat 64 D) (D + 8)) (hd : d + 16 ≤ D) (hD : D < 2 ^ 64) :
    StackAt d (r - 8#64 - 8#64) := by
  have e : ((r - 8#64 - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 D)).toNat = D - 16 - d := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨hsr.within (by rw [e]; omega), hsw.within (by rw [e]; omega)⟩

omit [XHost] in
/-- The `D` bytes below `r` as a call 16 bytes down leaves them: the pushed word, the return slot, the callee's
`d` bytes, the rest. -/
theorem grant_frame (r : BitVec 64) {D d : Nat} (hd : d + 16 ≤ D) (hD : D < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 D) D =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 16#64 - BitVec.ofNat 64 d) d ∗
        memRegion (r - 8#64 - BitVec.ofNat 64 (D - 8)) (D - 8 - 8 - d))) := by
  rw [memRegion_split_top (n := 8) (by omega) hD]
  have e : r - BitVec.ofNat 64 D = (r - 8#64) - BitVec.ofNat 64 (D - 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, memRegion_split_top (r := r - 8#64) (n := 8) (by omega) (by omega)]
  have e2 : (r - 8#64) - BitVec.ofNat 64 (D - 8) = ((r - 8#64) - 8#64) - BitVec.ofNat 64 (D - 8 - 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e2, memRegion_split_top (r := r - 8#64 - 8#64) (n := d) (by omega) (by omega), ← e2]
  have e3 : r - 8#64 - 8#64 = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e3]

/-! ## The ends -/

omit [XHost] in
/-- At an end: the memory handed over is any heap beside the caller's frame. -/
theorem end_any {m : DataMem} {A R : SepProp} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- An end at a give-up: the contract's end, the caller's frame unchanged. -/
theorem ref_end {D : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) : pnRefC.Outcome D x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

/-- A return of `pn_ref`: what the contract's outcome asks, from the result, the new image and the memory as the
epilogue leaves it (the callee's `d` bytes 16 below the entry). -/
theorem ref_ret {D d : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (w' : WholeImg2)
    (hd : d + 16 ≤ D) (hD : D < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : pnRefC.res x t.noMem st.noMem)
    (hok : StoreOK x.st w' x.anonH x.lzH ∧ WGrow2 x.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      WGeo x.w w')
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 d) d ∗
      memRegion (t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (D - 8)) (D - 8 - 8 - d) ∗
      (cells x t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗ R)) :
    pnRefC.Outcome D x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  rw [grant_frame _ hd hD]
  simp only [sepConj_assoc]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left ?_)))))) hm
  exact Entails.sepExists_right w' (SepProp.pure_intro hok)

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

/-- `sat_open3` under a WP judgement. -/
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-- After the maker of an inline node (`anon`, `lzero`): it returned the inline handle, the store is unchanged,
the images grew, the bvar table is kept. -/
theorem mk_inline {x : Args} {v : Node} {h rax : Nat} {B S : BitVec 64} {st' : Store} {img' : StoreImg2}
    {g' : GenImg} (hi : x.st.intern2 v = some (h, x.st)) (hstore : StoreOK x.st x.w x.anonH x.lzH)
    (hwacc : WholeAcc2 B S x.w) (h1 : x.st.intern2 v = some (rax, st')) (h2 : StoreImgOK2 st' img')
    (h3 : GenOKx st' g') (h4 : PayloadOK2 st' img'.us) (h5 : Grow2 x.w.img img') (h6 : g'.base = x.w.g.base)
    (h7 : g'.lg = x.w.g.lg) :
    rax = h ∧ StoreOK x.st ⟨img', g', x.w.bv⟩ x.anonH x.lzH ∧ WGrow2 x.w ⟨img', g', x.w.bv⟩ ∧
      WholeAcc2 B S ⟨img', g', x.w.bv⟩ := by
  rw [hi] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  refine ⟨rfl, ⟨⟨h2, h3, h4, hstore.1.bv⟩, hstore.2⟩, h5, StoreAcc2.of_grow hwacc.1 h5, ?_, hwacc.2.2⟩
  show WrOK g'.base (8 * 2 ^ g'.lg)
  rw [h6, h7]
  exact hwacc.2.1

inductive Cut | entry

def cuts (D : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pn_ref"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pnRefC.args x s ∧ pnRefC.acc x s ∧ StackOK D s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗ (pnRefC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k dN dA dZ : Nat} (hk : XInfixAt code k)
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hanon : (mk0C (.n .anonymous)).Meets dA (Kraken.Labels.label! "st_mk_nanon"))
    (hlz : (mk0C (.l .zero)).Meets dZ (Kraken.Labels.label! "st_mk_lzero"))
    (hD : 16 + max dN (max dA dZ) < 2 ^ 64)
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (16 + max dN (max dA dZ)) x R ra t).Region
      (pnRefC.Outcome (16 + max dN (max dA dZ)) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hdx, hline, hstore, hscr, htmp, hsz, hW⟩,
    ⟨hrL, hr840, hrT, hwacc⟩, hsr, hsw⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hrL' : RdOK s.regs.rdi.toBitVec x.L.length := hdi ▸ hrL
  obtain ⟨⟨e, he, he8⟩, hL64⟩ := hline
  have hL8 : 8 ≤ x.L.length := by omega
  refine wpS_conseq (M' := Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (16 + max dN (max dA dZ))) (16 + max dN (max dA dZ)) ∗
      ((s.regs.rdi.toBitVec ↦ᵣ x.L) ∗ ((s.regs.r14.toBitVec + 840#64) ↦₆₄ x.W) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (x.W + 16384#64) x.m.ll) ∗ ((x.W + 32768#64) ↦₆₄* x.m.tmp) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.w.img ∗ GenCells s.regs.r14.toBitVec x.w.g ∗
        BvarCells s.regs.r14.toBitVec x.w.bv ∗ R))) (fun m hm => ?_) ?_
  · simp only [pnRefC, cells, ScratchCells, WholeCells2, MachineData.noMem, h14, h15, hdi] at hm ⊢
    xsep hm
  have hDb := hD
  have hmN : dN ≤ max dN (max dA dZ) := Nat.le_max_left _ _
  have hmA : dA ≤ max dN (max dA dZ) := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hmZ : dZ ≤ max dN (max dA dZ) := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  xrun hk
  all_goals try (xend; exact ref_end (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by
    simp only [← sepConj_assoc] at hm; exact end_any hm))
  ·
    rw [grant_split (s.regs.rsp.toBitVec - 8#64) (d := dN) (by omega) (by omega)]
    xcallHe hnat with (⟨s.regs.rdi.toBitVec, x.L⟩ : LineArgs) (frame := F1)
    case hd => omega
    case hmem =>
      simp only [psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs => exact ⟨rfl, ⟨e, he, he8⟩, hL64⟩
    case hacc => exact hrL'
    case hstk => exact stk_callee hsr hsw (by omega) hD
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ref_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
        (by obtain ⟨k1, k2, k3, k4⟩ := hends.2.2.2.2; exact ⟨k1.trans hkept.1, k2.trans hkept.2.1,
          k3.trans hkept.2.2.1, k4.trans hkept.2.2.2⟩)
        (by simp only [← sepConj_assoc] at hm'; exact end_any hm')))
    case hret =>
      intro s' hres
      obtain ⟨⟨n, v, hrdx, hrax, hv19, hnL, hlf, hparse⟩, hsi', hdi', h8', h9', h10', h11'⟩ := hres
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hrdx hrax hsi' hdi' h8' h9'
      have ha0 : x.L[0] ≠ 34#8 := by
        intro h0
        have hb : (wordOfBytes Width.W8 (List.take 1 x.L) == 34#8) = false := by assumption
        rw [byte0_eq (by omega), h0] at hb
        exact absurd hb (by decide)
      have hraxN : s'.regs.rax.toBitVec.toNat = v := by
        rw [hrax, BitVec.toNat_ofNat]; omega
      have hti : x.tab.size ≤ 131072 := htmp.1
      have htl : x.m.tmp.length = 131072 := hscr.2
      refine wpS_conseq (M' := Satisfies (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dN) dN ∗ (s.regs.rdi.toBitVec ↦ᵣ x.L) ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
          memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (16 + max dN (max dA dZ) - 8))
            (16 + max dN (max dA dZ) - 8 - 8 - dN) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          ((s.regs.r14.toBitVec + 840#64) ↦₆₄ x.W) ∗ (ConLecheX86.Prove.Store.pointsToWords32 (x.W + 16384#64) x.m.ll) ∗
          ((x.W + 32768#64) ↦₆₄* x.m.tmp) ∗ StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.w.img ∗
          GenCells s.regs.r14.toBitVec x.w.g ∗ BvarCells s.regs.r14.toBitVec x.w.bv ∗ R)) (fun m hm => ?_) ?_
      · simp only [psNatC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
        have e16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
        rw [e16] at hm
        xsep hm
      xrun hk
      · xend
        exact ref_end (Or.inr (Or.inr rfl)) h14 h15 rfl hkept
          (by simp only [← sepConj_assoc] at hm; exact end_any hm)
      · have hlt : s'.regs.rax.toBitVec.ult s'.regs.r9.toBitVec = true := by assumption
        have hvi : v < x.i := by
          have := hlt
          simp only [BitVec.ult, decide_eq_true_eq] at this
          rw [hraxN, h9', hsi] at this
          exact this
        have hvt : v < x.tab.size := by omega
        have hea : x.W + s'.regs.rax.toBitVec * 8#64 + 32768#64 = (x.W + 32768#64) + BitVec.ofNat 64 (8 * v) := by
          rw [hrax]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
          omega
        have hrd : X86WP.MemRd (Satisfies (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
            memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dN) dN ∗ (s.regs.rdi.toBitVec ↦ᵣ x.L) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (16 + max dN (max dA dZ) - 8))
              (16 + max dN (max dA dZ) - 8 - 8 - dN) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
            ((s.regs.r14.toBitVec + 840#64) ↦₆₄ x.W) ∗ (ConLecheX86.Prove.Store.pointsToWords32 (x.W + 16384#64) x.m.ll) ∗
            ((x.W + 32768#64) ↦₆₄* x.m.tmp) ∗ StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.w.img ∗
            GenCells s.regs.r14.toBitVec x.w.g ∗ BvarCells s.regs.r14.toBitVec x.w.bv ∗ R))
            (x.W + s'.regs.rax.toBitVec * 8#64 + 32768#64) .W64 (x.m.tmp.getD v 0#64) :=
          rd_word (by xent) v (by omega) hea
        have hsl : x.m.tmp.getD v 0#64 = slotOf x.tab[v] := (htmp.2 v hvt).1
        have hh32 := (htmp.2 v hvt).2
        have hso := sortOf_le x.tab[v]
        have hrT' : RdOK (x.W + s'.regs.rax.toBitVec * 8#64 + 32768#64) 8 := by
          rw [hea]; exact hrT.sub (8 * v) 8 (by omega)
        xrun hk
        · xend
          exact ref_end (Or.inr (Or.inr rfl)) h14 h15 rfl hkept
            (by simp only [← sepConj_assoc] at hm; exact end_any hm)
        · have hsrt : x.m.tmp.getD v 0#64 >>> 32 = s'.regs.r8.toBitVec := by assumption
          rw [hsl, slotOf, pack_shr hh32 hso, h8'] at hsrt
          have hsrt' : sortOf x.tab[v] = x.srt := by
            rw [← hdx, ← hsrt, BitVec.toNat_ofNat]; omega
          xend
          refine ref_ret (d := dN) x.w (by omega) hDb (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl
            hsaved hkept ⟨n, .idx v, hdlOf x.tab[v], ?_, hnL, hlf, ?_, ?_, ?_⟩
            ⟨hstore, WGrow2.refl _, by rw [← h14, ← h15]; exact hwacc, ConLecheX86.F2.Prove.Pins.WGeo.refl _⟩ ?_
          · exact rdRef_nat (by omega) ha0 hparse
          · rw [← hsrt']; exact getRef_idx _ _ hvt
          · show BitVec.setWidth 64 (BitVec.setWidth 32 (x.m.tmp.getD v 0#64)) = _
            rw [hsl, slotOf, pack_low hh32 hso]
          · show s'.regs.rdx.toBitVec = _
            rw [hrdx, hdi]
          · rw [← hsp, ← h14, ← h15, hdi] at *
            simp only [cells, ScratchCells, WholeCells2]
            xsep hm
  ·
    have hq : wordOfBytes Width.W8 (List.take 1 x.L) = 34#8 := by assumption
    have hz : 72057594037927935#64 &&& wordOfBytes Width.W64 (List.take 8 x.L) = 9692686327639074#64 := by
      assumption
    have h2 : s.regs.rdx.toBitVec = 2#64 := by assumption
    have hsrt : x.srt = 2 := by rw [← hdx, h2]; rfl
    obtain ⟨hzr, hzlf⟩ := lzero_ref hL8 hz
    have hi : x.st.intern2 (.l .zero) = some (x.lzH, x.st) := ConLecheX86.Link.InlineOK.mkLZeroF2 hstore.1.wf hstore.2
    rw [grant_split (s.regs.rsp.toBitVec - 8#64) (d := dZ) (by omega) (by omega)]
    xcallHe hlz with (⟨x.st, x.w.img, x.w.g⟩ : F2.Prove.F10.Mk0.Args) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [mk0C, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs => exact ⟨hstore.1.img, hstore.1.gen, hstore.1.pay⟩
    case hacc => exact ⟨hwacc.1, hwacc.2.1⟩
    case hstk => exact stk_callee hsr hsw (by omega) hD
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ref_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
        hends.1.2.2.2.1
        (by obtain ⟨k1, k2, k3, k4⟩ := hends.1.2.2.2.2; exact ⟨k1.trans hkept.1, k2.trans hkept.2.1,
          k3.trans hkept.2.2.1, k4.trans hkept.2.2.2⟩)
        (by simp only [← sepConj_assoc] at hm'; exact end_any hm')))
    case hret =>
      intro s' _
      simp only [mk0C, GenMadePost2]
      refine wpS_open3 (fun st' img' g' hφ => ?_)
      obtain ⟨h1, h2', h3, h4, h5, h6, h7, -⟩ := hφ
      obtain ⟨hrx, hok', hgr', hacc'⟩ := mk_inline hi hstore hwacc h1 h2' h3 h4 h5 h6 h7
      xrun hk
      xend
      have hrx' : s'.regs.rax.toBitVec.toNat = x.lzH := hrx
      refine ref_ret (d := dZ) ⟨img', g', x.w.bv⟩ (by omega) hDb
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
        ⟨7, .lzero, x.lzH, hzr, by omega, hzlf, ?_, ?_, ?_⟩ ⟨hok', hgr', by rw [← h14, ← h15]; exact hacc', ConLecheX86.F2.Prove.Pins.WGeo.gen h6 h7⟩ ?_
      · simp [getRef, getLH, hsrt]
      · show s'.regs.rax.toBitVec = _
        rw [← hrx', BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show s.regs.rdi.toBitVec + 7#64 = _
        rw [hdi]
      · rw [← hsp, ← h14, ← h15, hdi] at *
        simp only [cells, ScratchCells, WholeCells2]
        xsep hm
  ·
    have hq : wordOfBytes Width.W8 (List.take 1 x.L) = 34#8 := by assumption
    have hz : 281474976710655#64 &&& wordOfBytes Width.W64 (List.take 8 x.L) = 37857711251746#64 := by
      assumption
    have h1' : s.regs.rdx.toBitVec = 1#64 := by assumption
    have hsrt : x.srt = 1 := by rw [← hdx, h1']; rfl
    obtain ⟨hzr, hzlf⟩ := anon_ref hL8 hz
    have hi : x.st.intern2 (.n .anonymous) = some (x.anonH, x.st) :=
      ConLecheX86.Link.InlineOK.mkNAnonF2 hstore.1.wf hstore.2
    rw [grant_split (s.regs.rsp.toBitVec - 8#64) (d := dA) (by omega) (by omega)]
    xcallHe hanon with (⟨x.st, x.w.img, x.w.g⟩ : F2.Prove.F10.Mk0.Args) (frame := F3)
    case hd => omega
    case hmem =>
      simp only [mk0C, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs => exact ⟨hstore.1.img, hstore.1.gen, hstore.1.pay⟩
    case hacc => exact ⟨hwacc.1, hwacc.2.1⟩
    case hstk => exact stk_callee hsr hsw (by omega) hD
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ref_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
        hends.1.2.2.2.1
        (by obtain ⟨k1, k2, k3, k4⟩ := hends.1.2.2.2.2; exact ⟨k1.trans hkept.1, k2.trans hkept.2.1,
          k3.trans hkept.2.2.1, k4.trans hkept.2.2.2⟩)
        (by simp only [← sepConj_assoc] at hm'; exact end_any hm')))
    case hret =>
      intro s' _
      simp only [mk0C, GenMadePost2]
      refine wpS_open3 (fun st' img' g' hφ => ?_)
      obtain ⟨h1, h2', h3, h4, h5, h6, h7, -⟩ := hφ
      obtain ⟨hrx, hok', hgr', hacc'⟩ := mk_inline hi hstore hwacc h1 h2' h3 h4 h5 h6 h7
      xrun hk
      xend
      have hrx' : s'.regs.rax.toBitVec.toNat = x.anonH := hrx
      refine ref_ret (d := dA) ⟨img', g', x.w.bv⟩ (by omega) hDb
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
        ⟨6, .anon, x.anonH, hzr, by omega, hzlf, ?_, ?_, ?_⟩ ⟨hok', hgr', by rw [← h14, ← h15]; exact hacc', ConLecheX86.F2.Prove.Pins.WGeo.gen h6 h7⟩ ?_
      · simp [getRef, getNH, hsrt]
      · show s'.regs.rax.toBitVec = _
        rw [← hrx', BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show s.regs.rdi.toBitVec + 6#64 = _
        rw [hdi]
      · rw [← hsp, ← h14, ← h15, hdi] at *
        simp only [cells, ScratchCells, WholeCells2]
        xsep hm

/-- **`pn_ref` meets its contract** on every host that holds its code, at every placement `k`, given the contracts
of its three callees with any reservations. -/
theorem pn_ref_meets_code {k dN dA dZ : Nat} (hk : XInfixAt code k)
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hanon : (mk0C (.n .anonymous)).Meets dA (Kraken.Labels.label! "st_mk_nanon"))
    (hlz : (mk0C (.l .zero)).Meets dZ (Kraken.Labels.label! "st_mk_lzero")) :
    pnRefC.Meets (16 + max dN (max dA dZ)) (Kraken.Labels.label! "pn_ref") := by
  intro x R ra t hcall hargs hacc hstk
  have hD := call_bound hcall
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts (16 + max dN (max dA dZ)) x R ra t).runs_label
    (fun | .entry => r_entry hk hnat hanon hlz hD x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`pn_ref`, the pinned text.** The code the reader reads from the pinned text of `pn_ref`, placed anywhere in any host program, meets `pnRefC` with the reservation
`16 + max dN (max dA dZ)` (the saved `rbx`, a call's return slot, the largest callee's reservation), given the
contracts of `ps_nat` (`psNatC`), `st_mk_nanon` and `st_mk_lzero` (`mk0C`): every call either returns (System V
registers kept, the store unchanged, its images grown) with M6's reference `rdRef` read in the same bytes and
M6's lookup at the slot's sort giving the handle in `rax`, or ends at a give-up (`GiveUpAt`). -/
theorem pn_ref_meets {k dN dA dZ : Nat}
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hanon : (mk0C (.n .anonymous)).Meets dA (Kraken.Labels.label! "st_mk_nanon"))
    (hlz : (mk0C (.l .zero)).Meets dZ (Kraken.Labels.label! "st_mk_lzero"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_ref k) :
    pnRefC.Meets (16 + max dN (max dA dZ)) (Kraken.Labels.label! "pn_ref") :=
  pn_ref_meets_code (code_eq_text ▸ hk) hnat hanon hlz

end ConLecheX86.F2.Prove.Pins.Ref
