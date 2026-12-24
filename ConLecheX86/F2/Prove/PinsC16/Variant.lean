import ConLecheX86.F2.Prove.PinsC16.Spec
import X86WP.Heap.LendContract
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Pins.Variant
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.PinsC16.Variant
import ConLecheX86.F2.Prove.View.WholeNoRO

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Variant
open_if_ns ConLecheX86.Prove.PinsC16.Variant
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding DeclLive DumpArgs DumpG DumpKeep DumpOK EntArgs Env EnvCells PinTabs PinTabsAcc StoreEnvOK TabDec VarArgs
open_if_ns ConLecheX86.F2.Prove.Pins

open_if_ns ConLecheX86.F2.Prove.PinsC16

/-! ## The code: the copy takes four words a turn -/

def b1 : Program := ⸨prog|
pn_variant__new:
  jne pn_variant__none
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %r13
  movq 856(%r14), %rbx
  movq 1424(%r14), %rcx
  subq %rbx, %rcx
  jb pn_variant__end
  cmpq $8, %rcx
  jb pn_variant__end
  subq $8, %rcx
  movq 1416(%r14), %rsi
  movq (%rsi,%rbx), %rbp
  cmpq %rcx, %rbp
  ja pn_variant__end
  cmpq $8, %r13
  jae cl_exhausted
  cmpq $4194288, %rbp
  ja cl_exhausted
  leaq 8(%rsi,%rbx), %rsi
  movq 840(%r14), %rdi
  addq $2097152, %rdi
  movq %rbp, %rcx
  andq $-32, %rcx
  xorl %edx, %edx
  testq %rcx, %rcx
  je pn_variant__tail⸩

def b2 : Program := ⸨prog|
pn_variant__q:
  movq (%rsi,%rdx), %r8
  movq 8(%rsi,%rdx), %r9
  movq %r8, (%rdi,%rdx)
  movq %r9, 8(%rdi,%rdx)
  movq 16(%rsi,%rdx), %r8
  movq 24(%rsi,%rdx), %r9
  movq %r8, 16(%rdi,%rdx)
  movq %r9, 24(%rdi,%rdx)
  addq $32, %rdx
  cmpq %rcx, %rdx
  jne pn_variant__q⸩

def b3 : Program := ⸨prog|
pn_variant__tail:
  cmpq %rbp, %rdx
  je pn_variant__copied⸩

def code : Program := ConLecheX86.Prove.PinsC16.Variant.b0 ++ b1 ++ b2 ++ b3 ++ ConLecheX86.Prove.PinsC16.Variant.b4 ++ ConLecheX86.Prove.PinsC16.Variant.b5 ++ ConLecheX86.Prove.PinsC16.Variant.b6 ++ ConLecheX86.Prove.PinsC16.Variant.b7

/-! ## The ghost values of the parse path -/

/-- The slice length at the cursor: the 8-byte little-endian word at `next`. -/
def Lx (x : VarArgs) : Nat := u64le x.ps.buf x.ps.next

/-- The slice's bytes. -/
def Dx (x : VarArgs) : List (BitVec 8) := ((bitsOf x.ps.buf).drop (x.ps.next + 8)).take (Lx x)

def Buf (x : VarArgs) (j : Nat) : List (BitVec 8) := (Dx x).take j ++ x.pb.drop j

/-! ## Values -/

/-! ## The model's answers -/

theorem var_lt {a l : Handle} {k : Nat} {st : Store} {ps : PinSt} (h : k < ps.parsed.size) :
    pnVariantF2 a l k st ps = .ok (some ps.parsed[k], st, ps) := by
  unfold pnVariantF2; rw [dite_eq_left h]

theorem var_gt {a l : Handle} {k : Nat} {st : Store} {ps : PinSt} (h : ps.parsed.size < k) :
    pnVariantF2 a l k st ps = .ok (none, st, ps) := by
  unfold pnVariantF2; rw [dite_eq_right (by omega), ite_eq_right (by omega)]

theorem var_none {a l : Handle} {k : Nat} {st : Store} {ps : PinSt} (h : k = ps.parsed.size)
    (hs : sliceAt ps.buf ps.next = none) : pnVariantF2 a l k st ps = .ok (none, st, ps) := by
  unfold pnVariantF2; rw [dite_eq_right (by omega), ite_eq_left h, hs]

theorem var_some {a l : Handle} {k L : Nat} {st st' : Store} {ps : PinSt} {d : PDump} {q : PinSetH}
    (h : k = ps.parsed.size) (hs : sliceAt ps.buf ps.next = some L) (h8 : ps.parsed.size < 8)
    (hd : scanDump ps.buf (ps.next + 8) L = some d) (hq : setHMkF2 a l d st = some (q, st')) :
    pnVariantF2 a l k st ps = .ok (some q, st', ⟨ps.buf, ps.next + 8 + L, ps.parsed.push q⟩) := by
  unfold pnVariantF2; rw [dite_eq_right (by omega), ite_eq_left h, hs]
  have h8' : ¬ (8 ≤ ps.parsed.size) := by omega
  simp only [maxVariants, h8', ite_false, hd, hq]

/-! ## PNBUF during the copy -/

theorem dx_length (x : VarArgs) (h : x.ps.next + 8 + Lx x ≤ x.ps.buf.size) : (Dx x).length = Lx x := by
  simp only [Dx, List.length_take, List.length_drop, bitsOf_length]; omega

theorem buf_length (x : VarArgs) (j : Nat) (hj : j ≤ Lx x) (h : x.ps.next + 8 + Lx x ≤ x.ps.buf.size)
    (hp : j ≤ x.pb.length) : (Buf x j).length = x.pb.length := by
  simp only [Buf, List.length_append, List.length_take, List.length_drop, dx_length x h]; omega

theorem dx_window (x : VarArgs) (j n : Nat) (hj : j + n ≤ Lx x) :
    ((bitsOf x.ps.buf).drop (x.ps.next + 8 + j)).take n = ((Dx x).drop j).take n := by
  simp only [Dx, List.drop_take, List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega)]

theorem buf_step (x : VarArgs) (j n : Nat) (hj : j + n ≤ Lx x) (h : x.ps.next + 8 + Lx x ≤ x.ps.buf.size) :
    replaceWindow (Buf x j) j n (((bitsOf x.ps.buf).drop (x.ps.next + 8 + j)).take n) = Buf x (j + n) := by
  have hD := dx_length x h
  have htj : ((Dx x).take j).length = j := by rw [List.length_take]; omega
  rw [dx_window x j n hj]
  simp only [replaceWindow, Buf]
  have hdn : ((Dx x).take j).drop (j + n) = [] := List.drop_eq_nil_of_le (by rw [htj]; omega)
  rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self,
    List.drop_append, htj, hdn, List.nil_append, List.drop_drop, show j + n - j = n by omega, List.take_add,
    List.append_assoc]

theorem buf_w (x : VarArgs) (i : Nat) (hi : i + 8 ≤ Lx x) (h : x.ps.next + 8 + Lx x ≤ x.ps.buf.size) :
    replaceWindow (Buf x i) i 8 (bytesW .W64 (wordOfBytes .W64
      (((bitsOf x.ps.buf).drop (x.ps.next + 8 + i)).take 8))) = Buf x (i + 8) := by
  rw [ConLecheX86.Prove.PinsC16.Variant.bytesW_wob64 _ (by rw [List.length_take, List.length_drop, bitsOf_length]; omega), buf_step x _ _ hi h]

theorem buf_w4 (x : VarArgs) (i : Nat) (hi : i + 32 ≤ Lx x) (h : x.ps.next + 8 + Lx x ≤ x.ps.buf.size) :
    replaceWindow (replaceWindow (replaceWindow (replaceWindow (Buf x i)
      i 8 (bytesW .W64 (wordOfBytes .W64 (((bitsOf x.ps.buf).drop (x.ps.next + 8 + i)).take 8))))
      (i + 8) 8 (bytesW .W64 (wordOfBytes .W64 (((bitsOf x.ps.buf).drop (x.ps.next + 8 + (i + 8))).take 8))))
      (i + 16) 8 (bytesW .W64 (wordOfBytes .W64 (((bitsOf x.ps.buf).drop (x.ps.next + 8 + (i + 16))).take 8))))
      (i + 24) 8 (bytesW .W64 (wordOfBytes .W64 (((bitsOf x.ps.buf).drop (x.ps.next + 8 + (i + 24))).take 8))) = Buf x (i + 32) := by
  rw [buf_w x i (by omega) h, buf_w x (i + 8) (by omega) h, show i + 8 + 8 = i + 16 by omega, buf_w x (i + 16) (by omega) h,
    show i + 16 + 8 = i + 24 by omega, buf_w x (i + 24) (by omega) h]

/-- The words' part of the list: its length less the last five bits. -/
theorem and32 {L : Nat} (hL : L < 2 ^ 64) : BitVec.ofNat 64 L &&& 18446744073709551584#64 = BitVec.ofNat 64 (32 * (L / 32)) := by
  have e : (18446744073709551584#64 : BitVec 64) = ~~~(31#64) := by decide
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : (31#64 : BitVec 64).getLsbD j = decide (j < 5) := by
    have : ∀ j : Fin 64, (31#64 : BitVec 64).getLsbD j.1 = decide (j.1 < 5) := by decide
    exact this ⟨j, hj⟩
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, h1, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  have h2 : (32 * (L / 32)).testBit j = (decide (5 ≤ j) && L.testBit j) := by
    rw [show 32 * (L / 32) = 2 ^ 5 * (L / 2 ^ 5) by rfl, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
    by_cases h : 5 ≤ j
    · rw [show j - 5 + 5 = j by omega]
    · simp [h]
  rw [h2]
  by_cases h : j < 5
  · simp [h, hj, show ¬ 5 ≤ j by omega]
  · simp [h, hj, show 5 ≤ j by omega]

theorem words_toNat {L : Nat} (hL : L < 2 ^ 64) : (BitVec.ofNat 64 (32 * (L / 32))).toNat = 32 * (L / 32) := by
  rw [BitVec.toNat_ofNat]; omega

theorem buf_b (x : VarArgs) (i : Nat) (hi : i + 1 ≤ Lx x) (h : x.ps.next + 8 + Lx x ≤ x.ps.buf.size) :
    replaceWindow (Buf x i) i 1 (bytesW .W8 (wordOfBytes .W8
      (((bitsOf x.ps.buf).drop (x.ps.next + 8 + i)).take 1))) = Buf x (i + 1) := by
  rw [ConLecheX86.Prove.PinsC16.Variant.bytesW_wob8 _ _ (by rw [bitsOf_length]; omega), buf_step x _ _ hi h]

/-! ## Records and the dump's bytes -/

variable [XHost]

/-- The data memory, PNBUF holding `pbuf`. -/
def Data (x : VarArgs) (S B : BitVec 64) (pbuf : List (BitVec 8)) : SepProp :=
  PinWords S x.p x.ps ∗ (x.p ↦ᵣ bitsOf x.ps.buf) ∗ (x.W ↦₆₄* x.recs) ∗
    ((x.W + 2097152#64) ↦ₛ pbuf) ∗ WholeCells2 B S x.w ∗ DumpCellsV S x.W x.g

theorem pre_eq (x : VarArgs) (t : MachineData) :
    pnVariantC.pre x t = Data x t.regs.r14.toBitVec t.regs.r15.toBitVec x.pb := rfl

/-- The facts of the parse path: `k = N < 8`, the slice fits and is not too long. -/
def PathOK (x : VarArgs) : Prop :=
  x.k = x.ps.parsed.size ∧ x.k < 8 ∧ x.ps.next + 8 + Lx x ≤ x.ps.buf.size ∧ Lx x ≤ 4194288

/-- The registers of the copy. -/
def CopyRegs (x : VarArgs) (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = BitVec.ofNat 64 x.ps.next ∧ s.regs.rbp.toBitVec = BitVec.ofNat 64 (Lx x) ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 x.k ∧ s.regs.rsi.toBitVec = x.p + BitVec.ofNat 64 x.ps.next + 8#64 ∧
    s.regs.rdi.toBitVec = x.W + 2097152#64 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (32 * (Lx x / 32))

/-- The arguments' facts besides `rdi`. -/
def ArgOK (x : VarArgs) : Prop :=
  StoreOK x.st x.w x.anonH x.lzH ∧ PinOK x.p x.ps x.recs ∧ x.pb.length = 4194304 ∧
    x.W.toNat + 8388608 < 2 ^ 64 ∧ DumpOK x.g ∧ StoreEnvOK x.st x.w (envOf x.W x.g)

/-- The cells of the post at the new ghost values. -/
def PostCells (x : VarArgs) (S B : BitVec 64) (ps' : PinSt) (recs' : List (BitVec 64)) (pb' : List (BitVec 8))
    (w' : WholeImg2) (g' : DumpG) : SepProp :=
  PinWords S x.p ps' ∗ (x.p ↦ᵣ bitsOf ps'.buf) ∗ (x.W ↦₆₄* recs') ∗ ((x.W + 2097152#64) ↦ₛ pb') ∗
    WholeCells2 B S w' ∗ DumpCellsV S x.W g'

/-- The facts of the post at the new ghost values. -/
def PostOK (x : VarArgs) (t : MachineData) (rax : BitVec 64) (st' : Store) (w' : WholeImg2) (ps' : PinSt)
    (recs' : List (BitVec 64)) (pb' : List (BitVec 8)) (g' : DumpG) : Prop :=
  (∃ r, pnVariantF2 x.anonH x.lzH x.k x.st x.ps = .ok (r, st', ps') ∧ VarRes x.W x.k r rax) ∧
    StoreOK st' w' x.anonH x.lzH ∧ StoreEnvOK st' w' (envOf x.W g') ∧ WGrow2 x.w w' ∧
    WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
    PinOK x.p ps' recs' ∧ pb'.length = 4194304 ∧ DumpOK g' ∧ DumpKeep x.g g' ∧ F2.Compose.Bridge.FreshFrom x.st st' w'.img ∧
      WGeo x.w w' ∧ (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us)

/-- A return of `pn_variant`: the contract's outcome from the post's facts and the memory, the reservation split
as the pushes use it. -/
theorem var_ret {dD : Nat} (hd : dD + 48 < 2 ^ 64) {x : VarArgs} {R : SepProp} {ra : Int64}
    {t st : MachineData} {st' : Store} {w' : WholeImg2} {ps' : PinSt} {recs' : List (BitVec 64)}
    {pb' : List (BitVec 8)} {g' : DumpG}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hok : PostOK x t st.regs.rax.toBitVec st' w' ps' recs' pb' g')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + dD)) (48 + dD) ∗
      (PostCells x t.regs.r14.toBitVec t.regs.r15.toBitVec ps' recs' pb' w' g' ∗ R)) :
    pnVariantEC.Outcome (48 + dD) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))) hm
  intro h hh
  refine ⟨st', w', ps', recs', pb', g', ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨hok, hh⟩

/-- An end of `pn_variant` at a give-up: the contract's end, the caller's frame kept. -/
theorem var_end {d : Nat} {x : VarArgs} {R A : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (ha : F1.GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ R) :
    pnVariantEC.Outcome d x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm⟩

/-- The post's facts when nothing changes. -/
theorem post_same {x : VarArgs} {t : MachineData} {rax : BitVec 64} {r : Option PinSetH}
    (hv : pnVariantF2 x.anonH x.lzH x.k x.st x.ps = .ok (r, x.st, x.ps)) (hres : VarRes x.W x.k r rax)
    (ha : ArgOK x) (hwacc : WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w) :
    PostOK x t rax x.st x.w x.ps x.recs x.pb x.g :=
  ⟨⟨r, hv, hres⟩, ha.1, ha.2.2.2.2.2, WGrow2.refl _, hwacc, ha.2.1, ha.2.2.1, ha.2.2.2.2.1, ⟨rfl, rfl, rfl⟩, fresh_refl _ _, ConLecheX86.F2.Prove.Pins.WGeo.refl _, id⟩

omit [XHost] in
theorem buf_zero (x : VarArgs) : Buf x 0 = x.pb := by
  simp only [Buf, List.take_zero, List.drop_zero, List.nil_append]

/-! ## The lending call of `pn_dump` -/

omit [XHost] in
theorem noro_whole (B S : BitVec 64) (w : WholeImg2) : SepProp.NoRO (WholeCells2 B S w) := by
  simp only [WholeCells2, GenCells, BvarCells]
  repeat (first
    | exact ConLecheX86.F2.Prove.View.storeCells_noRO _ _ _
    | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ | exact ConLecheX86.Prove.PinsC16.Variant.noro_w32 _ _
    | exact SepProp.NoRO.pointsToBytes _ _ | apply SepProp.NoRO.sepConj)

/-! ## The lending call of `pn_dump` -/

def LBytes (y : DumpArgs) : List (BitVec 8) := y.D ++ 0x0A#8 :: y.pad

def Own (y : DumpArgs) (t : MachineData) : SepProp :=
  (y.buf ↦ₛ LBytes y) ∗ ConLecheX86.Prove.PinsC16.Variant.DumpROV t.regs.r14.toBitVec y.g.sbase y.g.cap

def Lent (y : DumpArgs) (t : MachineData) : SepProp :=
  (y.buf ↦ᵣ LBytes y) ∗ ConLecheX86.Prove.PinsC16.Variant.DumpRO t.regs.r14.toBitVec y.g.sbase y.g.cap

def Qd (y : DumpArgs) (t : MachineData) : SepProp :=
  (y.rp ↦₆₄* y.rws) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.w ∗
    ConLecheX86.Prove.PinsC16.Variant.DumpRW t.regs.r14.toBitVec y.W y.g

/-- The facts of `pn_dump`'s post. -/
def DPost (y : DumpArgs) (t : MachineData) (st' : Store) (w' : WholeImg2) (rws' : List (BitVec 64))
    (g' : DumpG) : Prop :=
  (∃ d q, scanDumpL (F1.bytesU y.D) = some d ∧ setHMkF2 y.anonH y.lzH d y.st = some (q, st') ∧
        RecOK rws' 0 q) ∧ rws'.length = 256 ∧ StoreOK st' w' y.anonH y.lzH ∧
      StoreEnvOK st' w' (envOf y.W g') ∧ WGrow2 y.w w' ∧
      WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧ DumpOK g' ∧ DumpKeep y.g g' ∧ Store.Ext y.st st' ∧
      F2.Compose.Bridge.FreshFrom y.st st' w'.img ∧ WGeo y.w w' ∧ (ConLecheX86.Model.Store.PadsOK2 y.st y.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us)

def QdC (y : DumpArgs) (t : MachineData) (_st' : Store) (w' : WholeImg2) (rws' : List (BitVec 64))
    (g' : DumpG) : SepProp :=
  (y.rp ↦₆₄* rws') ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗ ConLecheX86.Prove.PinsC16.Variant.DumpRW t.regs.r14.toBitVec y.W g'

def Qd' (y : DumpArgs) (t : MachineData) (_s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ w' : WholeImg2, ∃∗ rws' : List (BitVec 64), ∃∗ g' : DumpG,
    ⌜DPost y t st' w' rws' g'⌝ ∗ QdC y t st' w' rws' g'

/-- The pin-line bytes are lent read-only, STRBUF's base word read-only (`Lends.pointsTo64`), the tables as
themselves. -/
theorem d_lend (y : DumpArgs) (t : MachineData) : Lends (Own y t) (Lent y t) :=
  Lends.sepConj (ConLecheX86.Prove.PinsC16.Variant.lends_bytes _ _) (Lends.sepConj (Lends.pointsTo64 _ _)
    (Lends.sepConj (Lends.pointsTo64 _ _) (ConLecheX86.Prove.PinsC16.Variant.lends_ro_self ConLecheX86.Prove.PinsC16.Variant.roplain_tabs)))

theorem d_pre (y : DumpArgs) (t : MachineData) : Lent y t ∗ Qd y t ⊢ pnDumpC.pre y t := by
  have e : (Lent y t ∗ Qd y t) = pnDumpC.pre y t := by
    simp only [Lent, Qd, pnDumpC, ConLecheX86.Prove.PinsC16.Variant.dump_split, LBytes]
    ac_rfl
  rw [e]; exact fun _ h => h

theorem d_post (y : DumpArgs) (t s : MachineData) : pnDumpC.post y t s ⊢ Qd' y t s ∗ anyHeap := by
  apply Lend.post_sepExists; intro st'
  apply Lend.post_sepExists; intro w'
  apply Lend.post_sepExists; intro rws'
  apply Lend.post_sepExists; intro g'
  have e : (⌜DPost y t st' w' rws' g'⌝ ∗ ((y.buf ↦ᵣ (y.D ++ 0x0A#8 :: y.pad)) ∗ (y.rp ↦₆₄* rws') ∗
      WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗ DumpCells t.regs.r14.toBitVec y.W g')) =
      (⌜DPost y t st' w' rws' g'⌝ ∗ QdC y t st' w' rws' g') ∗
        ((y.buf ↦ᵣ (y.D ++ 0x0A#8 :: y.pad)) ∗ ConLecheX86.Prove.PinsC16.Variant.DumpRO t.regs.r14.toBitVec g'.sbase g'.cap) := by
    simp only [QdC, ConLecheX86.Prove.PinsC16.Variant.dump_split]
    ac_rfl
  have k := Lend.post_keep_left (⌜DPost y t st' w' rws' g'⌝ ∗ QdC y t st' w' rws' g')
    ((y.buf ↦ᵣ (y.D ++ 0x0A#8 :: y.pad)) ∗ ConLecheX86.Prove.PinsC16.Variant.DumpRO t.regs.r14.toBitVec g'.sbase g'.cap)
  rw [← e] at k
  exact k

theorem d_noro (y : DumpArgs) (t s : MachineData) : SepProp.NoRO (Qd' y t s) := by
  refine SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj ?_
  exact (SepProp.NoRO.pointsToWords64 _ _).sepConj ((noro_whole _ _ _).sepConj (ConLecheX86.Prove.PinsC16.Variant.noro_rw _ _ _))

theorem dump_lend {d : Nat} {e : Int64} (hc : pnDumpC.Meets d e) : (lendC pnDumpC Own Qd Qd').Meets d e :=
  meets_lend hc Own Lent Qd Qd' d_lend d_pre d_post d_noro

def cuts2 (dD : Nat) (x : VarArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.PinsC16.Variant.Cut where
  lab | .entry => "pn_variant" | .q => "pn_variant__q" | .b => "pn_variant__b" | .copied => "pn_variant__copied"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pnVariantC.args x s ∧ pnVariantC.acc x s ∧
        StackAt (48 + dD) s.regs.rsp.toBitVec
    | .q => fun s => ConLecheX86.Prove.PinsC16.Variant.Frame dD t s ∧ ArgOK x ∧ pnVariantC.acc x t ∧ PathOK x ∧ CopyRegs x s ∧
        s.regs.rdx.toBitVec.toNat % 32 = 0 ∧ s.regs.rdx.toBitVec.toNat < 32 * (Lx x / 32)
    | .b => fun s => ConLecheX86.Prove.PinsC16.Variant.Frame dD t s ∧ ArgOK x ∧ pnVariantC.acc x t ∧ PathOK x ∧ CopyRegs x s ∧
        s.regs.rdx.toBitVec.toNat < Lx x
    | .copied => fun s => ConLecheX86.Prove.PinsC16.Variant.Frame dD t s ∧ ArgOK x ∧ pnVariantC.acc x t ∧ PathOK x ∧ CopyRegs x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + dD)) (48 + dD) ∗ (pnVariantC.pre x t.noMem ∗ R))
    | .q => fun s => SepProp.Satisfies (ConLecheX86.Prove.PinsC16.Variant.Stk dD ra t s.regs.rsp.toBitVec
        (Data x t.regs.r14.toBitVec t.regs.r15.toBitVec (Buf x s.regs.rdx.toBitVec.toNat) ∗ R))
    | .b => fun s => SepProp.Satisfies (ConLecheX86.Prove.PinsC16.Variant.Stk dD ra t s.regs.rsp.toBitVec
        (Data x t.regs.r14.toBitVec t.regs.r15.toBitVec (Buf x s.regs.rdx.toBitVec.toNat) ∗ R))
    | .copied => fun s => SepProp.Satisfies (ConLecheX86.Prove.PinsC16.Variant.Stk dD ra t s.regs.rsp.toBitVec
        (Data x t.regs.r14.toBitVec t.regs.r15.toBitVec (Buf x (Lx x)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .q => fun s => Lx x - s.regs.rdx.toBitVec.toNat + 2
    | .b => fun s => Lx x - s.regs.rdx.toBitVec.toNat + 1
    | .copied => fun _ => 0

section EntryRules

attribute [local xside] ConLecheX86.Prove.PinsC16.Variant.rd_len

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.PinsC16.Variant.code k) (dD : Nat) (hdD : dD + 48 < 2 ^ 64) (x : VarArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 dD x R ra t).Region (pnVariantEC.Outcome (48 + dD) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hok, hpin, hpb, hW, hdok, hsenv⟩, ⟨hrp, hwW, hwB, hwacc, hdacc⟩, hstk⟩ :=
    hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [pre_eq, ConLecheX86.Prove.PinsC16.Variant.grant_split _ _ hdD]
  simp only [Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
  rw [← h14, ← h15]
  have hS : WrOK s.regs.r14.toBitVec 4096 := hwacc.1.1
  obtain ⟨hsr, hsw⟩ := hstk
  have hpin0 := hpin
  obtain ⟨hrl, hnx, hps8, hpsz, hrecs⟩ := hpin
  have hA : ArgOK x := ⟨hok, hpin0, hpb, hW, hdok, hsenv⟩
  have hwacc' : WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w := by rw [← h14, ← h15]; exact hwacc
  have hdacc' : DumpAcc t.regs.r14.toBitVec x.W x.g := by rw [← h14]; exact hdacc
  have hsaved : Kraken.X64.SysV.SavedRegs t s := ⟨hbx, hbp, h12, h13, h14, h15⟩
  xrun hk
  case ht.hf.h.h.h.h.h.h.h.h.h.hf.h.hf.h.h =>
    have heq : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.ps.parsed.size := by assumption
    have hkN : x.k = x.ps.parsed.size := by rw [← hdi, heq, ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt (by omega)]
    have hb4 : BitVec.ult (BitVec.ofNat 64 x.ps.buf.size - BitVec.ofNat 64 x.ps.next) 8#64 = false := by
      assumption
    have hn8 : x.ps.next + 8 ≤ x.ps.buf.size := by
      have := ConLecheX86.Prove.PinsC16.Variant.ult_sub_false (by omega) hnx (by decide) hb4
      omega
    have hL := ConLecheX86.Prove.PinsC16.Variant.u64le_lt x.ps.buf x.ps.next hn8
    xrun hk
    ·
      xend
      simp only [← sepConj_assoc] at hm
      exact var_end (Or.inr (Or.inr rfl)) h14 h15 hdf hkept hm
    ·
      xend
      simp only [← sepConj_assoc] at hm
      exact var_end (Or.inr (Or.inr rfl)) h14 h15 hdf hkept hm
    ·
      have h8 : s.regs.rdi.toBitVec.ult 8#64 = true := by assumption
      have hk8 : x.k < 8 := by have := ConLecheX86.Prove.PinsC16.Variant.ult_true (by decide) h8; omega
      have hf : BitVec.ult (BitVec.ofNat 64 x.ps.buf.size - BitVec.ofNat 64 x.ps.next - 8#64)
          (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next)) = false := by assumption
      have hfit := ConLecheX86.Prove.PinsC16.Variant.fit_of (by omega) hn8 hL hf
      have hm4 : (4194288#64).ult (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next)) = false := by assumption
      have hmax := ConLecheX86.Prove.PinsC16.Variant.ult_const_false (by decide) hm4
      rw [ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL] at hmax
      have hq0 : (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) &&& 18446744073709551584#64 == 0#64) = false := by assumption
      have ha := and32 hL
      xcut .q
      · refine ⟨ConLecheX86.Prove.PinsC16.Variant.frame_entry hsp hal hsr hsw h14 h15 hdf hkept rfl, hA, ⟨hrp, hwW, hwB, hwacc', hdacc'⟩,
          ⟨hkN, hk8, hfit, hmax⟩, ⟨rfl, rfl, ?_, rfl, rfl, ha⟩, by first | trivial | rfl, ?_⟩
        · show s.regs.rdi.toBitVec = BitVec.ofNat 64 x.k
          rw [heq, hkN]
        · rw [ha] at hq0
          show 0 < 32 * (u64le x.ps.buf x.ps.next / 32)
          rcases Nat.eq_zero_or_pos (32 * (u64le x.ps.buf x.ps.next / 32)) with h | h
          · rw [h] at hq0; exact absurd hq0 (by decide)
          · exact h
      · simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq, buf_zero]
        rw [← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13]
        xnormt
        xsep hm
      · show u64le x.ps.buf x.ps.next - 0 + 2 < _
        omega
    ·
      xend
      have hf : BitVec.ult (BitVec.ofNat 64 x.ps.buf.size - BitVec.ofNat 64 x.ps.next - 8#64)
          (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next)) = true := by assumption
      have hnf := ConLecheX86.Prove.PinsC16.Variant.nofit_of (by omega) hn8 hL hf
      refine var_ret hdD (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        (post_same (var_none hkN (ConLecheX86.Prove.PinsC16.Variant.slice_long hn8 hnf)) rfl hA hwacc') ?_
      show m ⊨ _
      rw [ConLecheX86.Prove.PinsC16.Variant.grant_split _ _ hdD, ← hsp, ← h14, ← h15]
      simp only [PostCells, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
      xnormt
      xsep hm
    ·
      have h8 : s.regs.rdi.toBitVec.ult 8#64 = true := by assumption
      have hk8 : x.k < 8 := by have := ConLecheX86.Prove.PinsC16.Variant.ult_true (by decide) h8; omega
      have hf : BitVec.ult (BitVec.ofNat 64 x.ps.buf.size - BitVec.ofNat 64 x.ps.next - 8#64)
          (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next)) = false := by assumption
      have hfit := ConLecheX86.Prove.PinsC16.Variant.fit_of (by omega) hn8 hL hf
      have hm4 : (4194288#64).ult (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next)) = false := by assumption
      have hmax := ConLecheX86.Prove.PinsC16.Variant.ult_const_false (by decide) hm4
      rw [ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL] at hmax
      have he : 0#64 = BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) := by assumption
      have ha := and32 hL
      have hL0 : u64le x.ps.buf x.ps.next = 0 := by
        have := congrArg BitVec.toNat he
        rw [ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL] at this
        rw [← this]; rfl
      xcut .copied
      · refine ⟨ConLecheX86.Prove.PinsC16.Variant.frame_entry hsp hal hsr hsw h14 h15 hdf hkept rfl, hA, ⟨hrp, hwW, hwB, hwacc', hdacc'⟩,
          ⟨hkN, hk8, hfit, hmax⟩, ⟨rfl, rfl, ?_, rfl, rfl, ha⟩⟩
        show s.regs.rdi.toBitVec = BitVec.ofNat 64 x.k
        rw [heq, hkN]
      · simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
        rw [show Lx x = 0 from hL0, buf_zero]
        rw [← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13]
        xnormt
        xsep hm
    ·
      have h8 : s.regs.rdi.toBitVec.ult 8#64 = true := by assumption
      have hk8 : x.k < 8 := by have := ConLecheX86.Prove.PinsC16.Variant.ult_true (by decide) h8; omega
      have hf : BitVec.ult (BitVec.ofNat 64 x.ps.buf.size - BitVec.ofNat 64 x.ps.next - 8#64)
          (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next)) = false := by assumption
      have hfit := ConLecheX86.Prove.PinsC16.Variant.fit_of (by omega) hn8 hL hf
      have hm4 : (4194288#64).ult (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next)) = false := by assumption
      have hmax := ConLecheX86.Prove.PinsC16.Variant.ult_const_false (by decide) hm4
      rw [ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL] at hmax
      have hne : (0#64 == BitVec.ofNat 64 (u64le x.ps.buf x.ps.next)) = false := by assumption
      have ha := and32 hL
      have hpos : 0 < u64le x.ps.buf x.ps.next := by
        rcases Nat.eq_zero_or_pos (u64le x.ps.buf x.ps.next) with h | h
        · rw [h] at hne; exact absurd hne (by decide)
        · exact h
      xcut .b
      · refine ⟨ConLecheX86.Prove.PinsC16.Variant.frame_entry hsp hal hsr hsw h14 h15 hdf hkept rfl, hA, ⟨hrp, hwW, hwB, hwacc', hdacc'⟩,
          ⟨hkN, hk8, hfit, hmax⟩, ⟨rfl, rfl, ?_, rfl, rfl, ha⟩, ?_⟩
        · show s.regs.rdi.toBitVec = BitVec.ofNat 64 x.k
          rw [heq, hkN]
        · show 0 < u64le x.ps.buf x.ps.next
          exact hpos
      · simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
        rw [buf_zero]
        rw [← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13]
        xnormt
        xsep hm
      · show u64le x.ps.buf x.ps.next - 0 + 1 < _
        omega
  ·
    have hlt : s.regs.rdi.toBitVec.ult (BitVec.ofNat 64 x.ps.parsed.size) = true := by assumption
    have hkN : x.k < x.ps.parsed.size := by have := ConLecheX86.Prove.PinsC16.Variant.ult_true (by omega) hlt; omega
    xend
    refine var_ret hdD (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (post_same (var_lt hkN) ?_ hA hwacc') ?_
    · show x.W + s.regs.rdi.toBitVec <<< 11 = x.W + BitVec.ofNat 64 (2048 * x.k)
      rw [ConLecheX86.Prove.PinsC16.Variant.shl11 hdi (by omega)]
    · show m ⊨ _
      rw [ConLecheX86.Prove.PinsC16.Variant.grant_split _ _ hdD, ← hsp, ← h14, ← h15]
      simp only [PostCells, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
      xnormt
      xsep hm
  ·
    have hge : s.regs.rdi.toBitVec.ult (BitVec.ofNat 64 x.ps.parsed.size) = false := by assumption
    have hne : (s.regs.rdi.toBitVec == BitVec.ofNat 64 x.ps.parsed.size) = false := by assumption
    have hgt : x.ps.parsed.size < x.k := by
      have h1 := ConLecheX86.Prove.PinsC16.Variant.ult_false (by omega) hge
      have h2 : s.regs.rdi.toBitVec ≠ BitVec.ofNat 64 x.ps.parsed.size := by simpa using hne
      have h3 : s.regs.rdi.toBitVec.toNat ≠ x.ps.parsed.size := fun h =>
        h2 (BitVec.eq_of_toNat_eq (by rw [h, ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt (by omega)]))
      omega
    xend
    refine var_ret hdD (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (post_same (var_gt hgt) rfl hA hwacc') ?_
    show m ⊨ _
    rw [ConLecheX86.Prove.PinsC16.Variant.grant_split _ _ hdD, ← hsp, ← h14, ← h15]
    simp only [PostCells, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
    xnormt
    xsep hm
  all_goals
    have heq : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.ps.parsed.size := by assumption
    have hkN : x.k = x.ps.parsed.size := by rw [← hdi, heq, ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt (by omega)]
    have hshort : x.ps.buf.size < x.ps.next + 8 := by
      first
      | (have hc : (BitVec.ofNat 64 x.ps.buf.size).ult (BitVec.ofNat 64 x.ps.next) = true := by assumption
         have := ConLecheX86.Prove.PinsC16.Variant.ult_true (by omega) hc
         rw [ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt (by omega)] at this
         omega)
      | (have hc : BitVec.ult (BitVec.ofNat 64 x.ps.buf.size - BitVec.ofNat 64 x.ps.next) 8#64 = true := by
           assumption
         have := ConLecheX86.Prove.PinsC16.Variant.ult_sub_true (by omega) hnx (by decide) hc
         omega)
    xend
    refine var_ret hdD (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (post_same (var_none hkN (ConLecheX86.Prove.PinsC16.Variant.slice_short hshort)) rfl hA hwacc') ?_
    show m ⊨ _
    rw [ConLecheX86.Prove.PinsC16.Variant.grant_split _ _ hdD, ← hsp, ← h14, ← h15]
    simp only [PostCells, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
    xnormt
    xsep hm

end EntryRules

/-! ## The copy loops -/

/-- A load of the copy: a word of the list. -/
theorem cp_rd {p D ea : BitVec 64} {bs L : List (BitVec 8)} {Z : SepProp} {off : Nat} (hk : ea = p + BitVec.ofNat 64 off) (h : off + 8 ≤ bs.length) :
    X86WP.MemRd (Satisfies ((p ↦ᵣ bs) ∗ (D ↦ₛ L) ∗ Z)) ea .W64 (wordOfBytes .W64 ((bs.drop off).take 8)) :=
  ConLecheX86.Prove.PinsC16.Variant.rd_ro_at (SepProp.entails_refl _) hk h

/-- A store of the copy: the memory in the same order. -/
theorem cp_wr {p D ea : BitVec 64} {bs L : List (BitVec 8)} {Z : SepProp} {off : Nat} {v : BitVec 64} (hk : ea = D + BitVec.ofNat 64 off) (h : off + 8 ≤ L.length) :
    X86WP.MemWr (Satisfies ((p ↦ᵣ bs) ∗ (D ↦ₛ L) ∗ Z)) ea .W64 v (Satisfies ((p ↦ᵣ bs) ∗ (D ↦ₛ replaceWindow L off 8 (bytesW .W64 v)) ∗ Z)) := by
  have h1 := ConLecheX86.Prove.PinsC16.Variant.wr_at (w := .W64) (v := v) (P := (p ↦ᵣ bs) ∗ (D ↦ₛ L) ∗ Z) (F := (p ↦ᵣ bs) ∗ Z) (a := D) (bs := L)
    (by rw [sepConj_left_comm]; exact SepProp.entails_refl _) hk h
  intro m hm
  obtain ⟨a, b⟩ := h1 m hm
  exact ⟨a, by rw [sepConj_left_comm]; exact b⟩

theorem cp_len {L : List (BitVec 8)} {off N : Nat} {v : BitVec 64} (hL : L.length = N) (h : off + 8 ≤ N) :
    (replaceWindow L off 8 (bytesW .W64 v)).length = N := by
  rw [X86WP.Heap.length_replaceWindow, X86WP.Heap.bytesW_length]
  show min off L.length + 8 + (L.length - (off + 8)) = N
  omega

/-- The copy's memory: the list, the place it goes to, the rest. -/
theorem stk_data (dD : Nat) (x : VarArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c S B : BitVec 64) (pb : List (BitVec 8)) :
    ConLecheX86.Prove.PinsC16.Variant.Stk dD ra t c (Data x S B pb ∗ R) = (x.p ↦ᵣ bitsOf x.ps.buf) ∗ ((x.W + 2097152#64) ↦ₛ pb) ∗
      ConLecheX86.Prove.PinsC16.Variant.Stk dD ra t c (PinWords S x.p x.ps ∗ (x.W ↦₆₄* x.recs) ∗ WholeCells2 B S x.w ∗ DumpCellsV S x.W x.g ∗ R) := by
  simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data]
  ac_rfl

section LoopRules

attribute [local xside] ConLecheX86.Prove.PinsC16.Variant.rd_ro_at ConLecheX86.Prove.PinsC16.Variant.wr_at

set_option maxHeartbeats 4000000 in
theorem r_q {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.PinsC16.Variant.code k) (dD : Nat) (x : VarArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 dD x R ra t).Region (pnVariantEC.Outcome (48 + dD) x R ra t) .q := by
  xenter hk
  obtain ⟨hfr, hA, hacc, hpath, hcr, hi32, hi⟩ := hpre
  have hfr0 := hfr
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hsr, hsw⟩ := hfr
  obtain ⟨hbx, hbp, h13, hsi, hdi, hcx⟩ := hcr
  have hacc0 := hacc
  obtain ⟨hrp, hwW, hwB, hwacc, hdacc⟩ := hacc
  have hpath0 := hpath
  obtain ⟨hkN, hk8, hfit, hmax⟩ := hpath
  have hpb := hA.2.2.1
  have hpsz := hA.2.1.2.2.2.1
  have hW := hA.2.2.2.1
  have hbl := bitsOf_length x.ps.buf
  have hL : Lx x < 2 ^ 64 := by omega
  have hi4 : s.regs.rdx.toBitVec.toNat + 32 ≤ Lx x := by omega
  obtain ⟨i, hie⟩ : ∃ i, s.regs.rdx.toBitVec.toNat = i := ⟨_, rfl⟩
  have hiv : s.regs.rdx.toBitVec = BitVec.ofNat 64 i := by rw [← hie, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hie] at hi32 hi hi4
  have hBl : (Buf x i).length = 4194304 := by
    rw [buf_length x _ (by omega) hfit (by omega), hpb]
  have hea : ∀ j, s.regs.rsi.toBitVec + s.regs.rdx.toBitVec + BitVec.ofNat 64 j = x.p + BitVec.ofNat 64 (x.ps.next + 8 + (i + j)) := by
    intro j; rw [hsi, hiv]; bv_omega
  have hwa : ∀ j, s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + BitVec.ofNat 64 j = x.W + 2097152#64 + BitVec.ofNat 64 (i + j) := by
    intro j; rw [hdi, hiv]; bv_omega
  have hra : ∀ j, i + j + 8 ≤ Lx x → RdOK (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec + BitVec.ofNat 64 j) 8 := by
    intro j hj; rw [hea]; exact ConLecheX86.Prove.PinsC16.Variant.rd_ok_at hrp (by omega) (by omega)
  have hwr : ∀ j, i + j + 8 ≤ Lx x → WrOK (s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + BitVec.ofNat 64 j) 8 := by
    intro j hj; rw [hwa]; exact ConLecheX86.Prove.PinsC16.Variant.wr_ok_at hwB (by omega) (by omega)
  have a0 : s.regs.rsi.toBitVec + s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (x.ps.next + 8 + i) := by simpa using hea 0
  have a8 := hea 8; have a16 := hea 16; have a24 := hea 24
  have w0 : s.regs.rdi.toBitVec + s.regs.rdx.toBitVec = x.W + 2097152#64 + BitVec.ofNat 64 i := by simpa using hwa 0
  have w8 := hwa 8; have w16 := hwa 16; have w24 := hwa 24
  have r0 : RdOK (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec) 8 := by simpa using hra 0 (by omega)
  have r8 := hra 8 (by omega); have r16 := hra 16 (by omega); have r24 := hra 24 (by omega)
  have o0 : WrOK (s.regs.rdi.toBitVec + s.regs.rdx.toBitVec) 8 := by simpa using hwr 0 (by omega)
  have o8 := hwr 8 (by omega); have o16 := hwr 16 (by omega); have o24 := hwr 24 (by omega)
  clear hea hwa hra hwr
  have hr1 : (s.regs.rdx.toBitVec + 32#64).toNat = i + 32 := by
    rw [BitVec.toNat_add, hie, BitVec.toNat_ofNat]; omega
  rw [hie, stk_data]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ConLecheX86.Prove.PinsC16.Variant.Stk dD ra t s.regs.rsp.toBitVec
    (PinWords t.regs.r14.toBitVec x.p x.ps ∗ (x.W ↦₆₄* x.recs) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
      DumpCellsV t.regs.r14.toBitVec x.W x.g ∗ R) := ⟨_, rfl⟩
  rw [← hZ]
  have hbf := buf_w4 x i hi4 hfit
  have hbs : x.ps.next + 8 + i + 32 ≤ (bitsOf x.ps.buf).length := by omega
  clear hmem
  obtain ⟨L, hLe⟩ : ∃ L, L = Buf x i := ⟨_, rfl⟩
  obtain ⟨bs, hbse⟩ : ∃ bs, bs = bitsOf x.ps.buf := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = x.W + 2097152#64 := ⟨_, rfl⟩
  rw [← hLe] at hBl hbf ⊢
  rw [← hbse] at hbf hbs ⊢
  rw [← hD] at w0 w8 w16 w24 ⊢
  obtain ⟨n8, hn8⟩ : ∃ n8, n8 = x.ps.next + 8 := ⟨_, rfl⟩
  rw [← hn8] at a0 a8 a16 a24 hbf hbs
  have l0 := cp_rd (D := D) (L := L) (Z := Z) a0 (by omega : n8 + i + 8 ≤ bs.length)
  have l8 := cp_rd (D := D) (L := L) (Z := Z) a8 (by omega : n8 + (i + 8) + 8 ≤ bs.length)
  have s0 := cp_wr (p := x.p) (bs := bs) (Z := Z) (v := wordOfBytes .W64 ((bs.drop (n8 + i)).take 8)) w0 (by omega : i + 8 ≤ L.length)
  obtain ⟨L1, hL1⟩ : ∃ L1, L1 = replaceWindow L i 8 (bytesW .W64 (wordOfBytes .W64 ((bs.drop (n8 + i)).take 8))) := ⟨_, rfl⟩
  rw [← hL1] at s0 hbf
  have h1 : L1.length = 4194304 := by rw [hL1]; exact cp_len hBl (by omega)
  have s8 := cp_wr (p := x.p) (bs := bs) (Z := Z) (v := wordOfBytes .W64 ((bs.drop (n8 + (i + 8))).take 8)) w8 (by omega : i + 8 + 8 ≤ L1.length)
  obtain ⟨L2, hL2⟩ : ∃ L2, L2 = replaceWindow L1 (i + 8) 8 (bytesW .W64 (wordOfBytes .W64 ((bs.drop (n8 + (i + 8))).take 8))) := ⟨_, rfl⟩
  rw [← hL2] at s8 hbf
  have h2 : L2.length = 4194304 := by rw [hL2]; exact cp_len h1 (by omega)
  have l16 := cp_rd (D := D) (L := L2) (Z := Z) a16 (by omega : n8 + (i + 16) + 8 ≤ bs.length)
  have l24 := cp_rd (D := D) (L := L2) (Z := Z) a24 (by omega : n8 + (i + 24) + 8 ≤ bs.length)
  have s16 := cp_wr (p := x.p) (bs := bs) (Z := Z) (v := wordOfBytes .W64 ((bs.drop (n8 + (i + 16))).take 8)) w16 (by omega : i + 16 + 8 ≤ L2.length)
  obtain ⟨L3, hL3⟩ : ∃ L3, L3 = replaceWindow L2 (i + 16) 8 (bytesW .W64 (wordOfBytes .W64 ((bs.drop (n8 + (i + 16))).take 8))) := ⟨_, rfl⟩
  rw [← hL3] at s16 hbf
  have h3 : L3.length = 4194304 := by rw [hL3]; exact cp_len h2 (by omega)
  have s24 := cp_wr (p := x.p) (bs := bs) (Z := Z) (v := wordOfBytes .W64 ((bs.drop (n8 + (i + 24))).take 8)) w24 (by omega : i + 24 + 8 ≤ L3.length)
  rw [hbf] at s24
  have K := fun (_ : Unit) => And.intro hZ (And.intro hLe (And.intro hbse (And.intro hD hn8)))
  clear hZ hLe hbse hD hn8 hL1 hL2 hL3 hbf a0 a8 a16 a24 w0 w8 w16 w24
  xrun hk
  all_goals obtain ⟨hZ, hLe, hbse, hD, hn8⟩ := K ()
  ·
    have hne : (s.regs.rdx.toBitVec + 32#64 == s.regs.rcx.toBitVec) = false := by assumption
    have hlt : i + 32 ≠ 32 * (Lx x / 32) := fun h => by
      have e : s.regs.rdx.toBitVec + 32#64 = s.regs.rcx.toBitVec := BitVec.eq_of_toNat_eq (by rw [hr1, hcx, words_toNat hL]; exact h)
      rw [e] at hne; simp at hne
    xcut .q
    · refine ⟨hfr0, hA, hacc0, hpath0, ⟨hbx, hbp, h13, hsi, hdi, hcx⟩, ?_, ?_⟩
      · show (s.regs.rdx.toBitVec + 32#64).toNat % 32 = 0; omega
      · show (s.regs.rdx.toBitVec + 32#64).toNat < 32 * (Lx x / 32); omega
    · rw [hr1, stk_data, ← hZ, ← hbse, ← hD]; exact hm
    · show Lx x - (s.regs.rdx.toBitVec + 32#64).toNat + 2 < _
      rw [hr1]; omega
  ·
    have he2 : s.regs.rdx.toBitVec + 32#64 = s.regs.rbp.toBitVec := by assumption
    have hL8 : i + 32 = Lx x := by rw [← hr1, he2, hbp, ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL]
    xcut .copied
    · exact ⟨hfr0, hA, hacc0, hpath0, ⟨hbx, hbp, h13, hsi, hdi, hcx⟩⟩
    · rw [stk_data, ← hZ, ← hbse, ← hD, ← hL8]; exact hm
    · show 0 < _; omega
  ·
    have hne : (s.regs.rdx.toBitVec + 32#64 == s.regs.rbp.toBitVec) = false := by assumption
    have hlt : i + 32 ≠ Lx x := fun h => by
      have e : s.regs.rdx.toBitVec + 32#64 = s.regs.rbp.toBitVec := BitVec.eq_of_toNat_eq (by rw [hr1, hbp, ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL]; exact h)
      rw [e] at hne; simp at hne
    xcut .b
    · refine ⟨hfr0, hA, hacc0, hpath0, ⟨hbx, hbp, h13, hsi, hdi, hcx⟩, ?_⟩
      show (s.regs.rdx.toBitVec + 32#64).toNat < Lx x
      omega
    · rw [hr1, stk_data, ← hZ, ← hbse, ← hD]; exact hm
    · show Lx x - (s.regs.rdx.toBitVec + 32#64).toNat + 1 < _
      rw [hr1]; omega

set_option maxHeartbeats 4000000 in
theorem r_b {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.PinsC16.Variant.code k) (dD : Nat) (x : VarArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 dD x R ra t).Region (pnVariantEC.Outcome (48 + dD) x R ra t) .b := by
  xenter hk
  obtain ⟨hfr, hA, hacc, hpath, hcr, hi⟩ := hpre
  have hfr0 := hfr
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hsr, hsw⟩ := hfr
  obtain ⟨hbx, hbp, h13, hsi, hdi, hcx⟩ := hcr
  have hacc0 := hacc
  obtain ⟨hrp, hwW, hwB, hwacc, hdacc⟩ := hacc
  have hpath0 := hpath
  obtain ⟨hkN, hk8, hfit, hmax⟩ := hpath
  have hpb := hA.2.2.1
  have hpsz := hA.2.1.2.2.2.1
  have hW := hA.2.2.2.1
  have hbl := bitsOf_length x.ps.buf
  have hL : Lx x < 2 ^ 64 := by omega
  have hBl : (Buf x s.regs.rdx.toBitVec.toNat).length = 4194304 := by
    rw [buf_length x _ (by omega) hfit (by omega), hpb]
  have hea : s.regs.rsi.toBitVec + s.regs.rdx.toBitVec =
      x.p + BitVec.ofNat 64 (x.ps.next + 8 + s.regs.rdx.toBitVec.toNat) := by
    rw [hsi]; bv_omega
  have hwa : s.regs.rdi.toBitVec + s.regs.rdx.toBitVec =
      x.W + 2097152#64 + BitVec.ofNat 64 s.regs.rdx.toBitVec.toNat := by
    rw [hdi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hra : RdOK (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec) 1 := by
    rw [hea]; exact ConLecheX86.Prove.PinsC16.Variant.rd_ok_at hrp (by omega) (by omega)
  have hwr : WrOK (s.regs.rdi.toBitVec + s.regs.rdx.toBitVec) 1 := by
    rw [hwa]; exact ConLecheX86.Prove.PinsC16.Variant.wr_ok_at hwB (by omega) (by omega)
  have hr1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
  xrun hk
  ·
    have hne : (s.regs.rdx.toBitVec + 1#64 == s.regs.rbp.toBitVec) = false := by assumption
    have hne' : s.regs.rdx.toBitVec.toNat + 1 ≠ Lx x := by
      intro h
      have h2 : s.regs.rdx.toBitVec + 1#64 ≠ s.regs.rbp.toBitVec := by simpa using hne
      exact h2 (BitVec.eq_of_toNat_eq (by rw [hr1, hbp, ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL, h]))
    xcut .b
    · refine ⟨hfr0, hA, hacc0, hpath0, ⟨hbx, hbp, h13, hsi, hdi, hcx⟩, ?_⟩
      show (s.regs.rdx.toBitVec + 1#64).toNat < Lx x
      omega
    · rw [hr1]
      simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
      rw [buf_b x _ (by omega) hfit] at hm
      xnormt
      xsep hm
    all_goals (rw [hr1]; omega)
  ·
    have he : s.regs.rdx.toBitVec + 1#64 = s.regs.rbp.toBitVec := by assumption
    have hlast : s.regs.rdx.toBitVec.toNat + 1 = Lx x := by
      rw [← hr1, he, hbp, ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL]
    xcut .copied
    · exact ⟨hfr0, hA, hacc0, hpath0, ⟨hbx, hbp, h13, hsi, hdi, hcx⟩⟩
    · simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
      rw [buf_b x _ (by omega) hfit, hlast] at hm
      xnormt
      xsep hm
    all_goals omega

omit [XHost] in
/-- PNBUF after the sentinel: the lent bytes (the slice, LF, 15 more), then the rest. -/
theorem pnbuf_lb (x : VarArgs) (h : x.ps.next + 8 + Lx x ≤ x.ps.buf.size) :
    replaceWindow (Buf x (Lx x)) (Lx x) 1 (bytesW .W8 10#8) =
      (Dx x ++ 0x0A#8 :: (x.pb.drop (Lx x + 1)).take 15) ++ x.pb.drop (Lx x + 16) := by
  have hD := dx_length x h
  have hb : Buf x (Lx x) = Dx x ++ x.pb.drop (Lx x) := by
    simp only [Buf]; rw [List.take_of_length_le (by omega)]
  rw [hb, ConLecheX86.Prove.PinsC16.Variant.bytes10]
  simp only [replaceWindow]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append, hD, List.drop_drop,
    show Lx x + (Lx x + 1 - Lx x) = Lx x + 1 by omega]
  conv => lhs; rw [← List.take_append_drop 15 (List.drop (Lx x + 1) x.pb)]
  rw [List.drop_drop, show Lx x + 1 + 15 = Lx x + 16 by omega]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

omit [XHost] in
/-- The model's step on the parse path, from the dump's scan and `setH`. -/
theorem var_some_x {x : VarArgs} {d : PDump} {q : PinSetH} {st' : Store} (hpath : PathOK x)
    (hsd : scanDumpL (F1.bytesU (Dx x)) = some d) (hset : setHMkF2 x.anonH x.lzH d x.st = some (q, st')) :
    pnVariantF2 x.anonH x.lzH x.k x.st x.ps =
      .ok (some q, st', ⟨x.ps.buf, x.ps.next + 8 + Lx x, x.ps.parsed.push q⟩) := by
  obtain ⟨hkN, hk8, hfit, -⟩ := hpath
  refine var_some hkN (ConLecheX86.Prove.PinsC16.Variant.slice_ok hfit) (by omega) ?_ hset
  rw [scanDump_eq, ConLecheX86.Prove.PinsC16.Variant.extract_bytesU]; exact hsd

/-- The post's facts on the parse path. -/
theorem post_push {x : VarArgs} {t : MachineData} {st' : Store} {w' : WholeImg2} {rws' : List (BitVec 64)}
    {g' : DumpG} {d : PDump} {q : PinSetH} (hA : ArgOK x) (hpath : PathOK x)
    (hsd : scanDumpL (F1.bytesU (Dx x)) = some d) (hset : setHMkF2 x.anonH x.lzH d x.st = some (q, st'))
    (hrec : RecOK rws' 0 q) (hrws : rws'.length = 256) (hstok : StoreOK st' w' x.anonH x.lzH)
    (hsenv : StoreEnvOK st' w' (envOf x.W g')) (hwg : WGrow2 x.w w')
    (hwacc : WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w') (hdok : DumpOK g') (hkeep : DumpKeep x.g g')
    (hfresh : F2.Compose.Bridge.FreshFrom x.st st' w'.img) (hgeo : WGeo x.w w')
    (hpz : ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us) :
    PostOK x t (x.W + BitVec.ofNat 64 (2048 * x.k)) st' w' ⟨x.ps.buf, x.ps.next + 8 + Lx x, x.ps.parsed.push q⟩
      (x.recs.take (256 * x.k) ++ (rws' ++ x.recs.drop (256 * x.k + 256)))
      ((Dx x ++ 0x0A#8 :: (x.pb.drop (Lx x + 1)).take 15) ++ x.pb.drop (Lx x + 16)) g' := by
  have hpath0 := hpath
  obtain ⟨hkN, hk8, hfit, hmax⟩ := hpath
  have hpb := hA.2.2.1
  refine ⟨⟨some q, var_some_x hpath0 hsd hset, rfl⟩, hstok, hsenv, hwg, hwacc, ?_, ?_, hdok, hkeep, hfresh, hgeo, hpz⟩
  · rw [hkN]; exact ConLecheX86.Prove.PinsC16.Variant.pinok_push hA.2.1 (by omega) hfit hrws hrec
  · simp only [List.length_append, List.length_cons, List.length_take, List.length_drop, dx_length x hfit]
    omega

section CopiedRules

attribute [local irreducible] Lx

set_option maxHeartbeats 4000000 in
theorem r_copied {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.PinsC16.Variant.code k) (dD : Nat) (hdD : dD + 48 < 2 ^ 64)
    (hdump : pnDumpC.Meets dD (Kraken.Labels.label! "pn_dump")) (x : VarArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 dD x R ra t).Region (pnVariantEC.Outcome (48 + dD) x R ra t) .copied := by
  xenter hk
  obtain ⟨hfr, hA, hacc, hpath, hcr⟩ := hpre
  have hfr0 := hfr
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hsr, hsw⟩ := hfr
  obtain ⟨hbx, hbp, h13, hsi, hdi, hcx⟩ := hcr
  have hacc0 := hacc
  obtain ⟨hrp, hwW, hwB, hwacc, hdacc⟩ := hacc
  have hpath0 := hpath
  obtain ⟨hkN, hk8, hfit, hmax⟩ := hpath
  have hpb := hA.2.2.1
  have hW := hA.2.2.2.1
  have hlen : x.recs.length = 2048 := hA.2.1.1
  have hbl := bitsOf_length x.ps.buf
  have hL : Lx x < 2 ^ 64 := by omega
  have hBl : (Buf x (Lx x)).length = 4194304 := by
    rw [buf_length x _ (Nat.le_refl _) hfit (by omega), hpb]
  have hwa : s.regs.rdi.toBitVec + s.regs.rbp.toBitVec = x.W + 2097152#64 + BitVec.ofNat 64 (Lx x) := by
    rw [hdi, hbp]
  have hwr : WrOK (s.regs.rdi.toBitVec + s.regs.rbp.toBitVec) 1 := by
    rw [hwa]; exact ConLecheX86.Prove.PinsC16.Variant.wr_ok_at hwB (by omega) (by omega)
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hwacc.1.1
  have hA1 : (x.recs.take (256 * x.k)).length = 256 * x.k := by rw [List.length_take]; omega
  have hM1 : ((x.recs.drop (256 * x.k)).take 256).length = 256 := by
    rw [List.length_take, List.length_drop]; omega
  have hdi' : x.W + s.regs.r13.toBitVec <<< 11 = x.W + BitVec.ofNat 64 (2048 * x.k) := by
    rw [ConLecheX86.Prove.PinsC16.Variant.shl11 (by rw [h13, ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt (by omega)]) hk8]
  have hdx := dx_length x hfit
  simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
  rw [← h14, ← h15]
  xrun hk
  rw [pnbuf_lb x hfit, pointsToBytes_append, ConLecheX86.Prove.PinsC16.Variant.recs_eq x.recs x.k, ConLecheX86.Prove.PinsC16.Variant.words3 x.W _ _ _ x.k hA1 hM1,
    show ((s.regs.r14.toBitVec + 840#64) ↦₆₄ x.W) ∗ ConLecheX86.Prove.PinsC16.Variant.DumpRest s.regs.r14.toBitVec x.W x.g =
      ConLecheX86.Prove.PinsC16.Variant.DumpRW s.regs.r14.toBitVec x.W x.g ∗ ConLecheX86.Prove.PinsC16.Variant.DumpROV s.regs.r14.toBitVec x.g.sbase x.g.cap from
      (ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq _ _ _).symm.trans (ConLecheX86.Prove.PinsC16.Variant.dump_splitV _ _ _), hdi']
  xcallHe (dump_lend hdump) with (⟨x.st, x.w, x.anonH, x.lzH, x.W + 2097152#64, Dx x,
      (x.pb.drop (Lx x + 1)).take 15, x.W + BitVec.ofNat 64 (2048 * x.k), (x.recs.drop (256 * x.k)).take 256,
      x.W, x.g⟩ : DumpArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [lendC, Own, Qd, LBytes]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨rfl, hdi, ?_, ?_, ?_, hM1, hA.1, hA.2.2.2.2.1, by omega, hA.2.2.2.2.2, ?_⟩
    · show s.regs.rdi.toBitVec + s.regs.rbp.toBitVec = x.W + 2097152#64 + BitVec.ofNat 64 (Dx x).length
      rw [hwa, hdx]
    · show (x.W + 2097152#64).toNat + (Dx x).length + 16 < 2 ^ 64
      rw [hdx, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · show ((x.pb.drop (Lx x + 1)).take 15).length = 15
      rw [List.length_take, List.length_drop]; omega
    · show (x.W + BitVec.ofNat 64 (2048 * x.k)).toNat + 8 * 256 ≤ 2 ^ 64
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2048 * x.k) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
  case hacc =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show RdOK (x.W + 2097152#64) ((Dx x).length + 16)
      exact RdOK.within_wr hwB (by rw [hdx, BitVec.sub_self, BitVec.toNat_zero]; omega)
    · show WrOK (x.W + BitVec.ofNat 64 (2048 * x.k)) (8 * 256)
      exact ConLecheX86.Prove.PinsC16.Variant.wr_ok_at hwW (by omega) (by omega)
    · show WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.w
      rw [h14, h15]; exact hwacc
    · show DumpAcc s.regs.r14.toBitVec x.W x.g
      rw [h14]; exact hdacc
  case hstk =>
    show StackAt dD (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega),
      hsw.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)⟩
  case hend =>
    intro ra' a' s' hends hm'
    simp only [← sepConj_assoc] at hm'
    exact X86WP.Runs.done (Or.inl (var_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
      hends.2.2.2.1 (ConLecheX86.Prove.PinsC16.Variant.kept_tr hkept hends.2.2.2.2) hm'))
  case hret =>
    intro s' hres
    refine ConLecheX86.Prove.PinsC16.Variant.wpS_open4 (fun st' w' rws' g' hφ => ?_)
    obtain ⟨⟨d, q, hsd, hset, hrec⟩, hrws, hstok, hsenv, hwg, hwacc', hdok, hkeep, -, hfresh, hgeo, hpz⟩ := hφ
    have hwacc2 : WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' := by rw [← h14, ← h15]; exact hwacc'
    have hpost := post_push (t := t) hA hpath0 hsd hset hrec hrws hstok hsenv hwg hwacc2 hdok hkeep hfresh hgeo hpz
    simp only [Own, QdC, LBytes]
    have hsz : x.ps.buf.size < 2 ^ 64 := by have := hA.2.1.2.2.2.1; omega
    have e848 : s.regs.r13.toBitVec + 1#64 = BitVec.ofNat 64 (x.ps.parsed.push q).size := by
      rw [h13, Array.size_push, ← hkN]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have e856 : s.regs.rbx.toBitVec + s.regs.rbp.toBitVec + 8#64 = BitVec.ofNat 64 (x.ps.next + 8 + Lx x) := by
      rw [hbx, hbp]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hkeep' : g'.sbase = x.g.sbase := hkeep.1
    have hkeepc : g'.cap = x.g.cap := hkeep.2.2
    xrun hk
    xend
    refine var_ret hdD ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hpost ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hrsp]; bv_omega
    · show m ⊨ _
      rw [e848, e856] at hm
      rw [hrsp, ConLecheX86.Prove.PinsC16.Variant.grant_at _ _ hdD, ← h14, ← h15]
      simp only [PostCells, PinWords]
      rw [ConLecheX86.Prove.PinsC16.Variant.words3 x.W _ _ _ x.k hA1 hrws, pointsToBytes_append, ConLecheX86.Prove.PinsC16.Variant.dump_splitV, hkeep', hkeepc]
      xnormt
      xsep hm

end CopiedRules

end LoopRules

/-! ## The composition -/

/-- **`pn_variant` (the hand-written code) meets `pnVariantEC`** (`pnVariantC` with the made nodes' cache words)
with a stack of `48 + dD` bytes below its return cell, when the code at `pn_dump` meets `pnDumpC` with `dD`. -/
theorem pn_variant_meets_codeE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.PinsC16.Variant.code k) {dD : Nat} (hdD : dD + 48 < 2 ^ 64)
    (hdump : pnDumpC.Meets dD (Kraken.Labels.label! "pn_dump")) :
    pnVariantEC.Meets (48 + dD) (Kraken.Labels.label! "pn_variant") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 dD x R ra t).runs_label (fun
      | .entry => r_entry hk dD hdD x R ra t
      | .q => r_q hk dD x R ra t
      | .b => r_b hk dD x R ra t
      | .copied => r_copied hk dD hdD hdump x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.PinsC16.Variant
