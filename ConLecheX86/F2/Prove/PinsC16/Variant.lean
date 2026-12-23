import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86Text.F2
import X86WP.Heap.LendContract
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Pins.Variant
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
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
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive DumpAcc DumpArgs DumpCells DumpCellsV DumpG DumpKeep DumpOK EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes PinTabs PinTabsAcc StoreEnvOK TabDec VarArgs VarRes dumpCells_env envOK_of_dump envOf pnBlobC pnDumpC pnEntryC pnIdnameC pnVariantC pnVariantEC pnVariantEC_meets_pnVariantC
open_if_ns ConLecheX86.F2.Prove.Pins

open_if_ns ConLecheX86.F2.Prove.PinsC16

set_option maxRecDepth 8192 in
theorem code_eq_text2 : ConLecheX86.Prove.PinsC16.Variant.code = ConLecheX86.Text.F2.fn.pn_variant := by rfl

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

theorem buf_q (x : VarArgs) (i : Nat) (hi : 8 * i + 8 ≤ Lx x) (h : x.ps.next + 8 + Lx x ≤ x.ps.buf.size) :
    replaceWindow (Buf x (8 * i)) (8 * i) 8 (bytesW .W64 (wordOfBytes .W64
      (((bitsOf x.ps.buf).drop (x.ps.next + 8 + 8 * i)).take 8))) = Buf x (8 * (i + 1)) := by
  rw [ConLecheX86.Prove.PinsC16.Variant.bytesW_wob64 _ (by rw [List.length_take, List.length_drop, bitsOf_length]; omega), buf_step x _ _ hi h,
    show 8 * (i + 1) = 8 * i + 8 by omega]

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
    s.regs.rdi.toBitVec = x.W + 2097152#64 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (Lx x) >>> 3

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
        s.regs.rdx.toBitVec.toNat < Lx x / 8
    | .b => fun s => ConLecheX86.Prove.PinsC16.Variant.Frame dD t s ∧ ArgOK x ∧ pnVariantC.acc x t ∧ PathOK x ∧ CopyRegs x s ∧
        8 * (Lx x / 8) ≤ s.regs.rdx.toBitVec.toNat ∧ s.regs.rdx.toBitVec.toNat < Lx x
    | .copied => fun s => ConLecheX86.Prove.PinsC16.Variant.Frame dD t s ∧ ArgOK x ∧ pnVariantC.acc x t ∧ PathOK x ∧ CopyRegs x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + dD)) (48 + dD) ∗ (pnVariantC.pre x t.noMem ∗ R))
    | .q => fun s => SepProp.Satisfies (ConLecheX86.Prove.PinsC16.Variant.Stk dD ra t s.regs.rsp.toBitVec
        (Data x t.regs.r14.toBitVec t.regs.r15.toBitVec (Buf x (8 * s.regs.rdx.toBitVec.toNat)) ∗ R))
    | .b => fun s => SepProp.Satisfies (ConLecheX86.Prove.PinsC16.Variant.Stk dD ra t s.regs.rsp.toBitVec
        (Data x t.regs.r14.toBitVec t.regs.r15.toBitVec (Buf x s.regs.rdx.toBitVec.toNat) ∗ R))
    | .copied => fun s => SepProp.Satisfies (ConLecheX86.Prove.PinsC16.Variant.Stk dD ra t s.regs.rsp.toBitVec
        (Data x t.regs.r14.toBitVec t.regs.r15.toBitVec (Buf x (Lx x)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .q => fun s => Lx x / 8 - s.regs.rdx.toBitVec.toNat + Lx x + 2
    | .b => fun s => Lx x - s.regs.rdx.toBitVec.toNat + 1
    | .copied => fun _ => 0

section EntryRules

attribute [local xside] ConLecheX86.Prove.PinsC16.Variant.rd_len

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.PinsC16.Variant.code k) (dD : Nat) (hdD : dD + 48 < 2 ^ 64) (x : VarArgs)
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
      have hq0 : (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) >>> 3 == 0#64) = false := by assumption
      xcut .q
      · refine ⟨ConLecheX86.Prove.PinsC16.Variant.frame_entry hsp hal hsr hsw h14 h15 hdf hkept rfl, hA, ⟨hrp, hwW, hwB, hwacc', hdacc'⟩,
          ⟨hkN, hk8, hfit, hmax⟩, ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩, ?_⟩
        · show s.regs.rdi.toBitVec = BitVec.ofNat 64 x.k
          rw [heq, hkN]
        · have h1 : BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) >>> 3 ≠ 0#64 := by simpa using hq0
          have h2 := ConLecheX86.Prove.PinsC16.Variant.shr3 hL
          show 0 < u64le x.ps.buf x.ps.next / 8
          rcases Nat.eq_zero_or_pos (u64le x.ps.buf x.ps.next / 8) with h | h
          · exact absurd (BitVec.eq_of_toNat_eq (by rw [h2, h]; rfl)) h1
          · exact h
      · simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq, buf_zero]
        rw [← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13]
        xnormt
        xsep hm
      · show u64le x.ps.buf x.ps.next / 8 - 0 + u64le x.ps.buf x.ps.next + 2 < _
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
      have hz : BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) >>> 3 = 0#64 := by assumption
      have he : BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) >>> 3 * 8#64 =
          BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) := by assumption
      have hL0 : u64le x.ps.buf x.ps.next = 0 := by
        rw [hz] at he
        have := congrArg BitVec.toNat he
        rw [ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL] at this
        rw [← this]; rfl
      xcut .copied
      · refine ⟨ConLecheX86.Prove.PinsC16.Variant.frame_entry hsp hal hsr hsw h14 h15 hdf hkept rfl, hA, ⟨hrp, hwW, hwB, hwacc', hdacc'⟩,
          ⟨hkN, hk8, hfit, hmax⟩, ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩⟩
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
      have hz : BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) >>> 3 = 0#64 := by assumption
      have hne : (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) >>> 3 * 8#64 ==
          BitVec.ofNat 64 (u64le x.ps.buf x.ps.next)) = false := by assumption
      have hq : u64le x.ps.buf x.ps.next / 8 = 0 := by
        have := ConLecheX86.Prove.PinsC16.Variant.shr3 hL; rw [hz] at this; rw [← this]; rfl
      have hpos : 0 < u64le x.ps.buf x.ps.next := by
        rw [hz] at hne
        have h1 : (0#64 * 8#64) ≠ BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) := by simpa using hne
        rcases Nat.eq_zero_or_pos (u64le x.ps.buf x.ps.next) with h | h
        · exact absurd (by rw [h]; rfl) h1
        · exact h
      have hr0 : (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) >>> 3 * 8#64).toNat = 0 := by rw [hz]; rfl
      xcut .b
      · refine ⟨ConLecheX86.Prove.PinsC16.Variant.frame_entry hsp hal hsr hsw h14 h15 hdf hkept rfl, hA, ⟨hrp, hwW, hwB, hwacc', hdacc'⟩,
          ⟨hkN, hk8, hfit, hmax⟩, ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩, ?_, ?_⟩
        · show s.regs.rdi.toBitVec = BitVec.ofNat 64 x.k
          rw [heq, hkN]
        · show 8 * (u64le x.ps.buf x.ps.next / 8) ≤ _
          rw [hq]; omega
        · show (BitVec.ofNat 64 (u64le x.ps.buf x.ps.next) >>> 3 * 8#64).toNat < u64le x.ps.buf x.ps.next
          rw [hr0]; exact hpos
      · simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
        rw [hr0, buf_zero]
        rw [← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13]
        xnormt
        xsep hm
      · show u64le x.ps.buf x.ps.next - _ + 1 < _
        rw [hr0]; omega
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

section LoopRules

attribute [local xside] ConLecheX86.Prove.PinsC16.Variant.rd_ro_at ConLecheX86.Prove.PinsC16.Variant.wr_at

set_option maxHeartbeats 4000000 in
theorem r_q {k : Nat} (hk : XInfixAt ConLecheX86.Prove.PinsC16.Variant.code k) (dD : Nat) (x : VarArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 dD x R ra t).Region (pnVariantEC.Outcome (48 + dD) x R ra t) .q := by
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
  have hBl : (Buf x (8 * s.regs.rdx.toBitVec.toNat)).length = 4194304 := by
    rw [buf_length x _ (by omega) hfit (by omega), hpb]
  have hea : s.regs.rsi.toBitVec + s.regs.rdx.toBitVec * 8#64 =
      x.p + BitVec.ofNat 64 (x.ps.next + 8 + 8 * s.regs.rdx.toBitVec.toNat) := by
    rw [hsi]; bv_omega
  have hwa : s.regs.rdi.toBitVec + s.regs.rdx.toBitVec * 8#64 =
      x.W + 2097152#64 + BitVec.ofNat 64 (8 * s.regs.rdx.toBitVec.toNat) := by
    rw [hdi]; bv_omega
  have hra : RdOK (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec * 8#64) 8 := by
    rw [hea]; exact ConLecheX86.Prove.PinsC16.Variant.rd_ok_at hrp (by omega) (by omega)
  have hwr : WrOK (s.regs.rdi.toBitVec + s.regs.rdx.toBitVec * 8#64) 8 := by
    rw [hwa]; exact ConLecheX86.Prove.PinsC16.Variant.wr_ok_at hwB (by omega) (by omega)
  have hL : Lx x < 2 ^ 64 := by omega
  have hc8 : s.regs.rcx.toBitVec.toNat = Lx x / 8 := by rw [hcx, ConLecheX86.Prove.PinsC16.Variant.shr3 hL]
  have hr1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hr8 : (s.regs.rcx.toBitVec * 8#64).toNat = 8 * (Lx x / 8) := by
    rw [BitVec.toNat_mul, hc8]; simp only [BitVec.toNat_ofNat]; omega
  simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
  xrun hk
  ·
    have hne : (s.regs.rdx.toBitVec + 1#64 == s.regs.rcx.toBitVec) = false := by assumption
    have hne' : (s.regs.rdx.toBitVec + 1#64).toNat ≠ s.regs.rcx.toBitVec.toNat := fun h =>
      absurd (BitVec.eq_of_toNat_eq h) (by simpa using hne)
    xcut .q
    · refine ⟨hfr0, hA, hacc0, hpath0, ⟨hbx, hbp, h13, hsi, hdi, hcx⟩, ?_⟩
      show (s.regs.rdx.toBitVec + 1#64).toNat < Lx x / 8
      omega
    · rw [hr1]
      simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
      rw [buf_q x _ (by omega) hfit] at hm
      xnormt
      xsep hm
    all_goals (rw [hr1]; omega)
  ·
    have he1 : s.regs.rdx.toBitVec + 1#64 = s.regs.rcx.toBitVec := by assumption
    have he2 : s.regs.rcx.toBitVec * 8#64 = s.regs.rbp.toBitVec := by assumption
    have hq1 : s.regs.rdx.toBitVec.toNat + 1 = Lx x / 8 := by rw [← hr1, he1, hc8]
    have hL8 : 8 * (Lx x / 8) = Lx x := by
      have := congrArg BitVec.toNat he2
      rw [hr8, hbp, ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL] at this
      exact this
    xcut .copied
    · exact ⟨hfr0, hA, hacc0, hpath0, ⟨hbx, hbp, h13, hsi, hdi, hcx⟩⟩
    · simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
      rw [buf_q x _ (by omega) hfit, show 8 * (s.regs.rdx.toBitVec.toNat + 1) = Lx x by omega] at hm
      xnormt
      xsep hm
    all_goals omega
  ·
    have he1 : s.regs.rdx.toBitVec + 1#64 = s.regs.rcx.toBitVec := by assumption
    have hne : (s.regs.rcx.toBitVec * 8#64 == s.regs.rbp.toBitVec) = false := by assumption
    have hq1 : s.regs.rdx.toBitVec.toNat + 1 = Lx x / 8 := by rw [← hr1, he1, hc8]
    have hne' : 8 * (Lx x / 8) ≠ Lx x := fun h => by
      have : s.regs.rcx.toBitVec * 8#64 = s.regs.rbp.toBitVec := by
        apply BitVec.eq_of_toNat_eq; rw [hr8, hbp, ConLecheX86.Prove.PinsC16.Variant.toNat_ofNat_lt hL, h]
      exact absurd this (by simpa using hne)
    xcut .b
    · refine ⟨hfr0, hA, hacc0, hpath0, ⟨hbx, hbp, h13, hsi, hdi, hcx⟩, ?_, ?_⟩
      · show 8 * (Lx x / 8) ≤ (s.regs.rcx.toBitVec * 8#64).toNat
        rw [hr8]; exact Nat.le_refl _
      · show (s.regs.rcx.toBitVec * 8#64).toNat < Lx x
        rw [hr8]; omega
    · rw [hr8]
      simp only [ConLecheX86.Prove.PinsC16.Variant.Stk, Data, PinWords, ConLecheX86.Prove.PinsC16.Variant.dumpCells_eq]
      rw [buf_q x _ (by omega) hfit, show 8 * (s.regs.rdx.toBitVec.toNat + 1) = 8 * (Lx x / 8) by omega] at hm
      xnormt
      xsep hm
    all_goals (rw [hr8]; omega)

set_option maxHeartbeats 4000000 in
theorem r_b {k : Nat} (hk : XInfixAt ConLecheX86.Prove.PinsC16.Variant.code k) (dD : Nat) (x : VarArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 dD x R ra t).Region (pnVariantEC.Outcome (48 + dD) x R ra t) .b := by
  xenter hk
  obtain ⟨hfr, hA, hacc, hpath, hcr, hi0, hi⟩ := hpre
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
    · refine ⟨hfr0, hA, hacc0, hpath0, ⟨hbx, hbp, h13, hsi, hdi, hcx⟩, ?_, ?_⟩
      · show 8 * (Lx x / 8) ≤ (s.regs.rdx.toBitVec + 1#64).toNat
        omega
      · show (s.regs.rdx.toBitVec + 1#64).toNat < Lx x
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
theorem r_copied {k : Nat} (hk : XInfixAt ConLecheX86.Prove.PinsC16.Variant.code k) (dD : Nat) (hdD : dD + 48 < 2 ^ 64)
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
theorem pn_variant_meets_codeE {k : Nat} (hk : XInfixAt ConLecheX86.Prove.PinsC16.Variant.code k) {dD : Nat} (hdD : dD + 48 < 2 ^ 64)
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

/-- **`pn_variant`, the pinned text, meets `pnVariantEC`.** The code the reader reads from the pinned text of
`pn_variant`, placed anywhere in any host program whose code at `pn_dump` meets `pnDumpC` with a stack of `dD`
bytes, meets `pnVariantEC` (M6's `pnVariant`, and every node the call made has its cache words zero in the new
image) with `48 + dD` bytes below its return cell. -/
theorem pn_variant_meetsE {k : Nat} {dD : Nat} (hdump : pnDumpC.Meets dD (Kraken.Labels.label! "pn_dump"))
    (hdD : dD + 48 < 2 ^ 64) (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_variant k) :
    pnVariantEC.Meets (48 + dD) (Kraken.Labels.label! "pn_variant") :=
  pn_variant_meets_codeE (code_eq_text2 ▸ hk) hdD hdump

end ConLecheX86.F2.Prove.PinsC16.Variant
