import ConLecheX86.Prove.Nat.Big
import ConLecheX86.F2.Prove.Nat.BigCode
import ConLecheX86.F2.Prove.Nat.BigOut
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import X86WP.Rules.Gap.Stack

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Big

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat.Node
open ConLecheX86.Prove.Nat.Node (maxNat opIdx opValue LimbCells BoolCells)
open ConLecheX86.Pilot (AddResult natAddC)
open ConLecheX86.Prove.Nat.Big (Fr FrameOK arena_split peel ite_cases refused_of_size ex3_intro)

set_option linter.unusedSectionVars false

/-- The cut points: the entry, an operation's label, the bit loop of the power after `c` rounds, the power by squaring,
the tails (a number at the limb space, a literal 0 or 1, a bool word), and the division's call. -/
inductive Cut
  | entry
  | atL (pl : Bool)
  | op (o : ConLeche.Cached.NatBinOp) (pl : Bool)
  | bits (c : Nat) (pl : Bool)
  | gen
  | make (v : Nat) (lsp' : List (BitVec 64))
  | makeL (pl : Bool) (v : Nat) (o' : List (BitVec 64))
  | makeP (v : Nat) (o' : List (BitVec 64))
  | lit (one : Bool)
  | bool (b : Bool)
  | dm (o : ConLeche.Cached.NatBinOp) (m : Nat)

variable [XHost]

/-- The frame above a cut's `rsp = r`: the return cell, the four saved registers, the slot holding `h1`. -/
abbrev frameTop (ra : Int64) (t : MachineData) (x : Args) (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    (r ↦₆₄ BitVec.ofNat 64 x.h1)

/-- `binopC.args` without the registers of the call. -/
def ArgsP (x : Args) : Prop :=
  GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ BoolsOK x.st x.nT x.nF x.bt x.bf ∧
    x.st.node? x.h1 = some (.e (.natLit x.n1)) ∧ x.st.node? x.h2 = some (.e (.natLit x.n2)) ∧ x.lsp.length < 2 ^ 53

/-- The registers at `nat_big__at_l`: the two views, `r8` = the out buffer, `r9` = C. -/
def AtRegs (x : Args) (pl : Bool) (t s : MachineData) : Prop :=
  View.ViewRes t.regs.r15.toBitVec x.img.us x.img.top x.n1 s.regs.rdi.toBitVec s.regs.rsi.toBitVec ∧
  View.ViewRes t.regs.r15.toBitVec x.img.us x.img.top x.n2 s.regs.rdx.toBitVec s.regs.rcx.toBitVec ∧ RoomP x pl ∧
  s.regs.r8.toBitVec = outPtr t.regs.r15.toBitVec x pl ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 x.lsp.length

/-- The registers at an operation's label: the same, and `r12` = the out buffer. -/
def OpRegs (x : Args) (pl : Bool) (t s : MachineData) : Prop :=
  AtRegs x pl t s ∧ s.regs.r12.toBitVec = outPtr t.regs.r15.toBitVec x pl

/-- The registers at `nat_big__pow_bits` after `c` rounds: the view of `a`, `rcx` = y, the checks passed, `r10` =
64 (k1 - 1) + c, `rax` = top >>> c for a word `top`, c < 64; when `a` has one limb, `top` is `a` and `rax` is not
zero; `r8` and `r12` = the out buffer. -/
def PowRegs (x : Args) (pl : Bool) (t s : MachineData) (c : Nat) : Prop :=
  View.ViewRes t.regs.r15.toBitVec x.img.us x.img.top x.n1 s.regs.rdi.toBitVec s.regs.rsi.toBitVec ∧
  (RoomP x pl ∧ s.regs.r8.toBitVec = outPtr t.regs.r15.toBitVec x pl ∧ s.regs.r12.toBitVec = outPtr t.regs.r15.toBitVec x pl) ∧
  s.regs.r9.toBitVec = BitVec.ofNat 64 x.lsp.length ∧
  s.regs.rcx.toBitVec.toNat = x.n2 ∧ 1 ≤ x.n2 ∧ 1 ≤ s.regs.rsi.toBitVec.toNat ∧
  s.regs.rsi.toBitVec.toNat * x.n2 ≤ 2 ^ 24 ∧
  ConLeche.Cached.natOpRefusal maxNat .pow x.n1 x.n2 = none ∧
  s.regs.r10.toBitVec.toNat = 64 * (s.regs.rsi.toBitVec.toNat - 1) + c ∧ c < 64 ∧
  ∃ top : BitVec 64, s.regs.rax.toBitVec = top >>> c ∧
    (s.regs.rsi.toBitVec.toNat = 1 → top.toNat = x.n1 ∧ s.regs.rax.toBitVec ≠ 0#64)

/-- The registers at `nat_big__pow_gen`: the view of `a`, `rcx` = y, the checks passed, `r10` = the bit length of `a`,
between 64 (k1 - 1) + 1 and 64 k1. -/
def GenRegs (x : Args) (t s : MachineData) : Prop :=
  View.ViewRes t.regs.r15.toBitVec x.img.us x.img.top x.n1 s.regs.rdi.toBitVec s.regs.rsi.toBitVec ∧
  s.regs.r9.toBitVec = BitVec.ofNat 64 x.lsp.length ∧
  s.regs.rcx.toBitVec.toNat = x.n2 ∧ 1 ≤ x.n2 ∧ 1 ≤ s.regs.rsi.toBitVec.toNat ∧
  s.regs.rsi.toBitVec.toNat * x.n2 ≤ 2 ^ 24 ∧
  ConLeche.Cached.natOpRefusal maxNat .pow x.n1 x.n2 = none ∧
  64 * (s.regs.rsi.toBitVec.toNat - 1) + 1 ≤ s.regs.r10.toBitVec.toNat ∧
  s.regs.r10.toBitVec.toNat ≤ 64 * s.regs.rsi.toBitVec.toNat

/-- The registers at `nat_big__dm_m` (div / mod): the two views, `r12` = m = max(k1, 1), k2 ≥ 1, `r9` = C. -/
def DmRegs (x : Args) (t s : MachineData) (m : Nat) : Prop :=
  View.ViewRes t.regs.r15.toBitVec x.img.us x.img.top x.n1 s.regs.rdi.toBitVec s.regs.rsi.toBitVec ∧
  View.ViewRes t.regs.r15.toBitVec x.img.us x.img.top x.n2 s.regs.rdx.toBitVec s.regs.rcx.toBitVec ∧
  s.regs.r12.toBitVec.toNat = m ∧ m = max s.regs.rsi.toBitVec.toNat 1 ∧ 1 ≤ s.regs.rcx.toBitVec.toNat ∧
  s.regs.r9.toBitVec = BitVec.ofNat 64 x.lsp.length

/-- What a kernel left in the out buffer: `C` words `o'`, the first `r` of them the canonical limbs of `v`. -/
def OutRes (x : Args) (v : Nat) (r : BitVec 64) (o' : List (BitVec 64)) : Prop :=
  o'.length = x.lsp.length ∧ r.toNat ≤ x.lsp.length ∧ natOfWords (o'.take r.toNat) = v ∧ Canonical (o'.take r.toNat)

/-- The result `v` is the operation's, and con-leche refuses neither the operation nor the result. -/
def RefOK (x : Args) (v : Nat) : Prop :=
  ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none ∧ opValue x.op x.n1 x.n2 = .inl v ∧
    ConLeche.Cached.natResultRefused maxNat x.op (.lit (.natVal v)) = false

/-- The cells of a tail after a kernel: the store, the limb space with words `o`, the bool words. -/
abbrev TailCells (B S : BitVec 64) (x : Args) (o : List (BitVec 64)) : SepProp :=
  ((StoreCells2 B S x.img ∗ GenCells S x.g) ∗ LitCell S x.lr) ∗ LimbCells S x.L o ∗ BoolCells S x.bt x.bf

/-- The memory at a cut after the entry. -/
abbrev CutMem (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t s : MachineData) (P : SepProp) :=
  SepProp.Satisfies (frameTop ra t x s.regs.rsp.toBitVec ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗ (P ∗ R))

/-- The cut table of `nat_big`: label, facts, memory, measure. -/
def cuts (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_big" | .atL _ => "nat_big__at_l" | .bits .. => "nat_big__pow_bits" | .gen => "nat_big__pow_gen"
    | .make .. => "nat_big__make" | .makeL .. => "nat_big__make_l" | .makeP .. => "nat_big__make"
    | .op .add _ => "nat_big__add" | .op .sub _ => "nat_big__sub" | .op .mul _ => "nat_big__mul"
    | .op .pow _ => "nat_big__pow" | .op .beq _ => "nat_big__beq" | .op .ble _ => "nat_big__ble"
    | .op .div _ => "nat_big__divmod" | .op .mod _ => "nat_big__divmod" | .op .gcd _ => "nat_big__gcd"
    | .op .land _ => "nat_big__land" | .op .lor _ => "nat_big__lor" | .op .xor _ => "nat_big__xor"
    | .op .shiftLeft _ => "nat_big__shl" | .op .shiftRight _ => "nat_big__shr"
    | .lit true => "nat_big__one" | .lit false => "nat_big__zero"
    | .bool true => "nat_big__true" | .bool false => "nat_big__false"
    | .dm _ _ => "nat_big__dm_m"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ binopC.args x s ∧ binopC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 48)) (dg + 56)
    | .atL pl => fun s => Fr t s ∧ s.regs.rbx.toBitVec.toNat = opIdx x.op ∧ ArgsP x ∧ binopC.acc x t ∧
        FrameOK dg s.regs.rsp.toBitVec ∧ AtRegs x pl t s
    | .op o pl => fun s => Fr t s ∧ x.op = o ∧ s.regs.rbx.toBitVec.toNat = opIdx o ∧ ArgsP x ∧ binopC.acc x t ∧
        FrameOK dg s.regs.rsp.toBitVec ∧ OpRegs x pl t s
    | .bits c pl => fun s => Fr t s ∧ x.op = .pow ∧ ArgsP x ∧ binopC.acc x t ∧ FrameOK dg s.regs.rsp.toBitVec ∧
        PowRegs x pl t s c
    | .gen => fun s => Fr t s ∧ x.op = .pow ∧ ArgsP x ∧ binopC.acc x t ∧ FrameOK dg s.regs.rsp.toBitVec ∧
        GenRegs x t s
    | .make v lsp' => fun s => Fr t s ∧ ArgsP x ∧ binopC.acc x t ∧ FrameOK dg s.regs.rsp.toBitVec ∧ RefOK x v ∧
        modZero x.op x.n2 = false ∧ LimbRes x.L x.lsp.length v s.regs.rdi.toBitVec s.regs.rsi.toBitVec lsp'
    | .makeL pl v o' => fun s => Fr t s ∧ ArgsP x ∧ binopC.acc x t ∧ FrameOK dg s.regs.rsp.toBitVec ∧ RefOK x v ∧
        modZero x.op x.n2 = false ∧ RoomP x pl ∧ s.regs.r12.toBitVec = outPtr t.regs.r15.toBitVec x pl ∧ OutRes x v s.regs.rax.toBitVec o'
    | .makeP v o' => fun s => Fr t s ∧ ArgsP x ∧ binopC.acc x t ∧ FrameOK dg s.regs.rsp.toBitVec ∧ RefOK x v ∧
        modZero x.op x.n2 = false ∧ RoomP x true ∧ s.regs.rdi.toBitVec = outPtr t.regs.r15.toBitVec x true ∧ OutRes x v s.regs.rsi.toBitVec o'
    | .lit one => fun s => Fr t s ∧ ArgsP x ∧ binopC.acc x t ∧ FrameOK dg s.regs.rsp.toBitVec ∧
        RefOK x (if one then 1 else 0)
    | .bool b => fun s => Fr t s ∧ ArgsP x ∧ binopC.acc x t ∧ FrameOK dg s.regs.rsp.toBitVec ∧
        ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none ∧ opValue x.op x.n1 x.n2 = .inr b
    | .dm o m => fun s => Fr t s ∧ x.op = o ∧ (o = .div ∨ o = .mod) ∧ s.regs.rbx.toBitVec.toNat = opIdx o ∧
        ArgsP x ∧ binopC.acc x t ∧ FrameOK dg s.regs.rsp.toBitVec ∧ DmRegs x t s m
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 48)) (dg + 48) ∗ (binopC.pre x t.noMem ∗ R))
    | .atL _ => fun s => CutMem dg x R ra t s (NodeCells s.regs.r15.toBitVec s.regs.r14.toBitVec x)
    | .op .. => fun s => CutMem dg x R ra t s (NodeCells s.regs.r15.toBitVec s.regs.r14.toBitVec x)
    | .bits .. => fun s => CutMem dg x R ra t s (NodeCells s.regs.r15.toBitVec s.regs.r14.toBitVec x)
    | .gen => fun s => CutMem dg x R ra t s (NodeCells s.regs.r15.toBitVec s.regs.r14.toBitVec x)
    | .make _ lsp' => fun s => CutMem dg x R ra t s (TailCells s.regs.r15.toBitVec s.regs.r14.toBitVec x lsp')
    | .makeL pl _ o' => fun s => CutMem dg x R ra t s (OpCells s.regs.r15.toBitVec s.regs.r14.toBitVec x pl o')
    | .makeP _ o' => fun s => CutMem dg x R ra t s (OpCells s.regs.r15.toBitVec s.regs.r14.toBitVec x true o')
    | .lit _ => fun s => CutMem dg x R ra t s (NodeCells s.regs.r15.toBitVec s.regs.r14.toBitVec x)
    | .bool _ => fun s => CutMem dg x R ra t s (NodeCells s.regs.r15.toBitVec s.regs.r14.toBitVec x)
    | .dm _ _ => fun s => CutMem dg x R ra t s (NodeCells s.regs.r15.toBitVec s.regs.r14.toBitVec x)
  meas
    | .entry => fun _ => 2 ^ 66
    | .atL _ => fun _ => 2 ^ 65 + 1
    | .op .. => fun _ => 2 ^ 65
    | .bits .. => fun s => s.regs.rax.toBitVec.toNat + 2
    | .gen => fun _ => 1
    | .make .. => fun _ => 0
    | .makeL .. => fun _ => 1
    | .makeP .. => fun _ => 0
    | .lit _ => fun _ => 0
    | .bool _ => fun _ => 0
    | .dm _ _ => fun _ => 2 ^ 64

/-! ## Helpers -/

omit [XHost] in
/-- A word whose bits above bit `c` are clear, whose bits from `c` on are not all clear, and which shares no bit with its
predecessor is `2 ^ c`. -/
theorem pow2_of_bits {w : BitVec 64} {c : Nat} (hc : c < 64) (h0 : w >>> c ≠ 0#64) (h1 : w >>> (c + 1) = 0#64)
    (h2 : w &&& (w - 1#64) = 0#64) : w.toNat = 2 ^ c := by
  have hbc : w.getLsbD c = true := by
    rcases hb : w.getLsbD c with _ | _
    · exfalso; apply h0
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_ushiftRight]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using hb
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 1)) h1
        simp only [BitVec.getLsbD_ushiftRight] at this
        rw [show c + i = c + 1 + (i - 1) by omega]; simpa using this
    · rfl
  have hge : 2 ^ c ≤ w.toNat := Nat.ge_two_pow_of_testBit (by simpa [BitVec.getLsbD] using hbc)
  have hlt : w.toNat < 2 ^ (c + 1) := by
    have := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) (by simpa using this)
  rcases Nat.lt_or_ge (2 ^ c) w.toNat with hgt | hle
  · exfalso
    have hp : (w - 1#64).toNat = w.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 1 ≤ _; omega)]; rfl
    have hb2 : (w - 1#64).getLsbD c = true := by
      show Nat.testBit _ c = true
      rw [hp]
      have hq : (w.toNat - 1) / 2 ^ c = 1 := by
        rw [Nat.pow_succ] at hlt
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [Nat.testBit_eq_decide_div_mod_eq, hq]; rfl
    have := congrArg (fun v : BitVec 64 => v.getLsbD c) h2
    simp only [BitVec.getLsbD_and, hbc, hb2] at this
    simp at this
  · omega

omit [XHost] in
/-- A single canonical limb is not zero. -/
theorem canonical_one {w : BitVec 64} (h : Canonical [w]) : w ≠ 0#64 := by
  rcases h with h | h
  · cases h
  · intro e; apply h; rw [e]; rfl

/-- A give-up end of `nat_big`: the frame kept. -/
theorem b_exit {dg : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    {P : SepProp} (hg : ConLecheX86.Prove.Exit.GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    binopC.Outcome (dg + 48) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

/-- A limb slice of the arena is readable (`k` limbs from unit `i`: `8 k` bytes from `B + 4 i`). -/
theorem slice_rd {B : BitVec 64} {us : List (BitVec 32)} {i k : Nat} (hB : X86WP.RdOK B (4 * us.length))
    (hik : i + 2 * k ≤ us.length) (hws : us.length ≤ 2 ^ 32) :
    X86WP.RdOK (B + BitVec.ofNat 64 (4 * i)) (8 * (View.limbsAt us i k).length) :=
  X86WP.RdOK.within hB (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, View.limbsAt_length]
    omega)

omit [XHost] in
theorem slice_len {us : List (BitVec 32)} {i k : Nat} (_hik : i + 2 * k ≤ us.length) :
    (View.limbsAt us i k).length = k :=
  View.limbsAt_length us i k

omit [XHost] in
theorem ofNat_slice_len {us : List (BitVec 32)} {i : Nat} {r : BitVec 64} (_hik : i + 2 * r.toNat ≤ us.length) :
    r = BitVec.ofNat 64 (View.limbsAt us i r.toNat).length := by
  rw [View.limbsAt_length, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [XHost] in
/-- The pad of a literal below `2^64` is the returned handle (`st_mk_natlit`'s post). -/
theorem litPad_small {img : StoreImg2} {v : Nat} {s : MachineData} (hv : v < 2 ^ 64) :
    litPad img v s = s.regs.rax.toBitVec.toNat := by
  unfold litPad; rw [if_pos hv]

/-- The post of a made number, general form: the made literal `litMade` and the pad `litPadAt` of `NodePost`. -/
theorem post_made_at {x : Args} {t s : MachineData} {v : Nat} {o : List (BitVec 64)} (href : RefOK x v)
    (hl : o.length = x.lsp.length) :
    (GenMadePost2 (litMade x v) x.img x.g [2] (litPadAt x v s) t s ∗ LitCell t.regs.r14.toBitVec x.lr) ∗
      LimbCells t.regs.r14.toBitVec x.L o ∗ BoolCells t.regs.r14.toBitVec x.bt x.bf ⊢ NodePost x t s := by
  obtain ⟨h1, h2, h3⟩ := href
  unfold NodePost
  rw [h2]
  refine entails_trans ?_ (pure_intro h1)
  refine entails_trans ?_ (pure_intro h3)
  refine sepConj_mono_right (sepConj_mono_left ?_)
  exact entails_trans (pure_intro hl) (sepExists_intro (P := fun l : List (BitVec 64) =>
    ⌜l.length = x.lsp.length⌝ ∗ LimbCells t.regs.r14.toBitVec x.L l) o)

/-- The post of a number the text makes: not at `x % 0`, or a
value below `2^64` (where the two literals and the two pads agree). -/
theorem post_made {x : Args} {t s : MachineData} {v : Nat} {o : List (BitVec 64)} {p : Nat} (href : RefOK x v)
    (hmz : modZero x.op x.n2 = false ∨ v < 2 ^ 64) (hl : o.length = x.lsp.length) (hp : litPad x.img v s = p) :
    (GenMadePost2 (x.st.mkNatLitC2 v) x.img x.g [2] p t s ∗ LitCell t.regs.r14.toBitVec x.lr) ∗
      LimbCells t.regs.r14.toBitVec x.L o ∗ BoolCells t.regs.r14.toBitVec x.bt x.bf ⊢ NodePost x t s := by
  subst hp
  have hm : litMade x v = x.st.mkNatLitC2 v := hmz.elim litMade_of_ne litMade_small
  have hq : litPadAt x v s = litPad x.img v s := hmz.elim litPadAt_of_ne litPadAt_small
  rw [← hm, ← hq]
  exact post_made_at href hl

/-- The post of a boolean answer. -/
theorem post_bool {x : Args} {t s : MachineData} {b : Bool}
    (h1 : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none) (h2 : opValue x.op x.n1 x.n2 = .inr b)
    (hr : s.regs.rax.toBitVec = if b then x.bt else x.bf) :
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
        LitCell t.regs.r14.toBitVec x.lr) ∗ LimbCells t.regs.r14.toBitVec x.L x.lsp ∗
      BoolCells t.regs.r14.toBitVec x.bt x.bf ⊢ NodePost x t s := by
  unfold NodePost
  rw [h2]
  refine entails_trans ?_ (pure_intro h1)
  refine entails_trans ?_ (pure_intro hr)
  refine sepConj_mono_right (sepConj_mono_left ?_)
  exact entails_trans (pure_intro rfl) (sepExists_intro (P := fun l : List (BitVec 64) =>
    ⌜l.length = x.lsp.length⌝ ∗ LimbCells t.regs.r14.toBitVec x.L l) x.lsp)

/-- **The post of `a % 0`:** the node `h1` itself, the store and the memory unchanged (`nat_big.s:189-192`).
`NodePost` names there the find-first `mkNatLit2` with the pad at `rax` (`litMade_of_mod0`, `litPadAt_of_mod0`), which
finds `h1` under `WF2` (`NatNode.intern2_of_node`), for every `a`. -/
theorem post_same {x : Args} {t s : MachineData} (hargs : ArgsP x) (hop : x.op = .mod) (hn2 : x.n2 = 0)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x.h1) :
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
        LitCell t.regs.r14.toBitVec x.lr) ∗ LimbCells t.regs.r14.toBitVec x.L x.lsp ∗
      BoolCells t.regs.r14.toBitVec x.bt x.bf ⊢ NodePost x t s := by
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2', hl53⟩ := hargs
  have href : RefOK x x.n1 := ⟨by rw [hop]; rfl, by rw [hop, hn2]; simp [opValue], by rw [hop]; rfl⟩
  have hmz : modZero x.op x.n2 = true := by rw [hop, hn2]; rfl
  obtain ⟨ent, hent, -⟩ := node?_eq_some hn1
  have htop : @LT.lt Nat _ x.h1 x.st.top := lt_top_of_nodes hok.wf hent
  have hle := hok.wf.top_le
  have hcap := hok.wf.cap_le
  have hr : s.regs.rax.toBitVec.toNat = x.h1 := by rw [hrax, BitVec.toNat_ofNat]; omega
  refine entails_trans ?_ (post_made_at (o := x.lsp) href rfl)
  refine sepConj_mono_left (sepConj_mono_left ?_)
  rw [litMade_of_mod0 hmz, litPadAt_of_mod0 hmz, Store.mkNatLit2, Store.internE2, intern2_of_node hok.wf2 hn1]
  unfold GenMadePost2
  refine ex3_intro x.st x.img x.g (pure_intro ⟨by rw [hr], hok, hgen, hpay, Grow2.refl _, rfl, rfl, ?_, ?_⟩)
  · intro w _ h
    rw [hok.top, hr] at h
    omega
  · intro h
    rw [hok.top, hr] at h
    omega

omit [XHost] in
theorem ref_pow_y0 {x : Args} (hop : x.op = .pow) (h : x.n2 = 0) : RefOK x 1 := by
  refine ⟨?_, ?_, by rw [hop]; rfl⟩
  · rw [hop, h]; simp [ConLeche.Cached.natOpRefusal]
  · rw [hop, h]; simp [opValue]

omit [XHost] in
theorem ref_pow_a1 {x : Args} (hop : x.op = .pow) (h : x.n1 = 1) (hy : x.n2 ≤ 4294967295) : RefOK x 1 := by
  refine ⟨?_, ?_, by rw [hop]; rfl⟩
  · rw [hop, h]
    simp [ConLeche.Cached.natOpRefusal, ConLeche.Cached.natCountMax, Nat.not_lt.mpr hy]
  · rw [hop, h]; simp [opValue]

omit [XHost] in
theorem ref_pow_a0 {x : Args} (hop : x.op = .pow) (h : x.n1 = 0) (hy0 : x.n2 ≠ 0) (hy : x.n2 ≤ 4294967295) :
    RefOK x 0 := by
  refine ⟨?_, ?_, by rw [hop]; rfl⟩
  · rw [hop, h]
    simp [ConLeche.Cached.natOpRefusal, ConLeche.Cached.natCountMax, Nat.not_lt.mpr hy]
  · rw [hop, h]; simp [opValue, Nat.zero_pow (Nat.pos_of_ne_zero hy0)]

end ConLecheX86.F2.Prove.Nat.Big
