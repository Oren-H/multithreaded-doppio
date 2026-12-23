import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Nat.BinopCode
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Roots.R5Intern
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.M1.LinkHC

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Binop

open ConLecheX86
open ConLecheX86.Prove.Nat.Node (maxNat opIdx opValue LimbCells BoolCells natSizeBytes_small resultRefused_small
  opRefusal_other)
open ConLecheX86.F2.Prove.Nat.Node

inductive Cut
  | entry | add | sub | mul | ble | div | mod | land | lor | xor | shl | shr | pow | gcd | powl | mk | big

variable [XHost]

/-- What every cut keeps: `rsp` the entry's, the saved registers, DF clear, `Kept`, the entry's alignment, the
stack grant (the return cell, the pad word, a call's return cell and the callee's room `dg`) writable. -/
def Keep (dg : Nat) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 24)

/-- The handles kept for `nat_big`: `rdi` (the operation), `rsi` (`h1`) as at the entry, `r8 = h2`. -/
def Hand (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r8 = t.regs.rdx

/-- The small operands in registers: `rax = n1`, `rcx = n2`, both below `2^64`. -/
def Ops (x : Args) (t s : MachineData) : Prop :=
  x.n1 < 2 ^ 64 ∧ x.n2 < 2 ^ 64 ∧ s.regs.rax.toBitVec.toNat = x.n1 ∧ s.regs.rcx.toBitVec.toNat = x.n2 ∧ Hand t s

def cuts (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_binop" | .add => "nat_binop__add" | .sub => "nat_binop__sub" | .mul => "nat_binop__mul"
    | .ble => "nat_binop__ble" | .div => "nat_binop__div" | .mod => "nat_binop__mod"
    | .land => "nat_binop__land" | .lor => "nat_binop__lor" | .xor => "nat_binop__xor"
    | .shl => "nat_binop__shl" | .shr => "nat_binop__shr" | .pow => "nat_binop__pow"
    | .gcd => "nat_binop__gcd" | .powl => "nat_binop__pow_loop" | .mk => "nat_binop__mk"
    | .big => "nat_binop__big"
  pre
    | .entry => fun s => Keep dg t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx
    | .add => fun s => Keep dg t s ∧ x.op = .add ∧ Ops x t s
    | .sub => fun s => Keep dg t s ∧ x.op = .sub ∧ Ops x t s
    | .mul => fun s => Keep dg t s ∧ x.op = .mul ∧ Ops x t s
    | .ble => fun s => Keep dg t s ∧ x.op = .ble ∧ Ops x t s
    | .div => fun s => Keep dg t s ∧ x.op = .div ∧ Ops x t s
    | .mod => fun s => Keep dg t s ∧ x.op = .mod ∧ Ops x t s
    | .land => fun s => Keep dg t s ∧ x.op = .land ∧ Ops x t s
    | .lor => fun s => Keep dg t s ∧ x.op = .lor ∧ Ops x t s
    | .xor => fun s => Keep dg t s ∧ x.op = .xor ∧ Ops x t s
    | .shl => fun s => Keep dg t s ∧ x.op = .shiftLeft ∧ Ops x t s
    | .shr => fun s => Keep dg t s ∧ x.op = .shiftRight ∧ Ops x t s
    | .pow => fun s => Keep dg t s ∧ x.op = .pow ∧ Ops x t s
    | .gcd => fun s => Keep dg t s ∧ x.op = .gcd ∧ x.n1 < 2 ^ 64 ∧ x.n2 < 2 ^ 64 ∧
        Nat.gcd s.regs.rax.toBitVec.toNat s.regs.rcx.toBitVec.toNat = Nat.gcd x.n1 x.n2
    | .powl => fun s => Keep dg t s ∧ x.op = .pow ∧
        ConLeche.Cached.natOpRefusal maxNat .pow x.n1 x.n2 = none ∧ 1 ≤ s.regs.rcx.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat * s.regs.r9.toBitVec.toNat ^ s.regs.rcx.toBitVec.toNat = x.n1 ^ x.n2 ∧
        Hand t s
    | .mk => fun s => Keep dg t s ∧ ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none ∧
        opValue x.op x.n1 x.n2 = .inl s.regs.rax.toBitVec.toNat
    | .big => fun s => Keep dg t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
    (NodeCells s.regs.r15.toBitVec s.regs.r14.toBitVec x ∗ R))
  meas
    | .entry => fun _ => 2 ^ 66 + 2
    | .gcd => fun s => s.regs.rax.toBitVec.toNat + 1
    | .powl => fun s => s.regs.rcx.toBitVec.toNat + 1
    | .mk => fun _ => 0
    | .big => fun _ => 0
    | _ => fun _ => 2 ^ 66 + 1

/-! ## Facts of a literal node -/

omit [XHost] in
theorem node_facts {st : Store} {img : StoreImg2} {h n : Nat} (hok : StoreImgOK2 st img)
    (hp : PayloadOK2 st img.us) (hn : st.node? h = some (.e (.natLit n))) :
    h + 6 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.top ∧
    ((hdrAt img.us h).toNat.testBit 11 = true ↔ 2 ^ 64 ≤ n) ∧
    (n < 2 ^ 64 → u64At img.us (h + 2) = BitVec.ofNat 64 n) := by
  obtain ⟨ent, he, hv⟩ : ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e (.natLit n) := by
    unfold Store.node? at hn
    exact Option.map_eq_some_iff.mp hn
  obtain ⟨-, hsp0⟩ := hok.wf2.span h ent he
  have hsp : h + ent.node.units ≤ st.top := hsp0
  have hw : 6 ≤ ent.node.units := by
    rw [hv]; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false]; split <;> omega
  have hlen := hok.arena.len
  have hcap := hok.wf2.cap_le
  have htl := hok.wf2.top_le
  have htop := hok.top
  have hnb := hp.natBit2 h _ hn
  simp only [NatBitOK, fld1_iff] at hnb
  have hf := (hok.arena.node h ent he).2
  rw [hv] at hf
  refine ⟨by omega, by omega, by omega, Iff.of_eq hnb, hf⟩

/-! ## The dispatch: the operation's index, the header test, the operands -/

omit [XHost] in
theorem opIdx_lt (op : ConLeche.Cached.NatBinOp) : opIdx op < 14 := by cases op <;> decide

omit [XHost] in
theorem opIdx_inj {a b : ConLeche.Cached.NatBinOp} (h : opIdx a = opIdx b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp only [opIdx] at h; omega)

omit [XHost] in
theorem sw_op {r : BitVec 64} {op : ConLeche.Cached.NatBinOp} (hr : r.toNat = opIdx op) :
    (BitVec.setWidth 32 r).toNat = opIdx op := by
  have := opIdx_lt op
  rw [BitVec.toNat_setWidth, hr]; omega

omit [XHost] in
theorem op_is {r : BitVec 64} {op : ConLeche.Cached.NatBinOp} (hr : r.toNat = opIdx op) {k : Nat}
    (h : BitVec.setWidth 32 r = BitVec.ofNat 32 k) (hk : k < 14) : opIdx op = k := by
  have := congrArg BitVec.toNat h
  rw [sw_op hr, BitVec.toNat_ofNat] at this; omega

omit [XHost] in
theorem op_ne {r : BitVec 64} {op : ConLeche.Cached.NatBinOp} (hr : r.toNat = opIdx op) {k : Nat}
    (h : (BitVec.setWidth 32 r == BitVec.ofNat 32 k) = false) (hk : k < 14) : opIdx op ≠ k := by
  intro he
  have : BitVec.setWidth 32 r = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq; rw [sw_op hr, BitVec.toNat_ofNat]; omega
  simp [this] at h

omit [XHost] in
theorem pow_of {op : ConLeche.Cached.NatBinOp} (h0 : opIdx op ≠ 0) (h1 : opIdx op ≠ 1) (h2 : opIdx op ≠ 2)
    (h4 : opIdx op ≠ 4) (h5 : opIdx op ≠ 5) (h6 : opIdx op ≠ 6) (h7 : opIdx op ≠ 7) (h8 : opIdx op ≠ 8)
    (h9 : opIdx op ≠ 9) (h10 : opIdx op ≠ 10) (h11 : opIdx op ≠ 11) (h12 : opIdx op ≠ 12)
    (h13 : opIdx op ≠ 13) : op = .pow := by
  cases op <;> simp only [opIdx] at * <;> first | rfl | omega

omit [XHost] in
theorem bit11_or {w1 w2 : BitVec 64} (h : BitVec.setWidth 32 (w1 ||| w2) &&& 2048#32 = 0#32) :
    w1.toNat.testBit 11 = false ∧ w2.toNat.testBit 11 = false := by
  have e := congrArg (fun v : BitVec 32 => v.getLsbD 11) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_zero] at e
  have e2 : (2048#32).getLsbD 11 = true := by decide
  rw [e2, Bool.and_true] at e
  simp only [show decide (11 < 32) = true from rfl, Bool.true_and, Bool.or_eq_false_iff] at e
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
  exact e

omit [XHost] in
theorem u64At_bit11 (us : List (BitVec 32)) (j : Nat) :
    (u64At us j).toNat.testBit 11 = (hdrAt us j).toNat.testBit 11 := by
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
  unfold u64At hdrAt
  rw [BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  simp

omit [XHost] in
/-- The small path's operands: both headers' `F_BIGNAT` clear, so both literals are below `2^64` and their
word 1 (units `h+2`, `h+3`) is the value. -/
theorem ops_of {x : Args} {r1 r2 : BitVec 64} (hok : StoreImgOK2 x.st x.img) (hp : PayloadOK2 x.st x.img.us)
    (hn1 : x.st.node? x.h1 = some (.e (.natLit x.n1))) (hn2 : x.st.node? x.h2 = some (.e (.natLit x.n2)))
    (h1 : r1.toNat = x.h1) (h2 : r2.toNat = x.h2)
    (h : BitVec.setWidth 32 (u64At x.img.us r1.toNat ||| u64At x.img.us r2.toNat) &&& 2048#32 = 0#32) :
    x.n1 < 2 ^ 64 ∧ x.n2 < 2 ^ 64 ∧
    (u64At x.img.us (r1.toNat + 8 / 4)).toNat = x.n1 ∧
    (u64At x.img.us (r2.toNat + 8 / 4)).toNat = x.n2 := by
  obtain ⟨l1, ll, -, b1, w1⟩ := node_facts hok hp hn1
  obtain ⟨l2, -, -, b2, w2⟩ := node_facts hok hp hn2
  obtain ⟨c1, c2⟩ := bit11_or h
  rw [u64At_bit11, h1] at c1
  rw [u64At_bit11, h2] at c2
  have s1 : x.n1 < 2 ^ 64 := Nat.lt_of_not_le fun hc => by rw [b1.2 hc] at c1; exact absurd c1 (by decide)
  have s2 : x.n2 < 2 ^ 64 := Nat.lt_of_not_le fun hc => by rw [b2.2 hc] at c2; exact absurd c2 (by decide)
  refine ⟨s1, s2, ?_, ?_⟩
  · rw [h1, show x.h1 + 8 / 4 = x.h1 + 2 from rfl, w1 s1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt s1]
  · rw [h2, show x.h2 + 8 / 4 = x.h2 + 2 from rfl, w2 s2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt s2]

/-! ## The results: in place, after the maker, the ends -/

omit [XHost] in
theorem limb_ex (S L : BitVec 64) (l : List (BitVec 64)) :
    LimbCells S L l ⊢ ∃∗ l' : List (BitVec 64), ⌜l'.length = l.length⌝ ∗ LimbCells S L l' :=
  SepProp.entails_trans (SepProp.pure_intro (rfl : l.length = l.length))
    (SepProp.sepExists_intro (P := fun l' : List (BitVec 64) => ⌜l'.length = l.length⌝ ∗ LimbCells S L l') l)

omit [XHost] in
theorem made_self {st : Store} {img : StoreImg2} {g : GenImg} {t s : MachineData} {h n : Nat}
    (hok : StoreImgOK2 st img) (hgok : GenOKx st g) (hpok : PayloadOK2 st img.us)
    (hm : st.mkNatLitC2 n = some (h, st)) (htop : h < img.top) (hrax : s.regs.rax.toBitVec.toNat = h) :
    StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ GenCells t.regs.r14.toBitVec g ⊢
      GenMadePost2 (st.mkNatLitC2 n) img g [2] s.regs.rax.toBitVec.toNat t s := by
  unfold GenMadePost2
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro g)
  refine SepProp.pure_intro ⟨by rw [hm, hrax], hok, hgok, hpok, Grow2.refl img, rfl, rfl, ?_, ?_⟩
  · intro w _ hle; exfalso; omega
  · intro hlt; exfalso; omega

omit [XHost] in
/-- A Bool result in place: the store untouched. -/
theorem cells_inr {x : Args} {t s st : MachineData} {b : Bool} (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hr : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none)
    (hv : opValue x.op x.n1 x.n2 = .inr b) (hrax : st.regs.rax.toBitVec = if b then x.bt else x.bf) :
    NodeCells s.regs.r15.toBitVec s.regs.r14.toBitVec x ⊢ NodePost x t st := by
  rw [h14, h15]
  simp only [NodePost, hv]
  rw [pure_sepConj_of_true hr, pure_sepConj_of_true hrax]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (limb_ex _ _ _))

/-- The result `n1` in place: its node is `h1` (M1's `mkNatLit` finds it), the store untouched. -/
theorem cells_h1 {x : Args} {t s st : MachineData} (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hgi : GenImgsOK2 x.st x.img x.g)
    (hn1 : x.st.node? x.h1 = some (.e (.natLit x.n1))) (htop : x.h1 < x.img.top)
    (hr : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none) (hv : opValue x.op x.n1 x.n2 = .inl x.n1)
    (hs : x.n1 < 2 ^ 64) (hrax : st.regs.rax.toBitVec.toNat = x.h1) :
    NodeCells s.regs.r15.toBitVec s.regs.r14.toBitVec x ⊢ NodePost x t st := by
  rw [h14, h15]
  simp only [NodePost, hv, litMade_small hs, litPadAt_small hs, litPad, hs, ↓reduceIte]
  rw [pure_sepConj_of_true hr, pure_sepConj_of_true (resultRefused_small x.op hs)]
  exact SepProp.sepConj_mono (SepProp.sepConj_mono_left
      (made_self hgi.1 hgi.2.1 hgi.2.2 (ConLecheX86.F2.Roots.Prove.Nat.Binop.mk_selfC2 hs hgi.1.wf hn1) htop hrax))
    (SepProp.sepConj_mono_left (limb_ex _ _ _))

/-- A Nat result made by the maker. -/
theorem mk_post {x : Args} {t st : MachineData} {v : Nat}
    (hr : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none) (hv : opValue x.op x.n1 x.n2 = .inl v)
    (hs : v < 2 ^ 64) :
    (GenMadePost2 (x.st.mkNatLitC2 v) x.img x.g [2] st.regs.rax.toBitVec.toNat t st ∗
        LitCell t.regs.r14.toBitVec x.lr) ∗
      (LimbCells t.regs.r14.toBitVec x.L x.lsp ∗ BoolCells t.regs.r14.toBitVec x.bt x.bf) ⊢
      NodePost x t st := by
  simp only [NodePost, hv, litMade_small hs, litPadAt_small hs, litPad, hs, ↓reduceIte]
  rw [pure_sepConj_of_true hr, pure_sepConj_of_true (resultRefused_small x.op hs)]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (limb_ex _ _ _))

omit [XHost] in
theorem post_congr {x : Args} {t t' s s' : MachineData} (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hax : s'.regs.rax = s.regs.rax) :
    NodePost x t' s' = NodePost x t s := by
  unfold NodePost GenMadePost2 litPadAt litPad; rw [h14, h15, hax]

/-- A return in place (`retq` at the entry's `rsp`). -/
theorem bin_ret {dg : Nat} {x : Args} {R : SepProp} {ra : Int64} {t s st : MachineData} {Q : SepProp}
    (hdg : dg + 16 < 2 ^ 64) (hsp : s.regs.rsp = t.regs.rsp)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsv : Kraken.X64.SysV.SavedRegs t st) (hkp : Kept t st) (hQ : Q ⊢ NodePost x t.noMem st.noMem)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ (Q ∗ R)) :
    binopC.Outcome (dg + 16) x R ra t ⟨st, ra⟩ := by
  rw [hsp] at hm hrsp
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsv, ?_⟩, hkp, trivial⟩
  apply sysv_ret_mem (by omega)
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left hQ))

/-- The end at `cl_reject` (a refused count or size): the one give-up form, the caller's frame unchanged. -/
theorem bin_rej {dg : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ P) (hP : P ⊢ SepProp.anyHeap ∗ R) :
    binopC.Outcome (dg + 16) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

omit [XHost] in
theorem any_base {A R : SepProp} : A ∗ R ⊢ SepProp.anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
theorem any_step {A B R : SepProp} (h : B ⊢ SepProp.anyHeap ∗ R) : A ∗ B ⊢ SepProp.anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]; exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
/-- The grant of `dg + 16` bytes below the entry `rsp` `r`: the pad word, the call's return slot, the callee's
grant (as in `nat_make`). -/
theorem grant_pad_call (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by omega) hd, show dg + 16 - 8 = dg + 8 by omega]
  have hr := r.isLt
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by omega) (by omega), show dg + 8 - 8 = dg by omega]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hb, hc]

/-- The callee's stack facts at the call (`rsp = r - 8`), from the entry's. -/
theorem stk_call {r : BitVec 64} {dg : Nat}
    (hW : X86WP.WrOK (r - BitVec.ofNat 64 (dg + 16)) (dg + 24)) : StackAt dg (r - 8#64 - 8#64) := by
  have hr := r.isLt
  have e : r - 8#64 - 8#64 - BitVec.ofNat 64 dg = r - BitVec.ofNat 64 (dg + 16) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hw : X86WP.WrOK (r - 8#64 - 8#64 - BitVec.ofNat 64 dg) (dg + 8) := by
    rw [e]; exact hW.within (by simp)
  exact ⟨X86WP.RdOK.of_wr hw, hw⟩

/-! ## The refusals of `pow` and `shiftLeft` on small operands (pure) -/

theorem pow_none {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ 4294967295) (h : a ≤ 1 ∨ b = 0 ∨ 8 ≤ maxNat / b) :
    ConLeche.Cached.natOpRefusal maxNat .pow a b = none := by
  simp only [ConLeche.Cached.natOpRefusal, natSizeBytes_small ha, ConLeche.Cached.natCountMax]
  rw [ite_eq_right (by omega), ite_eq_right]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  omega

theorem shl_none {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ 4294967295) (h8 : b / 8 ≤ 134217719) :
    ConLeche.Cached.natOpRefusal maxNat .shiftLeft a b = none := by
  simp only [ConLeche.Cached.natOpRefusal, natSizeBytes_small ha, ConLeche.Cached.natCountMax]
  split
  · rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by simp only [maxNat, ConLeche.Cached.maxNatSizeDefault]; omega)]

set_option hygiene false in
/-- The jump of the dispatch to an operation's block. -/
macro "op_cut " c:term ", " kk:num ", " o:term : tactic => `(tactic| (
  obtain ⟨hs1, hs2, hv1, hv2⟩ := ops_of hok hpok hn1 hn2 hsi' hdx' (by assumption)
  have hoi : opIdx x.op = $kk := op_is hrd (by assumption) (by decide)
  xcut $c
  all_goals first
    | exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hW⟩, opIdx_inj (hoi.trans (rfl : $kk = opIdx $o)),
        hs1, hs2, hv1, hv2, hdi, hsi, hdx⟩
    | (simp only [NodeCells, StoreCells2, BoolCells]; xsep hm)
    | (show 2 ^ 66 + 1 < 2 ^ 66 + 2; omega)))

theorem r_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : Args)
    (R : SepProp) (ra : Int64) (t : MachineData) (hargs : binopC.args x t) (hacc : binopC.acc x t) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hW⟩, hdi, hsi, hdx⟩ := hpre
  obtain ⟨⟨hok, hgok, hpok⟩, hlit, hbools, hop, hh1, hh2, hn1, hn2, hl53⟩ := hargs
  obtain ⟨f1len, flen, f1top, f1bit, f1w⟩ := node_facts hok hpok hn1
  obtain ⟨f2len, -, f2top, f2bit, f2w⟩ := node_facts hok hpok hn2
  obtain ⟨⟨hwS, hwB, -⟩, -, -⟩ := hacc
  rw [← hsaved.2.2.2.2.1] at hwS
  rw [← hsaved.2.2.2.2.2] at hwB
  have hsi' : s.regs.rsi.toBitVec.toNat = x.h1 := by rw [hsi]; exact hh1
  have hdx' : s.regs.rdx.toBitVec.toNat = x.h2 := by rw [hdx]; exact hh2
  have hrd : s.regs.rdi.toBitVec.toNat = opIdx x.op := by rw [hdi]; exact hop
  simp only [NodeCells, StoreCells2, BoolCells]
  xrun hk
  ·
    xcut .big
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hW⟩, hdi, hsi, hdx⟩
    · simp only [NodeCells, StoreCells2, BoolCells]; xsep hm
  · op_cut .sub, 1, .sub
  · op_cut .add, 0, .add
  · op_cut .mul, 2, .mul
  · op_cut .ble, 5, .ble
  · op_cut .div, 6, .div
  · op_cut .mod, 7, .mod
  · op_cut .land, 9, .land
  · op_cut .lor, 10, .lor
  · op_cut .xor, 11, .xor
  · op_cut .shl, 12, .shiftLeft
  · op_cut .shr, 13, .shiftRight
  ·
    obtain ⟨hs1, hs2, hv1, hv2⟩ := ops_of hok hpok hn1 hn2 hsi' hdx' (by assumption)
    have hoi : opIdx x.op = 8 := op_is hrd (by assumption) (by decide)
    xcut .gcd
    all_goals first
      | exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hW⟩, opIdx_inj (hoi.trans (rfl : 8 = opIdx .gcd)), hs1, hs2,
          by rw [← hv1, ← hv2]⟩
      | (simp only [NodeCells, StoreCells2, BoolCells]; xsep hm)
      | omega
  ·
    obtain ⟨hs1, hs2, hv1, hv2⟩ := ops_of hok hpok hn1 hn2 hsi' hdx' (by assumption)
    have hpw : x.op = .pow := pow_of (op_ne hrd (by assumption) (by decide)) (op_ne hrd (by assumption) (by decide))
      (op_ne hrd (by assumption) (by decide)) (op_ne hrd (by assumption) (by decide))
      (op_ne hrd (by assumption) (by decide)) (op_ne hrd (by assumption) (by decide))
      (op_ne hrd (by assumption) (by decide)) (op_ne hrd (by assumption) (by decide))
      (op_ne hrd (by assumption) (by decide)) (op_ne hrd (by assumption) (by decide))
      (op_ne hrd (by assumption) (by decide)) (op_ne hrd (by assumption) (by decide))
      (op_ne hrd (by assumption) (by decide))
    xcut .pow
    all_goals first
      | exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hW⟩, hpw, hs1, hs2, hv1, hv2, hdi, hsi, hdx⟩
      | (simp only [NodeCells, StoreCells2, BoolCells]; xsep hm)
      | omega
  ·
    have hoi : opIdx x.op = 4 := op_is hrd (by assumption) (by decide)
    have hb : x.op = .beq := opIdx_inj (hoi.trans (rfl : 4 = opIdx .beq))
    have hne : (s.regs.rsi.toBitVec == s.regs.rdx.toBitVec) = false := by assumption
    have hn : x.n1 ≠ x.n2 := by
      intro he
      have h12 : x.h1 = x.h2 := by
        rw [← he] at hn2; exact ConLecheX86.Link.node?_inj hok.wf hn1 hn2
      have : s.regs.rsi.toBitVec = s.regs.rdx.toBitVec := BitVec.eq_of_toNat_eq (by rw [hsi', hdx', h12])
      simp [this] at hne
    xend
    exact bin_ret hdg hsp rfl hdf hsaved hkept
      (cells_inr hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
        (opRefusal_other _ _ _ _ (by rw [hb]; intro h; cases h) (by rw [hb]; intro h; cases h))
        (by rw [hb]; rfl) (by simp [hn])) hm
  ·
    have hoi : opIdx x.op = 4 := op_is hrd (by assumption) (by decide)
    have hb : x.op = .beq := opIdx_inj (hoi.trans (rfl : 4 = opIdx .beq))
    have heq : x.n1 = x.n2 := by
      have hr : s.regs.rsi.toBitVec = s.regs.rdx.toBitVec := by assumption
      have h12 : x.h1 = x.h2 := by rw [← hsi', ← hdx', hr]
      rw [h12, hn2] at hn1
      simp at hn1; omega
    xend
    exact bin_ret hdg hsp rfl hdf hsaved hkept
      (cells_inr hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
        (opRefusal_other _ _ _ _ (by rw [hb]; intro h; cases h) (by rw [hb]; intro h; cases h))
        (by rw [hb]; rfl) (by simp [heq])) hm

/-! ## Machine-word facts (pure) -/

omit [XHost] in
theorem mul_fits {a b : BitVec 64} (h : BitVec.ofInt 64 ((a.unsigned * b.unsigned) >>> 64) = 0#64) :
    a.toNat * b.toNat < 2 ^ 64 := by
  rw [X86WP.mul_hi_eq] at h
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at e
  have ha := a.isLt
  have hb := b.isLt
  have hlt : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hb)
  rw [Nat.mod_eq_of_lt hlt] at e
  refine Nat.lt_of_not_le fun hc => ?_
  have := Nat.div_pos hc (Nat.two_pow_pos 64)
  omega

omit [XHost] in
theorem mul_val {a b : BitVec 64} (h : BitVec.ofInt 64 ((a.unsigned * b.unsigned) >>> 64) = 0#64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (mul_fits h)]

omit [XHost] in
theorem low_bit (r : BitVec 64) : (BitVec.setWidth 32 r &&& 1#32).toNat = r.toNat % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.and_one_is_mod]
  omega

omit [XHost] in
theorem even_of {r : BitVec 64} (h : BitVec.setWidth 32 r &&& 1#32 = 0#32) : r.toNat % 2 = 0 := by
  have := congrArg BitVec.toNat h; rw [low_bit] at this; simpa using this

omit [XHost] in
theorem odd_of {r : BitVec 64} (h : (BitVec.setWidth 32 r &&& 1#32 == 0#32) = false) : r.toNat % 2 = 1 := by
  have h2 : BitVec.setWidth 32 r &&& 1#32 ≠ 0#32 := by simpa using h
  have : (BitVec.setWidth 32 r &&& 1#32).toNat ≠ 0 := fun e => h2 (BitVec.eq_of_toNat_eq (by simpa using e))
  rw [low_bit] at this; omega

omit [XHost] in
theorem shr1 (r : BitVec 64) : (r >>> 1).toNat = r.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [XHost] in
theorem shr3 (r : BitVec 64) : (r >>> 3).toNat = r.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [XHost] in
theorem pow_even (b e : Nat) (he : e % 2 = 0) : b ^ e = (b * b) ^ (e / 2) := by
  rw [← Nat.pow_two, ← Nat.pow_mul]; congr 1; omega

omit [XHost] in
theorem pow_odd (b e : Nat) (he : e % 2 = 1) : b ^ e = b * (b * b) ^ (e / 2) := by
  rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_succ']; congr 1; omega

omit [XHost] in
/-- The shift count `cl & 63` of a count at most 63. -/
theorem cnt (r : BitVec 64) (h : (63#64).ult r = false) :
    (BitVec.extractLsb' 0 8 r).toNat &&& 63 = r.toNat := by
  have h1 : r.toNat ≤ 63 := by simpa [BitVec.ult] using h
  rw [BitVec.extractLsb'_toNat]
  simp only [Nat.shiftRight_zero]
  rw [Nat.mod_eq_of_lt (by omega)]
  have key : ∀ k, k < 64 → k &&& 63 = k := by decide
  exact key _ (by omega)

omit [XHost] in
/-- `shlq` lost no bits when shifting back gives the operand. -/
theorem shl_exact {a : BitVec 64} {c : Nat} (h : a <<< c >>> c = a) : (a <<< c).toNat = a.toNat <<< c := by
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    at e ⊢
  have h1 := Nat.mod_le (a.toNat * 2 ^ c) (2 ^ 64)
  have h2 := Nat.div_mul_le_self (a.toNat * 2 ^ c % 2 ^ 64) (2 ^ c)
  rw [e] at h2
  omega

omit [XHost] in
theorem ult_f {a b : BitVec 64} (h : a.ult b = false) : ¬ a.toNat < b.toNat := by simpa [BitVec.ult] using h

omit [XHost] in
theorem ult_t {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by simpa [BitVec.ult] using h

omit [XHost] in
theorem ne0 {a : BitVec 64} (h : (a == 0#64) = false) : a.toNat ≠ 0 := by
  intro e; have : a = 0#64 := BitVec.eq_of_toNat_eq (by simpa using e); simp [this] at h

omit [XHost] in
theorem eq0 {a : BitVec 64} (h : a = 0#64) : a.toNat = 0 := by simp [h]

/-! ## The operations' blocks -/

set_option hygiene false in
/-- A jump to `mk` with the value `hV` (`opValue x.op x.n1 x.n2 = .inl rax`) and the refusal `hR`. -/
macro "to_mk " v:term : tactic => `(tactic| (
  xcut .mk
  all_goals first
    | exact ⟨hK, hR, $v⟩
    | exact hm
    | xsep hm
    | omega))

set_option hygiene false in
macro "to_big" : tactic => `(tactic| (
  xcut .big
  all_goals first
    | exact ⟨hK, hH.1, hH.2.1, hH.2.2⟩
    | exact hm
    | xsep hm
    | omega))

set_option hygiene false in
/-- The end at `cl_reject`. -/
macro "to_rej" : tactic => `(tactic| (
  xend
  exact bin_rej hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
    (by repeat (first | exact any_base | refine any_step ?_))))

set_option hygiene false in
macro "op_open" : tactic => `(tactic| (
  xenter hk
  obtain ⟨hK, hop, hs1, hs2, hax, hcx, hH⟩ := hpre
  have hK' := hK
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hW⟩ := hK'))

theorem r_add {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .add := by
  op_open
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  xrun hk
  · have hc : decide (18446744073709551616 ≤ s.regs.rcx.toBitVec.toNat + s.regs.rax.toBitVec.toNat) = false := by
      assumption
    simp only [decide_eq_false_iff_not] at hc
    have hV : opValue x.op x.n1 x.n2 = .inl (s.regs.rcx.toBitVec + s.regs.rax.toBitVec).toNat := by
      rw [hop]; show Sum.inl _ = Sum.inl _; congr 1; rw [BitVec.toNat_add]; omega
    to_mk hV
  · to_big

theorem r_sub {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .sub := by
  op_open
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  xrun hk
  · have hc := ult_f (by assumption : s.regs.rax.toBitVec.ult s.regs.rcx.toBitVec = false)
    have hV : opValue x.op x.n1 x.n2 = .inl (s.regs.rax.toBitVec - s.regs.rcx.toBitVec).toNat := by
      rw [hop]; show Sum.inl _ = Sum.inl _; congr 1; rw [BitVec.toNat_sub]; omega
    to_mk hV
  · have hc := ult_t (by assumption : s.regs.rax.toBitVec.ult s.regs.rcx.toBitVec = true)
    have hV : opValue x.op x.n1 x.n2 = .inl (0#64).toNat := by
      rw [hop]; show Sum.inl _ = Sum.inl _; congr 1; simp only [BitVec.toNat_ofNat]; omega
    to_mk hV

theorem r_mul {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .mul := by
  op_open
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  xrun hk
  · have hf := mul_val (by assumption :
      BitVec.ofInt 64 ((s.regs.rax.toBitVec.unsigned * s.regs.rcx.toBitVec.unsigned) >>> 64) = 0#64)
    have hV : opValue x.op x.n1 x.n2 = .inl (s.regs.rax.toBitVec * s.regs.rcx.toBitVec).toNat := by
      rw [hop, hf, hax, hcx] <;> rfl
    to_mk hV
  · to_big

theorem r_ble {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (hacc : binopC.acc x t) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .ble := by
  op_open
  obtain ⟨⟨hwS, -, -⟩, -, -⟩ := hacc
  rw [← hsaved.2.2.2.2.1] at hwS
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  simp only [NodeCells, BoolCells]
  xrun hk
  · have hc := ult_f (by assumption : s.regs.rcx.toBitVec.ult s.regs.rax.toBitVec = false)
    have hle : x.n1 ≤ x.n2 := by omega
    xend
    exact bin_ret hdg hsp rfl hdf hsaved hkept
      (cells_inr (b := decide (x.n1 ≤ x.n2)) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hR (by rw [hop] <;> rfl)
        (by simp [hle])) hm
  · have hc := ult_t (by assumption : s.regs.rcx.toBitVec.ult s.regs.rax.toBitVec = true)
    have hle : ¬ x.n1 ≤ x.n2 := by omega
    xend
    exact bin_ret hdg hsp rfl hdf hsaved hkept
      (cells_inr (b := decide (x.n1 ≤ x.n2)) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hR (by rw [hop] <;> rfl)
        (by simp [hle])) hm

theorem r_div {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .div := by
  op_open
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  xrun hk
  case hdx => rfl
  case hd0 => exact fun h => ne0 (a := s.regs.rcx.toBitVec) (by assumption) (eq0 h)
  · have hV : opValue x.op x.n1 x.n2 = .inl (s.regs.rax.toBitVec / s.regs.rcx.toBitVec).toNat := by
      rw [hop, BitVec.toNat_udiv, hax, hcx] <;> rfl
    to_mk hV
  · have hc := eq0 (by assumption : s.regs.rcx.toBitVec = 0#64)
    have hz : x.n2 = 0 := by omega
    have hV : opValue x.op x.n1 x.n2 = .inl (0#64).toNat := by
      rw [hop, hz]; exact congrArg Sum.inl (Nat.div_zero _)
    to_mk hV

theorem r_mod {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : binopC.args x t) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .mod := by
  op_open
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  obtain ⟨hgi, -, -, -, hh1, -, hn1, -, -⟩ := hargs
  obtain ⟨-, -, f1top, -, -⟩ := node_facts hgi.1 hgi.2.2 hn1
  xrun hk
  case hdx => rfl
  case hd0 => exact fun h => ne0 (a := s.regs.rcx.toBitVec) (by assumption) (eq0 h)
  try (case hrok => exact ret_rd hK)
  · have hV : opValue x.op x.n1 x.n2 = .inl (s.regs.rax.toBitVec % s.regs.rcx.toBitVec).toNat := by
      rw [hop, BitVec.toNat_umod, hax, hcx] <;> rfl
    to_mk hV
  ·
    have hc := eq0 (by assumption : s.regs.rcx.toBitVec = 0#64)
    have hz : x.n2 = 0 := by omega
    xend
    exact bin_ret hdg hsp rfl hdf hsaved hkept (cells_h1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hgi hn1 f1top hR
      (by rw [hop, hz]; exact congrArg Sum.inl (Nat.mod_zero _)) hs1
      (by show s.regs.rsi.toBitVec.toNat = x.h1; rw [hH.2.1]; exact hh1)) hm

theorem r_land {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .land := by
  op_open
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  xrun hk
  have hV : opValue x.op x.n1 x.n2 = .inl (s.regs.rax.toBitVec &&& s.regs.rcx.toBitVec).toNat := by
    rw [hop, BitVec.toNat_and, hax, hcx] <;> rfl
  to_mk hV

theorem r_lor {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .lor := by
  op_open
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  xrun hk
  have hV : opValue x.op x.n1 x.n2 = .inl (s.regs.rax.toBitVec ||| s.regs.rcx.toBitVec).toNat := by
    rw [hop, BitVec.toNat_or, hax, hcx] <;> rfl
  to_mk hV

theorem r_xor {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .xor := by
  op_open
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  xrun hk
  have hV : opValue x.op x.n1 x.n2 = .inl (s.regs.rax.toBitVec ^^^ s.regs.rcx.toBitVec).toNat := by
    rw [hop, BitVec.toNat_xor, hax, hcx] <;> rfl
  to_mk hV

theorem r_shl {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : binopC.args x t) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .shl := by
  op_open
  obtain ⟨hgi, -, -, -, hh1, -, hn1, -, -⟩ := hargs
  obtain ⟨-, -, f1top, -, -⟩ := node_facts hgi.1 hgi.2.2 hn1
  xrun hk
  try (case hrok => exact ret_rd hK)
  ·
    have h1 := ult_f (by assumption : (4294967295#64).ult s.regs.rcx.toBitVec = false)
    have h2 := ult_f (by assumption : (134217719#64).ult (s.regs.rcx.toBitVec >>> 3) = false)
    have hc := cnt _ (by assumption : (63#64).ult s.regs.rcx.toBitVec = false)
    have hx : s.regs.rax.toBitVec <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) >>>
        ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) = s.regs.rax.toBitVec := by assumption
    rw [hc] at hx
    rw [shr3] at h2
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1 h2
    have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by
      rw [hop]; exact shl_none hs1 (by omega) (by omega)
    have hV : opValue x.op x.n1 x.n2 =
        .inl (s.regs.rax.toBitVec <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63)).toNat := by
      rw [hop, hc, shl_exact hx, hax, hcx] <;> rfl
    to_mk hV
  ·
    have hz := eq0 (by assumption : s.regs.rax.toBitVec = 0#64)
    have e0 : x.n1 = 0 := by omega
    xend
    exact bin_ret hdg hsp rfl hdf hsaved hkept (cells_h1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hgi hn1 f1top
      (by rw [hop, e0] <;> rfl) (by rw [hop, e0]; exact congrArg Sum.inl (Nat.zero_shiftLeft _)) hs1
      (by show s.regs.rsi.toBitVec.toNat = x.h1; rw [hH.2.1]; exact hh1)) hm
  · to_rej
  · to_rej
  · to_big
  · to_big

theorem r_shr {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .shr := by
  op_open
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  xrun hk
  · have hc := cnt _ (by assumption : (63#64).ult s.regs.rcx.toBitVec = false)
    have hV : opValue x.op x.n1 x.n2 =
        .inl (s.regs.rax.toBitVec >>> ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63)).toNat := by
      rw [hop, hc, BitVec.toNat_ushiftRight, hax, hcx] <;> rfl
    to_mk hV
  · have hc := ult_t (by assumption : (63#64).ult s.regs.rcx.toBitVec = true)
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hc
    have hlt : x.n1 < 2 ^ x.n2 := Nat.lt_of_lt_of_le hs1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hV : opValue x.op x.n1 x.n2 = .inl (0#64).toNat := by
      rw [hop]; show Sum.inl _ = Sum.inl _; congr 1
      show x.n1 >>> x.n2 = (0#64).toNat
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] <;> rfl
    to_mk hV

theorem r_gcd {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .gcd := by
  xenter hk
  obtain ⟨hK, hop, hs1, hs2, hg⟩ := hpre
  have hK' := hK
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hW⟩ := hK'
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; rfl
  xrun hk
  case hdx => rfl
  case hd0 => exact fun h => ne0 (a := s.regs.rax.toBitVec) (by assumption) (eq0 h)
  ·
    have hc := ne0 (a := s.regs.rax.toBitVec) (by assumption)
    have hml := Nat.mod_lt s.regs.rcx.toBitVec.toNat (Nat.pos_of_ne_zero hc)
    xcut .gcd
    all_goals first
      | exact ⟨hK, hop, hs1, hs2, by
          show Nat.gcd (s.regs.rcx.toBitVec % s.regs.rax.toBitVec).toNat s.regs.rax.toBitVec.toNat = _
          rw [BitVec.toNat_umod, ← Nat.gcd_rec]; exact hg⟩
      | exact hm
      | xsep hm
      | (show (s.regs.rcx.toBitVec % s.regs.rax.toBitVec).toNat + 1 < s.regs.rax.toBitVec.toNat + 1
         rw [BitVec.toNat_umod]; omega)
  ·
    have hc := eq0 (by assumption : s.regs.rax.toBitVec = 0#64)
    have hV : opValue x.op x.n1 x.n2 = .inl s.regs.rcx.toBitVec.toNat := by
      rw [hop]; show Sum.inl (Nat.gcd x.n1 x.n2) = _; rw [← hg, hc, Nat.gcd_zero_left]
    to_mk hV

theorem r_pow {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .pow := by
  op_open
  xrun hk
  case hdx => rfl
  case hd0 => exact fun h => ne0 (a := s.regs.rcx.toBitVec) (by assumption) (eq0 h)
  ·
    have h1 := ult_f (by assumption : (4294967295#64).ult s.regs.rcx.toBitVec = false)
    have h3 := ne0 (a := s.regs.rcx.toBitVec) (by assumption)
    have h4 := ult_f (by assumption : (134217728#64 / s.regs.rcx.toBitVec).ult 8#64 = false)
    rw [BitVec.toNat_udiv] at h4
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1 h4
    rw [hcx] at h4
    have hr : ConLeche.Cached.natOpRefusal maxNat .pow x.n1 x.n2 = none :=
      pow_none hs1 (by omega) (Or.inr (Or.inr (show 8 ≤ 134217728 / x.n2 by omega)))
    xcut .powl
    all_goals first
      | exact ⟨hK, hop, hr, by show 1 ≤ s.regs.rcx.toBitVec.toNat; omega,
          by show (1#64).toNat * s.regs.rax.toBitVec.toNat ^ s.regs.rcx.toBitVec.toNat = _
             rw [hax, hcx] <;> simp, hH⟩
      | exact hm
      | xsep hm
      | (show s.regs.rcx.toBitVec.toNat + 1 < 2 ^ 66 + 1; omega)
  · to_rej
  ·
    have h1 := ult_f (by assumption : (4294967295#64).ult s.regs.rcx.toBitVec = false)
    have h2 := ult_f (by assumption : (1#64).ult s.regs.rax.toBitVec = false)
    have h3 := ne0 (a := s.regs.rax.toBitVec) (by assumption)
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1 h2
    have e1 : x.n1 = 1 := by omega
    have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by
      rw [hop]; exact pow_none hs1 (by omega) (Or.inl (by omega))
    have hV : opValue x.op x.n1 x.n2 = .inl (1#64).toNat := by
      rw [hop, e1]; show Sum.inl _ = Sum.inl _; simp
    to_mk hV
  ·
    have h1 := ult_f (by assumption : (4294967295#64).ult s.regs.rcx.toBitVec = false)
    have h2 := eq0 (by assumption : s.regs.rax.toBitVec = 0#64)
    have h3 := eq0 (by assumption : s.regs.rcx.toBitVec = 0#64)
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1
    have e1 : x.n1 = 0 := by omega
    have e2 : x.n2 = 0 := by omega
    have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by
      rw [hop]; exact pow_none hs1 (by omega) (Or.inl (by omega))
    have hV : opValue x.op x.n1 x.n2 = .inl (1#64).toNat := by
      rw [hop, e1, e2] <;> rfl
    to_mk hV
  ·
    have h1 := ult_f (by assumption : (4294967295#64).ult s.regs.rcx.toBitVec = false)
    have h2 := eq0 (by assumption : s.regs.rax.toBitVec = 0#64)
    have h3 := ne0 (a := s.regs.rcx.toBitVec) (by assumption)
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1
    have e1 : x.n1 = 0 := by omega
    have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by
      rw [hop]; exact pow_none hs1 (by omega) (Or.inl (by omega))
    have hV : opValue x.op x.n1 x.n2 = .inl (0#64).toNat := by
      rw [hop, e1]; exact congrArg Sum.inl (Nat.zero_pow (by omega))
    to_mk hV
  ·
    have h1 := ult_f (by assumption : (4294967295#64).ult s.regs.rcx.toBitVec = false)
    have h3 := eq0 (by assumption : s.regs.rcx.toBitVec = 0#64)
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1
    have e2 : x.n2 = 0 := by omega
    have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by
      rw [hop]; exact pow_none hs1 (by omega) (Or.inr (Or.inl e2))
    have hV : opValue x.op x.n1 x.n2 = .inl (1#64).toNat := by
      rw [hop, e2]; exact congrArg Sum.inl (Nat.pow_zero _)
    to_mk hV
  · to_rej

theorem r_powl {k : Nat} (hk : XInfixAt code k) (dg : Nat) (_hdg : dg + 16 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) : (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .powl := by
  xenter hk
  obtain ⟨hK, hop, hr, hc1, hinv, hH⟩ := hpre
  have hK' := hK
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hW⟩ := hK'
  have hR : ConLeche.Cached.natOpRefusal maxNat x.op x.n1 x.n2 = none := by rw [hop]; exact hr
  xrun hk
  ·
    have he := even_of (by assumption : BitVec.setWidth 32 s.regs.rcx.toBitVec &&& 1#32 = 0#32)
    have hn := ne0 (a := s.regs.rcx.toBitVec >>> 1) (by assumption)
    have hf := mul_val (by assumption :
      BitVec.ofInt 64 ((s.regs.r9.toBitVec.unsigned * s.regs.r9.toBitVec.unsigned) >>> 64) = 0#64)
    rw [shr1] at hn
    xcut .powl
    all_goals first
      | exact ⟨hK, hop, hr, by show 1 ≤ (s.regs.rcx.toBitVec >>> 1).toNat; rw [shr1]; omega,
          by show s.regs.r10.toBitVec.toNat * (s.regs.r9.toBitVec * s.regs.r9.toBitVec).toNat ^
                (s.regs.rcx.toBitVec >>> 1).toNat = _
             rw [shr1, hf, ← pow_even _ _ he]; exact hinv, hH⟩
      | exact hm
      | xsep hm
      | (show (s.regs.rcx.toBitVec >>> 1).toNat + 1 < s.regs.rcx.toBitVec.toNat + 1; rw [shr1]; omega)
  ·
    have he := even_of (by assumption : BitVec.setWidth 32 s.regs.rcx.toBitVec &&& 1#32 = 0#32)
    have hz := eq0 (by assumption : s.regs.rcx.toBitVec >>> 1 = 0#64)
    rw [shr1] at hz
    exfalso; omega
  · to_big
  · to_big
  ·
    have ho := odd_of (by assumption : (BitVec.setWidth 32 s.regs.rcx.toBitVec &&& 1#32 == 0#32) = false)
    have hf1 := mul_val (by assumption :
      BitVec.ofInt 64 ((s.regs.r10.toBitVec.unsigned * s.regs.r9.toBitVec.unsigned) >>> 64) = 0#64)
    have hn := ne0 (a := s.regs.rcx.toBitVec >>> 1) (by assumption)
    have hf := mul_val (by assumption :
      BitVec.ofInt 64 ((s.regs.r9.toBitVec.unsigned * s.regs.r9.toBitVec.unsigned) >>> 64) = 0#64)
    rw [shr1] at hn
    xcut .powl
    all_goals first
      | exact ⟨hK, hop, hr, by show 1 ≤ (s.regs.rcx.toBitVec >>> 1).toNat; rw [shr1]; omega,
          by show (s.regs.r10.toBitVec * s.regs.r9.toBitVec).toNat *
                (s.regs.r9.toBitVec * s.regs.r9.toBitVec).toNat ^ (s.regs.rcx.toBitVec >>> 1).toNat = _
             rw [shr1, hf, hf1, Nat.mul_assoc, ← pow_odd _ _ ho]; exact hinv, hH⟩
      | exact hm
      | xsep hm
      | (show (s.regs.rcx.toBitVec >>> 1).toNat + 1 < s.regs.rcx.toBitVec.toNat + 1; rw [shr1]; omega)
  ·
    have hf1 := mul_val (by assumption :
      BitVec.ofInt 64 ((s.regs.r10.toBitVec.unsigned * s.regs.r9.toBitVec.unsigned) >>> 64) = 0#64)
    have hz := eq0 (by assumption : s.regs.rcx.toBitVec >>> 1 = 0#64)
    rw [shr1] at hz
    have h1 : s.regs.rcx.toBitVec.toNat = 1 := by omega
    have hV : opValue x.op x.n1 x.n2 = .inl (s.regs.r10.toBitVec * s.regs.r9.toBitVec).toNat := by
      rw [hop]; show Sum.inl (x.n1 ^ x.n2) = _; rw [hf1, ← hinv, h1, Nat.pow_one]
    to_mk hV
  · to_big

/-! ## The two calls -/

theorem r_mk {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : binopC.args x t) (hacc : binopC.acc x t) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .mk := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hW⟩, hr, hv⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hgi, hlit, -⟩ := hargs
  obtain ⟨hsa, hga, -⟩ := hacc
  rw [← h14, ← h15] at hsa
  simp only [NodeCells]
  rw [grant_pad_call _ _ hdg]
  xrun hk
  xcallH hmk with (⟨x.st, x.img, x.g, s.regs.rax.toBitVec.toNat, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨hgi, hlit, rfl⟩
  case hacc => exact ⟨hsa, hga⟩
  case hstk => exact stk_call hW
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
      SepProp.Satisfies.mono (by repeat (first | exact any_base | refine any_step ?_)) hm'⟩))
  case hret =>
    intro s1 _
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
    · apply sysv_ret_mem (by omega)
      rw [← hsp, grant_pad_call _ _ hdg]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ ra.toBitVec)
        (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (mk_post hr hv (BitVec.isLt _))))) ?_
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, GenMadePost2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hm ⊢
      rw [h14, h15] at hm
      xsep hm

/-- The return after `nat_big`: its post (the same contract) at the call's state is the post at the entry's. -/
theorem big_ret {dg : Nat} {x : Args} {R : SepProp} {ra : Int64} {a : BitVec 64} {t u v w : MachineData} {m}
    (hm : m ⊨ memRegion (a - 16#64) 8 ∗ memRegion (a - 16#64 - BitVec.ofNat 64 dg) dg ∗ binopC.post x u v ∗
      (a ↦₆₄ ra.toBitVec) ∗ memRegion (a - 8#64) 8 ∗ R)
    (h14 : u.regs.r14 = t.regs.r14) (h15 : u.regs.r15 = t.regs.r15) (hax : v.regs.rax = w.regs.rax) :
    m ⊨ (a ↦₆₄ ra.toBitVec) ∗ (memRegion (a - 8#64) 8 ∗ memRegion (a - 16#64) 8 ∗
      memRegion (a - 16#64 - BitVec.ofNat 64 dg) dg) ∗ (binopC.post x t w ∗ R) := by
  have e : binopC.post x u v = binopC.post x t w := post_congr h14 h15 hax
  rw [e] at hm
  xsep hm

theorem r_big {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hbig : binopC.Meets dg (Kraken.Labels.label! "nat_big")) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : binopC.args x t) (hacc : binopC.acc x t) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 16) x R ra t) .big := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hW⟩, hdi, hsi, hdx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hgi, hlit, hbools, hop, hh1, hh2, hn1, hn2, hl53⟩ := hargs
  obtain ⟨hsa, hga, hla⟩ := hacc
  rw [← h14, ← h15] at hsa
  rw [grant_pad_call _ _ hdg]
  xrun hk
  xcallH hbig with x
  case hd => omega
  case hmem =>
    simp only [binopC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    exact ⟨hgi, hlit, hbools, by rw [hdi]; exact hop, by rw [hsi]; exact hh1, by rw [hdx]; exact hh2, hn1, hn2,
      hl53⟩
  case hacc => exact ⟨hsa, hga, hla⟩
  case hstk => exact stk_call hW
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      SepProp.Satisfies.mono (by repeat (first | exact any_base | refine any_step ?_)) hm'⟩))
  case hret =>
    intro s1 _
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
    · apply sysv_ret_mem (by omega)
      rw [← hsp, grant_pad_call _ _ hdg]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
      exact big_ret hm h14 h15 rfl

/-! ## `nat_binop` meets `binopC` -/

theorem binop_meets_code {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hbig : binopC.Meets dg (Kraken.Labels.label! "nat_big")) :
    binopC.Meets (dg + 16) (Kraken.Labels.label! "nat_binop") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts dg x R ra t).runs_label
    (fun
      | .entry => r_entry hk dg hdg x R ra t hargs hacc
      | .add => r_add hk dg hdg x R ra t | .sub => r_sub hk dg hdg x R ra t | .mul => r_mul hk dg hdg x R ra t
      | .ble => r_ble hk dg hdg x R ra t hacc | .div => r_div hk dg hdg x R ra t
      | .mod => r_mod hk dg hdg x R ra t hargs
      | .land => r_land hk dg hdg x R ra t | .lor => r_lor hk dg hdg x R ra t | .xor => r_xor hk dg hdg x R ra t
      | .shl => r_shl hk dg hdg x R ra t hargs | .shr => r_shr hk dg hdg x R ra t
      | .pow => r_pow hk dg hdg x R ra t | .gcd => r_gcd hk dg hdg x R ra t | .powl => r_powl hk dg hdg x R ra t
      | .mk => r_mk hk dg hdg hmk x R ra t hargs hacc | .big => r_big hk dg hdg hbig x R ra t hargs hacc)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hstk.2⟩, rfl, rfl, rfl⟩ hmem

theorem nat_binop_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_binop k) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hbig : binopC.Meets dg (Kraken.Labels.label! "nat_big")) :
    binopC.Meets (dg + 16) (Kraken.Labels.label! "nat_binop") :=
  binop_meets_code (code_eq_text ▸ hk) dg hdg hmk hbig

end ConLecheX86.F2.Prove.Nat.Binop
