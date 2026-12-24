import ConLecheX86.F2.Prove.Walk.LrTopCode
import ConLecheX86.Hand.Lx.PoolIntern
import ConLecheX86.Hand.Lx.Na

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)
open ConLecheX86.Hand.Lx (poolBase PoolOK PoolGot PoolExt RecOK bumpOf idxCell recN namesAt poolRec0 poolBytes poolLimit poolIdxN NaP NaEnt naKey naVal naOff poolExt_na)
open ConLecheX86.Hand.Lx.PoolIntern (pm MW ult_t ult_f and_mask off_eq rdBase rdPool npc_ea npc_eq32 got_found ap_add_toNat ap_lit_toNat)

namespace ConLecheX86.F2.Prove.Walk.LrTopPool

/-- The ghosts of the loops: the state at `inst_lr__nh`, LX's base word, the pool's words, the count and the names, the frame. -/
structure PA where
  t : MachineData
  lxb : BitVec 64
  pws : List (BitVec 64)
  n : Nat
  ks : List Handle
  F : SepProp
  /-- the constant's node, as its word stands in the frame -/
  Lw : BitVec 64
  /-- its name's handle -/
  nm : BitVec 32
  /-- the installed constants' level names, by the name's handle -/
  nmOf : Handle → Option (List Handle)

/-- The name as a word. -/
def PA.key (a : PA) : BitVec 64 := BitVec.setWidth 64 a.nm

/-- The number of the name's entry in NA. -/
def PA.ix (a : PA) : Nat := ((BitVec.setWidth 32 (a.key + a.key)) &&& 65520#32).toNat / 16

/-- The pool with the note: the name, and the address `v`. -/
def PA.noted (a : PA) (v : BitVec 64) : List (BitVec 64) := (a.pws.set (naOff + 2 * a.ix) a.key).set (naOff + 2 * a.ix + 1) v

/-- The registers the loops leave as they were (`rax rbx rcx rdx r8` and the status flags are free). -/
def Kept (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧
    s.regs.r11 = t.regs.r11 ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.zmms = t.zmms ∧ s.df = t.df

theorem Kept.r9 {t s : MachineData} (h : Kept t s) : s.regs.r9 = t.regs.r9 := h.2.2.1
theorem Kept.r10 {t s : MachineData} (h : Kept t s) : s.regs.r10 = t.regs.r10 := h.2.2.2.1
theorem Kept.r14 {t s : MachineData} (h : Kept t s) : s.regs.r14 = t.regs.r14 := h.2.2.2.2.2.2.2.2.2.1
theorem Kept.r15 {t s : MachineData} (h : Kept t s) : s.regs.r15 = t.regs.r15 := h.2.2.2.2.2.2.2.2.2.2.1
theorem Kept.rsp {t s : MachineData} (h : Kept t s) : s.regs.rsp = t.regs.rsp := h.2.2.2.2.2.1
theorem Kept.refl (t : MachineData) : Kept t t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans' {t s S : MachineData} (h2 : Kept t s) (h1 : Kept s S) : Kept t S := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h2
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7, a8.trans b8,
    a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12, a13.trans b13⟩

variable [XHost]

/-- The names' reads: `ks[i]` at `r9 + 4i`. -/
def KsRd (a : PA) : Prop :=
  ∀ (Q : SepProp) (i : Nat) (w : BitVec 64), i < a.n → w.toNat = i →
    RdOK (a.t.regs.r9.toBitVec + w * 4#64) 4 ∧
      MemRd (Satisfies (Q ∗ a.F)) (a.t.regs.r9.toBitVec + w * 4#64) .W32 (BitVec.ofNat 32 (a.ks.getD i 0))

/-- The reads of the constant's node and of its name. -/
def NmRd (a : PA) : Prop :=
  ∀ Q : SepProp, (RdOK (a.t.regs.rsp.toBitVec + 56#64) 8 ∧ MemRd (Satisfies (Q ∗ a.F)) (a.t.regs.rsp.toBitVec + 56#64) .W64 a.Lw) ∧
    RdOK (a.t.regs.r15.toBitVec + a.Lw * 4#64 + 8#64) 4 ∧ MemRd (Satisfies (Q ∗ a.F)) (a.t.regs.r15.toBitVec + a.Lw * 4#64 + 8#64) .W32 a.nm

/-- The facts of the ghosts. -/
def Facts (a : PA) : Prop :=
  1 ≤ a.n ∧ a.n < 2 ^ 32 ∧ a.ks.length = a.n ∧ (∀ i, i < a.n → a.ks.getD i 0 < 2 ^ 32) ∧
    PoolOK (poolBase a.lxb) a.pws ∧ RdOK (a.t.regs.r14.toBitVec + 3632#64) 8 ∧
    RdOK (poolBase a.lxb) poolBytes ∧ KsRd a ∧ a.t.regs.r10.toBitVec.toNat = a.n

/-- The facts of the note. -/
structure NFacts (a : PA) : Prop where
  rd : NmRd a
  wr : WrOK (poolBase a.lxb) poolBytes
  base : a.lxb = a.t.regs.r14.toBitVec + 301989888#64
  na : NaP a.nmOf (poolBase a.lxb) a.pws
  name : a.nmOf a.nm.toNat = some a.ks
  nz : a.nm ≠ 0#32

/-- The read of the stack limit, from every pool. -/
def LimRd (a : PA) (lim : BitVec 64) : Prop :=
  RdOK (a.t.regs.r14.toBitVec + 56#64) 8 ∧ ∀ Q : SepProp, MemRd (Satisfies (Q ∗ a.F)) (a.t.regs.r14.toBitVec + 56#64) .W64 lim

/-- The pool behind the look: that of the start, or with the note. -/
def PoolNow (a : PA) (pws : List (BitVec 64)) : Prop := PoolOK (poolBase a.lxb) pws ∧ PoolExt a.pws pws ∧ NaP a.nmOf (poolBase a.lxb) pws

/-- The loops' end, at `inst_lr__pin`. -/
def post (a : PA) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "inst_lr__pin" ∧ Kept a.t st.data ∧ ∃ pws, PoolNow a pws ∧
    Satisfies (pm a.t.regs.r14.toBitVec a.lxb pws a.F) st.data.dmem ∧
    (st.data.regs.rbx.toBitVec = 0#64 ∨
      ∃ pa, PoolGot (poolBase a.lxb) pws pws a.n a.ks pa ∧
        st.data.regs.rbx.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (4 * pa))

theorem NFacts.now {a : PA} (h : NFacts a) (hp : PoolOK (poolBase a.lxb) a.pws) : PoolNow a a.pws := ⟨hp, ConLecheX86.Hand.Lx.poolExt_refl _, h.na⟩

inductive Cut
  | names
  | nh (i : Nat)
  | npc (off i : Nat)
  | nopool

def cuts (a : PA) : Cuts Cut where
  lab
    | .names => "inst_lr__names"
    | .nh _ => "inst_lr__nh"
    | .npc _ _ => "inst_lr__npc"
    | .nopool => "inst_lr__nopool"
  pre
    | .names => fun s => Kept a.t s
    | .nh i => fun s => Kept a.t s ∧ s.regs.rcx.toBitVec.toNat = i ∧ i < a.n
    | .npc off i => fun s => Kept a.t s ∧ RecOK (poolBase a.lxb) a.pws (bumpOf a.pws) off ∧ recN a.pws off = a.n ∧
        s.regs.rbx.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (off + 4) ∧ s.regs.rcx.toBitVec.toNat = i ∧
        i < a.n ∧ ∀ i', i' < i → u32Of a.pws (off / 4 + 1 + i') = a.ks.getD i' 0
    | .nopool => fun s => Kept a.t s
  mem _ := fun s => Satisfies (pm s.regs.r14.toBitVec a.lxb a.pws a.F)
  meas
    | .names => fun _ => 2 * MW + a.n + 1
    | .nh i => fun _ => 2 * MW + (a.n - i)
    | .npc _ i => fun _ => MW + (a.n - i)
    | .nopool => fun _ => 0

/-- The name `ks[i]`, from every pool. -/
theorem rdKs {a : PA} (hks : KsRd a) (S : BitVec 64) {i : Nat} {w : BitVec 64} (hi : i < a.n) (hw : w.toNat = i) :
    MemRd (Satisfies (pm S a.lxb a.pws a.F)) (a.t.regs.r9.toBitVec + w * 4#64) .W32 (BitVec.ofNat 32 (a.ks.getD i 0)) :=
  (hks (((S + 3632#64) ↦₆₄ a.lxb) ∗ (poolBase a.lxb ↦₆₄* a.pws)) i w hi hw).2

/-! ## The entry of the names' places -/

theorem ix_lt (a : PA) : a.ix < 4096 := by
  unfold PA.ix
  rw [BitVec.toNat_and]
  have : (BitVec.setWidth 32 (a.key + a.key)).toNat &&& (65520#32).toNat ≤ 65520 := Nat.and_le_right
  lia

theorem and_mask16 (y : Nat) : (y &&& 65520) % 16 = 0 := by
  rw [← Nat.and_two_pow_sub_one_eq_mod _ 4, Nat.and_assoc]
  have : (65520 &&& (2 ^ 4 - 1)) = 0 := by decide
  rw [this, Nat.and_zero]

/-- The entry's offset. -/
theorem ix_off (a : PA) : BitVec.setWidth 64 (BitVec.setWidth 32 (a.key + a.key) &&& 65520#32) = BitVec.ofNat 64 (16 * a.ix) := by
  unfold PA.ix
  generalize BitVec.setWidth 32 (a.key + a.key) = y
  have h1 := and_mask16 y.toNat
  have h0 : y.toNat &&& 65520 ≤ 65520 := Nat.and_le_right
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_and, show (65520#32).toNat = 65520 from rfl]
  lia

/-- A word of the pool read. -/
theorem rdWord {S lxb ea : BitVec 64} {W : List (BitVec 64)} {F : SepProp} {j : Nat} (hea : (ea - poolBase lxb).toNat = 8 * j) (hj : j < W.length) :
    MemRd (Satisfies (pm S lxb W F)) ea .W64 (W.getD j 0#64) := by
  have h := X86WP.Heap.MemRd.of_words64_in_at (w := .W64) (P := pm S lxb W F) (F := ((S + 3632#64) ↦₆₄ lxb) ∗ F)
    (by rw [ConLecheX86.Hand.Lx.PoolIntern.pm_pool]; exact entails_refl _) hea (by simp only [Width.bytes]; lia) (by lia)
  rw [show 8 * j / 8 = j by lia, show 8 * (8 * j % 8) = 0 by lia, BitVec.ushiftRight_zero] at h
  exact h

/-- A word of the pool written. -/
theorem wrWord {S lxb ea : BitVec 64} {W : List (BitVec 64)} {F : SepProp} {j : Nat} {v : BitVec 64} (hea : (ea - poolBase lxb).toNat = 8 * j) (hj : j < W.length) :
    MemWr (Satisfies (pm S lxb W F)) ea .W64 v (Satisfies (pm S lxb (W.set j v) F)) := by
  have h := MemWr.of_words64_word64 (P := pm S lxb W F) (F := ((S + 3632#64) ↦₆₄ lxb) ∗ F) (a := poolBase lxb) (ws := W) (j := j) (v := v)
    (by rw [ConLecheX86.Hand.Lx.PoolIntern.pm_pool]; exact entails_refl _) hj
  have e : ea = poolBase lxb + BitVec.ofNat 64 (8 * j) := by
    apply BitVec.eq_of_toNat_eq
    have h1 := (poolBase lxb).isLt
    have h2 := ea.isLt
    rw [BitVec.toNat_sub] at hea
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  rw [e, ConLecheX86.Hand.Lx.PoolIntern.pm_pool S lxb (W.set j v) F]
  exact h

/-- An address of NA, from the pool's base. -/
theorem na_ea {S lxb o : BitVec 64} {i c : Nat} (hb : lxb = S + 301989888#64) (hi : i < 4096) (hc : c < 16777216) (ho : o = 318767104#64 + BitVec.ofNat 64 c) :
    (S + BitVec.ofNat 64 (16 * i) + o - poolBase lxb).toNat = 16 * i + c := by
  have h1 : poolBase lxb = S + 318767104#64 := by
    unfold poolBase
    rw [hb, BitVec.add_assoc, show (301989888#64 : BitVec 64) + BitVec.ofNat 64 ConLecheX86.Hand.Lx.poolBytes = 318767104#64 by decide]
  have h2 : S + BitVec.ofNat 64 (16 * i) + o - poolBase lxb = BitVec.ofNat 64 (16 * i + c) := by
    rw [h1, ho, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (16 * i) = y
    generalize BitVec.ofNat 64 c = z
    generalize (318767104#64 : BitVec 64) = K
    rw [show S + y + (K + z) = (y + z) + (S + K) by ac_rfl, BitVec.add_sub_cancel]
  rw [h2, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by lia)

/-- **The entry's two words**: where they stand, that they may be read, and that a write to them changes these words of the pool. -/
theorem na_cells {a : PA} {S : BitVec 64} (hb : a.lxb = S + 301989888#64) (hlen : a.pws.length = 2097152) :
    (S + BitVec.ofNat 64 (16 * a.ix) + 335478784#64 - poolBase a.lxb).toNat = 8 * (naOff + 2 * a.ix) ∧
      (S + BitVec.ofNat 64 (16 * a.ix) + 335478792#64 - poolBase a.lxb).toNat = 8 * (naOff + 2 * a.ix + 1) ∧
      MemRd (Satisfies (pm S a.lxb a.pws a.F)) (S + BitVec.ofNat 64 (16 * a.ix) + 335478784#64) .W64 (naKey a.pws a.ix) ∧
      MemRd (Satisfies (pm S a.lxb a.pws a.F)) (S + BitVec.ofNat 64 (16 * a.ix) + 335478792#64) .W64 (naVal a.pws a.ix) := by
  have hi := ix_lt a
  have hoff : naOff = 2088960 := rfl
  have e0 : (S + BitVec.ofNat 64 (16 * a.ix) + 335478784#64 - poolBase a.lxb).toNat = 8 * (naOff + 2 * a.ix) := by
    rw [na_ea (c := 16711680) hb hi (by decide) (by decide), hoff]; lia
  have e8 : (S + BitVec.ofNat 64 (16 * a.ix) + 335478792#64 - poolBase a.lxb).toNat = 8 * (naOff + 2 * a.ix + 1) := by
    rw [na_ea (c := 16711688) hb hi (by decide) (by decide), hoff]; lia
  exact ⟨e0, e8, rdWord e0 (by lia), rdWord e8 (by lia)⟩

/-- **The entry's record**: an entry with the call's name gives the address of a record under the bump; when its count is the call's, its names are the call's. -/
theorem na_rec {a : PA} (hn : NFacts a) (hpok : PoolOK (poolBase a.lxb) a.pws) (hkl : a.ks.length = a.n) (hkey : naKey a.pws a.ix = BitVec.setWidth 64 a.nm) :
    ∃ pa, naVal a.pws a.ix = poolBase a.lxb + BitVec.ofNat 64 (4 * pa) ∧ (naVal a.pws a.ix - 4#64 - poolBase a.lxb).toNat = 4 * (pa - 1) ∧ pa - 1 < 4177920 ∧
      (u32Of a.pws (pa - 1) = a.n → PoolGot (poolBase a.lxb) a.pws a.pws a.n a.ks pa) := by
  have hnz : BitVec.setWidth 64 a.nm ≠ 0#64 := fun h => hn.nz (by
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    have h2 := a.nm.isLt
    rw [BitVec.toNat_setWidth] at this
    simp only [BitVec.toNat_ofNat] at this ⊢; lia)
  have hent := hn.na a.ix (ix_lt a) (by rw [hkey]; exact hnz)
  rw [hkey] at hent
  have htn : (BitVec.setWidth 64 a.nm).toNat = a.nm.toNat := by rw [BitVec.toNat_setWidth]; have := a.nm.isLt; lia
  obtain ⟨pa, hv, hpa1, hrec, hnames⟩ := hent.use (ks := a.ks) (n := a.n) (L := a.ks) (by rw [htn]; exact hn.name) rfl
  obtain ⟨hr0, hr4, hrb, hrl⟩ := id hrec
  have hbump : bumpOf a.pws ≤ 16711680 := by
    rcases hpok.2.1 with h0 | ⟨_, h1, _⟩
    · simp only [poolRec0] at hr0; lia
    · simpa only [poolLimit] using h1
  have em : (naVal a.pws a.ix - 4#64 - poolBase a.lxb).toNat = 4 * (pa - 1) := by
    rw [hv]
    have e : poolBase a.lxb + BitVec.ofNat 64 (4 * pa) - 4#64 - poolBase a.lxb = BitVec.ofNat 64 (4 * (pa - 1)) := by
      rw [show 4 * pa = 4 * (pa - 1) + 4 by lia, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (4 * (pa - 1)) = y; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat]; lia
  refine ⟨pa, hv, em, by lia, fun hu => ?_⟩
  have hrn : recN a.pws (4 * (pa - 1)) = a.n := by unfold recN; rw [show 4 * (pa - 1) / 4 = pa - 1 by lia]; exact hu
  exact ⟨ConLecheX86.Hand.Lx.poolExt_refl _, hpok, hpa1, hrec, hrn, by rw [hnames hrn, List.take_of_length_le (by lia)]⟩

theorem na_note {a : PA} (hn : NFacts a) (hpok : PoolOK (poolBase a.lxb) a.pws) (hkl : a.ks.length = a.n) (hn1 : 1 ≤ a.n) {pa : Nat}
    (hg : PoolGot (poolBase a.lxb) a.pws a.pws a.n a.ks pa) :
    PoolNow a (a.noted (poolBase a.lxb + BitVec.ofNat 64 (4 * pa))) ∧
      PoolGot (poolBase a.lxb) (a.noted (poolBase a.lxb + BitVec.ofNat 64 (4 * pa))) (a.noted (poolBase a.lxb + BitVec.ofNat 64 (4 * pa))) a.n a.ks pa := by
  obtain ⟨-, -, g1, g2, g3, g4⟩ := hg
  have htn : a.key.toNat = a.nm.toNat := by unfold PA.key; rw [BitVec.toNat_setWidth]; have := a.nm.isLt; lia
  have he : NaEnt a.nmOf (poolBase a.lxb) a.pws a.key (poolBase a.lxb + BitVec.ofNat 64 (4 * pa)) :=
    ⟨a.ks, pa, a.n, by rw [htn]; exact hn.name, rfl, g1, g2, g3, hn1, by lia, by rw [g4, List.take_of_length_le (by lia)]⟩
  have hx := poolExt_na hpok (i := a.ix) a.key (poolBase a.lxb + BitVec.ofNat 64 (4 * pa))
  obtain ⟨e1, e2, e3⟩ := ConLecheX86.Hand.Lx.namesAt_poolExt hx g2
  have hp' : PoolOK (poolBase a.lxb) (a.noted (poolBase a.lxb + BitVec.ofNat 64 (4 * pa))) := ConLecheX86.Hand.Lx.poolOK_na hpok _ _
  refine ⟨⟨hp', hx, hn.na.put hpok he⟩, ConLecheX86.Hand.Lx.poolExt_refl _, hp', g1, e3, e1.trans g3, ?_⟩
  have e := e2
  unfold ConLecheX86.Hand.Lx.recNames at e
  rw [e1, g3, show 4 * (pa - 1) / 4 + 1 = pa by lia, g4] at e
  exact e

end ConLecheX86.F2.Prove.Walk.LrTopPool
