import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 tagOf pack fld)
open ConLecheX86.Prove.F10.B3 (rd_lp rd_tag rd_fields rd_live node_of_decodeL tag8_eq_iff pack_lo32 pack_hi32
  decodeL_param_view)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinEq.Eql
open_if_ns ConLecheX86.Prove.F9.PinEq.Eql ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

macro "homega" : tactic => `(tactic| ((try delta Handle at *) <;> omega))

/-- The tag numbers of the level nodes (this module's copy of the level rows of `tagOf`, tied to it by `rfl`). -/
def tlv : NodeL → Nat
  | .zero => 16 | .succ _ => 17 | .max .. => 18 | .imax .. => 19 | .param _ => 20

omit [XHost] in
theorem tagOf_l (v : NodeL) : tagOf (.l v) = tlv v := by cases v <;> rfl

omit [XHost] in
/-- A level node lies in the arena units (six units), the arena has at most `2 ^ 32` units; in `Nat`. -/
theorem live_l {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle} {v : NodeL}
    (hv : st.node? h = some (.l v)) : 2 ≤ h ∧ h + 6 ≤ us.length ∧ us.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  have h5 := har.len
  have h6 : ent.node.units = 6 := by rw [hev]; cases v <;> rfl
  rw [h6] at h1
  simp only [Handle] at *
  omega

omit [XHost] in
/-- The tag byte of a live node: byte 0 of its header unit. -/
theorem rd_tag2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (tagOf v) := by
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  have ht : ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt us h) 0 8 = tagOf v := by rw [← hev]; exact (har.node h ent hent).1.tag
  have hl := (us.getD h 0#32).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← ht]
  simp only [ConLecheX86.Prove.Store.fld, ConLecheX86.Prove.Store.hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one, Nat.shiftRight_zero]
  show (us.getD h 0#32).toNat % 2 ^ 8 = (us.getD h 0#32).toNat % 2 ^ 64 % 2 ^ 8 % 2 ^ 8
  omega

omit [XHost] in
/-- The tag byte of a live node read through the 64-bit load at the node (`movq (%r15,%rsi,4)`, then `%al`). -/
theorem rd_tag2q {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    BitVec.setWidth 8 (ConLecheX86.Prove.Store.u64At us h) = BitVec.ofNat 8 (tagOf v) := by
  rw [← rd_tag2 har hv]
  apply BitVec.eq_of_toNat_eq
  have h0 := (us.getD h 0).isLt
  have h1 := (us.getD (h + 1) 0).isLt
  simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.u64At]
  rw [BitVec.toNat_append_eq_mul_add]
  show ((us.getD (h + 1) 0).toNat * 2 ^ 32 + (us.getD h 0).toNat) % 2 ^ 8 = (us.getD h 0).toNat % 2 ^ 8
  omega

omit [XHost] in
/-- The F_LPARAM bit (bit 9 of the header unit) is the store's `hasLP`; the header unit is the low half of the
64-bit load at the node. -/
theorem rd_lp2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    (BitVec.setWidth 32 (ConLecheX86.Prove.Store.u64At us h) &&& 512#32 = 0#32) ↔ st.hasLP h = false := by
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  have hlp : (ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt us h) 9 1 = 1) = (ent.hdr.lp = true) := (har.node h ent hent).1.lp
  have hh : st.hasLP h = ent.hdr.lp := by
    simp [Store.hasLP, Store.hdrD, Store.hdr?, hent]
  have e : BitVec.setWidth 32 (ConLecheX86.Prove.Store.u64At us h) =
      BitVec.setWidth 32 (ConLecheX86.Prove.Store.hdrAt us h) := by
    apply BitVec.eq_of_toNat_eq
    have h0 := (us.getD h 0).isLt
    have h1 := (us.getD (h + 1) 0).isLt
    simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.u64At, ConLecheX86.Prove.Store.hdrAt]
    rw [BitVec.toNat_append_eq_mul_add]
    omega
  rw [e, ConLecheX86.Prove.F10.B3.rd_and512_iff, hh, hlp]
  simp

omit [XHost] in
/-- The field units of a live node. -/
theorem rd_fields2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : FieldsOK2 us h v := by
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  rw [← hev]; exact (har.node h ent hent).2

abbrev CB (n : Nat) := pinBelow Store.decodeL Store.pinEqL subL n

inductive Cut | entry | pj

/-- What the scan keeps of the entry. -/
def PK (n : Nat) (x : PArgs Level) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ eqlC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.rdx.toBitVec = x.M ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ MapOK x.st x.hs x.lw x.aP x.oR x.lp x.lr x.np x.nr ∧
  x.st.decodeL x.r = some x.er ∧ x.st.decodeL x.p = some x.ep ∧ x.lo.toNat + 48 ≤ x.lim.toNat ∧ x.p < n

/-- The parameter case: both nodes `param`, their names in `rdi` (record) and `rsi` (pin), `k` in `rcx`, `LP` in
`r8`. -/
def PV (x : PArgs Level) (s : MachineData) (a b : Nat) : Prop :=
  x.st.viewL? x.r = some (.param a) ∧ x.st.viewL? x.p = some (.param b) ∧
  s.regs.rdi.toBitVec.toNat = a ∧ s.regs.rsi.toBitVec.toNat = b ∧
  s.regs.rcx.toBitVec = BitVec.ofNat 64 x.lp.length ∧
  s.regs.r8.toBitVec = x.S + 8192#64 + BitVec.ofNat 64 (4 * x.aP)

def cuts (n : Nat) (x : PArgs Level) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pin_eql"
    | .pj => "pin_eql__pj"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (CB n).args x s ∧ eqlC.acc x s ∧
        X86WP.RdOK s.regs.rsp.toBitVec 8
    | .pj => fun s => PK n x t s ∧ ∃ a b, PV x s a b ∧ s.regs.rax.toBitVec.toNat ≤ x.lp.length ∧
        ∀ j (hj : j < x.lp.length), j < s.regs.rax.toBitVec.toNat → x.lp[j] ≠ b
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (eqlC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .pj => fun s => x.lp.length + 1 - s.regs.rax.toBitVec.toNat

omit [XHost] in
theorem idx8 {r : BitVec 64} {f : Nat} (hr : r.toNat = f) (hf : f < 2 ^ 32) : (r * 8#64).toNat / 8 = f := by
  rw [BitVec.toNat_mul, hr, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem idx8p {r : BitVec 64} {f : Nat} (c : Nat) (hr : r.toNat = f) (hf : f < 2 ^ 32) (hc : c < 2 ^ 32) :
    (r * 8#64 + BitVec.ofNat 64 c).toNat = 8 * f + c := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, hr]; simp only [BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem setz_val (b : Bool) : (0#64).replaceLow (BitVec.ofNat 8 b.toNat) = if b = true then 1#64 else 0#64 := by
  cases b <;> rfl

omit [XHost] in
theorem beq_bv {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) : (a == b) = decide (x = y) := by
  by_cases h : x = y
  · subst h; have : a = b := BitVec.eq_of_toNat_eq (ha.trans hb.symm); simp [this]
  · have : a ≠ b := fun e => h (ha.symm.trans ((congrArg BitVec.toNat e).trans hb)); simp [this, h]

omit [XHost] in
theorem beq_bv32 {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (hx : x < 2 ^ 32)
    (hy : y < 2 ^ 32) : (BitVec.setWidth 32 a == BitVec.setWidth 32 b) = decide (x = y) := by
  have e1 : (BitVec.setWidth 32 a).toNat = x := by rw [BitVec.toNat_setWidth, ha]; omega
  have e2 : (BitVec.setWidth 32 b).toNat = y := by rw [BitVec.toNat_setWidth, hb]; omega
  by_cases h : x = y
  · subst h; have : BitVec.setWidth 32 a = BitVec.setWidth 32 b := BitVec.eq_of_toNat_eq (e1.trans e2.symm)
    simp [this]
  · have : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b := fun e =>
      h (e1.symm.trans ((congrArg BitVec.toNat e).trans e2))
    simp [this, h]

omit [XHost] in
theorem any2 {A B R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ (B ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem ret_mem {a v : BitVec 64} {Q : SepProp} {m : Mem 64} (hm : m ⊨ (a ↦₆₄ v) ∗ Q) :
    m ⊨ (a ↦₆₄ v) ∗ memRegion (a - BitVec.ofNat 64 0) 0 ∗ Q := by
  rw [memRegion_zero, SepProp.emp_sepConj]; exact hm

omit [XHost] in
theorem hi32_of {w : BitVec 64} {a b : Nat} (hw : w = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> (8 * 4)))).toNat = b := by
  rw [hw, show 8 * 4 = 32 from rfl, pack_hi32 ha hb, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem lo32_of {w : BitVec 64} {a b : Nat} (hw : w = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = a := by
  rw [hw, pack_lo32 ha hb, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem tag_eq_of {w : BitVec 64} {v : ConLecheX86.Model.Node} {c : Nat}
    (hw : BitVec.setWidth 8 w = BitVec.ofNat 8 (tagOf v))
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 c) (hc : c < 256) : tagOf v = c := by
  rw [hw] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  have h1 := ConLecheX86.Prove.F10.B3.rd_tagOf_lt v
  omega

omit [XHost] in
theorem tag32_eq_iff (v w : ConLecheX86.Model.Node) :
    BitVec.setWidth 32 (BitVec.ofNat 8 (tagOf v)) = BitVec.setWidth 32 (BitVec.ofNat 8 (tagOf w)) ↔
      tagOf v = tagOf w := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at e
    have h1 := ConLecheX86.Prove.F10.B3.rd_tagOf_lt v
    have h2 := ConLecheX86.Prove.F10.B3.rd_tagOf_lt w
    omega
  · intro h; rw [h]

omit [XHost] in
theorem below8 {lo T : BitVec 64} (h : lo.toNat + 8 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion lo ((T - 8#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e : (T - 8#64).toNat = T.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) h, e]

omit [XHost] in
theorem sub_sub8 {T : BitVec 64} {a b : Nat} (hab : a + 8 = b) (_hb : b < 2 ^ 64) (_h : b ≤ T.toNat) :
    T - BitVec.ofNat 64 a - 8#64 = T - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem toNat_subk {T : BitVec 64} {a : Nat} (h : a ≤ T.toNat) : (T - BitVec.ofNat 64 a).toNat = T.toNat - a := by
  have hT := T.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- The four 8-byte frames below `T` cut from the stack area. -/
theorem frame_split {lo T : BitVec 64} (h : lo.toNat + 32 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion lo ((T - 32#64).toNat - lo.toNat) := by
  rw [below8 (by homega), below8 (T := T - 8#64) (by rw [toNat_subk (a := 8) (by homega)]; omega),
    sub_sub8 (a := 8) (b := 16) rfl (by decide) (by homega),
    below8 (T := T - 16#64) (by rw [toNat_subk (a := 16) (by homega)]; omega),
    sub_sub8 (a := 16) (b := 24) rfl (by decide) (by homega),
    below8 (T := T - 24#64) (by rw [toNat_subk (a := 24) (by homega)]; omega),
    sub_sub8 (a := 24) (b := 32) rfl (by decide) (by homega)]

omit [XHost] in
theorem sub_24_8 {T : BitVec 64} (_h : 32 ≤ T.toNat) : T - 24#64 - 8 = T - 32#64 := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  show (2 ^ 64 - 8 + ((2 ^ 64 - 24 % 2 ^ 64 + T.toNat) % 2 ^ 64)) % 2 ^ 64 = _
  omega

omit [XHost] in
/-- **A frame of three saved words given back**: the return cell, the three cells and the callee's return cell
below `T`, and the cells of the call with the stack area below the frame, make the cells with the whole stack
area again. -/
theorem join3 {lo T ra v1 v2 v3 : BitVec 64} {A1 A2 A3 A4 A5 A6 A7 R : SepProp} (hT : lo.toNat + 32 ≤ T.toNat) :
    (T ↦₆₄ ra) ∗ ((T - 8#64) ↦₆₄ v1) ∗ ((T - 16#64) ↦₆₄ v2) ∗ ((T - 24#64) ↦₆₄ v3) ∗ memRegion (T - 32#64) 8 ∗
      (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ memRegion lo ((T - 32#64).toNat - lo.toNat)) ∗ R ⊢
    (T ↦₆₄ ra) ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ memRegion lo (T.toNat - lo.toNat)) ∗ R := by
  rw [frame_split hT]
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono
      (pointsTo64_memRegion _ _) (SepProp.entails_refl _))))) ?_
  xent

omit [XHost] in
/-- The callee's entry stack pointer, with `noMem`. -/
theorem ce_rsp (s : MachineData) (ra : Int64) :
    (X86WP.Mech.callEntry s ra).noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 := X86WP.Mech.callEntry_rsp s ra

omit [XHost] in
/-- The state after a call, spelled out (`rfl`: this module's view of rule library v2's `afterCall`). -/
theorem ac_eq (s s' : MachineData) : X86WP.afterCall s s' =
    { s' with
      regs := { s'.regs with rbx := s.regs.rbx, rsp := s.regs.rsp, rbp := s.regs.rbp,
                             r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }
      df := false } := rfl

omit [XHost] in
theorem not_ult {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  have e : a.ult b = decide (a.toNat < b.toNat) := rfl
  rw [e, decide_eq_false_iff_not] at h
  omega

omit [XHost] in
/-- The H area cut at the pin's slots. -/
theorem hs_split {a : BitVec 64} {hs : List (BitVec 32)} {aP : Nat} (h : aP ≤ hs.length) :
    (a ↦₃₂* hs) = (a ↦₃₂* hs.take aP) ∗ ((a + BitVec.ofNat 64 (4 * aP)) ↦₃₂* hs.drop aP) := by
  conv => lhs; rw [← List.take_append_drop aP hs]
  rw [WordList.words32_append, List.length_take, Nat.min_eq_left h]

omit [XHost] in
/-- `hs_split` inside a chain. -/
theorem hs_split' {a : BitVec 64} {hs : List (BitVec 32)} {aP : Nat} (h : aP ≤ hs.length) (G : SepProp) :
    ((a ↦₃₂* hs) ∗ G) = (a ↦₃₂* hs.take aP) ∗ ((a + BitVec.ofNat 64 (4 * aP)) ↦₃₂* hs.drop aP) ∗ G := by
  rw [hs_split h, SepProp.sepConj_assoc]

omit [XHost] in
/-- One 32-bit cell of a list cut out, inside a chain. -/
theorem cell_split {a : BitVec 64} {vs : List (BitVec 32)} {j : Nat} (h : j < vs.length) (G : SepProp) :
    ((a ↦₃₂* vs) ∗ G) = ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂ vs.getD j 0#32) ∗ (a ↦₃₂* vs.take j) ∗
      ((a + BitVec.ofNat 64 (4 * j) + 4#64) ↦₃₂* vs.drop (j + 1)) ∗ G := by
  rw [WordList.words32_cell a vs j h, SepProp.sepConj_assoc, SepProp.sepConj_assoc]

omit [XHost] in
theorem beq_n {w : Nat} {a b : BitVec w} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) :
    (a == b) = decide (x = y) := by
  by_cases h : x = y
  · subst h; have : a = b := BitVec.eq_of_toNat_eq (ha.trans hb.symm); simp [this]
  · have : a ≠ b := fun e => h (ha.symm.trans ((congrArg BitVec.toNat e).trans hb)); simp [this, h]

omit [XHost] in
theorem lr_val {lw : List (BitVec 64)} {oR j off : Nat} (hoff : off = 8 * oR + 4 + 4 * j) :
    (BitVec.setWidth 32 (lw.getD (off / 8) 0#64 >>> (8 * (off % 8)))).toNat =
      ConLecheX86.Prove.F1.Decl.u32At lw oR (j + 1) := by
  have e1 : off / 8 = oR + (j + 1) / 2 := by omega
  have e2 : 8 * (off % 8) = 32 * ((j + 1) % 2) := by omega
  have e : ConLecheX86.Prove.F1.Decl.u32At lw oR (j + 1) =
      (lw.getD (oR + (j + 1) / 2) 0#64).toNat / 2 ^ (32 * ((j + 1) % 2)) % 2 ^ 32 := rfl
  rw [e, e1, e2, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [XHost] in
theorem getD_drop {α : Type} (l : List α) (n j : Nat) (d : α) : (l.drop n).getD j d = l.getD (n + j) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

end ConLecheX86.F2.Prove.F9.PinEq.Eql
