import ConLecheX86.F2.Prove.Ctx.PlaceC
import ConLecheX86.F2.Prove.Ctx.PlaceLaw
import ConLecheX86.F2.Prove.Ctx.PlaceCode
import ConLecheX86.F2.Prove.Walk.AbsGoFacts
import ConLecheX86.F2.Store.Facts2
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB wpS_callP afterP)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc WkPlace wkOff)

namespace ConLecheX86.F2.Prove.Ctx.Place

/-- The slot of a term: the upper half of a product of 32 bits. -/
def slotOf (e : Nat) : Nat := (BitVec.ofNat 32 e * 2654435761#32).toNat / 65536

theorem slotOf_lt (e : Nat) : slotOf e < 65536 := by
  unfold slotOf
  have := (BitVec.ofNat 32 e * 2654435761#32).isLt
  lia

def offP (e : Nat) : BitVec 64 := BitVec.ofNat 64 (16 * slotOf e) - 1048576#64

def SlotW (e : Nat) (z : BitVec 64) : Prop := z = offP e ∨ ∃ j, WkPlace j ∧ z = wkOff j

variable [XHost]

/-- The contract for the terms below `n`. -/
def placeBelow (n : Nat) : Proc PlaceArgs PlaceRes := { ctxPlaceP with args := fun x t => ctxPlaceP.args x t ∧ x.e < n }

inductive Cut
  | entry | num | over
  | miss (z : BitVec 64) (y : PlaceRes) | low (y : PlaceRes) | deep (y : PlaceRes)
  | letV (z : BitVec 64) (q : Nat) (y : PlaceRes) | letB (z : BitVec 64) (q : Nat) (y : PlaceRes)
  | last (z : BitVec 64) (c q : Nat) (y : PlaceRes) | put (z : BitVec 64) (q : Nat) (y : PlaceRes)

/-- What the call's values say: nothing of it changes. -/
structure Env (x : PlaceArgs) (lo : BitVec 64) (t : MachineData) : Prop where
  ok : StoreImgOK2 x.st x.img
  live : (x.st.decodeE x.e).isSome
  fv : fvCut x.st x.e = false
  ctab : CtxTab x.st x.opened x.lows x.top x.ws
  cplc : CtxPlaces x.opened x.img.us
  wrS : WrOK x.S 4096
  rdB : RdOK x.B (4 * x.img.us.length)
  rdE : RdOK (x.S + 277872640#64) (4 * 262144)
  acc : PlaceAcc x.S
  wacc : WkAcc x.S
  num : NumOK x.c
  pos : 1 ≤ x.c.num
  says : PlaceSays x
  r24 : 24 ≤ x.room
  r14 : t.regs.r14.toBitVec = x.S
  r15 : t.regs.r15.toBitVec = x.B
  rdi : t.regs.rdi.toBitVec.toNat = x.e
  area : StackArea lo t.regs.rsp.toBitVec
  need : lo.toNat + x.room ≤ t.regs.rsp.toBitVec.toNat
  hi : t.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64
  room : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 56 ≤ x.room + x.lim.toNat

/-- What holds of the registers and the table at every cut. -/
structure Kp (x : PlaceArgs) (y : PlaceRes) (t s : MachineData) : Prop where
  keep : KeepB t s
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  df : s.df = false
  tab : Tabs x y

/-- In the frame. -/
structure Fr (x : PlaceArgs) (z : BitVec 64) (y : PlaceRes) (t s : MachineData) : Prop extends Kp x y t s where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64
  lim : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  slot : SlotW x.e z

/-- The memory outside of the frame. -/
def Cells (x : PlaceArgs) (y : PlaceRes) : SepProp :=
  X86WP.Heap.pointsToWords32 x.B x.img.us ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ CtxCells x.S x.top x.low x.ws ∗ PlaceFl x.S x.lim x.first x.left y.ser y.sers y.tab ∗ NumCells x.S (setWk x.c y.w)

/-- The memory in the frame. -/
def FrMem (x : PlaceArgs) (z : BitVec 64) (y : PlaceRes) (lo : BitVec 64) (R : SepProp) (ra : Int64) (T : BitVec 64) : SepProp :=
  (T ↦₆₄ ra.toBitVec) ∗ ((T - 8#64) ↦₆₄ z) ∗ ((T - 16#64) ↦₆₄ BitVec.ofNat 64 x.e) ∗ memRegion lo ((T - 16#64).toNat - lo.toNat) ∗ (Cells x y ∗ R)

def cuts (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ctx_place" | .num => "ctx_place_num" | .over => "ctx_place_over" | .miss .. => "ctx_place__miss" | .low .. => "ctx_place__low" | .deep .. => "ctx_place__deep" | .letV .. => "ctx_place__let_v" | .letB .. => "ctx_place__let_b"
    | .last .. => "ctx_place__last" | .put .. => "ctx_place__put"
  pre
    | .entry => fun s => Env x lo t ∧ Kp x (PlaceArgs.res0 x) t s ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi
    | .num => fun s => Env x lo t ∧ Kp x (PlaceArgs.res0 x) t s ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ ∃ i T, x.st.viewE? x.e = some (.fvar i T)
    | .over => fun s => Env x lo t ∧ Kp x (PlaceArgs.res0 x) t s ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rcx.toBitVec = offP x.e ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.img.us.getD x.e 0#32) ∧ ∀ i T, x.st.viewE? x.e ≠ some (.fvar i T)
    | .miss z y => fun s => Env x lo t ∧ Kp x y t s ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rcx.toBitVec = z ∧ SlotW x.e z ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.img.us.getD x.e 0#32) ∧ ∀ i T, x.st.viewE? x.e ≠ some (.fvar i T)
    | .low y | .deep y => fun s => Env x lo t ∧ Kp x y t s ∧ s.regs.rsp = t.regs.rsp
    | .letV z q y => fun s => Env x lo t ∧ Fr x z y t s ∧ s.regs.rax.toBitVec.toNat = q ∧ q < 65536 ∧ ∃ T v b, x.st.viewE? x.e = some (.letE T v b) ∧ Part x.st x.opened T q
    | .letB z q y => fun s => Env x lo t ∧ Fr x z y t s ∧ s.regs.rax.toBitVec.toNat = q ∧ q < 65536 ∧
        ∃ T v b, x.st.viewE? x.e = some (.letE T v b) ∧ Part x.st x.opened T q ∧ Part x.st x.opened v q
    | .last z c q y => fun s => Env x lo t ∧ Fr x z y t s ∧ s.regs.rax.toBitVec.toNat = q ∧ q < 65536 ∧ s.regs.rdi.toBitVec.toNat = c ∧ c < x.e ∧ (x.st.decodeE c).isSome ∧
        ∀ q', q ≤ q' → Part x.st x.opened c q' → Part x.st x.opened x.e q'
    | .put z q y => fun s => Env x lo t ∧ Fr x z y t s ∧ s.regs.rax.toBitVec.toNat = q ∧ q < 65536 ∧ Part x.st x.opened x.e q
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x (PlaceArgs.res0 x) ∗ R)))
    | .num => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x (PlaceArgs.res0 x) ∗ R)))
    | .over => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x (PlaceArgs.res0 x) ∗ R)))
    | .miss _ y | .low y | .deep y => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x y ∗ R)))
    | .letV z _ y => fun _ => Satisfies (FrMem x z y lo R ra t.regs.rsp.toBitVec)
    | .letB z _ y => fun _ => Satisfies (FrMem x z y lo R ra t.regs.rsp.toBitVec)
    | .last z _ _ y => fun _ => Satisfies (FrMem x z y lo R ra t.regs.rsp.toBitVec)
    | .put z _ y => fun _ => Satisfies (FrMem x z y lo R ra t.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 7 | .num => fun _ => 6 | .over => fun _ => 6 | .miss .. => fun _ => 5 | .low .. => fun _ => 1 | .deep .. => fun _ => 0 | .letV .. => fun _ => 4 | .letB .. => fun _ => 3 | .last .. => fun _ => 2 | .put .. => fun _ => 1

/-! ## Numbers -/

omit [XHost] in
theorem sub8 {T : BitVec 64} (h : 8 ≤ T.toNat) : (T - 8#64).toNat = T.toNat - 8 := by
  have := T.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
omit [XHost] in
theorem sub16 {T : BitVec 64} (h : 16 ≤ T.toNat) : (T - 16#64).toNat = T.toNat - 16 := by
  have := T.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- The stack area with its top 8 bytes apart. -/
theorem area8 {lo T : BitVec 64} (h : lo.toNat + 8 ≤ T.toNat) : memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion lo ((T - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h, sub8 (by lia)]

theorem Env.frame {x : PlaceArgs} {lo : BitVec 64} {t : MachineData} (E : Env x lo t) (hl : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat) :
    lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧ 32 ≤ x.room := by
  have := E.room hl; have := E.need; lia

theorem Env.e32 {x : PlaceArgs} {lo : BitVec 64} {t : MachineData} (E : Env x lo t) : x.e < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome E.live
  exact (ConLecheX86.F2.Prove.Walk.AbsGo.node_words E.ok hv).2.2.2

omit [XHost] in
/-- The slot's words, by bytes from the table's begin: the term, its place, the number. -/
theorem slot_off0 (S : BitVec 64) (e : Nat) : (S + offP e + 56098816#64 - (S + 55050240#64)).toNat = 16 * slotOf e := by
  have h := slotOf_lt e
  unfold offP
  rw [show S + (BitVec.ofNat 64 (16 * slotOf e) - 1048576#64) + 56098816#64 - (S + 55050240#64) = BitVec.ofNat 64 (16 * slotOf e) by
    generalize BitVec.ofNat 64 (16 * slotOf e) = A; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]
  lia
omit [XHost] in
theorem slot_off4 (S : BitVec 64) (e : Nat) : (S + offP e + 56098820#64 - (S + 55050240#64)).toNat = 16 * slotOf e + 4 := by
  have h := slotOf_lt e
  unfold offP
  rw [show S + (BitVec.ofNat 64 (16 * slotOf e) - 1048576#64) + 56098820#64 - (S + 55050240#64) = BitVec.ofNat 64 (16 * slotOf e) + 4#64 by
    generalize BitVec.ofNat 64 (16 * slotOf e) = A; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia
omit [XHost] in
theorem slot_off8 (S : BitVec 64) (e : Nat) : (S + offP e + 56098824#64 - (S + 55050240#64)).toNat = 16 * slotOf e + 8 := by
  have h := slotOf_lt e
  unfold offP
  rw [show S + (BitVec.ofNat 64 (16 * slotOf e) - 1048576#64) + 56098824#64 - (S + 55050240#64) = BitVec.ofNat 64 (16 * slotOf e) + 8#64 by
    generalize BitVec.ofNat 64 (16 * slotOf e) = A; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- A place's number, by bytes. -/
theorem ser_off (S r : BitVec 64) (hr : r.toNat < 65536) : (S + r * 8#64 + 54525952#64 - (S + 54525952#64)).toNat = 8 * r.toNat := by
  rw [BitVec.add_assoc, BitVec.add_comm (r * 8#64), ← BitVec.add_assoc, BitVec.add_comm (S + 54525952#64), BitVec.add_sub_cancel, BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

/-! ## The ends -/

theorem out_none {x : PlaceArgs} {y : PlaceRes} {lo : BitVec 64} {R : SepProp} {ra : Int64} {t st : MachineData} (E : Env x lo t) (K : Kp x y t st)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hax : st.regs.rax.toBitVec.toNat = 4294967295)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x y ∗ R))) :
    ctxPlaceP.Out x lo R ra t ⟨st, ra⟩ :=
  Proc.out_ret y E.area.1 E.hi hrsp K.df K.keep ⟨K.tab, K.r12, K.r13, Or.inl hax⟩ hm

theorem out_some {x : PlaceArgs} {y : PlaceRes} {lo : BitVec 64} {R : SepProp} {ra : Int64} {t st : MachineData} {q : Nat} (E : Env x lo t) (K : Kp x y t st)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hax : st.regs.rax.toBitVec.toNat = q) (hq : q < 65536) (hp : Part x.st x.opened x.e q)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x y ∗ R))) :
    ctxPlaceP.Out x lo R ra t ⟨st, ra⟩ :=
  Proc.out_ret y E.area.1 E.hi hrsp K.df K.keep ⟨K.tab, K.r12, K.r13, Or.inr ⟨by show st.regs.rax.toBitVec.toNat < _; rw [hax]; exact hq,
    fun h => by have h' : st.regs.rax.toBitVec.toNat < _ := h; show Stands _ _ _ st.regs.rax.toBitVec.toNat; rw [hax] at h' ⊢; exact hp h'⟩⟩ hm

end ConLecheX86.F2.Prove.Ctx.Place
