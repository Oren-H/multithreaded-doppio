import X86Arm.MicroSound
import X86Arm.XVal

/-!
# Constants, addresses and operands: the emitted code computes them
-/

namespace X86Arm

open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth)
open Kraken.X64 (Reg64 Reg Width AddrExpr RegOrMem Operand)

/-! ## The relation between the two machines -/

/-- The live flags agree. -/
structure FRel (f : Live) (x : Kraken.X64.StatusFlags) (y : Kraken.AArch64.StatusFlags) : Prop where
  c : f.cf = true → y.c = !x.cf
  z : f.zf = true → y.z = x.zf
  n : f.sf = true → y.n = x.sf
  v : f.of = true → y.v = x.of

/-- **The relation**: registers, memory and the live flags agree. -/
structure Rel (f : Live) (s : XData) (a : AState) : Prop where
  reg : ∀ r, a.reg (gpr r) = s.regs.get64 r
  mem : a.mem = s.dmem
  fl : FRel f s.status a.fl

/-- Only registers in `S` change, and perhaps flags. -/
structure Keep (S : List XReg) (a b : AState) : Prop where
  reg : ∀ r, r ∉ S → b.reg r = a.reg r
  mem : b.mem = a.mem

theorem Keep.refl (S : List XReg) (a : AState) : Keep S a a := ⟨fun _ _ => rfl, rfl⟩

theorem Keep.trans {S} {a b c : AState} (h : Keep S a b) (h' : Keep S b c) : Keep S a c :=
  ⟨fun r hr => (h'.reg r hr).trans (h.reg r hr), h'.mem.trans h.mem⟩

theorem Keep.mono {S S'} {a b : AState} (h : Keep S a b) (hs : ∀ r ∈ S, r ∈ S') : Keep S' a b :=
  ⟨fun r hr => h.reg r fun h'' => hr (hs r h''), h.mem⟩

theorem Keep.set {S} (a : AState) (d : XReg) (v : BitVec 64) (hd : d ∈ S) : Keep S a (a.set d v) :=
  ⟨fun r hr => if_neg (show ¬ r = d from fun e => hr (e ▸ hd)), rfl⟩

theorem Keep.flags {S} (a : AState) (f) : Keep S a (a.flags f) := ⟨fun _ _ => rfl, rfl⟩

/-- The scratch registers. -/
abbrev scr : List XReg := [TA, TS, TD, T1, T2]

theorem gpr_scr (r : Reg64) : gpr r ∉ scr := by cases r <;> simp [gpr]

theorem FRel.sub {f g : Live} {x y} (h : FRel f x y) (hs : g.sub f = true) : FRel g x y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Live.sub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hs
  constructor <;> intro h <;> simp_all

theorem Rel.keep {f s} {a b : AState} (h : Rel f s a) (hk : Keep scr a b) (hf : b.fl = a.fl) : Rel f s b :=
  ⟨fun r => (hk.reg _ (gpr_scr r)).trans (h.reg r), hk.mem.trans h.mem, hf ▸ h.fl⟩

/-! ## Reading and writing registers -/

@[simp] theorem set_same (a : AState) (d v) : (a.set d v).reg d = v := if_pos rfl
theorem set_other (a : AState) {d r : XReg} (v) (h : r ≠ d) : (a.set d v).reg r = a.reg r := if_neg h
@[simp] theorem set_set (a : AState) (d v u) : (a.set d v).set d u = a.set d u := by
  simp only [AState.set, AState.mk.injEq, and_true]
  funext r; split <;> rfl
@[simp] theorem set_fl (a : AState) (d v) : (a.set d v).fl = a.fl := rfl
@[simp] theorem set_mem (a : AState) (d v) : (a.set d v).mem = a.mem := rfl
@[simp] theorem setz_fl (a : AState) (d v) : (a.setz d v).fl = a.fl := by cases d <;> rfl
@[simp] theorem setz_mem (a : AState) (d v) : (a.setz d v).mem = a.mem := by cases d <;> rfl
@[simp] theorem flags_fl (a : AState) (f) : (a.flags f).fl = f := rfl
@[simp] theorem flags_reg (a : AState) (f) : (a.flags f).reg = a.reg := rfl
@[simp] theorem flags_mem (a : AState) (f) : (a.flags f).mem = a.mem := rfl
@[simp] theorem setz_xzr (a : AState) (v) : a.setz .XZR v = a := rfl
@[simp] theorem setz_reg (a : AState) (d v) : a.setz (.reg d) v = a.set d v := rfl
@[simp] theorem get_reg (a : AState) (d) : a.get (.reg d) = a.reg d := rfl
@[simp] theorem get_xzr (a : AState) : a.get .XZR = 0 := rfl

variable {A : String → Int64} {lab : String → Bool} {Rd Wr : Nat → Prop}

theorem steps_exec {m : M} {c : List M} {a b : AState} (hm : m.isAlu = true) (h : Steps A Rd Wr c (m.exec A a) b) :
    Steps A Rd Wr (m :: c) a b := by
  refine ⟨m.exec A a, ?_, h⟩
  cases m <;> first | rfl | cases hm

/-- What a list of instructions without memory accesses does. -/
def execs (A : String → Int64) (c : List M) (a : AState) : AState := c.foldl (fun a m => m.exec A a) a

theorem steps_execs {c : List M} (a : AState) (hc : c.all M.isAlu = true) : Steps A Rd Wr c a (execs A c a) := by
  induction c generalizing a with
  | nil => rfl
  | cons m c ih =>
    rw [List.all_cons, Bool.and_eq_true] at hc
    exact steps_exec hc.1 (ih _ hc.2)

/-! ## Constants -/

theorem exec_movz (a : AState) (d i k) : (M.movz d i k).exec A a = a.set d (i.setWidth 64 <<< (16 * k.val)) := rfl
theorem exec_movn (a : AState) (d i k) : (M.movn d i k).exec A a = a.set d (~~~(i.setWidth 64 <<< (16 * k.val))) := rfl
theorem exec_movk (a : AState) (d i k) : (M.movk d i k).exec A a =
    a.set d ((a.reg d &&& ~~~(0xffff#64 <<< (16 * k.val))) ||| (i.setWidth 64 <<< (16 * k.val))) := rfl

theorem loadImm_steps (d : XReg) (v : BitVec 64) (a : AState) : Steps A Rd Wr (loadImm d v) a (a.set d v) := by
  have key : ∀ c : List M, c.all M.isAlu = true → execs A c a = a.set d v → Steps A Rd Wr c a (a.set d v) :=
    fun c hc he => he ▸ steps_execs a hc
  unfold loadImm
  by_cases h3 : chunk v 3 = 0xffff#16 <;> by_cases h3' : chunk v 3 = 0#16 <;>
  by_cases h2 : chunk v 2 = 0xffff#16 <;> by_cases h2' : chunk v 2 = 0#16 <;>
  by_cases h1 : chunk v 1 = 0xffff#16 <;> by_cases h1' : chunk v 1 = 0#16 <;>
  first
  | (exfalso; simp_all; done)
  | (simp only [h1, h2, h3, h1', h2', h3', show ¬ (0#16 = 65535#16) by decide,
       show ¬ (65535#16 = 0#16) by decide, if_true, if_false, List.filterMap_cons, List.filterMap_nil]
     apply key
     · rfl
     · simp only [execs, List.foldl_cons, List.foldl_nil, exec_movz, exec_movk, exec_movn, set_set, set_same]
       refine congrArg _ ?_
       have pc : ∀ k, chunk v k = part v k := fun _ => rfl
       clear key
       simp only [pc] at *
       refine ext_part fun k => ?_
       simp only [part_movk, part_not, part_movz]
       match k with
       | 0 => simp
       | 1 => simp [h1, h1']
       | 2 => simp [h2, h2']
       | 3 => simp [h3, h3'])

/-- `d := n + v`. -/
theorem addConst_steps (d n : XReg) (v : BitVec 64) (a : AState) (hn : n ≠ T2) (hd : d ≠ T2) :
    ∃ b, Steps A Rd Wr (addConst d n v) a b ∧ b.reg d = a.reg n + v ∧ Keep [d, T2] a b ∧ b.fl = a.fl := by
  unfold addConst
  split
  · rename_i h; subst h
    exact ⟨_, ⟨_, rfl, rfl⟩, by simp [M.exec, Alu.eval, AState.gw], Keep.set _ _ _ (by simp), rfl⟩
  split
  · rename_i h
    refine ⟨_, ⟨_, rfl, rfl⟩, ?_, Keep.set _ _ _ (by simp), rfl⟩
    simp only [M.exec, set_same, shImm]
    rw [if_neg (by simp), low12 h]
  split
  · rename_i h
    refine ⟨_, ⟨_, rfl, rfl⟩, ?_, Keep.set _ _ _ (by simp), rfl⟩
    simp only [M.exec, set_same, shImm]
    rw [if_neg (by simp), low12 h, BitVec.sub_neg]
  split
  · rename_i h
    refine ⟨_, ⟨_, rfl, _, rfl, rfl⟩, ?_, (Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp)), rfl⟩
    simp only [M.exec, set_same, shImm]
    rw [if_pos trivial, if_neg (by simp), BitVec.add_assoc, low24 h]
  · refine ⟨_, (loadImm_steps T2 v a).append ⟨_, rfl, rfl⟩, ?_,
      (Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp)), rfl⟩
    simp [M.exec, Alu.eval, AState.gw, set_other _ _ hn]

/-! ## Addresses -/

theorem scale_eq (c : Width) (x : BitVec 64) : x <<< (scaleOf c).val = x * BitVec.ofNat 64 c.bytes := by
  cases c
  · show x <<< 0 = x * 1#64; eqlin
  · show x <<< 1 = x * 2#64; eqlin
  · show x <<< 2 = x * 4#64; eqlin
  · show x <<< 3 = x * 8#64; eqlin

/-- A register that addresses may use as a base: scratch or one of the program. -/
def Base (t b : XReg) : Prop := b = t ∨ ∃ r, b = gpr r

theorem addrBase_steps {t : XReg} {m : AddrExpr} {c b d} (h : addrBase lab t m = some (c, b, d))
    {rs : Kraken.X64.Reg64s} {a : AState} (hr : ∀ r, a.reg (gpr r) = rs.get64 r) :
    ∃ a', Steps A Rd Wr c a a' ∧ a'.reg b + d = ea A rs m ∧ Keep [t] a a' ∧ a'.fl = a.fl ∧ Base t b := by
  unfold addrBase at h
  split at h
  · cases h
    exact ⟨a, rfl, by simp [ea, hr], Keep.refl _ _, rfl, .inr ⟨_, rfl⟩⟩
  · cases h
    refine ⟨_, ⟨_, rfl, rfl⟩, ?_, Keep.set _ _ _ (by simp), rfl, .inl rfl⟩
    simp only [M.exec, set_same, ea, get_reg, hr, scale_eq]
  · cases h
    refine ⟨_, ⟨_, rfl, rfl⟩, ?_, Keep.set _ _ _ (by simp), rfl, .inl rfl⟩
    simp only [M.exec, set_same, ea, get_reg, get_xzr, hr, scale_eq]
  · split at h
    · cases h
      refine ⟨_, ⟨_, rfl, _, rfl, rfl⟩, ?_, (Keep.set _ _ _ (by simp)).trans (Keep.set _ _ _ (by simp)), rfl, .inl rfl⟩
      simp only [M.exec, set_same, ea]
      rw [split12]; simp
    · cases h
  · cases h

theorem base_ne {t b : XReg} (h : Base t b) {x : XReg} (hx : x ∈ scr) (ht : t ≠ x) : b ≠ x := by
  rcases h with rfl | ⟨r, rfl⟩
  · exact ht
  · intro h; exact gpr_scr r (h ▸ hx)

theorem addrReg_steps {t : XReg} {m : AddrExpr} {c} (h : addrReg lab t m = some c) (ht : t ≠ T2)
    {rs : Kraken.X64.Reg64s} {a : AState} (hr : ∀ r, a.reg (gpr r) = rs.get64 r) :
    ∃ a', Steps A Rd Wr c a a' ∧ a'.reg t = ea A rs m ∧ Keep [t, T2] a a' ∧ a'.fl = a.fl := by
  unfold addrReg at h
  split at h
  · rename_i c' b d he
    cases h
    obtain ⟨a1, h1, h2, h3, h4, h5⟩ := addrBase_steps (A := A) (Rd := Rd) (Wr := Wr) he hr
    obtain ⟨a2, k1, k2, k3, k4⟩ := addConst_steps (A := A) (Rd := Rd) (Wr := Wr) t b d a1 (base_ne h5 (by simp) ht) ht
    exact ⟨a2, h1.append k1, k2.trans h2, (h3.mono (by simp)).trans k3, k4.trans h4⟩
  · cases h

theorem memW_bytes (w : Width) : (memW w).bytes = w.bytes := by cases w <;> rfl
theorem memW_bits (w : Width) : (memW w).bits = w.bits := by cases w <;> rfl

theorem offset_val {w : Width} {d : BitVec 64} {o : Off} (h : offset w d = some o) : o.val (memW w) = d := by
  unfold offset at h
  dsimp only at h
  split at h
  · rename_i h'
    cases h
    simp only [Off.val, memW_bytes]
    apply BitVec.eq_of_toNat_eq
    have := d.isLt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := _ / _) h'.1, h'.2, Nat.mod_eq_of_lt this]
  split at h
  · rename_i h'
    cases h
    simp only [Off.val]
    exact sext9 h'.1 h'.2
  · cases h

theorem addrMem_steps {w : Width} {m : AddrExpr} {c b o} (h : addrMem lab w m = some (c, b, o))
    {rs : Kraken.X64.Reg64s} {a : AState} (hr : ∀ r, a.reg (gpr r) = rs.get64 r) :
    ∃ a', Steps A Rd Wr c a a' ∧ a'.reg b + o.val (memW w) = ea A rs m ∧ Keep [TA, T2] a a' ∧ a'.fl = a.fl ∧
      Base TA b := by
  unfold addrMem at h
  split at h
  · rename_i c' b' d he
    obtain ⟨a1, h1, h2, h3, h4, h5⟩ := addrBase_steps (A := A) (Rd := Rd) (Wr := Wr) he hr
    split at h
    · rename_i o' ho
      cases h
      exact ⟨a1, h1, by rw [offset_val ho]; exact h2, h3.mono (by simp), h4, h5⟩
    · cases h
      obtain ⟨a2, k1, k2, k3, k4⟩ :=
        addConst_steps (A := A) (Rd := Rd) (Wr := Wr) TA b' d a1 (base_ne h5 (by simp) (by decide)) (by decide)
      refine ⟨a2, h1.append k1, ?_, (h3.mono (by simp)).trans k3, k4.trans h4, .inl rfl⟩
      simpa [Off.val] using k2.trans h2
  · cases h

theorem addrMem_ok {w : Width} {m : AddrExpr} {r} (h : addrMem lab w m = some r) : AddrOk lab m := by
  unfold addrMem at h
  split at h
  · rename_i he; exact ⟨_, _, he⟩
  · cases h

theorem addrReg_ok {t} {m : AddrExpr} {r} (h : addrReg lab t m = some r) : AddrOk lab m := by
  unfold addrReg at h
  split at h
  · rename_i he; exact ⟨_, _, he⟩
  · cases h

/-! ## Operands -/

theorem get_low (rs : Kraken.X64.Reg64s) (r : Reg64) (w : Width) : rs.get (.low r w) = (rs.get64 r).setWidth w.bits := by
  simp only [Kraken.X64.Reg64s.get, Reg.base, Reg.offset]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, BitVec.drop, BitVec.getLsbD_extractLsb', hi]
  try omega

theorem Rel.get {f} {s : XData} {a : AState} (h : Rel f s a) (r : Reg64) (w : Width) :
    (a.reg (gpr r)).setWidth w.bits = s.regs.get (.low r w) := by rw [h.reg, get_low]

theorem fetch_ok {t : XReg} {w : Width} {o : RegOrMem w} {l : Loc} (h : fetch lab t o = some l) : RmOk lab o := by
  unfold fetch at h
  split at h
  · trivial
  · cases h
  · split at h
    · rename_i he; exact addrMem_ok he
    · cases h

/-- Where `fetch` says that a memory operand is, it is. -/
def MemAt (A : String → Int64) (s : XData) {w : Width} (o : RegOrMem w) (m : Option (XReg × Off)) (a : AState) : Prop :=
  ∀ x, o = .mem x → ∃ b i, m = some (b, i) ∧ a.reg b + i.val (memW w) = ea A s.regs x ∧ Base TA b

theorem fetch_steps {t : XReg} {w : Width} {o : RegOrMem w} {l : Loc} (h : fetch lab t o = some l) (ht : t ≠ TA)
    {f} {s : XData} {a : AState} (hr : Rel f s a) (ho : RmRd A Rd s o) (hs : t ∈ scr) :
    ∃ a', Steps A Rd Wr l.code a a' ∧ (a'.reg l.reg).setWidth w.bits = rmVal A s o ∧ Keep [t, TA, T2] a a' ∧
      a'.fl = a.fl ∧ Base t l.reg ∧ MemAt A s o l.mem a' := by
  unfold fetch at h
  split at h
  · rename_i r
    cases h
    exact ⟨a, rfl, hr.get r _, Keep.refl _ _, rfl, .inr ⟨r, rfl⟩, fun x hx => by cases hx⟩
  · cases h
  · rename_i m
    split at h
    · rename_i c b i he
      cases h
      obtain ⟨a1, h1, h2, h3, h4, h5⟩ := addrMem_steps (A := A) (Rd := Rd) (Wr := Wr) he hr.reg
      obtain ⟨hb, hi⟩ := ho
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hi
      refine ⟨a1.set t ((BitVec.ofInt w.bits v).setWidth 64), h1.append ⟨_, ⟨?_, v, ?_, ?_⟩, rfl⟩, ?_, ?_, h4,
        .inl rfl, ?_⟩
      · rw [h2, memW_bytes]; exact hb
      · rw [h2, memW_bytes, h3.mem, hr.mem]; exact hv
      · cases w <;> rfl
      · rw [set_same, rmVal, memVal, hv]
        cases w <;> simp
      · exact (h3.mono (by simp)).trans (Keep.set _ _ _ (by simp))
      · intro x hx
        cases hx
        refine ⟨b, i, rfl, ?_, h5⟩
        rw [set_other _ _ (base_ne h5 hs (Ne.symm ht))]
        exact h2
    · cases h

theorem fetchSrc_ok {w : Width} {o : Operand w} {r} (h : fetchSrc lab o = some r) : OpOk lab o := by
  unfold fetchSrc at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, h, _⟩ := h
    exact fetch_ok h
  · trivial
  · cases h

/-- A source register stays when the destination operand is read. -/
def SrcReg (x : XRegOrXzr) : Prop := x = .XZR ∨ ∃ b, x = .reg b ∧ Base TS b

theorem SrcReg.keep {x} (h : SrcReg x) {a b : AState} (hk : Keep [TD, TA, T2] a b) : b.get x = a.get x := by
  rcases h with rfl | ⟨r, rfl, hb⟩
  · rfl
  · refine hk.reg r ?_
    have h1 := base_ne hb (x := TD) (by simp) (by decide)
    have h2 := base_ne hb (x := TA) (by simp) (by decide)
    have h3 := base_ne hb (x := T2) (by simp) (by decide)
    simp [h1, h2, h3]

theorem fetchSrc_steps {w : Width} {o : Operand w} {c x} (h : fetchSrc lab o = some (c, x))
    {f} {s : XData} {a : AState} (hr : Rel f s a) (ho : OpRd A Rd s o) :
    ∃ a', Steps A Rd Wr c a a' ∧ (a'.get x).setWidth w.bits = opVal A s o ∧ Keep [TS, TA, T2] a a' ∧
      a'.fl = a.fl ∧ SrcReg x := by
  unfold fetchSrc at h
  split at h
  · rename_i o
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨l, h, rfl, rfl⟩ := h
    obtain ⟨a', h1, h2, h3, h4, h5, _⟩ := fetch_steps (Wr := Wr) h (by decide) hr ho (by simp)
    exact ⟨a', h1, h2, h3, h4, .inr ⟨_, rfl, h5⟩⟩
  · rename_i v
    split at h
    · rename_i h0
      cases h; subst h0
      refine ⟨a, rfl, ?_, Keep.refl _ _, rfl, .inl rfl⟩
      simp [opVal]
    · cases h
      exact ⟨_, loadImm_steps TS _ a, by simp [opVal], Keep.set _ _ _ (by simp), rfl, .inr ⟨_, rfl, .inl rfl⟩⟩
  · cases h

/-! ## The destination -/

/-- The register `x` holds the result `v`: for 32 and 64 bits with zeros above it, for less with anything. -/
def Res (w : Width) (v : w.type) (x : BitVec 64) : Prop :=
  if isWide w = true then x = v.setWidth 64 else x.setWidth w.bits = v

theorem Res.low {w : Width} {v : w.type} {x : BitVec 64} (h : Res w v x) : x.setWidth w.bits = v := by
  unfold Res at h
  split at h
  · subst h; cases w <;> simp
  · exact h

/-- The registers other than the result agree. -/
structure Mid {w : Width} (s : XData) (d : RegOrMem w) (a : AState) : Prop where
  reg : ∀ r, gpr r ≠ resReg d → a.reg (gpr r) = s.regs.get64 r
  mem : a.mem = s.dmem

theorem replaceLow8 (x : BitVec 64) (v : BitVec 8) :
    x.replaceLow v = (x &&& ~~~0xff#64) ||| v.setWidth 64 := by
  simp only [BitVec.replaceLow, BitVec.drop]
  show ((x.extractLsb' 8 56) ++ v).setWidth 64 = _
  bits

theorem replaceLow16 (x : BitVec 64) (v : BitVec 16) :
    x.replaceLow v = (x &&& ~~~0xffff#64) ||| v.setWidth 64 := by
  simp only [BitVec.replaceLow, BitVec.drop]
  show ((x.extractLsb' 16 48) ++ v).setWidth 64 = _
  bits

/-- **The write to the destination.** -/
theorem writeBack_steps {w : Width} {d : RegOrMem w} {m e} (h : writeBack d m = some e) {live} {s : XData} {a : AState}
    (hm : Mid s d a) (hd : MemAt A s d m a) (hw : RmWr A Wr s d) {v : w.type} (hv : Res w v (a.reg (resReg d)))
    (hf : FRel live s.status a.fl) :
    ∃ a', Steps A Rd Wr e a a' ∧ Rel live (rmSet A s d v) a' := by
  unfold writeBack at h
  split at h
  · rename_i r
    have wide (h1 : resReg (.reg (.low r w) : RegOrMem w) = gpr r)
        (h2 : ∀ q, ((s.setReg (.low r w) v).regs.get64 q) = if q = r then a.reg (gpr r) else s.regs.get64 q) :
        Rel live (rmSet A s (.reg (.low r w)) v) a := by
      refine ⟨fun q => ?_, hm.mem, hf⟩
      show _ = (s.setReg (.low r w) v).regs.get64 q
      rw [h2 q]
      split
      · subst q; rfl
      · rename_i hq; exact hm.reg q (by rw [h1]; exact fun h => hq (gpr_inj.mp h))
    have old : isWide w = false → a.reg (gpr r) = s.regs.get64 r := fun h => hm.reg r (by
      simp only [resReg, h]; exact fun h => gpr_scr r (by rw [h]; simp))
    cases w
    · cases h
      refine ⟨_, ⟨_, rfl, rfl⟩, fun q => ?_, hm.mem, hf⟩
      have hv : (a.reg TD).setWidth 8 = v := hv
      show (a.set (gpr r) _).reg (gpr q) = (s.regs.set64 r (BitVec.replaceLow (s.regs.get64 r) v)).get64 q
      rw [xget_set, replaceLow8, ← old rfl, ← hv]
      split
      · subst q; rw [set_same]; simp only [lowBits, get_reg]; simp; bits
      · rename_i hq
        rw [set_other _ _ fun h => hq (gpr_inj.mp h)]
        exact hm.reg q fun h => gpr_scr q (h ▸ by simp [resReg, isWide])
    · cases h
      refine ⟨_, ⟨_, rfl, rfl⟩, fun q => ?_, hm.mem, hf⟩
      have hv : (a.reg TD).setWidth 16 = v := hv
      show (a.set (gpr r) _).reg (gpr q) = (s.regs.set64 r (BitVec.replaceLow (s.regs.get64 r) v)).get64 q
      rw [xget_set, replaceLow16, ← old rfl, ← hv]
      split
      · subst q; rw [set_same]; simp only [lowBits, get_reg]; simp; bits
      · rename_i hq
        rw [set_other _ _ fun h => hq (gpr_inj.mp h)]
        exact hm.reg q fun h => gpr_scr q (h ▸ by simp [resReg, isWide])
    · cases h
      refine ⟨a, rfl, wide rfl fun q => ?_⟩
      have hv : a.reg (gpr r) = v.setWidth 64 := hv
      rw [hv]; exact xget_set ..
    · cases h
      refine ⟨a, rfl, wide rfl fun q => ?_⟩
      have hv : a.reg (gpr r) = v.setWidth 64 := hv
      rw [hv]
      refine (xget_set ..).trans ?_
      simp
  · rename_i x b i
    cases h
    obtain ⟨b', i', he, hx, hb⟩ := hd x rfl
    cases he
    obtain ⟨hw1, hw2⟩ := hw
    refine ⟨_, ⟨_, ⟨?_, ?_, rfl⟩, rfl⟩, fun q => ?_, ?_, hf⟩
    · rw [hx, memW_bytes]; exact hw1
    · rw [hx, memW_bytes, hm.mem]; exact hw2
    · exact hm.reg q fun h => gpr_scr q (h ▸ by simp [resReg])
    · show Mem.storeInt a.mem _ _ _ = Mem.storeInt s.dmem _ _ _
      rw [hx, memW_bytes, hm.mem]
      have := hv.low
      congr 1
      rw [← this]
      cases w <;> rfl
  · cases h

/-- **An operation on a destination operand**: read it, compute `v`, write it. -/
theorem dst_steps {w : Width} {d : RegOrMem w} {l : Loc} {k e : List M} (h1 : fetch lab TD d = some l)
    (h3 : writeBack d l.mem = some e) {f live : Live} {s : XData} {a : AState} (hr : Rel f s a)
    (hrd : RmRd A Rd s d) (hwr : RmWr A Wr s d) {st : Kraken.X64.StatusFlags} {v : w.type}
    (hk : ∀ a1, Keep [TD, TA, T2] a a1 → a1.fl = a.fl → (a1.reg l.reg).setWidth w.bits = rmVal A s d →
      ∃ a2, Steps A Rd Wr k a1 a2 ∧ Res w v (a2.reg (resReg d)) ∧ Keep [resReg d, TD, T1, T2] a1 a2 ∧
        FRel live st a2.fl) :
    ∃ a', Steps A Rd Wr (l.code ++ k ++ e) a a' ∧ Rel live (rmSet A { s with status := st } d v) a' := by
  obtain ⟨a1, h11, h12, h13, h14, h15, h16⟩ := fetch_steps (Wr := Wr) h1 (by decide) hr hrd (by simp)
  obtain ⟨a2, h21, h22, h23, h24⟩ := hk a1 h13 h14 h12
  have hr1 := hr.keep (h13.mono (by simp)) h14
  have hmid : Mid { s with status := st } d a2 := by
    refine ⟨fun r hq => ?_, h23.mem.trans hr1.mem⟩
    rw [h23.reg _ ?_]
    · exact hr1.reg r
    · have := gpr_scr r
      simp only [List.mem_cons, not_or] at this ⊢
      exact ⟨hq, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have hmem : MemAt A { s with status := st } d l.mem a2 := by
    intro x hx
    obtain ⟨b, i, hb1, hb2, hb3⟩ := h16 x hx
    refine ⟨b, i, hb1, ?_, hb3⟩
    rw [h23.reg]
    · exact hb2
    · subst hx
      have e1 := base_ne hb3 (x := TD) (by simp) (by decide)
      have e2 := base_ne hb3 (x := T1) (by simp) (by decide)
      have e3 := base_ne hb3 (x := T2) (by simp) (by decide)
      simp [resReg, e1, e2, e3]
  obtain ⟨a3, h31, h32⟩ := writeBack_steps (A := A) (Rd := Rd) (Wr := Wr) h3 hmid hmem (by cases d <;> exact hwr) h22 h24
  exact ⟨a3, (h11.append h21).append h31, h32⟩

end X86Arm
