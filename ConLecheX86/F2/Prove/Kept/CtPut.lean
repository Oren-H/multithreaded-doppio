import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.Prove.Kept.CtPut
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.Prove.Kept.CtPut (frame48 low32 sat_open2 wpS_open2)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.CtPut

/-- The F_NRES bit (bit 10) of the header unit of node `h`: `true` = the node is not known to resolve. -/
def nresW (us : List (BitVec 32)) (h : Nat) : Bool := (us.getD h 0#32).toNat / 1024 % 2 == 1

def put3 (o : Nat) (us : List (BitVec 32)) (h v : Nat) : List (BitVec 32) :=
  us.set (h + 6 + o / 4) (BitVec.ofNat 32 v)

/-- The ghost values of a call: `kr_fresh`'s, the key as a `Nat`, the value. -/
structure Args where
  fx : FArgs
  /-- The key, as a `Nat` (`fx.h` is a `Handle`: `omega` reads no fact typed at it). -/
  h : Nat
  v : Nat

def FreshOK (x : FArgs) : Prop :=
  StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.h).isSome ∧ (x.ovl = 0#64 ↔ x.V.ovl = []) ∧
    x.lit.getLsbD 0 = x.st.natRes ∧ (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.st.strRes ∧ (x.V.ovl = [] → NameOK x.st x.V x.img.us) ∧
    x.lo.toNat + 16 ≤ x.lim.toNat

/-- **What the put leaves**: the store `st'` and its image `img'` after it (`o` = the half). -/
def Post (o : Nat) (x : Args) (st' : Store) (img' : StoreImg2) : Prop :=
  if nresW x.fx.img.us x.h then
    ∃ img1, freshStore x.fx.st x.fx.V x.fx.h = some st' ∧ StoreImgOK2 st' img1 ∧ FreshWords x.fx.st x.fx.img img1 ∧
      img' = (if nresW img1.us x.h then img1 else { img1 with us := put3 o img1.us x.h x.v })
  else st' = x.fx.st ∧ img' = { x.fx.img with us := put3 o x.fx.img.us x.h x.v }

variable [XHost]

def ctPutC (o : Nat) : Contract Args where
  pre x t := fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 32#64)
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.fx.h = x.h ∧ x.h + 7 < x.fx.img.us.length ∧
    t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v ∧ FreshOK x.fx ∧ ∃ n us, x.fx.st.node? x.h = some (.e (.const n us))
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜Post o x st' img'⌝ ∗
    fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx.img ∧
    StackArea x.fx.lo (t.regs.rsp.toBitVec - 48#64)

theorem ctPutC_pre (o : Nat) (x : Args) (t : MachineData) :
    (ctPutC o).pre x t = fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 32#64) :=
  rfl

/-! ## Unit lemmas -/

omit [XHost] in
/-- The guard's test is the F_NRES bit: the zero flag is set iff `nresW` is false. -/
theorem guard_nres (us : List (BitVec 32)) (j : Nat) :
    ((us.getD j 0#32 &&& 1024#32) == 0#32) = !nresW us j := by
  unfold nresW
  generalize us.getD j 0#32 = w
  have e : (1024#32 : BitVec 32) = BitVec.twoPow 32 10 := by decide
  rw [e, BitVec.and_twoPow]
  have hb : w.getLsbD 10 = (w.toNat / 1024 % 2 == 1) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    simp only [Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ 10) with h | h <;> simp [h]
  rw [hb]
  rcases (w.toNat / 1024 % 2 == 1)
  · simp
  · simp only [Bool.not_true]; decide

/-- A return: what the contract's outcome asks, from the image after and the memory. -/
theorem cp_ret {o : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store}
    {img' : StoreImg2}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hpost : Post o x st' img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗
      (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗ R)) :
    (ctPutC o).Outcome 48 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [ctPutC, MachineData.noMem]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st')
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img')
  exact SepProp.pure_intro hpost

/-- `cp_ret` with the reservation in the five pieces of the fresh path. -/
theorem cp_ret2 {o : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store}
    {img' : StoreImg2} {a b : BitVec 64}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hpost : Post o x st' img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a) ∗
        ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ b)) ∗
      (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗ R)) :
    (ctPutC o).Outcome 48 x R ra t ⟨st, ra⟩ :=
  cp_ret hrsp hdf hsaved hkept hpost
    (SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (frame48 _ _ _))) hm)

omit [XHost] in
theorem put3_def (o : Nat) (us : List (BitVec 32)) (h v : Nat) :
    put3 o us h v = us.set (h + 6 + o / 4) (BitVec.ofNat 32 v) := rfl

omit [XHost] in
theorem post_clear {o : Nat} {x : Args} {st' : Store} {img' : StoreImg2} (hn : nresW x.fx.img.us x.h = false)
    (h : st' = x.fx.st ∧ img' = { x.fx.img with us := put3 o x.fx.img.us x.h x.v }) : Post o x st' img' := by
  unfold Post; rw [if_neg (by rw [hn]; decide)]; exact h

omit [XHost] in
theorem post_set {o : Nat} {x : Args} {st' : Store} {img' : StoreImg2} (hn : nresW x.fx.img.us x.h = true)
    (h : ∃ img1, freshStore x.fx.st x.fx.V x.fx.h = some st' ∧ StoreImgOK2 st' img1 ∧
      FreshWords x.fx.st x.fx.img img1 ∧
      img' = (if nresW img1.us x.h then img1 else { img1 with us := put3 o img1.us x.h x.v })) :
    Post o x st' img' := by
  unfold Post; rw [if_pos hn]; exact h

/-- The single cut of a put. -/
inductive Cut | entry

def cuts (o : Nat) (lab : String) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => lab
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (ctPutC o).args x s ∧ (ctPutC o).acc x s ∧ StackOK 48 s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ ((ctPutC o).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

end ConLecheX86.F2.Prove.Kept.CtPut
