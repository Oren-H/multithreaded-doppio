import ConLecheX86.F2.Prove.Store.GenVar2
import ConLecheX86.F2.Prove.Store.AppKeepGen
import ConLecheX86.F2.Prove.Store.GenVarCode2
import ConLecheX86.F2.Prove.Store.GenVarLemmas2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Store.GenWay
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left left_zero left_succ left_low4 left_above)

namespace ConLecheX86.F2.Prove.Store.GenVar
open_if_ns ConLecheX86.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

/-! ## The count above the top -/

/-- `us'` is `us` but for the candidate's second unit, which holds `w`. -/
structure Cnt (us : List (BitVec 32)) (c : Nat) (w : BitVec 32) (us' : List (BitVec 32)) : Prop where
  len : us'.length = us.length
  ne : ∀ m, m ≠ c + 1 → us'.getD m 0#32 = us.getD m 0#32
  cnt : us'.getD (c + 1) 0#32 = w
  put : ∀ y, us'.set (c + 1) y = us.set (c + 1) y

theorem Cnt.of {us : List (BitVec 32)} {c : Nat} (h : c + 1 < us.length) (w : BitVec 32) :
    Cnt us c w (us.set (c + 1) w) :=
  ⟨List.length_set .., fun _ hm => getD_set_ne2 (Ne.symm hm), getD_set_self2 h, fun _ => List.set_set ..⟩

theorem Cnt.u64 {us us' : List (BitVec 32)} {c : Nat} {w : BitVec 32} (h : Cnt us c w us') {k : Nat} (h0 : k ≠ c)
    (h1 : k ≠ c + 1) : u64At us' k = u64At us k := by
  unfold u64At
  rw [show us'.getD (k + 1) 0 = us.getD (k + 1) 0 from h.ne _ (by omega), show us'.getD k 0 = us.getD k 0 from h.ne _ h1]

/-- The call's image with the count of step `d` above its top. -/
def cimg (x : GenFix.Args) (d : Nat) : StoreImg2 := { x.img with us := x.img.us.set (x.img.top + 1) (left d) }

variable [XHost]

/-- **The count is no part of the store**: the image with it stands for the same store. -/
theorem cimg_ok {x : GenFix.Args} (hok : StoreImgOK2 x.st x.img) (hv : genVar x.v = true) (he : x.img.top % 2 = 0) (d : Nat) :
    StoreImgOK2 x.st (cimg x d) := by
  have hp : placeU x.st.top x.v = x.st.top := var_place hv (by rw [← hok.top]; exact he)
  have hpi : placeU x.img.top x.v = x.img.top := var_place hv he
  have hst : x.st.padTop2 x.v = x.st := by unfold Store.padTop2; rw [hp]
  have h := GenChunkMk.StoreImgOK2.pad x.v hok (x.img.us.set (x.img.top + 1) (left d)) (List.length_set ..)
    (fun j hj => getD_set_ne2 (by omega)) (by rw [hp]; exact hok.wf2.top_le) (fun h => absurd h (by rw [hpi]; exact Nat.lt_irrefl _))
  rw [hst, hpi] at h
  exact h

theorem cimg_pay {x : GenFix.Args} (hok : StoreImgOK2 x.st x.img) (hp : PayloadOK2 x.st x.img.us) (d : Nat) :
    PayloadOK2 x.st (cimg x d).us :=
  GenChunkMk.PayloadOK2.of_agree hok.wf2 hp (fun j hj => getD_set_ne2 (by have := hok.top; omega))

theorem cimg_grow (x : GenFix.Args) (d : Nat) : Grow2 x.img (cimg x d) :=
  ⟨List.length_set .., fun j hj => getD_set_ne2 (by omega), Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The fold's step as the registers hold it. -/
theorem var_fold_reg (x w : BitVec 64) :
    (w + x) * 18446744072069020081#64 ^^^ ((w + x) * 18446744072069020081#64) >>> 32 = foldW x w := by
  rw [BitVec.add_comm w x]
  rfl

inductive Cut | entry | hash (j : Nat) | hash4 (j : Nat) | hashed | probe (d : Nat) | look (d : Nat) | chk (d : Nat)
  | next (d : Nat) | two (d j : Nat) | tag (d : Nat) | cmp (d j : Nat) | clong (d j : Nat) | hit (d : Nat) | miss (d : Nat)

/-- The slot the walk is at after `d` steps. -/
abbrev slotAt (x : GenFix.Args) (d : Nat) : Nat := x.g.way x.v d

/-- The facts of the ghost values alone. -/
def ArgsOK (x : GenFix.Args) : Prop :=
  StoreImgOK2 x.st x.img ∧ GenOKx x.st x.g ∧ PayloadOK2 x.st x.img.us ∧ x.st.KidsOK x.v ∧
    genVar x.v = true ∧ x.v.fits = true ∧ x.img.top + x.v.units ≤ x.img.limit ∧ x.img.top % 2 = 0 ∧
    CandOK x.st x.img.us x.img.top x.v

/-- What holds at every cut after the entry. -/
def Base (x : GenFix.Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  ArgsOK x ∧ genVarRC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.rdi.toBitVec.toNat = x.v.words ∧ s.regs.rsi.toBitVec.toNat = genOff x.v ∧
  s.regs.r9.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64

def HashRegs (x : GenFix.Args) (t : MachineData) (j : Nat) (s : MachineData) : Prop :=
  Base x t s ∧ s.regs.rcx.toBitVec.toNat = genOff x.v + 1 + j ∧ j < (genKeyWords x.v).length ∧
  KeyRest x.v j s.regs.rax.toBitVec ∧ s.regs.r10.toBitVec = 11400714819323198485#64

/-- At `st_gen_var__hash4`: four key words are left, the four chains stand in `rax`, `rdx`, `r8`, `r11`, and `rdi` is four words less. -/
def Hash4Regs (x : GenFix.Args) (t : MachineData) (j : Nat) (s : MachineData) : Prop :=
  (s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    ArgsOK x ∧ genVarRC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
    s.regs.rdi.toBitVec.toNat + 4 = x.v.words ∧ s.regs.rsi.toBitVec.toNat = genOff x.v ∧
    s.regs.r9.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) ∧
  s.regs.rcx.toBitVec.toNat = genOff x.v + 1 + j ∧ j + 4 ≤ (genKeyWords x.v).length ∧
  KeyRest4 x.v j s.regs.rax.toBitVec s.regs.rdx.toBitVec s.regs.r8.toBitVec s.regs.r11.toBitVec ∧
  s.regs.r10.toBitVec = 11400714819323198485#64

/-- At `st_gen_var__hashed`: `rax` is the hash. -/
def HashedRegs (x : GenFix.Args) (t s : MachineData) : Prop := Base x t s ∧ s.regs.rax.toBitVec = genH64 x.v

/-- What holds all along the walk at step `d`: every slot before it on the path holds another node. -/
def WalkRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  Base x t s ∧ s.regs.r8.toBitVec = x.g.base ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.v) ∧ d < x.g.seqLen ∧
  ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt x e)) ≠ some x.v

/-- At the look of step `d`: `rax` is the slot's byte offset. -/
def ProbeRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  WalkRegs x t d s ∧ s.regs.rax.toBitVec.toNat = 8 * slotAt x d

/-- At `st_gen_var__chk`: `r11` is slot `d`'s word, whose low half is not `hash32`. -/
def ChkRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ s.regs.r11.toBitVec = x.g.slot (slotAt x d) ∧
  (x.g.slot (slotAt x d)).toNat % 2 ^ 32 ≠ hash32 x.v

/-- At `st_gen_var__next`: slot `d` is occupied and holds another node. -/
def NextRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ x.g.slot (slotAt x d) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v

/-- At `st_gen_var__two`, key word `j`: step `d` begins a home; `rax` is the fold over the words before `j` from its
number on. -/
def TwoRegs (x : GenFix.Args) (t : MachineData) (d j : Nat) (s : MachineData) : Prop :=
  WalkRegs x t d s ∧ d % 8 = 0 ∧ 0 < d ∧ d < 528 ∧ s.regs.rcx.toBitVec.toNat = genOff x.v + 1 + j ∧
  j < (genKeyWords x.v).length ∧
  s.regs.rax.toBitVec = ((genKeyWords x.v).take j).foldl foldW (BitVec.ofNat 64 (placeOf d))

/-- At `st_gen_var__miss`: slot `d` is empty. -/
def MissRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ x.g.slot (slotAt x d) = 0#64

/-- At `st_gen_var__tag`: `r11` is slot `d`'s word, whose low half is `hash32`. -/
def TagRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ s.regs.r11.toBitVec = x.g.slot (slotAt x d) ∧
  (x.g.slot (slotAt x d)).toNat % 2 ^ 32 = hash32 x.v

/-- At `st_gen_var__cmp`, word `j` of the key: `r11` is the address `B + 4 h` of slot `d`'s node `h`. -/
def CmpRegs (x : GenFix.Args) (t : MachineData) (d j : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ x.g.slot (slotAt x d) ≠ 0#64 ∧
  (x.g.slot (slotAt x d)).toNat % 2 ^ 32 = hash32 x.v ∧
  fld (hdrAt x.img.us (x.g.hdl (slotAt x d))) 0 8 = fld (hdrAt x.img.us x.img.top) 0 8 ∧
  s.regs.r11.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (x.g.hdl (slotAt x d)) * 4#64 ∧
  s.regs.rcx.toBitVec.toNat = genOff x.v + 1 + j ∧ genOff x.v + 1 + j < x.v.words ∧
  ∀ i, i < j → u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
    u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + i))

/-- At `st_gen_var__clong`: behind key word 0, four words are left. -/
def ClongRegs (x : GenFix.Args) (t : MachineData) (d j : Nat) (s : MachineData) : Prop :=
  CmpRegs x t d j s ∧ 0 < j ∧ genOff x.v + 1 + j + 4 ≤ x.v.words

/-- At `st_gen_var__hit`: slot `d` holds `v`. -/
def HitRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ x.st.node? (x.g.hdl (slotAt x d)) = some x.v

/-- The memory at a cut after the entry, over the image `img`: the CALL state's registers. -/
def CutMem (x : GenFix.Args) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2) : DataMem → Prop :=
  SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ GenCells t.regs.r14.toBitVec x.g) ∗ R))

def cuts (x : GenFix.Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "st_gen_var" | .hash _ => "st_gen_var__hash" | .hash4 _ => "st_gen_var__hash4"
    | .hashed => "st_gen_var__hashed" | .probe _ => "st_gen_var__probe" | .look _ => "st_gen_var__look"
    | .chk _ => "st_gen_var__chk" | .next _ => "st_gen_var__next" | .two _ _ => "st_gen_var__two"
    | .tag _ => "st_gen_var__tag" | .cmp _ _ => "st_gen_var__cmp" | .clong _ _ => "st_gen_var__clong"
    | .hit _ => "st_gen_var__hit" | .miss _ => "st_gen_var__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        genVarRC.args x s ∧ genVarRC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .hash j => HashRegs x t j
    | .hash4 j => Hash4Regs x t j
    | .hashed => HashedRegs x t
    | .probe d => ProbeRegs x t d
    | .look d => ProbeRegs x t d
    | .chk d => ChkRegs x t d
    | .next d => NextRegs x t d
    | .two d j => TwoRegs x t d j
    | .tag d => TagRegs x t d
    | .cmp d j => CmpRegs x t d j
    | .clong d j => ClongRegs x t d j
    | .hit d => HitRegs x t d
    | .miss d => MissRegs x t d
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (genVarRC.pre x t.noMem ∗ R))
    | .hash _ => fun _ => CutMem x R ra t x.img
    | .hash4 _ => fun _ => CutMem x R ra t x.img
    | .hashed => fun _ => CutMem x R ra t x.img
    | .probe d => fun _ => CutMem x R ra t (cimg x d)
    | .look d => fun _ => CutMem x R ra t (cimg x d)
    | .chk d => fun _ => CutMem x R ra t (cimg x d)
    | .next d => fun _ => CutMem x R ra t (cimg x d)
    | .two d _ => fun _ => CutMem x R ra t (cimg x d)
    | .tag d => fun _ => CutMem x R ra t (cimg x d)
    | .cmp d _ => fun _ => CutMem x R ra t (cimg x d)
    | .clong d _ => fun _ => CutMem x R ra t (cimg x d)
    | .hit d => fun _ => CutMem x R ra t (cimg x d)
    | .miss d => fun _ => CutMem x R ra t (cimg x d)
  meas
    | .entry => fun _ => 2 ^ 128
    | .hash4 j => fun _ => 2 ^ 101 + (x.v.words - j)
    | .hash j => fun _ => 2 ^ 100 + (x.v.words - j)
    | .hashed => fun _ => 2 ^ 99
    | .two d j => fun _ => 2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38 + 2 ^ 37) + (x.v.words - j)
    | .probe d => fun _ => 2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38)
    | .look d => fun _ => 2 ^ 40 * (x.g.seqLen - d) + (2 ^ 39 + 2 ^ 38)
    | .tag d => fun _ => 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 39
    | .clong d j => fun _ => 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 38 + (x.v.words - j)
    | .cmp d j => fun _ => 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 37 + (x.v.words - j)
    | .hit d => fun _ => 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 36
    | .chk d => fun _ => 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 36
    | .next d => fun _ => 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35
    | .miss d => fun _ => 2 ^ 40 * (x.g.seqLen - d)

theorem genVarRC_pre (x : GenFix.Args) (t : MachineData) :
    genVarRC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      GenCells t.regs.r14.toBitVec x.g) := rfl

/-! ## The walk's steps -/

theorem gput_flgV (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).flg = t.flg := rfl

/-- The walk of step `d` reaches an empty slot only after slots that hold other nodes: once slot `d` holds another
node, `d + 1` is still below the path's length. -/
theorem walk_next_lt {x : GenFix.Args} {d : Nat} (hg : GenOKx x.st x.g)
    (hprev : ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt x e)) ≠ some x.v)
    (hs : x.g.slot (slotAt x d) ≠ 0#64) : d + 1 < x.g.seqLen := by
  refine hg.next_lt (v := x.v) fun e he => ?_
  rcases Nat.lt_or_ge e d with h | h
  · exact (hprev e h).1
  · rw [show e = d by omega]; exact hs

theorem walk_prev {x : GenFix.Args} {d : Nat}
    (hprev : ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt x e)) ≠ some x.v)
    (hs : x.g.slot (slotAt x d) ≠ 0#64) (hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v) :
    ∀ e, e < d + 1 → x.g.slot (slotAt x e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt x e)) ≠ some x.v := by
  intro e he
  rcases Nat.lt_or_ge e d with h | h
  · exact hprev e h
  · rw [show e = d by omega]; exact ⟨hs, hnot⟩

/-! ## Unit indices in the forms the stepper leaves -/

omit [XHost] in
/-- A word of the candidate at the entry: `4 c + 8 r` bytes past the arena's base, unit `c + 2 r`. -/
theorem idx_c {r : BitVec 64} {c k : Nat} (hr : r.toNat = k) (h : c + 2 * k < 2 ^ 60) :
    (BitVec.ofNat 64 c * 4#64 + r * 8#64).toNat / 4 = c + 2 * k := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  simp only [BitVec.toNat_ofNat]
  omega

/-- A word of the chunk at `r9 + 8 r`, `r9 = B + 4 c`: unit `c + 2 r`. -/
theorem idx_r9 {B r9 r : BitVec 64} {c k : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = k)
    (h : c + 2 * k < 2 ^ 60) : (r9 + r * 8#64 - B).toNat / 4 = c + 2 * k := by
  rw [h9, idx_off]
  exact idx_c hr h

omit [XHost] in
/-- `r9`'s value as a number (for the access checks of the stepper). -/
theorem r9_toNat {B r9 : BitVec 64} {c : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (_hc : c < 2 ^ 60) :
    r9.toNat = (B.toNat + 4 * c) % 2 ^ 64 := by
  rw [h9, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The unit after the candidate's header unit: `(r9 + 4 - B) / 4 = c + 1`. -/
theorem idx_r9_4 {B r9 : BitVec 64} {c : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hc : c < 2 ^ 60) :
    (r9 + 4#64 - B).toNat / 4 = c + 1 := by
  rw [h9, idx_off]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The new top: `top + 2 nw` units (`leaq (%rdx,%rdi,2), %rcx`). -/
theorem top_units {v : Node} {c : Nat} (hu : v.units = 2 * v.words) :
    BitVec.ofNat 64 c + BitVec.ofNat 64 v.words * 2#64 = BitVec.ofNat 64 (c + v.units) := by
  apply BitVec.eq_of_toNat_eq
  rw [hu]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The key tag byte loaded and zero-extended (`movzbl`), as a number. -/
theorem tag8u {us : List (BitVec 32)} {j n : Nat} (h : fld (hdrAt us j) 0 8 = n) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32))) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have e := toNat_unit_lowU us j 8
  rw [h] at e
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at e ⊢
  omega

omit [XHost] in
theorem hpart_zero2 {v : Node} {us : List (BitVec 32)} {j : Nat} (h : fld (hdrAt us j) 0 8 = genKeyTag v) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32))) * 11400714819323198485#64 =
      hpart v 0 := by
  rw [tag8u h, BitVec.mul_comm]
  rfl

omit [XHost] in
/-- Two tag bytes of units compared equal (`cmpb %cl, 0(%r15,%r11,4)`). -/
theorem fld8_eqU {us : List (BitVec 32)} {i j : Nat}
    (h : BitVec.setWidth 8 (us.getD i 0#32) = BitVec.setWidth 8 (us.getD j 0#32)) :
    fld (hdrAt us i) 0 8 = fld (hdrAt us j) 0 8 := by
  rw [← toNat_unit_lowU, ← toNat_unit_lowU, h]

omit [XHost] in
theorem fld8_neU {us : List (BitVec 32)} {i j : Nat}
    (h : (BitVec.setWidth 8 (us.getD i 0#32) == BitVec.setWidth 8 (us.getD j 0#32)) = false) :
    fld (hdrAt us i) 0 8 ≠ fld (hdrAt us j) 0 8 := by
  intro he
  rw [← toNat_unit_lowU, ← toNat_unit_lowU] at he
  rw [BitVec.eq_of_toNat_eq he] at h
  simp at h

omit [XHost] in
/-- A slot whose low half is the `hash32` of a chunk is occupied: `hash32` of a chunk has bit 31 set. -/
theorem slot_ne_of_lowV {g : GenImg} {i : Nat} {v : Node} (hv : genVar v = true)
    (h : (g.slot i).toNat % 2 ^ 32 = hash32 v) : g.slot i ≠ 0#64 := by
  intro h0
  have hc : hash32 v / 2 ^ 31 = 1 := by rw [hash32_class]; exact hv
  rw [h0, BitVec.toNat_zero, Nat.zero_mod] at h
  omega

omit [XHost] in
/-- The slot's high half, loaded as 32 bits at byte 4 of the slot word and zero-extended (`movl 4(%r8,%rax), %eax`):
the handle. -/
theorem slot_hi32_toNat (S : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (S >>> 32))).toNat = S.toNat / 2 ^ 32 := by
  have := S.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
/-- The handle of a slot word, shifted down (`shrq $32, %r11`), as a 64-bit value. -/
theorem slot_shr32_eq {S : BitVec 64} {h : Nat} (hS : S.toNat / 2 ^ 32 = h) : S >>> 32 = BitVec.ofNat 64 h := by
  apply BitVec.eq_of_toNat_eq
  have := S.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- A word of the chunk at `r9 + 8 r + 8`, `r9 = B + 4 c`: unit `c + 2 r + 2`. -/
theorem idx_r9_8 {B r9 r : BitVec 64} {c k m : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = k)
    (h : c + 2 * k + 2 < 2 ^ 60) (hm : c + 2 * k + 2 = m) : (r9 + r * 8#64 + 8#64 - B).toNat / 4 = m := by
  subst h9
  have hB := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  omega

omit [XHost] in
/-- The same word as a byte offset: `4 (c + 2 r + 2)`. -/
theorem off_r9_8 {B r9 r : BitVec 64} {c k m : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = k)
    (h : c + 2 * k + 2 < 2 ^ 60) (hm : c + 2 * k + 2 = m) : (r9 + r * 8#64 + 8#64 - B).toNat = 4 * m := by
  subst h9
  have hB := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  omega

/-- A fact kept away from the side-condition solvers of the stepper. Their `assumption` test unfolds every
equation of the context at default transparency: with the compare's outcome `u64At us a = u64At us b` in the
context, each frame match of the steps after it unfolds `u64At` and `List.getD`; the arithmetic facts are kept away
for the same reason. -/
structure Keep (p : Prop) : Prop where
  out : p

/-- A word of the candidate at `r9 + 8 r`, `r9 = B + 4 c`, as a byte offset: `4 (c + 2 r)`. -/
theorem off_r9 {B r9 r : BitVec 64} {c k : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = k)
    (h : c + 2 * k < 2 ^ 60) : (r9 + r * 8#64 - B).toNat = 4 * (c + 2 * k) := by
  rw [h9, idx_off, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The candidate's second unit as a byte offset (`4(%r9)`). -/
theorem off_r9_4 {B r9 : BitVec 64} {c : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hc : c < 2 ^ 60) :
    (r9 + 4#64 - B).toNat = 4 * (c + 1) := by
  rw [h9, idx_off]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- A word at `r + 8 q + b` (`b = 8 m`), `r = B + 4 c`, as a byte offset: `4 (c + 2 (k + m))`. -/
theorem off_disp {B r q : BitVec 64} {c k m : Nat} (h9 : r = B + BitVec.ofNat 64 c * 4#64) (hq : q.toNat = k)
    (h : c + 2 * k + 2 * m < 2 ^ 60) : (r + q * 8#64 + BitVec.ofNat 64 (8 * m) - B).toNat = 4 * (c + 2 * (k + m)) := by
  subst h9
  have hB := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hq]
  omega

/-! ## The ends -/

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem var_exh {x : GenFix.Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    genVarRC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨MakerEnds.of_exh (t := t.noMem) (s := st.noMem) hsp h14 h15 hdf hkept, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `st_gen_var`: what the contract's outcome asks, from the result and the memory. -/
theorem var_ret {x : GenFix.Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store)
    (img' : StoreImg2) (g' : GenImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.intern2 x.v = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ GenOKx st' g' ∧
      PayloadOK2 st' img'.us ∧ Grow2 x.img img' ∧ g'.base = x.g.base ∧ g'.lg = x.g.lg ∧
      (∀ w ∈ freshW x.v, Fresh02 x.img img' st.regs.rax.toBitVec.toNat w) ∧
      Pad02 x.img img' (placeU x.img.top x.v) ∧ AppKeep x.img img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ R)) :
    genVarRC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [genVarRC, withPost, genVarC, GenMadeRPost2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right g'
    (SepProp.pure_intro hres)))

/-- The pad fact of the post: the placement is the top (a chunk at an even top), so nothing is asked. -/
theorem pad_top {x : GenFix.Args} (hvar : genVar x.v = true) (hev : x.img.top % 2 = 0) (img' : StoreImg2) :
    Pad02 x.img img' (placeU x.img.top x.v) := by
  intro hlt
  rw [var_place hvar hev] at hlt
  exact absurd hlt (Nat.lt_irrefl _)

/-- A HIT gives `intern2`'s answer. -/
theorem intern2_hit {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  have hi : st.index[v]? = some h := (hwf.index _ _).mpr hv
  unfold Store.intern2
  rw [hi]

end ConLecheX86.F2.Prove.Store.GenVar
