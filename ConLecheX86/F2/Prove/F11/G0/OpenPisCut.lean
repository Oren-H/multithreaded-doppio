import ConLecheX86.F2.Prove.F11.G0.OpenCallees
import ConLecheX86.F2.Prove.F11.G0.OpenModel
import ConLecheX86.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.Code
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)
open ConLecheX86.F2.Prove.F11.G0.OpenModel
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)

namespace ConLecheX86.F2.Prove.F11.G0.OpenPisCut
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.F2.Prove.F11.G0.OpenPisCode (code)

variable [XHost]

/-! ## Stack and room pieces -/

omit [XHost] in
theorem sub_8_8 (T : BitVec 64) : T - 8#64 - 8#64 = T - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub_16_8 (T : BitVec 64) : T - 16#64 - 8#64 = T - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub_24_8 (T : BitVec 64) : T - 24#64 - 8#64 = T - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub_32_8 (T : BitVec 64) : T - 32#64 - 8#64 = T - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The entry's `rsp` (`S + 40`) less the 48 bytes of the frame and a callee's return cell: the callee's entry. -/
theorem sub_48 (S : BitVec 64) : S + 40#64 - BitVec.ofNat 64 48 = S - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem add40_sub40 (S : BitVec 64) : S + 40#64 - 40#64 = S := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The function's five frame words at the top of the stack area. -/
theorem split40 {lo T : BitVec 64} (h : lo.toNat + 40 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗
      memRegion lo ((T - 40#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e24 : (T - 24#64).toNat = T.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e32 : (T - 32#64).toNat = T.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split8 (by lia), split8 (r := T - 8#64) (by lia), sub_8_8, split8 (r := T - 16#64) (by lia), sub_16_8,
    split8 (r := T - 24#64) (by lia), sub_24_8, split8 (r := T - 32#64) (by lia), sub_32_8]

omit [XHost] in
theorem s40_8 (S : BitVec 64) : S + 40#64 - 8#64 = S + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem s40_16 (S : BitVec 64) : S + 40#64 - 16#64 = S + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem s40_24 (S : BitVec 64) : S + 40#64 - 24#64 = S + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem s40_32 (S : BitVec 64) : S + 40#64 - 32#64 = S + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The stack area of the call (`S + 40` = the entry's `rsp`, `S` the loop's) as the five frame words at `S + 32`,
.., `S`, the callee's return cell at `S - 8` and the rest below: the form of the cut's memory, for a return. -/
theorem split40s {lo S : BitVec 64} (h : lo.toNat + 8 ≤ S.toNat) (h2 : S.toNat + 40 < 2 ^ 64) :
    memRegion lo ((S + 40#64).toNat - lo.toNat) = memRegion (S + 32#64) 8 ∗ memRegion (S + 24#64) 8 ∗
      memRegion (S + 16#64) 8 ∗ memRegion (S + 8#64) 8 ∗ memRegion S 8 ∗ memRegion (S - 8#64) 8 ∗
      memRegion lo ((S - 8#64).toNat - lo.toNat) := by
  have e : (S + 40#64).toNat = S.toNat + 40 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [split40 (T := S + 40#64) (by lia), s40_8, s40_16, s40_24, s40_32, add40_sub40, split8 (r := S) h]

/-! ## The contract's pieces as they read (by `rfl`: no definition of another module is unfolded) -/

section Forms

variable {σ : Type} [IndCtx σ] {W : SView}

omit [XHost] in
theorem cells_eq (B S : BitVec 64) (wi : W.Img) : W.cells B S wi = (X86WP.Heap.pointsToWords32 B (W.arena wi)) ∗ W.rest B S wi := rfl

omit [XHost] in
theorem ibroom_eq (S base top lim : BitVec 64) :
    IbRoom S base top lim = ((S + 936#64) ↦₆₄ base) ∗ ((S + 944#64) ↦₆₄ top) ∗ ((S + 952#64) ↦₆₄ lim) ∗
      memRegion top (lim.toNat - top.toNat) := rfl

omit [XHost] in
theorem openout_none (S base top lim : BitVec 64) : OpenOut S base top lim none = IbRoom S base top lim := rfl

omit [XHost] in
theorem openout_some (S base top lim : BitVec 64) (fs : List Handle) (b : Handle) :
    OpenOut S base top lim (some (fs, b)) =
      ⌜IbRoomGrow base top (round8 (4 * fs.length)) lim⌝ ∗
        (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * fs.length))) lim ∗ IbList top (cells32 fs) ∗
          memRegion (top + BitVec.ofNat 64 (4 * fs.length)) (round8 (4 * fs.length) - 4 * fs.length)) := rfl

omit [XHost] in
theorem stackmem_eq (lo : BitVec 64) (t : MachineData) :
    StackMem lo t = memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) := rfl

omit [XHost] in
theorem cells32_nil : cells32 [] = [] := rfl

omit [XHost] in
theorem iblist_nil (a : BitVec 64) : IbList a [] = emp := rfl

omit [XHost] in
theorem bodyOr0_none : bodyOr0 none = 0 := rfl

theorem pre_eq (x : OArgs σ W) (t : MachineData) : (openPisC σ W).pre x t.noMem =
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (W.arena x.wi)) ∗ W.rest t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi) ∗
      (((t.regs.r14.toBitVec + 936#64) ↦₆₄ x.base) ∗ ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗
        ((t.regs.r14.toBitVec + 952#64) ↦₆₄ x.lim) ∗ memRegion x.top (x.lim.toNat - x.top.toNat)) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) := rfl

theorem post_eq (x : OArgs σ W) (t st : MachineData) : (openPisC σ W).post x t st =
    ∃∗ r : Option (List Handle × Handle), ∃∗ s' : σ, ∃∗ wi' : W.Img,
      ⌜openPisAtFvarsFF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat x.s =
          .ok (r, s') ∧ W.ok (IndCtx.store s') wi' ∧ W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∧
        W.lok wi' x.lo⌝ ∗
        (W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∗
          OpenOut t.regs.r14.toBitVec x.base x.top x.lim r ∗ StackMem x.lo t) := rfl

end Forms

omit [XHost] in
theorem ex3_intro {α β γ : Type _} {P : α → β → γ → SepProp} (a : α) (b : β) (c : γ) :
    P a b c ⊢ ∃∗ x, ∃∗ y, ∃∗ z, P x y z :=
  entails_trans (sepExists_intro (P := fun z => P a b z) c)
    (entails_trans (sepExists_intro (P := fun y => ∃∗ z, P a y z) b)
      (sepExists_intro (P := fun x => ∃∗ y, ∃∗ z, P x y z) a))

omit [XHost] in
/-- The memory after a call whose post opens two ghost values under a pure fact. -/
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `sat_open2` under a WP judgement. -/
theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

/-! ## Facts of the model's handles -/

omit [XHost] in
theorem cells32_toNat : ∀ (as : List Handle), (∀ a ∈ as, a < 2 ^ 32) → (cells32 as).map BitVec.toNat = as
  | [], _ => rfl
  | a :: as, h => by
    show (BitVec.ofNat 32 a).toNat :: (cells32 as).map BitVec.toNat = a :: as
    rw [cells32_toNat as (fun b hb => h b (List.mem_cons_of_mem a hb)), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (h a List.mem_cons_self)]

omit [XHost] in
theorem cells32_mem {as : List Handle} {v : BitVec 32} (hv : v ∈ cells32 as) : ∃ a ∈ as, v = BitVec.ofNat 32 a :=
  List.mem_map.1 hv |>.imp fun _ ⟨h1, h2⟩ => ⟨h1, h2.symm⟩

/-! ## The cut table -/

inductive Cut (σ : Type) (W : SView) where
  | entry
  | loop (sm : σ) (wi : W.Img) (as : List Handle)
  | done (sm : σ) (wi : W.Img) (as : List Handle)

/-- At the entry: the call's state. -/
def EntryP (σ : Type) [IndCtx σ] (W : SView) (x : OArgs σ W) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (openPisC σ W).args x s ∧ (openPisC σ W).acc x s ∧
  StackAt 0 s.regs.rsp.toBitVec ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx

def Inv (σ : Type) [IndCtx σ] (W : SView) (x : OArgs σ W) (t : MachineData) (sm : σ) (wi : W.Img)
    (as : List Handle) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbp.toBitVec.toNat + as.length = t.regs.rdi.toBitVec.toNat ∧
  s.regs.r12.toBitVec = x.top ∧ s.regs.r13.toBitVec.toNat = as.length ∧
  ((IndCtx.store sm).viewE? s.regs.rbx.toBitVec.toNat).isSome ∧
  openPisAtFvarsFF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat x.s =
    openTail as.toArray s.regs.rbp.toBitVec.toNat s.regs.rbx.toBitVec.toNat
      (t.regs.rdx.toBitVec.toNat + as.length) sm ∧
  W.ok (IndCtx.store sm) wi ∧ (IndCtx.store sm).WF2 ∧
  W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec wi ∧ W.lok wi x.lo ∧
  (∀ a ∈ as, ((IndCtx.store sm).decodeE a).isSome ∧ a < 2 ^ 32) ∧
  (as = [] ∨ t.regs.rdx.toBitVec.toNat + as.length ≤ 2 ^ 32) ∧
  x.top.toNat + 4 * as.length ≤ x.lim.toNat ∧ IbRoomOK x.base x.top x.lim ∧
  RdOK t.regs.r15.toBitVec (4 * (W.arena wi).length) ∧ IbRoomAcc t.regs.r14.toBitVec x.top x.lim ∧
  StackArea x.lo t.regs.rsp.toBitVec ∧ x.lo.toNat + 48 + W.need ≤ t.regs.rsp.toBitVec.toNat ∧
  RdOK (s.regs.rsp.toBitVec - 8#64) 48 ∧ WrOK (s.regs.rsp.toBitVec - 8#64) 48

def LMem {σ : Type} {W : SView} (x : OArgs σ W) (t : MachineData) (wi : W.Img) (as : List Handle)
    (r : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (W.arena wi)) ∗ W.rest t.regs.r15.toBitVec t.regs.r14.toBitVec wi ∗
    ((t.regs.r14.toBitVec + 936#64) ↦₆₄ x.base) ∗ ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗
    ((t.regs.r14.toBitVec + 952#64) ↦₆₄ x.lim) ∗ IbList x.top (cells32 as) ∗
    memRegion (x.top + BitVec.ofNat 64 (4 * as.length))
      (x.lim.toNat - (x.top + BitVec.ofNat 64 (4 * as.length)).toNat) ∗
    memRegion x.lo (r.toNat - x.lo.toNat)

def cuts (σ : Type) [IndCtx σ] (W : SView) (x : OArgs σ W) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut σ W) where
  lab
    | .entry => "ib_open_pis"
    | .loop .. => "ib_open_pis__loop"
    | .done .. => "ib_open_pis__done"
  pre
    | .entry => fun s => EntryP σ W x t s
    | .loop sm wi as => fun s => Inv σ W x t sm wi as s
    | .done sm wi as => fun s => Inv σ W x t sm wi as s ∧ s.regs.rbp.toBitVec = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((openPisC σ W).pre x t.noMem ∗ R))
    | .loop _ wi as => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rdx.toBitVec) ∗
        (LMem x t wi as s.regs.rsp.toBitVec ∗ R))
    | .done _ wi as => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rdx.toBitVec) ∗
        (LMem x t wi as s.regs.rsp.toBitVec ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop .. => fun s => s.regs.rbp.toBitVec.toNat + 1
    | .done .. => fun _ => 0

/-! ## The return -/

/-- A return of `ib_open_pis` with the answer `r`, the model's end state `s'` and the view's image `wi'`: the
System V return (`rsp` up by 8, the saved registers and the kept fields as at the call) with the post's memory. -/
theorem ret_out {σ : Type} [IndCtx σ] {W : SView} {x : OArgs σ W} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (r : Option (List Handle × Handle)) (s' : σ) (wi' : W.Img)
    (hrun : openPisAtFvarsFF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat x.s =
      .ok (r, s'))
    (hok : W.ok (IndCtx.store s') wi') (hacc : W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec wi')
    (hlok : W.lok wi' x.lo) (hrax : st.regs.rax.toBitVec.toNat = bodyOr0 r) (hrdx : st.regs.rdx.toBitVec = x.top)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∗ OpenOut t.regs.r14.toBitVec x.base x.top x.lim r ∗
        StackMem x.lo t) ∗ R)) :
    (openPisC σ W).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, ⟨r, s', hrun, hrax, hrdx⟩⟩
  refine Satisfies.mono (sepConj_mono (entails_refl _) (sepConj_mono (entails_refl _) (sepConj_mono_left ?_))) hm
  rw [post_eq]
  refine entails_trans ?_ (ex3_intro r s' wi')
  exact pure_intro ⟨hrun, hok, hacc, hlok⟩

/-! ## The three regions (stated) and the assembly -/

/-- The entry region (`OpenPisEntry.r_entry`). -/
def EntryRegion (σ : Type) [IndCtx σ] (W : SView) : Prop :=
  ∀ {k : Nat}, XInfixAt code k → ∀ (x : OArgs σ W) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts σ W x R ra t).Region ((openPisC σ W).Outcome 0 x R ra t) .entry

/-- The loop region, relative to the two callees (`OpenPisLoop.r_loop`). -/
def LoopRegion (σ : Type) [IndCtx σ] (W : SView) : Prop :=
  ∀ {k : Nat}, XInfixAt code k → (instListWC σ W).Meets 0 (Kraken.Labels.label! "inst_list") →
    (mkFVarWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
    ∀ (x : OArgs σ W) (R : SepProp) (ra : Int64) (t : MachineData) (sm : σ) (wi : W.Img) (as : List Handle),
      (cuts σ W x R ra t).Region ((openPisC σ W).Outcome 0 x R ra t) (.loop sm wi as)

/-- The end of the loop, relative to `inst_list` (`OpenPisDone.r_done`). -/
def DoneRegion (σ : Type) [IndCtx σ] (W : SView) : Prop :=
  ∀ {k : Nat}, XInfixAt code k → (instListWC σ W).Meets 0 (Kraken.Labels.label! "inst_list") →
    ∀ (x : OArgs σ W) (R : SepProp) (ra : Int64) (t : MachineData) (sm : σ) (wi : W.Img) (as : List Handle),
      (cuts σ W x R ra t).Region ((openPisC σ W).Outcome 0 x R ra t) (.done sm wi as)

/-- **The assembly**: the three regions give `openPisC σ W` (reservation 0) at `ib_open_pis`. -/
theorem meets_of {σ : Type} [IndCtx σ] (W : SView) {k : Nat} (hk : XInfixAt code k)
    (hil : (instListWC σ W).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hfv : (mkFVarWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (he : EntryRegion σ W) (hl : LoopRegion σ W) (hd : DoneRegion σ W) :
    (openPisC σ W).Meets 0 (Kraken.Labels.label! "ib_open_pis") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hreg : ∀ j, (cuts σ W x R ra t).Region ((openPisC σ W).Outcome 0 x R ra t) j := fun
    | .entry => he hk x R ra t
    | .loop sm wi as => hl hk hil hfv x R ra t sm wi as
    | .done sm wi as => hd hk hil x R ra t sm wi as
  exact (cuts σ W x R ra t).runs_label hreg .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl, rfl, rfl⟩ hmem

end ConLecheX86.F2.Prove.F11.G0.OpenPisCut
