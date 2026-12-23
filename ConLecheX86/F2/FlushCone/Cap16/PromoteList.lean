import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (StackFit)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.Cap16.List74
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

open_if_ns ConLecheX86.F2.Prove.Cap16

/-! ## A run's words, promoted left to right -/

/-- One word's step keeps the store growing. -/
theorem PromotedW.ext' {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    Store.Ext st st' := by
  rcases Nat.lt_or_ge h sb with hl | hg
  · rw [(hw.1 hl).2]; exact Store.Ext.refl _
  · exact (hw.2 hg).ext

/-- A run promoted left to right keeps the store growing. -/
theorem PromotedList.ext' {sb : Nat} {src st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') : Store.Ext st st' := by
  induction hl with
  | nil => exact Store.Ext.refl _
  | cons hw _ ih => exact (PromotedW.ext' hw).trans ih

/-- **One more word at the right end**: the loop's step. -/
theorem PromotedList.snoc {sb : Nat} {src st st1 st2 : Store} {hs hs' : List Handle} {h h' : Handle}
    (hl : PromotedList sb src st st1 hs hs') (hw : PromotedW src st1 st2 sb h h') :
    PromotedList sb src st st2 (hs ++ [h]) (hs' ++ [h']) := by
  revert hw
  induction hl with
  | nil => intro hw; exact PromotedList.cons hw PromotedList.nil
  | cons h1 _ ih => intro hw; exact PromotedList.cons h1 (ih hw)

/-- The clause of the posts, from the store `st0`. -/
def NameZ (st0 st : Store) (img : StoreImg2) : Prop :=
  ∀ (hh : Handle) (v : NodeN), st.node? hh = some (.n v) → st0.node? hh = none →
    F2.Prove.Env.nw img.us hh = 0

theorem NameZ.refl (st : Store) (img : StoreImg2) : NameZ st st img := by
  intro hh v h1 h0
  rw [h1] at h0
  cases h0

theorem NameZ.trans {st0 st1 st2 : Store} {img1 img2 : StoreImg2}
    (h01 : NameZ st0 st1 img1) (h12 : NameZ st1 st2 img2) (hx : Store.Ext st1 st2)
    (hok1 : StoreImgOK2 st1 img1) (hg : Grow2 img1 img2) : NameZ st0 st2 img2 := by
  intro hh v hn2 hn0
  cases hn1 : st1.nodes[hh]? with
  | none => exact h12 hh v hn2 (by simp only [Store.node?, hn1, Option.map_none])
  | some ent =>
    have he2 := hx.nodes hh ent hn1
    have hv : ent.node = .n v := by
      simp only [Store.node?, he2, Option.map_some] at hn2
      exact Option.some.inj hn2
    have h1 : st1.node? hh = some (.n v) := by simp only [Store.node?, hn1, Option.map_some, hv]
    have hz := h01 hh v h1 hn0
    rw [F2.Prove.Env.nw_grow hok1 hg h1]
    exact hz

/-! ## Lists -/

theorem take_set_succ {α : Type} (l : List α) (i : Nat) (v : α) (hi : i < l.length) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl i), List.getElem?_set_self hi]; rfl

theorem take_succ_getD (l : List (BitVec 32)) (i : Nat) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i 0#32] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem getD_of_drop {ws hs : List (BitVec 32)} {i : Nat} (hd : ws.drop i = hs.drop i)
    (hi : i < hs.length) : ws.getD i 0#32 = hs.getD i 0#32 := by
  have hl := congrArg List.length hd
  simp only [List.length_drop] at hl
  have hiw : i < ws.length := by omega
  have h1 : hs.drop i = hs[i] :: hs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h2 : ws.drop i = ws[i] :: ws.drop (i + 1) := List.drop_eq_getElem_cons hiw
  rw [h1, h2] at hd
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact (List.cons.inj hd).1

theorem drop_succ_of_drop {ws hs : List (BitVec 32)} {i : Nat} (hd : ws.drop i = hs.drop i) :
    ws.drop (i + 1) = hs.drop (i + 1) := by
  rw [← List.tail_drop, hd, List.tail_drop]

theorem getD_mem {hs : List (BitVec 32)} {i : Nat} (hi : i < hs.length) : hs.getD i 0#32 ∈ hs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c :=
  ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

/-! ## The stack area in the pieces the frame uses -/

/-- The saved `rbx` at `r - 8`, the saved `rbp` at `r - 16`, the alignment word at `r - 24`, the callee's
return cell at `r - 32`, and the rest of the stack area below. -/
theorem area4 (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)))) := by
  have hr := r.isLt
  have hl := lo.isLt
  have e32 : (r - 32#64).toNat = r.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e32]
  have e : r.toNat - lo.toNat = r.toNat - 32 - lo.toNat + 8 + 8 + 8 + 8 := by omega
  rw [e, memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega),
    memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega)]
  have a1 : lo + BitVec.ofNat 64 (r.toNat - 32 - lo.toNat) = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a2 : lo + BitVec.ofNat 64 (r.toNat - 32 - lo.toNat + 8) = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a3 : lo + BitVec.ofNat 64 (r.toNat - 32 - lo.toNat + 8 + 8) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a4 : lo + BitVec.ofNat 64 (r.toNat - 32 - lo.toNat + 8 + 8 + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [a1, a2, a3, a4]
  ac_rfl

/-! ## Heap-layer helpers -/

theorem any_absorb' {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- The memory after a call whose post opens three ghost values under a pure fact. -/
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

variable [XHost]

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-- `rsp` written with the value it is known to hold. -/
theorem wpS_rsp {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rsp.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rsp := UInt64.ofBitVec v } } M) : wpS p Q E s M := by
  subst h; exact hw

/-- `rbx` written with the value it is known to hold. -/
theorem wpS_rbx {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rbx.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rbx := UInt64.ofBitVec v } } M) : wpS p Q E s M := by
  subst h; exact hw

/-- `r14` and `r15` written with the entry's. -/
theorem wpS_r1415 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v w : UInt64} (h14 : s.regs.r14 = v) (h15 : s.regs.r15 = w)
    (hw : wpS p Q E { s with regs := { s.regs with r14 := v, r15 := w } } M) : wpS p Q E s M := by
  subst h14; subst h15; exact hw

/-! ## The cuts -/

/-- The entry's facts, at every cut: DF clear, the contract's `args` and `acc`, the entry's alignment. -/
def TFacts (V : Tables2) (x : ListArgs V) (t : MachineData) : Prop :=
  t.df = false ∧ (listC V).args x t ∧ (listC V).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

structure LG (V : Tables2) where
  i : Nat
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 32)

def LFacts (V : Tables2) (x : ListArgs V) (t : MachineData) (g : LG V) : Prop :=
  g.i ≤ x.hs.length ∧ g.ws.length = x.hs.length ∧ g.ws.drop g.i = x.hs.drop g.i ∧
    PromotedList x.sb x.src x.st g.st ((x.hs.take g.i).map (·.toNat)) ((g.ws.take g.i).map (·.toNat)) ∧
    StoreImgOK2 g.st g.img ∧ V.ok g.st g.img g.vi ∧ V.acc t.regs.r14.toBitVec g.vi ∧ Grow2 x.img g.img ∧
    LitResOK g.st x.lr ∧ ScratchOK x.src g.img.us x.sus ∧ SrcAgree x.src g.st x.sb ∧ g.st.decl = x.st.decl ∧
    NameZ x.st g.st g.img ∧
    ConLecheX86.F2.Flush.Promote.CacheZero2 g.st g.img.us x.st.top ∧
    ConLecheX86.Model.Store.PadsOK2 g.st g.img.us

inductive Cut (V : Tables2) | entry | loop (g : LG V)

def cuts (V : Tables2) (x : ListArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab | .entry => "cap_promote_list" | .loop _ => "cap_promote_list__loop"
  pre
    | .entry => fun s => s = t ∧ TFacts V x t
    | .loop g => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧
        s.regs.rbx.toBitVec = x.eb + BitVec.ofNat 64 (8 * x.off + 4) + BitVec.ofNat 64 (4 * g.i) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.hs.length - g.i) ∧
        s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
        s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ TFacts V x t ∧ LFacts V x t g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((listC V).pre x t.noMem ∗ R))
    | .loop g => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
        (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        (memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat) ∗
        (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec g.img ∗
        (ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.img.limit x.sus ∗
        (V.cells t.regs.r14.toBitVec g.vi ∗
        (((t.regs.r14.toBitVec + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
        (LitCell t.regs.r14.toBitVec x.lr ∗
        (ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
        (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
        (((x.eb + BitVec.ofNat 64 (8 * x.off)) ↦₃₂ BitVec.ofNat 32 x.hs.length) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (x.eb + BitVec.ofNat 64 (8 * x.off + 4)) g.ws ∗ R)))))))))))))))
  meas | .entry => fun _ => x.hs.length + 1 | .loop g => fun _ => x.hs.length - g.i

/-! ## The return -/

/-- **A return of `cap_promote_list`**: the contract's outcome from the cells after the loop, the frame undone. -/
theorem l_ret {V : Tables2} {x : ListArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (hs' : List (BitVec 32))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : PromotedList x.sb x.src x.st st' x.ns (hs'.map (·.toNat)) ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ LitResOK st' x.lr ∧
      ScratchOK x.src img'.us x.sus ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      NameZ x.st st' img' ∧ hs'.length = x.hs.length ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧ ConLecheX86.Model.Store.PadsOK2 st' img'.us)
    (hroom : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) (v1 v2 : BitVec 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v1) ∗
        (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗
        (memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
        (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        (memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat) ∗
        (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.img.limit x.sus ∗
        (V.cells t.regs.r14.toBitVec vi' ∗
        (((t.regs.r14.toBitVec + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
        (LitCell t.regs.r14.toBitVec x.lr ∗
        (ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
        (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
        (((x.eb + BitVec.ofNat 64 (8 * x.off)) ↦₃₂ BitVec.ofNat 32 x.hs.length) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (x.eb + BitVec.ofNat 64 (8 * x.off + 4)) hs' ∗ R))))))))))))))) :
    (listC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  have hpost : ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
      V.cells t.regs.r14.toBitVec vi' ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
      LitCell t.regs.r14.toBitVec x.lr ∗ ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
      ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.img.limit x.sus) ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ x.eb) ∗
      ((x.eb + BitVec.ofNat 64 (8 * x.off)) ↦₃₂ BitVec.ofNat 32 x.hs.length) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (x.eb + BitVec.ofNat 64 (8 * x.off + 4)) hs')) ⊢
      (listC V).post x t.noMem st.noMem :=
    Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
      (Entails.sepExists_right hs' (SepProp.pure_intro hφ))))
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (entails_trans ?_ (sepConj_mono_left hpost))) hm
  rw [area4 x.lo t.regs.rsp.toBitVec hroom, show O_SCR_BASE = 2048 from rfl, show O_ENV_BASE = 1248 from rfl]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _))) ?_
  xent

/-! ## Branch facts -/

omit [XHost] in
theorem off_ne_zero {rdi : BitVec 64} {off : Nat} (hdi : rdi.toNat = off) (h0 : off ≠ 0)
    (h32 : off < 2 ^ 32) (hz : BitVec.setWidth 32 rdi = 0#32) : False := by
  have h := congrArg BitVec.toNat hz
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  omega

omit [XHost] in
theorem cnt_zero {rbp : BitVec 64} {n i : Nat} (hbp : rbp = BitVec.ofNat 64 (n - i)) (hn : n < 2 ^ 32)
    (hz : BitVec.setWidth 32 rbp = 0#32) : n - i = 0 := by
  subst hbp
  have h := congrArg BitVec.toNat hz
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  omega

omit [XHost] in
theorem cnt_ne {rbp : BitVec 64} {n i : Nat} (hbp : rbp = BitVec.ofNat 64 (n - i)) (hn : n < 2 ^ 32)
    (hz : (BitVec.setWidth 32 rbp == 0#32) = false) (h0 : n - i = 0) : False := by
  subst hbp
  rw [h0] at hz
  exact absurd hz (by decide)

omit [XHost] in
theorem rbx0 (eb : BitVec 64) (off : Nat) :
    eb + BitVec.ofNat 64 (8 * off) + 4#64 = eb + BitVec.ofNat 64 (8 * off + 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem rbx_succ (a : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 (4 * i) + 4#64 = a + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem rbp_succ {n i : Nat} (hi : i < n) (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (n - i)) - 1#32) = BitVec.ofNat 64 (n - (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_list k)
    (x : ListArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((listC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, hargs, hacc, hal⟩ := id hF
  obtain ⟨hdi, hoff0, hoff32, hok, hvok, hwf, hsb, hlr0, hsok, hsag, hlimx, hlive, hn32, hfit, hpz⟩ := id hargs
  obtain ⟨hsacc, hvacc, hwl, harea, hscacc⟩ := id hacc
  have hNL : needList = 32 := rfl
  have hfit2 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by have := hfit.2; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32) (by omega)
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsacc.1
  have hcnt : WrOK (x.eb + BitVec.ofNat 64 (8 * x.off)) 4 := hwl.within (by
    rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  have e8 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 8#64 = BitVec.ofNat 64 (8 * x.off) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [show (listC V).pre x s.noMem =
    (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
      V.cells s.regs.r14.toBitVec x.vi ∗
      ((s.regs.r14.toBitVec + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
      LitCell s.regs.r14.toBitVec x.lr ∗ ConLecheX86.Prove.F7.LimitCell s.regs.r14.toBitVec x.lim ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
      ConLecheX86.F2.Flush.Promote.ScratchCells2 s.regs.r15.toBitVec x.img.limit x.sus) ∗
    ((s.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
    ((x.eb + BitVec.ofNat 64 (8 * x.off)) ↦₃₂ BitVec.ofNat 32 x.hs.length) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.eb + BitVec.ofNat 64 (8 * x.off + 4)) x.hs) from rfl]
  rw [area4 x.lo s.regs.rsp.toBitVec hfit2]
  xrun hk
  all_goals try (exfalso; exact off_ne_zero hdi hoff0 hoff32 (by assumption))
  rw [e8]
  xrun hk
  xcut (.loop ⟨0, x.st, x.img, x.vi, x.hs⟩)
  case pre =>
    refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hF,
      ⟨Nat.zero_le _, rfl, rfl, PromotedList.nil, hok, hvok, hvacc, Grow2.refl _, hlr0, hsok, hsag, rfl,
        NameZ.refl _ _, ConLecheX86.F2.Prove.Cap16.GoLeafArms.cacheZero_refl _ _, hpz⟩⟩
    · exact rbx0 x.eb x.off
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  case mem =>
    xsep hm
  case meas =>
    omega

set_option maxHeartbeats 8000000 in
theorem r_loop {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_list k)
    (hgo : (goC V).Meets 0 (Kraken.Labels.label! "cap_promote_go"))
    (x : ListArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG V) :
    (cuts V x R ra t).Region ((listC V).Outcome 0 x R ra t) (.loop g) := by
  rcases g with ⟨i, st, img, vi, ws⟩
  xenter hk
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hL⟩ := hpre
  dsimp only at hbx hbp
  obtain ⟨hdft, hargs, hacc, hal⟩ := id hF
  obtain ⟨hdi, hoff0, hoff32, hok0, hvok0, hwf0, hsb, hlr0, hsok0, hsag0, hlimx, hlive, hn32, hfit, -⟩ := id hargs
  obtain ⟨hsacc, hvacc0, hwl, harea, hscacc⟩ := id hacc
  dsimp only [LFacts] at hL
  obtain ⟨hin, hwsl, hdrop, hpl, hok, hvok, hvacc, hgrow, hlr, hsok, hsag, hdecl, hnz, hcz, hpz⟩ := id hL
  have hNL : needList = 32 := rfl
  have hfit2 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by have := hfit.2; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32) (by omega)
  have hrlt := t.regs.rsp.toBitVec.isLt
  have e24 : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e32 : (t.regs.rsp.toBitVec - 32#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hS : WrOK t.regs.r14.toBitVec 4096 := hsacc.1
  have hst : Store.Ext x.st st := PromotedList.ext' hpl
  have hlim : img.limit = x.img.limit := by rw [hok.limit, hok0.limit, hst.cap]
  have hacc1 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img := StoreAcc2.of_grow hsacc hgrow
  refine wpS_rsp hsp (wpS_rbx hbx (wpS_r1415 h14 h15 ?_))
  by_cases hi : i < x.hs.length
  ·
    have hiw : i < ws.length := by omega
    have hw : ws.getD i 0#32 = x.hs.getD i 0#32 := getD_of_drop hdrop hi
    have hcell : WrOK (x.eb + BitVec.ofNat 64 (8 * x.off + 4) + BitVec.ofNat 64 (4 * i)) 4 :=
      hwl.within (by
        have := x.eb.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)
    rw [words32_cell (x.eb + BitVec.ofNat 64 (8 * x.off + 4)) ws i hiw]
    xrun hk
    all_goals try (exfalso; have := cnt_zero hbp hn32 (by assumption); omega)
    ·
      have hhigh : x.sb ≤ (x.hs.getD i 0#32).toNat := by
        rename_i hb
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat] at hb
        rw [hw] at hb
        omega
      have hlv := hlive _ (getD_mem hi) hhigh
      have hw32 := (x.hs.getD i 0#32).isLt
      xcallHe hgo with (⟨x.src, x.sus, st, img, vi, x.sb, x.lim, x.lo, x.lr⟩ : GoArgs V) (frame := F)
      case F =>
        exact (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
          (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
          (((x.eb + BitVec.ofNat 64 (8 * x.off)) ↦₃₂ BitVec.ofNat 32 x.hs.length) ∗
          (((x.eb + BitVec.ofNat 64 (8 * x.off + 4) + BitVec.ofNat 64 (4 * i)) ↦₃₂ ws.getD i 0#32) ∗
          ((ConLecheX86.Prove.Store.pointsToWords32 (x.eb + BitVec.ofNat 64 (8 * x.off + 4)) (ws.take i)) ∗
          ((ConLecheX86.Prove.Store.pointsToWords32 (x.eb + BitVec.ofNat 64 (8 * x.off + 4) + BitVec.ofNat 64 (4 * i) + 4#64)
            (ws.drop (i + 1))) ∗ R))))))))
      case hd => omega
      case hmem =>
        simp only [goC, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          UInt64.toBitVec_ofBitVec, show O_SCR_BASE = 2048 from rfl]
        rw [memRegion_zero, SepProp.emp_sepConj,
          show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 32#64 from by bv_omega, hlim]
        xent
      case hal =>
        xnormt
        rw [e24]
        omega
      case hdf => xn hdf
      case hargs =>
        simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
        refine ⟨hok, hvok, hok.wf2, hsb, hlr, hsok, hsag, by rw [hlim]; exact hlimx, ?_, ?_, ?_, ?_, ⟨hfit.1, ?_⟩, hpz⟩
        · simp only [BitVec.toNat_setWidth]; omega
        · simp only [BitVec.toNat_setWidth, hw]; omega
        · simp only [BitVec.toNat_setWidth, hw]
          rw [Nat.mod_eq_of_lt (show (x.hs.getD i 0#32).toNat < 2 ^ 64 by omega)]
          exact hlv.1
        · simp only [BitVec.toNat_setWidth, hw]
          rw [Nat.mod_eq_of_lt (show (x.hs.getD i 0#32).toNat < 2 ^ 64 by omega)]
          exact hlv.2
        · show x.lo.toNat + needGo ≤ (t.regs.rsp.toBitVec - 24#64 - 8).toNat
          have : needGo = 0 := rfl
          rw [show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 32#64 from by bv_omega, e32]
          omega
      case hacc =>
        simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
        refine ⟨hacc1, hvacc, ?_, by rw [hlim]; exact hscacc⟩
        rw [show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 from by bv_omega]
        exact harea.below (by omega)
      case hstk =>
        simp only [Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 from by bv_omega]
        refine (harea.below (n := 32) (by omega)).guard (slack := 0) ?_
        have : (t.regs.rsp.toBitVec - BitVec.ofNat 64 32).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        rw [this]; omega
      case hend =>
        intro ra' a' s'' hends hm'
        have hg := GiveUpAt.trans (t := t) hends rfl rfl
          ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
        exact Runs.done (Or.inl (Or.inr ⟨hg, any_absorb' (any_absorb' (any_absorb' (any_absorb'
          (any_absorb' (any_absorb' (any_absorb' (any_absorb' (any_absorb' hm'))))))))⟩))
      case hret =>
        intro s'' hres
        simp only [goC]
        refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
        simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          UInt64.toBitVec_ofBitVec] at hφ hres ⊢
        obtain ⟨hpr, hok1, hvok1, hvacc1, hgrow1, hlr1, hsok1, hsag1, hdecl1, hnz1, hcz1, hpz1⟩ := hφ
        have hres' : s''.regs.rax.toBitVec.toNat < 2 ^ 32 := hres
        have hrdi : (BitVec.setWidth 64 (ws.getD i 0#32)).toNat = (x.hs.getD i 0#32).toNat := by
          simp only [BitVec.toNat_setWidth, hw]; omega
        rw [show O_SCR_BASE = 2048 from rfl, memRegion_zero, SepProp.emp_sepConj, hlim]
        xrun hk
        xcut (.loop ⟨i + 1, st1, img1, vi1, ws.set i (BitVec.setWidth 32 s''.regs.rax.toBitVec)⟩)
        case pre =>
          refine ⟨rfl, ?_, ?_, by xn h12, by xn h13, rfl, rfl, rfl, hkept, hF,
            ⟨show i + 1 ≤ x.hs.length by omega, by rw [List.length_set]; exact hwsl, ?_, ?_, hok1, hvok1, hvacc1,
              grow_trans hgrow hgrow1, hlr1, hsok1, hsag1, hdecl1.trans hdecl,
              NameZ.trans hnz hnz1 hpr.ext hok hgrow1,
              ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_trans hok.wf hok hgrow1 hpr.wf.toWF hpr.keeps hcz hcz1, hpz1⟩⟩
          · xnormt
            exact rbx_succ _ i
          · xnormt
            rw [hbp]
            first
              | exact rbp_succ hi hn32
              | (apply BitVec.eq_of_toNat_eq
                 simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
                 omega)
          · rw [List.drop_set_of_lt (Nat.lt_succ_self i)]
            exact drop_succ_of_drop hdrop
          · rw [take_succ_getD x.hs i hi, take_set_succ ws i _ hiw, List.map_append, List.map_append]
            simp only [List.map_cons, List.map_nil]
            refine PromotedList.snoc hpl ⟨fun hlt => absurd hhigh (Nat.not_le.mpr hlt), fun _ => ?_⟩
            have hv : (BitVec.setWidth 32 s''.regs.rax.toBitVec).toNat = s''.regs.rax.toBitVec.toNat := by
              simp only [BitVec.toNat_setWidth]; omega
            simp only [List.map_cons, List.map_nil, hv]
            rw [← hrdi]
            exact hpr
        case mem =>
          rw [← words32_cell_set (x.eb + BitVec.ofNat 64 (8 * x.off + 4)) ws i hiw]
          xsep hm
        case meas => omega
    ·
      have hlow : (x.hs.getD i 0#32).toNat < x.sb := by
        rename_i hb
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat] at hb
        rw [hw] at hb
        omega
      xcut (.loop ⟨i + 1, st, img, vi, ws⟩)
      case pre =>
        refine ⟨rfl, ?_, ?_, by xn h12, by xn h13, rfl, rfl, by xn hdf, hkept, hF,
          ⟨show i + 1 ≤ x.hs.length by omega, hwsl, drop_succ_of_drop hdrop, ?_, hok, hvok, hvacc, hgrow, hlr,
            hsok, hsag, hdecl, hnz, hcz, hpz⟩⟩
        · xnormt
          exact rbx_succ _ i
        · xnormt
          rw [hbp]
          first
            | exact rbp_succ hi hn32
            | (apply BitVec.eq_of_toNat_eq
               simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
               omega)
        · rw [take_succ_getD x.hs i hi, take_succ_getD ws i hiw, List.map_append, List.map_append, hw]
          exact PromotedList.snoc hpl (PromotedW.of_low hlow)
      case mem =>
        rw [words32_cell (x.eb + BitVec.ofNat 64 (8 * x.off + 4)) ws i hiw]
        xsep hm
      case meas => omega
  ·
    xrun hk
    all_goals try (exfalso; exact cnt_ne hbp hn32 (by assumption) (by omega))
    xend
    have hwsn : ws.take i = ws := List.take_of_length_le (by omega)
    have hhsn : x.hs.take i = x.hs := List.take_of_length_le (by omega)
    rw [hwsn, hhsn] at hpl
    refine l_ret st img vi ws ?_ hdf ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ⟨hpl, hok, hvok, hvacc, hgrow, hlr, hsok, hsag, hdecl, hnz, hwsl, hcz, hpz⟩ hfit2
      t.regs.rbx.toBitVec t.regs.rbp.toBitVec ?_
    · xnormt; bv_omega
    · rfl
    · rfl
    · xn h12
    · xn h13
    · rfl
    · rfl
    · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    · xsep hm

/-- **`cap_promote_list` meets `listC V`** on every host that holds the fixed text's `cap_promote_list` at `k`,
given `cap_promote_go`'s contract. -/
theorem list_meets_code {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_list k)
    (hgo : (goC V).Meets 0 (Kraken.Labels.label! "cap_promote_go")) :
    (listC V).Meets 0 (Kraken.Labels.label! "cap_promote_list") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V x R ra t).runs_label (fun
    | .entry => r_entry hk x R ra t
    | .loop g => r_loop hk hgo x R ra t g) .entry rfl ⟨rfl, hdf, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Prove.Cap16.List74
