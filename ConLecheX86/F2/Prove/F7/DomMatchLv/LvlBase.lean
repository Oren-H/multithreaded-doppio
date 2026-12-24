import ConLecheX86.F2.Prove.F7.DomMatchLv.Contract
import ConLecheX86.F2.Prove.F7.DomMatchLv.Code
import ConLecheX86.F2.Prove.Lvl.SubstFacts
import ConLecheX86.Hand.Prove.F7.DomMatch.GoFacts
import ConLecheX86.M3a.InstRevLink

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

section Model

variable {st : Store} {ks us : List Handle} {u v : Handle}

theorem lm_noLP (h : st.hasLP u = false) : lvlMatch st ks us u v = (u == v) := by rw [lvlMatch]; simp [h]

theorem lm_param (h : st.hasLP u = true) {n : Handle} (hu : st.viewL? u = some (.param n)) : lvlMatch st ks us u v = ((lpLookupS ks us n).getD u == v) := by
  rw [lvlMatch]; simp [h, hu]

theorem lm_ntag (h : st.hasLP u = true) {a b : NodeL} (hu : st.viewL? u = some a) (hv : st.viewL? v = some b) (h1 : tagOf (.l a) ≠ tagOf (.l b)) (h2 : tagOf (.l a) ≠ 20) :
    lvlMatch st ks us u v = false := by
  rw [lvlMatch]; simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, hu]
  cases a <;> cases b <;> simp_all [tagOf]

theorem lm_succ (h : st.hasLP u = true) {a b : Handle} (hu : st.viewL? u = some (.succ a)) (hv : st.viewL? v = some (.succ b)) (ha : a < u) :
    lvlMatch st ks us u v = lvlMatch st ks us a b := by
  rw [lvlMatch]; simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, hu, hv, ha, ite_true]

theorem lm_max (h : st.hasLP u = true) {a b a' b' : Handle} (hu : st.viewL? u = some (.max a b)) (hv : st.viewL? v = some (.max a' b')) (ha : a < u) (hb : b < u) :
    lvlMatch st ks us u v = (lvlMatch st ks us a a' && lvlMatch st ks us b b') := by
  rw [lvlMatch]; simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, hu, hv, ha, hb, ite_true]

theorem lm_imax (h : st.hasLP u = true) {a b a' b' : Handle} (hu : st.viewL? u = some (.imax a b)) (hv : st.viewL? v = some (.imax a' b')) (ha : a < u) (hb : b < u) :
    lvlMatch st ks us u v = (lvlMatch st ks us a a' && lvlMatch st ks us b b') := by
  rw [lvlMatch]; simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, hu, hv, ha, hb, ite_true]

/-- A live level's node; its parts are live and lie below it. -/
def LKids (st : Store) (u : Handle) : NodeL → Prop
  | .succ a => a < u ∧ (st.decodeL a).isSome
  | .max a b | .imax a b => (a < u ∧ (st.decodeL a).isSome) ∧ b < u ∧ (st.decodeL b).isSome
  | .zero => st.hasLP u = false
  | .param n => n < u

theorem lv_view (hwf : st.WF) (h : (st.decodeL u).isSome) : ∃ a, st.viewL? u = some a ∧ LKids st u a := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp h
  cases U with
  | zero => exact ⟨_, decodeL_inv hU, by rw [LKids, hasLP_specL hwf hU]; rfl⟩
  | succ U => obtain ⟨a, h1, h2, h3⟩ := decodeL_inv hU; exact ⟨_, h1, h2, by rw [h3]; rfl⟩
  | max U V => obtain ⟨a, b, h1, h2, h2', h3, h3'⟩ := decodeL_inv hU; exact ⟨_, h1, ⟨h2, by rw [h3]; rfl⟩, h2', by rw [h3']; rfl⟩
  | imax U V => obtain ⟨a, b, h1, h2, h2', h3, h3'⟩ := decodeL_inv hU; exact ⟨_, h1, ⟨h2, by rw [h3]; rfl⟩, h2', by rw [h3']; rfl⟩
  | param N => obtain ⟨n, h1, h2, -⟩ := decodeL_inv hU; exact ⟨_, h1, h2⟩

end Model

variable [XHost]

/-- The contract for visited handles below `n`. -/
def lvlBelow (n : Nat) : Contract LvA := { lvlC with args := fun x t => lvlC.args x t ∧ t.regs.rdi.toBitVec.toNat < n }

/-- The model's answer on the argument registers. -/
def lvlModel (x : LvA) (t : MachineData) : Bool := lvlMatch x.st x.L.ksL x.L.vsL t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat

/-- The cuts of `lvl_match`; `look i`: `i` names passed. -/
inductive LCut | go | top | param (nm : Nat) | look (nm i : Nat) | bin (a b a' b' : Nat)

/-- What holds at every cut of the activation entered at `t`. -/
def LAt (n : Nat) (x : LvA) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    (lvlBelow n).args x s ∧ lvlC.acc x s ∧ StackAt 0 s.regs.rsp.toBitVec ∧ lvlModel x t = lvlModel x s ∧
    s.regs.rdx = t.regs.rdx ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- The memory at every cut. -/
def LMem (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((lvlBelow n).pre x t.noMem ∗ R)

/-- The cut table of `lvl_match`. -/
def lcuts (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts LCut where
  lab | .go => "lvl_match" | .top => "lvl_match__top" | .param _ => "lvl_match__param" | .look .. => "lvl_match__look" | .bin .. => "lvl_match__bin"
  pre
    | .go => fun s => LAt n x t s
    | .top => fun s => LAt n x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat
    | .param nm => fun s => LAt n x t s ∧ x.st.hasLP s.regs.rdi.toBitVec.toNat = true ∧ x.st.viewL? s.regs.rdi.toBitVec.toNat = some (.param nm) ∧ nm < 2 ^ 32
    | .bin a b a' b' => fun s => LAt n x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ x.st.hasLP s.regs.rdi.toBitVec.toNat = true ∧
        ((x.st.viewL? s.regs.rdi.toBitVec.toNat = some (.max a b) ∧ x.st.viewL? s.regs.rsi.toBitVec.toNat = some (.max a' b')) ∨
          (x.st.viewL? s.regs.rdi.toBitVec.toNat = some (.imax a b) ∧ x.st.viewL? s.regs.rsi.toBitVec.toNat = some (.imax a' b')))
    | .look nm i => fun s => LAt n x t s ∧ x.st.hasLP s.regs.rdi.toBitVec.toNat = true ∧ x.st.viewL? s.regs.rdi.toBitVec.toNat = some (.param nm) ∧
        nm < 2 ^ 32 ∧ s.regs.rax.toBitVec.toNat = nm ∧ s.regs.rcx.toBitVec.toNat = i ∧ s.regs.r8.toBitVec.toNat = x.L.ksL.length ∧ i < x.L.ksL.length ∧
        ∀ j, j < i → x.L.ksL.getD j 0 ≠ nm
  mem | _ => fun s => SepProp.Satisfies (LMem n x R ra t s)
  meas
    | .go => fun s => (s.regs.rdi.toBitVec.toNat + 3) * 2 ^ 64
    | .top => fun s => (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 64
    | .param _ => fun _ => 2 ^ 64 + 1
    | .look _ i => fun _ => 2 ^ 64 - i
    | .bin .. => fun s => (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 64 - 1

/-- **A return of `lvl_match`** at the entry's frame. -/
theorem lvl_ret {n : Nat} {x : LvA} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdx : st.regs.rdx = t.regs.rdx) (h9 : st.regs.r9 = t.regs.r9) (h10 : st.regs.r10 = t.regs.r10)
    (h11 : st.regs.r11 = t.regs.r11) (hres : st.regs.rax.toBitVec.toNat = (lvlModel x t).toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((GoCells x.toGoA t ∗ x.L.cells) ∗ R)) : (lvlBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres, hdx, h9, h10, h11⟩
  simp only [lvlBelow, lvlC, MachineData.noMem]
  rw [memRegion_zero, emp_sepConj]
  exact SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm

theorem lvl_exh {n : Nat} {x : LvA} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hdf : s.df = false) (hk : Kept t s) (hm : m ⊨ anyHeap ∗ R) : (lvlBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

end ConLecheX86.F2.Prove.F7.DomMatchLv
