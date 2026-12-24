import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.NumStep
import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.DoorAgain
import X86WP.Tactic
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F11.Rapp.TopM

open ConLecheX86.Prove.F11

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace wnWords wnSlots oWn numW)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo Says bwClearC)
open ConLecheX86.Hand.Kept.WkTab (WkAcc)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW Again again_exit wpS_callDoor leafCode numCells_two setMark setMark_ok)

variable [XHost]

/-! ## The statement -/

theorem pre_eq (V : Tables2) (dm dd : Nat) (x : PTA V) (t : MachineData) :
    (rappTopC V dm dd).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ RCells t.regs.r14.toBitVec x.lim x.nst ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8 ∗
      HsRO t.regs.rdi.toBitVec x.names) := rfl

/-! ## The stack (closed address facts: `bv_omega` does not terminate in the regions' contexts) -/

omit [XHost] in
theorem sub_sub' (r : BitVec 64) (a b c : Nat) (h : c = a + b) : r - BitVec.ofNat 64 a - BitVec.ofNat 64 b = r - BitVec.ofNat 64 c := by
  subst h; rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat]
omit [XHost] in
theorem sub8_8' (r : BitVec 64) : r - 8#64 - 8 = r - 16#64 := sub_sub' r 8 8 16 rfl
omit [XHost] in
theorem sub88_8' (r : BitVec 64) : r - 88#64 - 8 = r - 96#64 := sub_sub' r 88 8 96 rfl
omit [XHost] in
theorem toNat_sub96 {r : BitVec 64} (h : 96 ≤ r.toNat) : (r - 96#64).toNat = r.toNat - 96 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
omit [XHost] in
theorem al88 {r : BitVec 64} (h : r.toNat % 16 = 8) : (r - 88#64).toNat % 16 = 0 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
omit [XHost] in
theorem al8 {r : BitVec 64} (h : r.toNat % 16 = 8) : (r - 8#64).toNat % 16 = 0 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
omit [XHost] in
theorem zext32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; lia

omit [XHost] in
theorem grant_word (r : BitVec 64) (a b d e : Nat) (hb : b = a + 8) (he : d = e + 8) (hd : d < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 a - BitVec.ofNat 64 d) d = memRegion (r - BitVec.ofNat 64 b) 8 ∗ memRegion (r - BitVec.ofNat 64 b - BitVec.ofNat 64 e) e := by
  rw [region_top_split (n := 8) (by lia) hd, sub_sub' r a 8 b hb, show d - 8 = e by lia]

omit [XHost] in
theorem grant_call (r : BitVec 64) {dd : Nat} (hd : dd + 96 < 2 ^ 64) :
    memRegion (r - 88#64 - BitVec.ofNat 64 (dd + 8)) (dd + 8) = memRegion (r - 96#64) 8 ∗ memRegion (r - 96#64 - BitVec.ofNat 64 dd) dd :=
  grant_word r 88 96 (dd + 8) dd rfl rfl (by lia)

def Low8 (r : BitVec 64) : SepProp :=
  memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 72#64) 8 ∗ memRegion (r - 80#64) 8))))))

omit [XHost] in
theorem low8_eq (r : BitVec 64) : memRegion (r - 80#64) 64 = Low8 r := by
  have h := grant_word r 16 24 64 56 rfl rfl (by decide)
  rw [show r - BitVec.ofNat 64 16 - BitVec.ofNat 64 64 = r - 80#64 from sub_sub' r 16 64 80 rfl, grant_word r 24 32 56 48 rfl rfl (by decide), grant_word r 32 40 48 40 rfl rfl (by decide),
    grant_word r 40 48 40 32 rfl rfl (by decide), grant_word r 48 56 32 24 rfl rfl (by decide), grant_word r 56 64 24 16 rfl rfl (by decide), grant_word r 64 72 16 8 rfl rfl (by decide),
    grant_word r 72 80 8 0 rfl rfl (by decide), memRegion_zero, SepProp.sepConj_emp] at h
  exact h

omit [XHost] in
theorem grant12 (r : BitVec 64) {dd : Nat} (hd : dd + 96 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 96)) (dd + 96) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (Low8 r ∗ (memRegion (r - 88#64) 8 ∗ (memRegion (r - 96#64) 8 ∗ memRegion (r - 96#64 - BitVec.ofNat 64 dd) dd)))) := by
  have h := grant_word r 0 8 (dd + 96) (dd + 88) rfl rfl hd
  rw [show r - BitVec.ofNat 64 0 = r from BitVec.sub_zero r, grant_word r 8 16 (dd + 88) (dd + 80) rfl rfl (by lia), grant_word r 16 24 (dd + 80) (dd + 72) rfl rfl (by lia),
    grant_word r 24 32 (dd + 72) (dd + 64) rfl rfl (by lia), grant_word r 32 40 (dd + 64) (dd + 56) rfl rfl (by lia), grant_word r 40 48 (dd + 56) (dd + 48) rfl rfl (by lia),
    grant_word r 48 56 (dd + 48) (dd + 40) rfl rfl (by lia), grant_word r 56 64 (dd + 40) (dd + 32) rfl rfl (by lia), grant_word r 64 72 (dd + 32) (dd + 24) rfl rfl (by lia),
    grant_word r 72 80 (dd + 24) (dd + 16) rfl rfl (by lia), grant_word r 80 88 (dd + 16) (dd + 8) rfl rfl (by lia), grant_word r 88 96 (dd + 8) dd rfl rfl (by lia)] at h
  rw [h]
  unfold Low8
  simp only [sepConj_assoc]

/-- A callee's stack `f` bytes below the entry's. -/
theorem stk_below {D d f : Nat} {r : BitVec 64} (h : StackAt D r) (hf : f + d ≤ D) (hD : D < 2 ^ 64) :
    StackAt d (r - BitVec.ofNat 64 f) := by
  have hr := r.isLt
  have e : ((r - BitVec.ofNat 64 f - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 D)).toNat = D - f - d := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  exact ⟨h.1.within (by rw [e]; lia), h.2.within (by rw [e]; lia)⟩

/-! ## The callee's post, opened -/

omit [XHost] in
theorem sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem wpS_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := sat_openE hm; h a m hm'

omit [XHost] in
theorem sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem wpS_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure hm; h hφ m hm'

omit [XHost] in
theorem sat_openL {α : Type} {A F : SepProp} {P : α → SepProp} {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem wpS_openL {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ (P a ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((∃∗ a, P a) ∗ F))) := fun m hm => let ⟨a, hm'⟩ := sat_openL hm; h a m hm'

theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ (C ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((⌜φ⌝ ∗ C) ∗ F))) := fun m hm => by
  obtain ⟨g, hg, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, pure_sepConj] at hg
  exact h hg.1 m ⟨g, hg.2, hk⟩

/-! ## The ends -/

omit [XHost] in
theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

omit [XHost] in
theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `xaf`: `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
local macro "xaf" : tactic => `(tactic| (repeat (first | exact af_base _ | refine af_cons ?_)))

def Later {V : Tables2} (x : PTA V) (t : MachineData) (y : PTA V) (s : MachineData) : Prop :=
  (∃ (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c : NumSt), y = { x with st := st', img := img', vi := vi', nst := c } ∧ Grow2 x.img img' ∧
    RappLeft x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat t.regs.r8.toBitVec.toNat x.st st') ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8

abbrev TopOut (V : Tables2) (dm dd : Nat) (x : PTA V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  OutcomeW (rappTopC V dm dd) (Again (rappTopC V dm dd) (dd + 96) Later (Kraken.Labels.label! "ib_replace_apps_b")) (dd + 96) x R ra t st

theorem top_end {V : Tables2} {dm dd : Nat} {x : PTA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    TopOut V dm dd x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩)

theorem top_ret {V : Tables2} {dm dd : Nat} {x : PTA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : NumSt)
    (hd : dd + 96 < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ConLecheX86.F2.Prove.F11.Replace.rapp x.names t.regs.rdx.toBitVec.toNat 0 t.regs.rcx.toBitVec.toNat t.regs.r8.toBitVec.toNat x.st =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      NumOK ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 96)) (dd + 96) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        RCells t.regs.r14.toBitVec x.lim ws' ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8 ∗ HsRO t.regs.rdi.toBitVec x.names) ∗ R)) :
    TopOut V dm dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩)
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (SepProp.pure_intro hres))))

theorem again_exit_grant {α : Type} {c : Contract α} {d : Nat} {up : α → MachineData → α → MachineData → Prop} {B : Int64} {x y : α} {R P : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop} (hd : d < 2 ^ 64)
    (hT : ∀ st, Again c d up B x R ra t st → T st) (hup : ∀ m, up x t y { s with dmem := m }) (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (ha : c.args y s.noMem) (hac : c.acc y s.noMem) (hstk : StackOK d t)
    (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre y s.noMem ∗ R))) :
    ExitS (fun a s' => Runs a s' T) B s (Satisfies P) := by
  intro m hm
  refine Runs.done (hT _ ⟨y, hup m, rfl, UInt64.toBitVec_inj.mp hsp, hsv, ⟨by show s.regs.rsp.toBitVec.toNat % 16 = 8; rw [hsp]; exact hal, hdf, ?_⟩, ha, hac, by show StackAt d s.regs.rsp.toBitVec; rw [hsp]; exact hstk⟩)
  have h1 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre y s.noMem ∗ R)) := by
    rw [hsp]; exact Satisfies.mono hP hm
  exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by lia) h) (sat_split_retCell h1)

/-! ## The cut table -/

inductive Cut (V : Tables2) | entry | run (c : NumSt) | full (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c : NumSt) (e : BitVec 32)

/-- The entry's facts, at every cut. -/
def TFacts (V : Tables2) (dm dd : Nat) (x : PTA V) (t : MachineData) : Prop :=
  t.df = false ∧ (rappTopC V dm dd).args x t ∧ (rappTopC V dm dd).acc x t ∧ StackOK (dd + 96) t ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dd + 96 < 2 ^ 64

def Begun {V : Tables2} (x : PTA V) (t : MachineData) (c : NumSt) : Prop :=
  RappM x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat x.st c.num c

def Left {V : Tables2} (x : PTA V) (t : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c : NumSt) : Prop :=
  StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ NumOK c ∧
    RappLeft x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat t.regs.r8.toBitVec.toNat x.st st'

def Frame (t : MachineData) (r : BitVec 64) (e : BitVec 32) : SepProp :=
  ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r - 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r - 48#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((r - 56#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((r - 64#64) ↦₆₄ t.regs.rcx.toBitVec) ∗
    ((r - 72#64) ↦₆₄ t.regs.r8.toBitVec) ∗ memRegion (r - 80#64) 8 ∗ ((r - 88#64) ↦₆₄ e.setWidth 64)

def FullMem {V : Tables2} (dd : Nat) (x : PTA V) (R : SepProp) (ra : Int64) (t : MachineData) (img' : StoreImg2) (vi' : V.Img) (c : NumSt) (e : BitVec 32) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Frame t t.regs.rsp.toBitVec e ∗ memRegion (t.regs.rsp.toBitVec - 96#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 96#64 - BitVec.ofNat 64 dd) dd ∗
    StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ NumCells t.regs.r14.toBitVec c ∗
    memRegion (t.regs.r14.toBitVec + 3920#64) 8 ∗ HsRO t.regs.rdi.toBitVec x.names ∗ R

def cuts (V : Tables2) (dm dd : Nat) (x : PTA V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "ib_replace_apps__door"
    | .run .. => "ib_replace_apps__run"
    | .full .. => "ib_replace_apps__full"
  pre
    | .entry => fun s => s = t ∧ TFacts V dm dd x t
    | .run c => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8 ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ TFacts V dm dd x t ∧ Begun x t c
    | .full st' img' vi' c _ => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ TFacts V dm dd x t ∧ Left x t st' img' vi' c
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 96)) (dd + 96) ∗
        ((rappTopC V dm dd).pre x t.noMem ∗ R))
    | .run c => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ Low8 s.regs.rsp.toBitVec ∗
        memRegion (s.regs.rsp.toBitVec - 88#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 96#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 96#64 - BitVec.ofNat 64 dd) dd ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ NumCells s.regs.r14.toBitVec c ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗
        HsRO s.regs.rdi.toBitVec x.names ∗ R)
    | .full _ img' vi' c e => fun _ => SepProp.Satisfies (FullMem dd x R ra t img' vi' c e)
  meas
    | .entry => fun _ => 2
    | .run .. => fun _ => 1
    | .full .. => fun _ => 0

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {dm dd k : Nat} (hk : XInfixAt RappsCode.code k)
    (hw : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (x : PTA V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm dd x R ra t).Region (TopOut V dm dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hok, hvok, hsi, hdx, hcs, h8, hdec, hnok, hlim, hfam, h96⟩,
    ⟨hacc, hvacc, h56, hna⟩, hstk, hal, hdd⟩ := id hF
  have hwS : WrOK s.regs.r14.toBitVec 4096 := hacc.1
  obtain ⟨Z, hZ⟩ : ∃ Z : SepProp, ∀ n, NumCells s.regs.r14.toBitVec { x.nst with num := n } = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW n) ∗ Z :=
    ⟨((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW x.nst.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((s.regs.r14.toBitVec + oWn) ↦₆₄* x.nst.wn) ∗
      ConLecheX86.Hand.Kept.WkTab.WkCells s.regs.r14.toBitVec x.nst.wk, fun _ => rfl⟩
  have hZ0 : NumCells s.regs.r14.toBitVec x.nst = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.nst.num) ∗ Z := hZ x.nst.num
  rw [pre_eq, grant12 _ hdd, ← low8_eq]
  simp only [RCells, hZ0]
  xrun hk
  ·
    have hN := ConLecheX86.F2.Prove.Walk.Wn.Key.raise_lt hnok.num (by assumption)
    xcut (.run { x.nst with num := x.nst.num + 1 })
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hF,
        Memo.start hnok hN (Says.oldP (Nat.le_add_left 1 _) hN (Nat.lt_succ_self _))⟩
    · rw [ConLecheX86.F2.Prove.Walk.Wn.numW_up hN] at hm
      rw [← low8_eq, hZ]
      xsep hm
  ·
    have hN := ConLecheX86.F2.Prove.Walk.Wn.Key.raise_ge hnok.num (by assumption)
    rw [ConLecheX86.F2.Prove.Walk.Wn.numW_over hnok.num hN]
    xcallHe hw with ({ x.nst with num := 0 } : NumSt) (frame := Fw)
    case Fw =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 88#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 96#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 96#64 - BitVec.ofNat 64 dd) dd ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ HsRO s.regs.rdi.toBitVec x.names ∗ R
    case hd => lia
    case hmem =>
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [sub8_8', hZ, show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 from sub_sub' _ 16 64 80 rfl]
      xent
    case hal => exact al8 hal
    case hdf => exact hdf
    case hargs => exact ⟨hnok.len, hna.2.1⟩
    case hacc => exact ⟨hwS, hna.1⟩
    case hstk =>
      show StackAt 64 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [sub8_8']
      exact stk_below hstk (by lia) hdd
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', -⟩ := hends
      exact Runs.done (Or.inl (top_end ⟨GiveUp.exhausted, h14', h15', hdf', Kept.intro⟩ hm' (by xaf)))
    case hret =>
      intro s' _
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
      obtain ⟨-, hcx', hdx', hdi', hsi', h8', -, htn⟩ := hφ
      rw [sub8_8', show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 from sub_sub' _ 16 64 80 rfl,
        show ({ x.nst with num := 0 } : NumSt).cleared = x.nst.cleared from rfl]
      xrun hk
      xcut (.run x.nst.cleared)
      · exact ⟨rfl, hdi', hsi', hdx', hcx', h8', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hF,
          Memo.cleared hnok.wk htn (Says.oldP (N := 1) (M := 0) (Nat.le_refl 1) (by decide) (by decide))⟩
      · rw [← low8_eq, show s'.regs.rdi = s.regs.rdi from hdi']
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_run {V : Tables2} {dm dd k kl : Nat} (hk : XInfixAt RappsCode.code k) (hleaf : XInfixAt leafCode kl)
    (hgo : MeetsW (rgoC V dm dd) (RappFull dd) dd (Kraken.Labels.label! "ib_replace_apps_go"))
    (x : PTA V) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) :
    (cuts V dm dd x R ra t).Region (TopOut V dm dd x R ra t) (.run c) := by
  xenter hk
  obtain ⟨hsp, hdi, hsi, hdx, hcx, h8, hsaved, hdf, hkept, hF, hB⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hsit, hdxt, hcst, h8t, hdec, hnok, hlim, hfam, h96⟩,
    ⟨hacc, hvacc, h56, hna⟩, hstk, hal, hdd⟩ := id hF
  have hmemo : RappM x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat x.st c.num c := hB
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hwr : ∀ j : Nat, 8 ≤ j → j ≤ 96 → WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 j) 8 := fun j h1 h2 => by
    rw [hsp]; exact StackOK.wr hstk (by lia) (j := j) (n := 8) (by lia) (by lia)
  have hw8 := hwr 8 (by decide) (by decide)
  have hw16 := hwr 16 (by decide) (by decide)
  have hw24 := hwr 24 (by decide) (by decide)
  have hw32 := hwr 32 (by decide) (by decide)
  have hw40 := hwr 40 (by decide) (by decide)
  have hw48 := hwr 48 (by decide) (by decide)
  have hw56 := hwr 56 (by decide) (by decide)
  have hw64 := hwr 64 (by decide) (by decide)
  have hw72 := hwr 72 (by decide) (by decide)
  have hw80 := hwr 80 (by decide) (by decide)
  have hw88 := hwr 88 (by decide) (by decide)
  have hr88 := RdOK.of_wr hw88
  have hr32 := RdOK.of_wr hw32
  have hr24 := RdOK.of_wr hw24
  have hr16 := RdOK.of_wr hw16
  have hr8 := RdOK.of_wr hw8
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk hdd
  have hwS4 : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1
  have h20x : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := hwS4.sub 3920 8 (by decide)
  have hR20 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr h20x
  have h08 : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hwS4.sub 3908 4 (by decide)
  have hR08 : RdOK (s.regs.r14.toBitVec + 3908#64) 4 := RdOK.of_wr h08
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat = t.regs.r8.toBitVec.toNat := by
    rw [h8]; exact zext32 h8t
  have h96n : (s.regs.rsp.toBitVec - 96#64).toNat = t.regs.rsp.toBitVec.toNat - 96 := by rw [hsp]; exact toNat_sub96 h96
  obtain ⟨Z0, eZ0, eZ0'⟩ := ConLecheX86.F2.Prove.Walk.Wn.numCells_ents s.regs.r14.toBitVec c
  simp only [Low8]
  rw [eZ0]
  xrun hk
  refine wpS_callDoor (D := dd + 8) ?htgt hgo (x := (⟨x.st, x.img, x.vi, x.names, t.regs.rdx.toBitVec.toNat, t.regs.rcx.toBitVec.toNat, ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32, c.num, x.lim, c.wk.mark, .own 0⟩ : PA V))
    (W := RappWhole s.regs.r14.toBitVec s.regs.r15.toBitVec s.regs.rdi.toBitVec t.regs.r8.toBitVec.toNat
      (⟨x.st, x.img, x.vi, x.names, t.regs.rdx.toBitVec.toNat, t.regs.rcx.toBitVec.toNat, ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32, c.num, x.lim, c.wk.mark, .own 0⟩ : PA V))
    (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Frame t s.regs.rsp.toBitVec c.wk.ents ∗ R) (by lia) (by lia) hleaf ?hX h20x ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
  case htgt => xtgt
  case hX =>
    rintro R' ra' t' st ⟨m', ra2, rfl⟩ hw
    have h := hw.whole
    simp only [callEntry, Reg64s.get64, Reg64s.set64, hrdi] at h ⊢
    exact h
  case hmem =>
    simp only [rgoC, PCells, RCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [grant_call _ hdd, eZ0']
    simp only [Frame]
    rw [← hbx, ← hbp, ← h12, ← h13, ← hdi, ← hsi, ← hdx, ← hcx, ← h8, show s.regs.rsp.toBitVec - 88#64 - 8#64 = s.regs.rsp.toBitVec - 96#64 from sub88_8' _]
    xent
  case hal => show (s.regs.rsp.toBitVec - 88#64).toNat % 16 = 0; rw [hsp]; exact al88 hal
  case hdf => exact hdf
  case hargs =>
    simp only [rgoC, PEntry, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok, by rw [hsi]; exact hsit, by rw [hdx]; exact zext32 hdxt, hdxt, by rw [hcx],
      by rw [← hsit]; exact hcst, hmemo.ents _, trivial, by show 0 < wnSlots; decide, hlim, ?_⟩, ?_, ?_⟩
    · intro hl
      rw [sub88_8', h96n] at hl ⊢
      have := hfam (by lia)
      lia
    · rw [hrdi]; exact h8t
    · rw [hrdi]; exact hdec
  case hacc =>
    simp only [rgoC, PAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc, h56, hna.1, hna.2.2⟩
  case hstk =>
    show StackAt dd (s.regs.rsp.toBitVec - 88#64 - 8)
    rw [hsp, sub88_8']
    exact stk_below hstk (by lia) hdd
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (top_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
  case hret =>
    intro s' _
    simp only [rgoC]
    refine wpS_openL fun st' => wpS_openL fun img' => wpS_openL fun vi' => wpS_openL fun ws' => wpS_pureL fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr', hmemo', -, -⟩ := hφ
    simp only [PCells, RCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun hvacc' hgr' ⊢
    obtain ⟨Z1, eZ1, eZ1'⟩ := ConLecheX86.F2.Prove.Walk.Wn.numCells_ents s.regs.r14.toBitVec ws'
    rw [eZ1, grant_call _ hdd]
    simp only [Frame]
    xstep 2
    ·
      exfalso
      rename_i hz
      have h0 : s.regs.rsp.toBitVec - 96#64 = 0#64 := by simpa using hz
      rw [h0] at h96n
      have h1 : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [h1] at h96n
      lia
    xrun hk
    xend
    simp only [afterCall] at hrun
    rw [hrdi] at hrun
    have hw : BitVec.setWidth 32 (BitVec.setWidth 64 c.wk.ents) = c.wk.ents := by simp
    refine top_ret st' img' vi' (ConLecheX86.F2.Prove.Walk.Wn.setEnts ws' c.wk.ents) hdd ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hrun, hok', hvok', by rw [← h14]; exact hvacc', hgr', ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hmemo'.ok _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · rw [← hsp, grant12 _ hdd, ← h14, ← h15, ← hdi]
      simp only [RCells, Low8]
      rw [eZ1']
      try rw [hw] at hm
      xsep hm
  case hback =>
    intro s'' b1 b2 b3 b4
    unfold RappWhole
    refine wpS_openL fun st' => wpS_openL fun img' => wpS_openL fun vi' => wpS_openL fun ws' => wpS_pureL fun hφ => ?_
    obtain ⟨⟨hok', hvok', hvacc', hgr', hmemo', -, -⟩, hleft⟩ := hφ
    have hsp2 : s''.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 88#64 := by rw [b1]
    have g14 : s''.regs.r14 = s.regs.r14 := b2
    have g15 : s''.regs.r15 = s.regs.r15 := b3
    simp only [PCells, RCells, Reg64s.get64]
    rw [grant_call _ hdd, ← g14]
    have hR20' : RdOK (s''.regs.r14.toBitVec + 3920#64) 8 := by rw [g14]; exact hR20
    xstep 2
    xcut (.full st' img' vi' ws' c.wk.ents)
    · exact ⟨by rw [hsp2, hsp], g14.trans h14, g15.trans h15, b4, hF, hok', hvok', by rw [← h14]; exact hvacc', hgr', hmemo'.ok, hleft⟩
    · unfold FullMem
      rw [← hsp, ← h14, ← h15, ← hdi, ← g14]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_full {V : Tables2} {dm dd k : Nat} (hk : XInfixAt RappsCode.code k)
    (x : PTA V) (R : SepProp) (ra : Int64) (t : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (c : NumSt) (e : BitVec 32) :
    (cuts V dm dd x R ra t).Region (TopOut V dm dd x R ra t) (.full st' img' vi' c e) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hF, hok', hvok', hvacc', hgr', hno', hleft⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hsit, hdxt, hcst, h8t, hdec, hnok, hlim, hfam, h96⟩,
    ⟨hacc, hvacc, h56, hna⟩, hstk, hal, hdd⟩ := id hF
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have ha : ∀ (a b : Nat), a + b = 88 → t.regs.rsp.toBitVec - BitVec.ofNat 64 a = s.regs.rsp.toBitVec + BitVec.ofNat 64 b := fun a b h => by
    rw [hsp, show (88#64 : BitVec 64) = BitVec.ofNat 64 b + BitVec.ofNat 64 a by rw [BitVec.ofNat_add_ofNat, Nat.add_comm b a, h], ← BitVec.sub_sub]
    generalize t.regs.rsp.toBitVec = r
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have a8 := ha 8 80 rfl
  have a16 := ha 16 72 rfl
  have a24 := ha 24 64 rfl
  have a32 := ha 32 56 rfl
  have a40 := ha 40 48 rfl
  have a48 := ha 48 40 rfl
  have a56 := ha 56 32 rfl
  have a64 := ha 64 24 rfl
  have a72 := ha 72 16 rfl
  have a80 := ha 80 8 rfl
  have a88 : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := hsp.symm
  have hrd : ∀ (j b : Nat), 8 ≤ j → j + b = 88 → RdOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 b) 8 := fun j b h1 h2 => by
    rw [← ha j b h2]; exact StackOK.rd hstk hdd (j := j) (n := 8) (by lia) (by lia)
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.rd hstk hdd (j := 88) (n := 8) (by lia) (by lia)
  have hr16 := hrd 72 16 (by decide) rfl
  have hr24 := hrd 64 24 (by decide) rfl
  have hr32 := hrd 56 32 (by decide) rfl
  have hr40 := hrd 48 40 (by decide) rfl
  have hr48 := hrd 40 48 (by decide) rfl
  have hr56 := hrd 32 56 (by decide) rfl
  have hr64 := hrd 24 64 (by decide) rfl
  have hr72 := hrd 16 72 (by decide) rfl
  have hr80 := hrd 8 80 (by decide) rfl
  have hwS4 : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1
  have h96x : WrOK (s.regs.r14.toBitVec + 96#64) 8 := hwS4.sub 96 8 (by decide)
  have hR96 : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr h96x
  have h08 : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hwS4.sub 3908 4 (by decide)
  obtain ⟨Z, eZ, eZ'⟩ := numCells_two s.regs.r14.toBitVec c
  simp only [FullMem, Frame]
  rw [a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, a88, ht, ← h14, ← h15, eZ]
  xrun hk
  have hw : BitVec.setWidth 32 (BitVec.setWidth 64 e) = e := by simp
  try rw [hw]
  refine again_exit_grant hdd (y := { x with st := st', img := img', vi := vi', nst := setMark (ConLecheX86.F2.Prove.Walk.Wn.setEnts c e) (c.wk.mark - 1#64) }) (fun st h => Or.inl (Or.inr h))
    (fun _ => ⟨⟨st', img', vi', _, rfl, hgr', hleft⟩, rfl, rfl, rfl, rfl, rfl⟩)
    (by xnormt; rw [ht]) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hal hdf ⟨hok', hvok', hsit, hdxt, hcst, h8t, isSome_ext hleft.ext hdec, setMark_ok (ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hno' _) _, hlim, ?_, ?_⟩ ?_ hstk ?_
  · xnormt; rw [← ht]; exact hfam
  · xnormt; rw [← ht]; exact h96
  · show StoreAcc2 _ _ _ ∧ V.acc _ _ ∧ RdOK _ _ ∧ _
    xnormt
    rw [h15, h14]
    exact ⟨hacc.of_grow hgr', hvacc', h56, hna⟩
  · simp only [rappTopC, RCells, MachineData.noMem]
    xnormt
    rw [grant12 _ hdd]
    simp only [Low8]
    rw [a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, a88, ht, eZ', show s.regs.rsp.toBitVec + 88#64 - 96#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent

/-! ## The top -/

theorem rapp_door_code {k kl : Nat} (hk : XInfixAt RappsCode.code k) (hleaf : XInfixAt leafCode kl) (V : Tables2) (dm dd : Nat)
    (hc : RappCallees V dm) (hgo : MeetsW (rgoC V dm dd) (RappFull dd) dd (Kraken.Labels.label! "ib_replace_apps_go")) :
    MeetsW (rappTopC V dm dd) (Again (rappTopC V dm dd) (dd + 96) Later (Kraken.Labels.label! "ib_replace_apps_b")) (dd + 96) (Kraken.Labels.label! "ib_replace_apps__door") := by
  rcases Nat.lt_or_ge (dd + 96) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V dm dd x R ra t).runs_label (fun
      | .entry => r_entry hk hc.clear x R ra t
      | .run c => r_run hk hleaf hgo x R ra t c
      | .full st' img' vi' c e => r_full hk x R ra t st' img' vi' c e) .entry rfl
      ⟨rfl, hdf, hargs, hacc, hstk, hal, hdd⟩ hmem
  · exact MeetsW.of_large hdd _

end ConLecheX86.F2.Prove.F11.Rapp.TopM
