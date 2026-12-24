import ConLecheX86.Prove.Walk.AbsRange
import ConLecheX86.F2.Prove.Walk.AbsSelf
import ConLecheX86.F2.Prove.Walk.AbsGoEnds
import ConLecheX86.F2.Prove.Walk.AbsGoHEnds
import ConLecheX86.F2.Prove.Walk.AbsGnC
import ConLecheX86.F2.Prove.Walk.AbsGnHC
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Prove.Walk.WkKept
import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.DoorAgain
import ConLecheX86.F2.Prove.Walk.AbsGnLeft
import ConLecheX86.F2.Prove.Walk.AbsGnCuts
import ConLecheX86.F2.Prove.Walk.AbsGnHCuts
import ConLecheX86.F2.Prove.Walk.CallHeW
import ConLecheX86.F2.Prove.Walk.LnTop
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Mech.Conseq
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.AbsRange
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsRange

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsCode

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc numW setKept setEnts setEnts_ok wpS_save wpS_entsZero wpS_giveBack)
open ConLecheX86.Hand.Kept.WkTab (WkCells wkHints)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo Says bwClearC raise_lt raise_ge)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW wpS_callDoor leafCode numCells_two setMark setMark_ok)

variable [XHost]

/-! ## The cut table -/

/-- The facts of the entry `t` (register-free in `s`). -/
def RangeEntry (V : Tables2) (m dd : Nat) (x : AbdArgs V) (t : MachineData) : Prop :=
  (walkAbsRangeC V m dd).args x t ∧ (walkAbsRangeC V m dd).acc x t ∧ StackOK (dd + 16) t ∧ dd + 16 < 2 ^ 64 ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

def RangeMem (V : Tables2) (dd : Nat) (x : AbdArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2) (vi : V.Img)
    (g : BitVec 32) (ws : List (BitVec 64)) (n : NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ V.cells t.regs.r14.toBitVec vi ∗
      LiftCells t.regs.r14.toBitVec x.lim g x.wbase ws ∗ NumCells t.regs.r14.toBitVec n ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8) ∗ R)

def Fr8 (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r - 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r - 48#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((r - 56#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((r - 64#64) ↦₆₄ t.regs.rcx.toBitVec)

def CameMem (V : Tables2) (dd : Nat) (x : AbdArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2) (vi : V.Img)
    (g : BitVec 32) (ws : List (BitVec 64)) (n : NumSt) (w : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Fr8 t t.regs.rsp.toBitVec ∗ memRegion (t.regs.rsp.toBitVec - 72#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 80#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (dd - 64)) (dd - 64) ∗
    StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ V.cells t.regs.r14.toBitVec vi ∗
      LiftCells t.regs.r14.toBitVec x.lim g x.wbase ws ∗ NumCells t.regs.r14.toBitVec n ∗ ((t.regs.r14.toBitVec + 3920#64) ↦₆₄ w) ∗ R

/-- The cuts of `abs_range`. -/
inductive DoorCut (V : Tables2)
  | entry
  | run (g : BitVec 32) (ws : List (BitVec 64))
  | num (g : BitVec 32) (ws : List (BitVec 64)) (n : NumSt)
  | came (st' : Store) (img' : StoreImg2) (vi' : V.Img) (g : BitVec 32) (ws' : List (BitVec 64)) (n' : NumSt) (r : Option Handle)
  | full (st' : Store) (img' : StoreImg2) (vi' : V.Img) (g : BitVec 32) (ws' : List (BitVec 64)) (n' : NumSt)
  | old (st' : Store) (img' : StoreImg2) (vi' : V.Img) (g : BitVec 32) (ws' : List (BitVec 64)) (n' : NumSt)

def Bumped {V : Tables2} (x : AbdArgs V) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  t.regs.rdx.toBitVec.toNat ≠ 0 ∧ absTCut x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat = false ∧
    t.regs.rsi.toBitVec.toNat < 2 ^ 28 ∧ t.regs.rdx.toBitVec.toNat < 2 ^ 28 ∧ t.regs.rcx.toBitVec.toNat < absLim ∧ ws.length = aWords ∧
    MemoOK (AbsP t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat x.st) absWalkKind g ws ∧ StampsLe g ws ∧
    ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws g ws

def Numbered {V : Tables2} (x : AbdArgs V) (t : MachineData) (n : NumSt) : Prop :=
  t.regs.rcx.toBitVec.toNat < 65534 ∧ AbsKeep t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat x.st n

structure Went {V : Tables2} (x : AbdArgs V) (t : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (g : BitVec 32) (ws' : List (BitVec 64)) (n' : NumSt) : Prop where
  img : StoreImgOK2 st' img'
  vok : V.ok st' img' vi'
  vacc : V.acc t.regs.r14.toBitVec vi'
  grow : Grow2 x.img img'
  ext : Ext x.st st'
  len : ws'.length = aWords
  memo : MemoOK (AbsP t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat st') absWalkKind g ws'
  stamps : StampsLe g ws'
  live : ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws g ws'
  num : NumOK n'

def OldIn {V : Tables2} (x : AbdArgs V) (t : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (g : BitVec 32) (ws' : List (BitVec 64)) (n' : NumSt) : Prop :=
  StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ Ext x.st st' ∧
    awr t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat st' =
      awr t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat x.st ∧
    awrE t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat st' =
      awrE t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat x.st ∧
    NumOK n' ∧ t.regs.rdx.toBitVec.toNat ≠ 0 ∧ absTCut st' t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat = false ∧
    t.regs.rsi.toBitVec.toNat < 2 ^ 28 ∧ t.regs.rdx.toBitVec.toNat < 2 ^ 28 ∧ t.regs.rcx.toBitVec.toNat < absLim ∧ ws'.length = aWords ∧
    MemoOK (AbsP t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat st') absWalkKind g ws' ∧ StampsLe g ws' ∧
    ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws g ws'

theorem Bumped.old {V : Tables2} {m dd : Nat} {x : AbdArgs V} {t : MachineData} {g : BitVec 32} {ws : List (BitVec 64)} (h : Bumped x t g ws) (hE : RangeEntry V m dd x t) :
    OldIn x t x.st x.img x.vi g ws x.nst := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨⟨a1, a2, -, -, -, -, -, -, -, -, a11, -⟩, ⟨-, b2, -, -⟩, -, -, -⟩ := hE
  exact ⟨a1, a2, b2, Grow2.refl _, Ext.refl _, rfl, rfl, a11, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

omit [XHost] in
theorem absTCut_ext {st st' : Store} (hwf : st.WF) (hx : Ext st st') {h : Handle} (hd : (st.decodeE h).isSome) (d : Nat) : absTCut st' d h = absTCut st d h := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  obtain ⟨E₀, hE₀⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨E, hE⟩ := ConLecheX86.Link.decodeE_some (G := st.ctx) hwf hE₀ []
  have hE' := ConLecheX86.Link.decodeE_ext (hx.withCtx []) hE
  simp only [Store.withCtx] at hE hE'
  have hf : fvrOf st' h = fvrOf st h := by unfold fvrOf; simp only [hE, hE']
  simp only [absTCut, hf, fvCut_ext hx hv]

theorem Went.old {V : Tables2} {m dd : Nat} {x : AbdArgs V} {t : MachineData} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {g : BitVec 32} {ws ws' : List (BitVec 64)} {n' : NumSt}
    (h : Went x t st' img' vi' g ws' n') (hB : Bumped x t g ws) (hE : RangeEntry V m dd x t)
    (hl : AbsLeft t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat x.st st') : OldIn x t st' img' vi' g ws' n' := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ := hB
  obtain ⟨⟨a1, -, -, a4, -⟩, -⟩ := hE
  exact ⟨h.img, h.vok, h.vacc, h.grow, h.ext, hl.run, hl.runE a1.wf a4, h.num, h1, (absTCut_ext a1.wf h.ext a4 _).trans h2, h3, h4, h5, h.len, h.memo, h.stamps, h.live⟩

def CameRegs (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false

def cameW (t : MachineData) (r : Option Handle) : BitVec 64 := match r with
  | some _ => t.regs.rsp.toBitVec - 80#64
  | none => 0#64

def CameR {V : Tables2} (x : AbdArgs V) (t s : MachineData) (st' : Store) (r : Option Handle) : Prop := match r with
  | some a => s.regs.rax.toBitVec.toNat = a ∧ absRangeWF2 memoAlways x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat = some (a, st')
  | none => AbsLeft t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat x.st st'

def rangeCuts (V : Tables2) (m dd : Nat) (x : AbdArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (DoorCut V) where
  lab
    | .entry => "abs_range" | .run .. => "abs_range__run" | .num .. => "abs_range__num" | .came .. => "abs_range__came" | .full .. => "abs_range__full" | .old .. => "abs_range__old"
  pre
    | .entry => fun s => RangeRegs t s ∧ RangeEntry V m dd x t
    | .run g ws => fun s => RangeRegs t s ∧ RangeEntry V m dd x t ∧ Bumped x t g ws
    | .num g ws n => fun s => RangeRegs t s ∧ RangeEntry V m dd x t ∧ Bumped x t g ws ∧ Numbered x t n
    | .came st' img' vi' g ws' n' r => fun s => CameRegs t s ∧ RangeEntry V m dd x t ∧ (∃ ws, Bumped x t g ws) ∧ Went x t st' img' vi' g ws' n' ∧ CameR x t s st' r
    | .full st' img' vi' g ws' n' => fun s => CameRegs t s ∧ RangeEntry V m dd x t ∧ (∃ ws, Bumped x t g ws) ∧ Went x t st' img' vi' g ws' n' ∧ CameR x t s st' none
    | .old st' img' vi' g ws' n' => fun s => RangeRegs t s ∧ RangeEntry V m dd x t ∧ OldIn x t st' img' vi' g ws' n'
  mem
    | .entry => fun _ => SepProp.Satisfies (RangeMem V dd x R ra t x.img x.vi x.gen x.ws x.nst)
    | .run g ws => fun _ => SepProp.Satisfies (RangeMem V dd x R ra t x.img x.vi g ws x.nst)
    | .num g ws n => fun _ => SepProp.Satisfies (RangeMem V dd x R ra t x.img x.vi g ws n)
    | .came _ img' vi' g ws' n' r => fun _ => SepProp.Satisfies (CameMem V dd x R ra t img' vi' g ws' n' (cameW t r))
    | .full _ img' vi' g ws' n' => fun _ => SepProp.Satisfies (CameMem V dd x R ra t img' vi' g ws' n' 0#64)
    | .old _ img' vi' g ws' n' => fun _ => SepProp.Satisfies (RangeMem V dd x R ra t img' vi' g ws' n')
  meas
    | .entry => fun _ => 5 | .run .. => fun _ => 4 | .num .. => fun _ => 3 | .came .. => fun _ => 2 | .full .. => fun _ => 1 | .old .. => fun _ => 0

/-! ## The stack -/

/-! ## The two ways out -/

/-- **A give-up of `abs_range`**: the contract's end. -/
theorem rAbs_end {V : Tables2} {m dd : Nat} {x : AbdArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (walkAbsRangeC V m dd).Outcome (dd + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

theorem rAbs_post_of {V : Tables2} {m dd : Nat} {x : AbdArgs V} {t st : MachineData} (st' : Store)
    (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64)) (nst' : NumSt)
    (hp : absRangeWF2 memoAlways x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat
        t.regs.rcx.toBitVec.toNat = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen' ws') ∧ NumOK nst') :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ NumCells t.regs.r14.toBitVec nst' ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8) ⊢ (walkAbsRangeC V m dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right nst' (SepProp.pure_intro hp))))))

/-- **A return of `abs_range`**: the return cell and the reservation back, the post beside `R`. -/
theorem rAbs_ret {V : Tables2} {m dd : Nat} {x : AbdArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd + 16 ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
        ((walkAbsRangeC V m dd).post x t.noMem st.noMem ∗ R))) :
    (walkAbsRangeC V m dd).Outcome (dd + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-! ## The model at the three tops -/

omit [XHost] in
/-- `k = 0`: the model returns `e` and the store. -/
theorem rAbs_zero {st : Store} {e d c : Nat} :
    absRangeWF2 memoAlways st e d 0 c = some (e, st) := by
  unfold absRangeWF2; rfl

omit [XHost] in
/-- The text's cutoff holds: the model returns `e` and the store. -/
theorem rAbs_tcut {st : Store} {e d k c : Nat} (hcut : absTCut st d e = true) :
    absRangeWF2 memoAlways st e d k c = some (e, st) := by
  unfold absRangeWF2
  by_cases h0 : k = 0
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_left (absCut_of_absTCut hcut)]

omit [XHost] in
theorem rAbs_walk {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome) {d k c : Nat}
    (h0 : k ≠ 0) (hc : c < absLim) (hd28 : d < 2 ^ 28) (hk28 : k < 2 ^ 28) {p : Handle × Store}
    (hrun : awr d k e c st = some p) : absRangeWF2 memoAlways st e d k c = some p :=
  ConLecheX86.F2.Prove.Walk.absRangeW_of_awr memoAlways hwf hd h0 hc hd28 hk28 hrun

omit [XHost] in
/-- Past the two tests, below the bound: the model's answer is the walk with the model's cut (`awrE`), on
every success of it (the cut: the node and the store; else `rAbs_walk`). -/
theorem rAbs_walkE {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome) {d k c : Nat}
    (h0 : k ≠ 0) (hc : c < absLim) (hd28 : d < 2 ^ 28) (hk28 : k < 2 ^ 28) {p : Handle × Store}
    (hrun : awrE d k e c st = some p) : absRangeWF2 memoAlways st e d k c = some p := by
  rw [awrE] at hrun
  by_cases hcut : absCut st d e = true
  · rw [if_pos hcut] at hrun
    rw [← hrun]
    unfold absRangeWF2
    rw [ite_eq_right h0, ite_eq_left hcut]
  · rw [if_neg hcut] at hrun
    exact rAbs_walk hwf hd h0 hc hd28 hk28 hrun

omit [XHost] in
theorem rAbs_mask (r : BitVec 64) :
    BitVec.setWidth 32 (if r.ult 8#64 = false then 2048#64 else 256#64) = ConLecheX86.F2.Prove.Walk.AbsGoH.tmask r.toNat := by
  unfold ConLecheX86.F2.Prove.Walk.AbsGoH.tmask
  by_cases h : r.toNat < 8
  · have hu : r.ult 8#64 = true := by simp [BitVec.ult]; lia
    rw [hu, ite_eq_left h]; decide
  · have hu : r.ult 8#64 = false := by simp [BitVec.ult]; lia
    rw [hu, ite_eq_right h]; decide

/-! ## Opening a callee's post inside `wpS` -/

omit [XHost] in
theorem rAbs_lt28 {a : BitVec 64} (h : a >>> 28 = 0#64) : a.toNat < 2 ^ 28 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at this
  have := a.isLt
  lia

omit [XHost] in
/-- The text's test `(d | k) >> 28 = 0`: both below `2^28`. -/
theorem rAbs_or28 {a b : BitVec 64} (h : (a ||| b) >>> 28 = 0#64) : a.toNat < 2 ^ 28 ∧ b.toNat < 2 ^ 28 := by
  rw [BitVec.ushiftRight_or_distrib, BitVec.or_eq_zero_iff] at h
  exact ⟨rAbs_lt28 h.1, rAbs_lt28 h.2⟩

/-! ## The regions -/

set_option maxHeartbeats 1000000 in
/-- **The region of the entry**: `k = 0` or the cutoff returns `e` with the store unchanged; `(d | k) >> 28 ≠ 0`
or the cursor at the bound give up; the bump without carry goes on to `abs_range__run` at `gen + 1`
(`memo_bump`); the carry calls `walk_wrap` and goes on at the generation 1 and the area `clearStamps ws`
(`memo_wrap`). -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) (x : AbdArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (rangeCuts V mk dd x R ra t).Region ((walkAbsRangeC V mk dd).Outcome (dd + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hr16, hstkb, hno, h80⟩, ⟨hacc, hvacc, hwA, hwN⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hv' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some v := by rw [hdi]; exact hv
  have hdec' : (x.st.decodeE s.regs.rdi.toBitVec.toNat).isSome := by rw [hdi]; exact hdec
  have hk32 := kid_facts2 hiok hdec
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi]; lia
  have hrdi2 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hk32.2.2
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
    rw [hdi]; simp only [BitVec.toNat_setWidth]; lia
  simp only [RangeMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
  rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact rAbs_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      xend
      exact rAbs_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      have hne : t.regs.rdx.toBitVec.toNat ≠ 0 := by rw [← hdx]; exact rAbs_ne0 ‹_›
      have hnz := ‹(x.img.us.getD _ 0#32 &&& _ == 0#32) = false›
      rw [rAbs_mask] at hnz
      have hcut : absTCut x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat = false := by
        rw [← hdi, ← hsi]; exact ConLecheX86.F2.Prove.Walk.AbsGoH.tcut_false hiok hv' hdec' _ hnz
      have hdk := rAbs_or28 (a := s.regs.rsi.toBitVec) (b := s.regs.rdx.toBitVec) ‹_›
      have h28d : t.regs.rsi.toBitVec.toNat < 2 ^ 28 := by rw [← hsi]; exact hdk.1
      have h28k : t.regs.rdx.toBitVec.toNat < 2 ^ 28 := by rw [← hdx]; exact hdk.2
      have hc : t.regs.rcx.toBitVec.toNat < absLim := by rw [← hcx]; exact absLim_ult ‹_›
      have hnc := rAbs_nc ‹_›
      have hb := memo_bump hsl hnc
      xcut (.run (x.gen + 1#32) x.ws)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE, hne, hcut, h28d, h28k, hc, hlen,
          hb.1 _ _ (by decide), hb.2.1, fun k hk _ => LiveFrom.bump hk hsl hnc⟩
      · simp only [RangeMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
        rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
        xsep hm
    ·
      have h0 : t.regs.rdx.toBitVec.toNat = 0 := by rw [← hdx]; exact rAbs_eq0 ‹_›
      xend
      refine rAbs_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (rAbs_post_of x.st x.img x.vi x.gen x.ws x.nst
          ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
              rw [hrax, h0]; exact rAbs_zero,
            hiok, hvok, hvacc, Grow2.refl _, hlen, hsl, fun k _ _ => LiveFrom.refl k x.gen x.ws, hno⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
      xsep hm
    ·
      have hz := ‹x.img.us.getD _ 0#32 &&& _ = 0#32›
      rw [rAbs_mask] at hz
      have hcut : absTCut x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat = true := by
        rw [← hdi, ← hsi]; exact (ConLecheX86.F2.Prove.Walk.AbsGoH.tcut_iff hiok hv' hdec' _).1 hz
      xend
      refine rAbs_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (rAbs_post_of x.st x.img x.vi x.gen x.ws x.nst
          ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
              rw [hrax]; exact rAbs_tcut hcut,
            hiok, hvok, hvacc, Grow2.refl _, hlen, hsl, fun k _ _ => LiveFrom.refl k x.gen x.ws, hno⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
      xsep hm
    ·
      have hne : t.regs.rdx.toBitVec.toNat ≠ 0 := by rw [← hdx]; exact rAbs_ne0 ‹_›
      have hnz := ‹(x.img.us.getD _ 0#32 &&& _ == 0#32) = false›
      rw [rAbs_mask] at hnz
      have hcut : absTCut x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat = false := by
        rw [← hdi, ← hsi]; exact ConLecheX86.F2.Prove.Walk.AbsGoH.tcut_false hiok hv' hdec' _ hnz
      have hdk := rAbs_or28 (a := s.regs.rsi.toBitVec) (b := s.regs.rdx.toBitVec) ‹_›
      have h28d : t.regs.rsi.toBitVec.toNat < 2 ^ 28 := by rw [← hsi]; exact hdk.1
      have h28k : t.regs.rdx.toBitVec.toNat < 2 ^ 28 := by rw [← hdx]; exact hdk.2
      have hc : t.regs.rcx.toBitVec.toNat < absLim := by rw [← hcx]; exact absLim_ult ‹_›
      have hwr := memo_wrap hlen
      xcallHe hwrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs) (frame := Fw)
      case Fw =>
        exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dd) dd ∗
          StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ NumCells s.regs.r14.toBitVec x.nst ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ R
      case hd => lia
      case hmem =>
        simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
          emp_sepConj, StoreCells2, HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs => exact ⟨hlen, hnw⟩
      case hacc => exact ⟨hwA, hwS.sub 532 4 (by lia), RdOK.of_wr (hwS.sub 928 8 (by lia))⟩
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact rAbs_stk hstk (by lia)
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s' hres
        obtain ⟨-, hdi', hsi', hdx', hcx', -, -⟩ := hres
        simp only [Wrap.wrapC, memRegion_zero, emp_sepConj]
        xrun hk
        xcut (.run 1#32 (clearStamps x.ws))
        · exact ⟨⟨hsp, hsaved, rfl, hkept, hdi'.trans hdi, hsi'.trans hsi, hdx'.trans hdx, hcx'.trans hcx⟩, hE, hne,
            hcut, h28d, h28k, hc, (length_clearStamps _).trans hlen, hwr.1 _ _ (by decide), hwr.2.1,
            fun k hk _ => LiveFrom.wrap hk hlen⟩
        · simp only [RangeMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
          simp only [StoreCells2, HotCellsApp2, HotCells] at hm
          xsep hm

omit [XHost] in
/-- `cmpl $8, %r13d` on `r13 = d | k << 32`, `jae` not taken: `d < 8`. -/
theorem rAbs_lt8 {r : BitVec 64} {d k : Nat} (hr : r.toNat = d + k * 2 ^ 32) (hd : d < 2 ^ 32)
    (h : (BitVec.setWidth 32 r).ult 8#32 = true) : d < 8 := by
  have hlow : (BitVec.setWidth 32 r).toNat = d := by
    simp only [BitVec.toNat_setWidth]; rw [hr]; lia
  simp [BitVec.ult, hlow] at h; lia

omit [XHost] in
/-- `cmpl $8, %r13d` on `r13 = d | k << 32`, `jae` taken: `8 ≤ d`. -/
theorem rAbs_ge8 {r : BitVec 64} {d k : Nat} (hr : r.toNat = d + k * 2 ^ 32) (hd : d < 2 ^ 32)
    (h : (BitVec.setWidth 32 r).ult 8#32 = false) : 8 ≤ d := by
  have hlow : (BitVec.setWidth 32 r).toNat = d := by
    simp only [BitVec.toNat_setWidth]; rw [hr]; lia
  simp [BitVec.ult, hlow] at h; lia

omit [XHost] in
theorem numW_step (N : Nat) : numW N + 65536#32 = numW (N + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [numW, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem numW_turn {N : Nat} (hN : N < 2 ^ 16) (h : ¬ N + 1 < 2 ^ 16) : numW N + 65536#32 = numW 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, Wn.numW_toNat hN, Wn.numW_toNat (by decide), show N = 65535 by lia]
  rfl

omit [XHost] in
theorem split_clear (r : BitVec 64) {dd : Nat} (h80 : 80 ≤ dd + 16) (hd : dd + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 16)) (dd + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 80#64) 64 ∗ memRegion (r - 80#64 - BitVec.ofNat 64 (dd - 64)) (dd - 64))) := by
  rw [rAbs_split _ hd, region_top_split (r := r - 16#64) (d := dd) (n := 64) (by lia) (by lia), show r - 16#64 - BitVec.ofNat 64 64 = r - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
theorem le_last {r : BitVec 64} (h : (65533#64).ult r = false) : r.toNat < 65534 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
  exact Nat.lt_succ_of_le h

set_option maxHeartbeats 4000000 in
theorem r_run {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (hcl : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) (x : AbdArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    (rangeCuts V mk dd x R ra t).Region ((walkAbsRangeC V mk dd).Outcome (dd + 16) x R ra t) (.run g ws) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE, hB⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hr16, hstkb, hno, h80⟩, ⟨hacc, hvacc, hwA, hwN, hwG, hwK⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.state
  rw [← h14] at hwN hwG
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  simp only [RangeMem, NumCells, WkCells, wkHints]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    xcut (.old x.st x.img x.vi g ws x.nst)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE, hB.old hE⟩
    · simp only [RangeMem, NumCells, WkCells, wkHints]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  ·
    xcut (.old x.st x.img x.vi g ws x.nst)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE, hB.old hE⟩
    · simp only [RangeMem, NumCells, WkCells, wkHints]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  ·
    have hc16 : t.regs.rcx.toBitVec.toNat < 65534 := by rw [← hcx]; exact le_last (by assumption)
    have hnc : x.nst.num + 1 < 2 ^ 16 := raise_lt hno.num (by assumption)
    rw [numW_step] at *
    xcut (.num g ws { x.nst with num := x.nst.num + 1 })
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE, hB, hc16, Memo.start hno hnc fun k r h => Says.oldP (Nat.le_add_left _ _) hnc (Nat.lt_succ_self _) k r h⟩
    · simp only [RangeMem, NumCells, WkCells, wkHints]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  ·
    have hc16 : t.regs.rcx.toBitVec.toNat < 65534 := by rw [← hcx]; exact le_last (by assumption)
    have hc : ¬ x.nst.num + 1 < 2 ^ 16 := raise_ge hno.num (by assumption)
    rw [numW_turn hno.num hc, split_clear _ (by lia) hd64]
    xcallHe hcl with (⟨0, x.nst.old, x.nst.wn, x.nst.wk⟩ : NumSt) (frame := Fw)
    case Fw =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (dd - 64)) (dd - 64) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ LiftCells s.regs.r14.toBitVec x.lim g x.wbase ws ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ R
    case hd => decide
    case hmem =>
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, NumCells, WkCells, wkHints]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨hno.len, hwG⟩
    case hacc => exact ⟨hS, hwN⟩
    case hstk =>
      show StackAt 64 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact rAbs_stk hstk (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (rAbs_end ⟨GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩ hm' (by xaf)))
    case hret =>
      intro s' _
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine rAbs_pure fun hφ => ?_
      obtain ⟨-, hcx', hdx', hdi', hsi', -, -, htn⟩ := hφ
      simp only [afterCall] at hcx' hdx' hdi' hsi'
      rw [show (⟨0, x.nst.old, x.nst.wn, x.nst.wk⟩ : NumSt).cleared = x.nst.cleared from rfl]
      xrun hk
      xcut (.num g ws x.nst.cleared)
      · exact ⟨⟨hsp, hsaved, rfl, hkept, hdi'.trans hdi, hsi'.trans hsi, hdx'.trans hdx, hcx'.trans hcx⟩, hE, hB, hc16,
          Memo.cleared hno.wk htn fun k r h => Says.oldP (Nat.le_refl _) (by decide) (Nat.lt_succ_self _) k r h⟩
      · simp only [RangeMem]
        rw [← h14, ← h15, ← hsp, split_clear _ (by lia) hd64]
        xsep hm

omit [XHost] in
theorem rAbs_split10 (r : BitVec 64) {dd : Nat} (h64 : 64 ≤ dd) (hd : dd + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 16)) (dd + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
        (memRegion (r - 64#64) 8 ∗ (memRegion (r - 72#64) 8 ∗ (memRegion (r - 80#64) 8 ∗ memRegion (r - 80#64 - BitVec.ofNat 64 (dd - 64)) (dd - 64)))))))))) := by
  have w : ∀ (a b d e : Nat), b = a + 8 → d = e + 8 → d < 2 ^ 64 → memRegion (r - BitVec.ofNat 64 a - BitVec.ofNat 64 d) d = memRegion (r - BitVec.ofNat 64 b) 8 ∗ memRegion (r - BitVec.ofNat 64 b - BitVec.ofNat 64 e) e := fun a b d e hb he hd => by
    rw [region_top_split (n := 8) (by lia) hd, show r - BitVec.ofNat 64 a - BitVec.ofNat 64 8 = r - BitVec.ofNat 64 b by subst hb; rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat], show d - 8 = e by lia]
  have h := w 0 8 (dd + 16) (dd + 8) rfl (by lia) hd
  rw [show r - BitVec.ofNat 64 0 = r from BitVec.sub_zero r, w 8 16 (dd + 8) dd rfl (by lia) (by lia), w 16 24 dd (dd - 8) rfl (by lia) (by lia), w 24 32 (dd - 8) (dd - 16) rfl (by lia) (by lia),
    w 32 40 (dd - 16) (dd - 24) rfl (by lia) (by lia), w 40 48 (dd - 24) (dd - 32) rfl (by lia) (by lia), w 48 56 (dd - 32) (dd - 40) rfl (by lia) (by lia), w 56 64 (dd - 40) (dd - 48) rfl (by lia) (by lia),
    w 64 72 (dd - 48) (dd - 56) rfl (by lia) (by lia), w 72 80 (dd - 56) (dd - 64) rfl (by lia) (by lia)] at h
  exact h

def WentCells {V : Tables2} (Y : AbnArgs V) (S B : BitVec 64) (h c : Nat) : SepProp :=
  ∃∗ ls : AbsGn.LS V, ⌜AbsGn.LS.OK Y S ls ∧ AbsLeft Y.d Y.k h c Y.st ls.st⌝ ∗
    (StoreCells2 B S ls.img ∗ V.cells S ls.vi ∗ LiftCells S Y.lim Y.gen Y.wbase ls.ws ∗ NumCells S ls.nst)

theorem wentOfGn {V : Tables2} {d : Nat} {Y : AbnArgs V} {R : SepProp} {ra : Int64} {u : MachineData} {st : MachineState} (h : AbsGn.Full d Y R ra u st) :
    st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = u.regs.r14 ∧ st.data.regs.r15 = u.regs.r15 ∧ st.data.df = false ∧
      (st.data.dmem ⊨ (u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
        (WentCells Y u.regs.r14.toBitVec u.regs.r15.toBitVec u.regs.rdi.toBitVec.toNat u.regs.rsi.toBitVec.toNat ∗ R))) := by
  obtain ⟨h1, h2, h3, h4, ls, hok, hl, hm⟩ := h
  refine ⟨h1, h2, h3, h4, Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm⟩
  exact Entails.sepExists_right ls (SepProp.pure_intro ⟨hok, hl⟩)

theorem wentOfGnh {V : Tables2} {d : Nat} {Y : AbnArgs V} {R : SepProp} {ra : Int64} {u : MachineData} {st : MachineState} (h : AbsGnH.Full d Y R ra u st) :
    st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = u.regs.r14 ∧ st.data.regs.r15 = u.regs.r15 ∧ st.data.df = false ∧
      (st.data.dmem ⊨ (u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
        (WentCells Y u.regs.r14.toBitVec u.regs.r15.toBitVec u.regs.rdi.toBitVec.toNat u.regs.rsi.toBitVec.toNat ∗ R))) := by
  obtain ⟨h1, h2, h3, h4, ls, hok, hl, hm⟩ := h
  refine ⟨h1, h2, h3, h4, Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm⟩
  exact Entails.sepExists_right (⟨ls.st, ls.img, ls.vi, ls.ws, ls.nst⟩ : AbsGn.LS V)
    (SepProp.pure_intro ⟨⟨hok.img, hok.vok, hok.vacc, hok.grow, hok.ext, hok.len, hok.memo, hok.stamps, hok.live, hok.fix⟩, hl⟩)

theorem wpS_ex {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp} {C : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ (C a ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((∃∗ a, C a) ∗ F))) := by
  rintro m ⟨hh, ⟨h1, h2, hd, rfl, ha, h3, h4, hd', rfl, ⟨a, hp⟩, hf⟩, hk⟩
  exact h a m ⟨_, ⟨h1, _, hd, rfl, ha, h3, h4, hd', rfl, hp, hf⟩, hk⟩

theorem wpS_pr {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ (C ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  rintro m ⟨hh, ⟨h1, h2, hd, rfl, ha, h3, h4, hd', rfl, hp, hf⟩, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨_, ⟨h1, _, hd, rfl, ha, h3, h4, hd', rfl, hp.2, hf⟩, hk⟩

omit [XHost] in
theorem sub_cut (r : BitVec 64) (a b c d : Nat) (h : a + b = c + d) : r - BitVec.ofNat 64 a - BitVec.ofNat 64 b = r - BitVec.ofNat 64 c - BitVec.ofNat 64 d := by
  rw [BitVec.sub_sub, BitVec.sub_sub, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, h]

omit [XHost] in
theorem room_cut (r : BitVec 64) {dd : Nat} (h64 : 64 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - 80#64 - BitVec.ofNat 64 (dd - 64)) (dd - 56) = memRegion (r - 80#64) 8 ∗ memRegion (r - 80#64 - BitVec.ofNat 64 (dd - 64)) (dd - 64) := by
  have h := region_top_split (r := r - 72#64) (d := dd - 56) (n := 8) (by lia) (by lia)
  rw [show r - 72#64 - BitVec.ofNat 64 (dd - 56) = r - 80#64 - BitVec.ofNat 64 (dd - 64) from sub_cut r 72 (dd - 56) 80 (dd - 64) (by lia),
    show r - 72#64 - BitVec.ofNat 64 8 = r - 80#64 by rw [BitVec.sub_sub]; rfl, show dd - 56 - 8 = dd - 64 by lia] at h
  exact h

set_option maxHeartbeats 4000000 in
theorem r_num {k : Nat} (hk : XInfixAt code k) {kl : Nat} (hleaf : XInfixAt leafCode kl) (V : Tables2) (mk dd : Nat) (hmk : 32 ≤ mk)
    (hgo : MeetsW (absGnC V mk (dd - 64)) (AbsGn.Full (dd - 64)) (dd - 64) (Kraken.Labels.label! "abs_gn"))
    (hgoh : MeetsW (absGnHC V mk (dd - 64)) (AbsGnH.Full (dd - 64)) (dd - 64) (Kraken.Labels.label! "abs_gnh")) (x : AbdArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) (n : NumSt) :
    (rangeCuts V mk dd x R ra t).Region ((walkAbsRangeC V mk dd).Outcome (dd + 16) x R ra t) (.num g ws n) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE, hB, hc16, hkeep⟩ := hpre
  obtain ⟨hne, hcut, h28d, h28k, hc, hwl, hmemo, hsg, hlive⟩ := id hB
  have h32d : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by lia
  have h32k : t.regs.rdx.toBitVec.toNat < 2 ^ 32 := by lia
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hr16, hstkb, hno, h80⟩, ⟨hacc, hvacc, hwA, hwN, -, hwK⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have h64 : 64 ≤ dd := by lia
  have hrs : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hr8, hw8⟩ := AbsGo.stack_top hstk (n := 8) (by lia)
  obtain ⟨hr16, hw16⟩ := AbsGo.stack_top hstk (n := 16) (by lia)
  obtain ⟨hr24, hw24⟩ := AbsGo.stack_top hstk (n := 24) (by lia)
  obtain ⟨hr32, hw32⟩ := AbsGo.stack_top hstk (n := 32) (by lia)
  obtain ⟨hr40, hw40⟩ := AbsGo.stack_top hstk (n := 40) (by lia)
  obtain ⟨hr48, hw48⟩ := AbsGo.stack_top hstk (n := 48) (by lia)
  obtain ⟨hr56, hw56⟩ := AbsGo.stack_top hstk (n := 56) (by lia)
  obtain ⟨hr64, hw64⟩ := AbsGo.stack_top hstk (n := 64) (by lia)
  obtain ⟨hr72, hw72⟩ := AbsGo.stack_top hstk (n := 72) (by lia)
  obtain ⟨hr80, hw80⟩ := AbsGo.stack_top hstk (n := 80) (by lia)
  rw [hrs] at hr8 hw8 hr16 hw16 hr24 hw24 hr32 hw32 hr40 hw40 hr48 hw48 hr56 hw56 hr64 hw64 hr72 hw72 hr80 hw80
  have hS3920 : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := hwS.sub 3920 8 (by decide)
  have h13v : (s.regs.rsi.toBitVec ||| s.regs.rdx.toBitVec <<< 32).toNat =
      t.regs.rsi.toBitVec.toNat + t.regs.rdx.toBitVec.toNat * 2 ^ 32 := by
    rw [hsi, hdx]; exact rAbs_r13 h32d h32k
  simp only [RangeMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
  rw [← h14, ← h15, hrs, rAbs_split10 _ h64 hd64]
  as_aux_lemma =>
    xstep 10
    refine wpS_save (S := s.regs.r14.toBitVec) (c := n) (F := ?Fk) rfl hwS ?hk1 ?_
    case hk1 => xent
    refine wpS_entsZero (S := s.regs.r14.toBitVec) (c := setKept n n.wk.ents) (F := ?Fz) rfl hwS ?hz1 ?_
    case hz1 => xent
    xrun hk
    ·
      have hlt : t.regs.rsi.toBitVec.toNat < 8 := rAbs_lt8 h13v h32d ‹_›
      refine wpS_callDoor (D := dd - 56) (d := dd - 64) (W := WentCells (⟨⟨x.st, x.img, x.vi, t.regs.rsi.toBitVec.toNat, t.regs.rdx.toBitVec.toNat, ws, x.wbase, g, x.lim⟩, setEnts (setKept n n.wk.ents) 0#32⟩ : AbnArgs V)
          t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat) (kl := kl) (by xtgt)
        (hgo.know fun _ u => u.regs.r14 = t.regs.r14 ∧ u.regs.r15 = t.regs.r15 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rcx)
        (x := (⟨⟨x.st, x.img, x.vi, t.regs.rsi.toBitVec.toNat, t.regs.rdx.toBitVec.toNat, ws, x.wbase, g, x.lim⟩, setEnts (setKept n n.wk.ents) 0#32⟩ : AbnArgs V))
        (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          (((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ (((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
            (((s.regs.rsp.toBitVec - 48#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ (((s.regs.rsp.toBitVec - 56#64) ↦₆₄ s.regs.rdx.toBitVec) ∗ (((s.regs.rsp.toBitVec - 64#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
              (memRegion (s.regs.rsp.toBitVec - 72#64) 8 ∗ R))))))))))
        (by lia) (by lia) hleaf ?hX ?hcell ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
      case hX =>
        rintro R' ra' u st hu ⟨hw, k14, k15, kdi, ksi⟩
        change u.regs.r14 = t.regs.r14 at k14
        change u.regs.r15 = t.regs.r15 at k15
        change u.regs.rdi = t.regs.rdi at kdi
        change u.regs.rsi = t.regs.rcx at ksi
        obtain ⟨h1, h2, h3, h4, hm⟩ := wentOfGn hw
        rw [k14, k15, kdi, ksi] at hm
        exact ⟨h1, h2, h3, h4, hm⟩
      case hcell => exact hS3920
      case hmem =>
        simp only [absGnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 (dd - 56) = s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (dd - 64) from sub_cut _ 72 (dd - 56) 80 (dd - 64) (by lia),
          room_cut _ (by lia) (by lia), show s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 80#64 by rw [BitVec.sub_sub]; rfl]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        refine ⟨?_, h14, h15, hdi, hcx⟩
        simp only [absGnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hiok, hvok, h13v, h32d, h32k, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hcx]; exact hc16, by rw [hdi, ← absTCut_lt (st := x.st) (h := t.regs.rdi.toBitVec.toNat) hlt]; exact hcut,
          hwl, hnw, ⟨hmemo, (hkeep.kept _).ents _⟩, hsg, ⟨hlim, hmk, by lia⟩, ?_⟩
        intro hl
        have e : (s.regs.rsp.toBitVec - 72#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 80 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e] at hl ⊢
        have := hstkb (by lia)
        lia
      case hacc =>
        simp only [absGnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hvacc, hwA, hwN, hwK, hacc.state⟩
      case hstk =>
        show StackAt (dd - 64) (s.regs.rsp.toBitVec - 72#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 72#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 80 by rw [BitVec.sub_sub]; rfl]
        exact rAbs_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (rAbs_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine wpS_ex fun st' => wpS_ex fun img' => wpS_ex fun vi' => wpS_ex fun ws' => wpS_ex fun nst' => wpS_pr fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hkeep', hsg', hlive', -⟩ := hφ
        simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        rw [hdi, hcx] at hrun
        rw [h14] at hvacc'
        simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 (dd - 56) = s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (dd - 64) from sub_cut _ 72 (dd - 56) 80 (dd - 64) (by lia),
          room_cut _ (by lia) (by lia), show s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 80#64 by rw [BitVec.sub_sub]; rfl]
        xrun hk
        xcut (.came st' img' vi' g ws' nst' (some s'.regs.rax.toBitVec.toNat))
        · exact ⟨⟨by show s.regs.rsp.toBitVec - 72#64 = _; rw [hsp], h14, h15, rfl⟩, hE, ⟨ws, hB⟩,
            ⟨hok', hvok', hvacc', hgr', (awr_grows _ _ _ _ _ _ _ hiok.wf hdec hrun).2.1, hlen', hkeep'.1, hsg', fun j hj hn => (hlive j hj hn).trans (hlive' j hj hn), hkeep'.2.ok⟩,
            rfl, rAbs_walk hiok.wf hdec hne hc h28d h28k hrun⟩
        · simp only [CameMem, Fr8, cameW, StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13, ← hdi, ← hsi, ← hdx, ← hcx, ← hsp]
          xsep hm
      case hback =>
        intro s' hsp' h14' h15' hdf'
        refine wpS_ex fun ls => wpS_pr fun hls => ?_
        obtain ⟨hls, hleft⟩ := hls
        change s'.regs.r14 = s.regs.r14 at h14'
        change s'.regs.r15 = s.regs.r15 at h15'
        have hsp2 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 := by rw [hsp']
        simp only [Reg64s.get64]
        rw [show s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 (dd - 56) = s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (dd - 64) from sub_cut _ 72 (dd - 56) 80 (dd - 64) (by lia),
          room_cut _ (by lia) (by lia), ← h14, ← h15, ← h14']
        xrun hk
        xcut (.came ls.st ls.img ls.vi g ls.ws ls.nst none)
        · exact ⟨⟨hsp2.trans (by rw [hsp]), h14'.trans h14, h15'.trans h15, hdf'⟩, hE, ⟨ws, hB⟩,
            ⟨hls.img, hls.vok, hls.vacc, hls.grow, hls.ext, hls.len, hls.memo.1, hls.stamps, fun j hj hn => (hlive j hj hn).trans (hls.live j hj hn), hls.memo.2.ok⟩, hleft⟩
        · simp only [CameMem, Fr8, cameW, StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13, ← hdi, ← hsi, ← hdx, ← hcx, ← hsp, ← h14']
          simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells] at hm
          xsep hm
    ·
      have hge : 8 ≤ t.regs.rsi.toBitVec.toNat := rAbs_ge8 h13v h32d ‹_›
      refine wpS_callDoor (D := dd - 56) (d := dd - 64) (W := WentCells (⟨⟨x.st, x.img, x.vi, t.regs.rsi.toBitVec.toNat, t.regs.rdx.toBitVec.toNat, ws, x.wbase, g, x.lim⟩, setEnts (setKept n n.wk.ents) 0#32⟩ : AbnArgs V)
          t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat) (kl := kl) (by xtgt)
        (hgoh.know fun _ u => u.regs.r14 = t.regs.r14 ∧ u.regs.r15 = t.regs.r15 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rcx)
        (x := (⟨⟨x.st, x.img, x.vi, t.regs.rsi.toBitVec.toNat, t.regs.rdx.toBitVec.toNat, ws, x.wbase, g, x.lim⟩, setEnts (setKept n n.wk.ents) 0#32⟩ : AbnArgs V))
        (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          (((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ (((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
            (((s.regs.rsp.toBitVec - 48#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ (((s.regs.rsp.toBitVec - 56#64) ↦₆₄ s.regs.rdx.toBitVec) ∗ (((s.regs.rsp.toBitVec - 64#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
              (memRegion (s.regs.rsp.toBitVec - 72#64) 8 ∗ R))))))))))
        (by lia) (by lia) hleaf ?hX ?hcell ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
      case hX =>
        rintro R' ra' u st hu ⟨hw, k14, k15, kdi, ksi⟩
        change u.regs.r14 = t.regs.r14 at k14
        change u.regs.r15 = t.regs.r15 at k15
        change u.regs.rdi = t.regs.rdi at kdi
        change u.regs.rsi = t.regs.rcx at ksi
        obtain ⟨h1, h2, h3, h4, hm⟩ := wentOfGnh hw
        rw [k14, k15, kdi, ksi] at hm
        exact ⟨h1, h2, h3, h4, hm⟩
      case hcell => exact hS3920
      case hmem =>
        simp only [absGnHC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 (dd - 56) = s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (dd - 64) from sub_cut _ 72 (dd - 56) 80 (dd - 64) (by lia),
          room_cut _ (by lia) (by lia), show s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 80#64 by rw [BitVec.sub_sub]; rfl]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        refine ⟨?_, h14, h15, hdi, hcx⟩
        simp only [absGnHC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hiok, hvok, h13v, h32d, h32k, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hcx]; exact hc16, by rw [hdi]; exact absHCut_false hcut hge,
          hwl, hnw, ⟨hmemo, (hkeep.kept _).ents _⟩, hsg, ⟨hlim, hmk, by lia⟩, ?_⟩
        intro hl
        have e : (s.regs.rsp.toBitVec - 72#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 80 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e] at hl ⊢
        have := hstkb (by lia)
        lia
      case hacc =>
        simp only [absGnHC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hvacc, hwA, hwN, hwK, hacc.state⟩
      case hstk =>
        show StackAt (dd - 64) (s.regs.rsp.toBitVec - 72#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 72#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 80 by rw [BitVec.sub_sub]; rfl]
        exact rAbs_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (rAbs_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine wpS_ex fun st' => wpS_ex fun img' => wpS_ex fun vi' => wpS_ex fun ws' => wpS_ex fun nst' => wpS_pr fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hkeep', hsg', hlive', -⟩ := hφ
        simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        rw [hdi, hcx] at hrun
        rw [h14] at hvacc'
        simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 (dd - 56) = s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (dd - 64) from sub_cut _ 72 (dd - 56) 80 (dd - 64) (by lia),
          room_cut _ (by lia) (by lia), show s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 80#64 by rw [BitVec.sub_sub]; rfl]
        xrun hk
        xcut (.came st' img' vi' g ws' nst' (some s'.regs.rax.toBitVec.toNat))
        · exact ⟨⟨by show s.regs.rsp.toBitVec - 72#64 = _; rw [hsp], h14, h15, rfl⟩, hE, ⟨ws, hB⟩,
            ⟨hok', hvok', hvacc', hgr', (awrE_grows _ _ hiok.wf hdec hrun).2.1, hlen', hkeep'.1, hsg', fun j hj hn => (hlive j hj hn).trans (hlive' j hj hn), hkeep'.2.ok⟩,
            rfl, rAbs_walkE hiok.wf hdec hne hc h28d h28k hrun⟩
        · simp only [CameMem, Fr8, cameW, StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13, ← hdi, ← hsi, ← hdx, ← hcx, ← hsp]
          xsep hm
      case hback =>
        intro s' hsp' h14' h15' hdf'
        refine wpS_ex fun ls => wpS_pr fun hls => ?_
        obtain ⟨hls, hleft⟩ := hls
        change s'.regs.r14 = s.regs.r14 at h14'
        change s'.regs.r15 = s.regs.r15 at h15'
        have hsp2 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 := by rw [hsp']
        simp only [Reg64s.get64]
        rw [show s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 (dd - 56) = s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (dd - 64) from sub_cut _ 72 (dd - 56) 80 (dd - 64) (by lia),
          room_cut _ (by lia) (by lia), ← h14, ← h15, ← h14']
        xrun hk
        xcut (.came ls.st ls.img ls.vi g ls.ws ls.nst none)
        · exact ⟨⟨hsp2.trans (by rw [hsp]), h14'.trans h14, h15'.trans h15, hdf'⟩, hE, ⟨ws, hB⟩,
            ⟨hls.img, hls.vok, hls.vacc, hls.grow, hls.ext, hls.len, hls.memo.1, hls.stamps, fun j hj hn => (hlive j hj hn).trans (hls.live j hj hn), hls.memo.2.ok⟩, hleft⟩
        · simp only [CameMem, Fr8, cameW, StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hbx, ← hbp, ← h12, ← h13, ← hdi, ← hsi, ← hdx, ← hcx, ← hsp, ← h14']
          simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells] at hm
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_came {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : AbdArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (g : BitVec 32) (ws' : List (BitVec 64)) (n' : NumSt) (r : Option Handle) :
    (rangeCuts V mk dd x R ra t).Region ((walkAbsRangeC V mk dd).Outcome (dd + 16) x R ra t) (.came st' img' vi' g ws' n' r) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf⟩, hE, hB, hW, hR⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hr16, hstkb, hno, h80⟩, ⟨hacc, hvacc, hwA, hwN⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hwS, -, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  have h64 : 64 ≤ dd := by lia
  have hrs : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hr8, -⟩ := AbsGo.stack_top hstk (n := 8) (by lia)
  obtain ⟨hr16, -⟩ := AbsGo.stack_top hstk (n := 16) (by lia)
  obtain ⟨hr24, -⟩ := AbsGo.stack_top hstk (n := 24) (by lia)
  obtain ⟨hr32, -⟩ := AbsGo.stack_top hstk (n := 32) (by lia)
  obtain ⟨hr40, -⟩ := AbsGo.stack_top hstk (n := 40) (by lia)
  obtain ⟨hr48, -⟩ := AbsGo.stack_top hstk (n := 48) (by lia)
  obtain ⟨hr56, -⟩ := AbsGo.stack_top hstk (n := 56) (by lia)
  obtain ⟨hr64, -⟩ := AbsGo.stack_top hstk (n := 64) (by lia)
  obtain ⟨hr72, -⟩ := AbsGo.stack_top hstk (n := 72) (by lia)
  have a8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 64#64 := by rw [hrs]; bv_omega
  have a16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 56#64 := by rw [hrs]; bv_omega
  have a24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 48#64 := by rw [hrs]; bv_omega
  have a32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 40#64 := by rw [hrs]; bv_omega
  have a40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hrs]; bv_omega
  have a48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; bv_omega
  have a56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; bv_omega
  have a64 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; bv_omega
  have a72 : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [hrs]; bv_omega
  have a80 : t.regs.rsp.toBitVec - 80#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hrs]; bv_omega
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 64#64 from a8] at hr8
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec + 56#64 from a16] at hr16
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec + 48#64 from a24] at hr24
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec + 40#64 from a32] at hr32
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec + 32#64 from a40] at hr40
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec + 24#64 from a48] at hr48
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec + 16#64 from a56] at hr56
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec + 8#64 from a64] at hr64
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec from a72] at hr72
  have hR3920 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr (hwS.sub 3920 8 (by decide))
  cases r with
  | none =>
    simp only [CameMem, Fr8, cameW, StoreCells2, HotCellsApp2, HotCells, LiftCells]
    rw [← h14, ← h15]
    as_aux_lemma =>
      xstep 3
      · xcut (.full st' img' vi' g ws' n')
        · exact ⟨⟨hsp, h14, h15, hdf⟩, hE, hB, hW, hR⟩
        · simp only [CameMem, Fr8, StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15]
          xsep hm
  | some a =>
    obtain ⟨hax, hres⟩ := hR
    have hnz : s.regs.rsp.toBitVec - 8#64 ≠ 0#64 := by
      intro h
      have h1 := congrArg BitVec.toNat h
      rw [hsp] at h1
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h1
      omega
    simp only [CameMem, Fr8, cameW, StoreCells2, HotCellsApp2, HotCells, LiftCells]
    rw [a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, ← h14, ← h15, hrs]
    as_aux_lemma =>
      xstep 3
      · exact absurd (by assumption) hnz
      refine wpS_giveBack (S := s.regs.r14.toBitVec) (c := n') (F := ?Fb) rfl hwS ?hk2 ?_
      case hk2 => xent
      xrun hk
      xend
      refine rAbs_ret (by show s.regs.rsp.toBitVec + 80#64 = _; rw [hrs, BitVec.add_assoc]; rfl) hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ Kept.intro (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (rAbs_post_of st' img' vi' g ws' (setEnts n' n'.wk.kept)
          ⟨?_, hW.img, hW.vok, hW.vacc, hW.grow, hW.len, hW.stamps, hW.live, setEnts_ok hW.num _⟩)))) ?_
      · show _ = some (s.regs.rax.toBitVec.toNat, st')
        rw [hax]; exact hres
      · simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
        rw [rAbs_split10 _ h64 hd64, a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, ← h14, ← h15, hrs]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : AbdArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (g : BitVec 32) (ws' : List (BitVec 64)) (n' : NumSt) :
    (rangeCuts V mk dd x R ra t).Region ((walkAbsRangeC V mk dd).Outcome (dd + 16) x R ra t) (.full st' img' vi' g ws' n') := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf⟩, hE, ⟨ws, hB⟩, hW, hR⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hr16, hstkb, hno, h80⟩, ⟨hacc, hvacc, hwA, hwN⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hwS, -, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  have h64 : 64 ≤ dd := by lia
  have hrs : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hr8, -⟩ := AbsGo.stack_top hstk (n := 8) (by lia)
  obtain ⟨hr16, -⟩ := AbsGo.stack_top hstk (n := 16) (by lia)
  obtain ⟨hr24, -⟩ := AbsGo.stack_top hstk (n := 24) (by lia)
  obtain ⟨hr32, -⟩ := AbsGo.stack_top hstk (n := 32) (by lia)
  obtain ⟨hr40, -⟩ := AbsGo.stack_top hstk (n := 40) (by lia)
  obtain ⟨hr48, -⟩ := AbsGo.stack_top hstk (n := 48) (by lia)
  obtain ⟨hr56, -⟩ := AbsGo.stack_top hstk (n := 56) (by lia)
  obtain ⟨hr64, -⟩ := AbsGo.stack_top hstk (n := 64) (by lia)
  obtain ⟨hr72, -⟩ := AbsGo.stack_top hstk (n := 72) (by lia)
  have a8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 64#64 := by rw [hrs]; bv_omega
  have a16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 56#64 := by rw [hrs]; bv_omega
  have a24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 48#64 := by rw [hrs]; bv_omega
  have a32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 40#64 := by rw [hrs]; bv_omega
  have a40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hrs]; bv_omega
  have a48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; bv_omega
  have a56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; bv_omega
  have a64 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; bv_omega
  have a72 : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [hrs]; bv_omega
  have a80 : t.regs.rsp.toBitVec - 80#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hrs]; bv_omega
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 64#64 from a8] at hr8
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec + 56#64 from a16] at hr16
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec + 48#64 from a24] at hr24
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec + 40#64 from a32] at hr32
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec + 32#64 from a40] at hr40
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec + 24#64 from a48] at hr48
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec + 16#64 from a56] at hr56
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec + 8#64 from a64] at hr64
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec from a72] at hr72
  have hspt : (⟨s.regs.rsp.toBitVec + 72#64⟩ : UInt64) = t.regs.rsp := UInt64.toBitVec_inj.mp hrs.symm
  simp only [CameMem, Fr8, StoreCells2, HotCellsApp2, HotCells, LiftCells]
  rw [a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, ← h14, ← h15, hrs]
  as_aux_lemma =>
    xstep 1
    refine wpS_giveBack (S := s.regs.r14.toBitVec) (c := n') (F := ?Fb) rfl hwS ?hFb ?_
    case hFb => xent
    refine ConLecheX86.F2.Prove.Walk.Wn.wpS_markDown (c := setEnts n' n'.wk.kept) (F := ?Fm) (S := s.regs.r14.toBitVec) rfl hwS ?hFm (fun f => ?_)
    case hFm => xent
    xrun hk
    xcut (.old st' img' vi' g ws' (ConLecheX86.F2.Prove.Walk.Wn.setMark (setEnts n' n'.wk.kept) (n'.wk.mark - 1#64)))
    · exact ⟨⟨hspt, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, hdf, Kept.intro, rfl, rfl, rfl, rfl⟩, hE,
        Went.old { hW with num := ConLecheX86.F2.Prove.Walk.Wn.setMark_ok (setEnts_ok hW.num _) _ } hB hE hR⟩
    · simp only [RangeMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [rAbs_split10 _ h64 hd64, a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, ← h14, ← h15, hrs]
      xsep hm

set_option maxHeartbeats 1000000 in
theorem r_old {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (hgo : (absGoC V mk dd).Meets dd (Kraken.Labels.label! "abs_go"))
    (hgoh : (absGoHC V mk dd).Meets dd (Kraken.Labels.label! "abs_goh")) (x : AbdArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (st0 : Store) (img0 : StoreImg2) (vi0 : V.Img) (g : BitVec 32) (ws : List (BitVec 64)) (n : NumSt) :
    (rangeCuts V mk dd x R ra t).Region ((walkAbsRangeC V mk dd).Outcome (dd + 16) x R ra t) (.old st0 img0 vi0 g ws n) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE, ⟨hiok, hvok, hvacc, hgr, hext, hrunL, hrunE, hno, hne, hcut, h28d, h28k, hc, hwl, hmemo, hsg, hlive⟩⟩ :=
    hpre
  have h32d : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by lia
  have h32k : t.regs.rdx.toBitVec.toNat < 2 ^ 32 := by lia
  obtain ⟨⟨hiokX, -, hrdi, hdecX, hlen, hnw, hsl, hlim, hr16, hstkb, -, h80⟩, ⟨hacc0, -, hwA, hwN⟩, hstk, hd64, hal⟩ := id hE
  have hacc : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img0 := hacc0.of_grow hgr
  have hdec : (st0.decodeE t.regs.rdi.toBitVec.toNat).isSome := isSome_ext hext hdecX
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  obtain ⟨hr8, hw8⟩ := AbsGo.stack_top hstk (n := 8) (by lia)
  rw [← hsp] at hr8 hw8
  have h13v : (s.regs.rsi.toBitVec ||| s.regs.rdx.toBitVec <<< 32).toNat =
      t.regs.rsi.toBitVec.toNat + t.regs.rdx.toBitVec.toNat * 2 ^ 32 := by
    rw [hsi, hdx]; exact rAbs_r13 h32d h32k
  simp only [RangeMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
  rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
  as_aux_lemma =>
    xrun hk
    ·
      have hlt : t.regs.rsi.toBitVec.toNat < 8 := rAbs_lt8 h13v h32d ‹_›
      xcallHe hgo with
        (⟨st0, img0, vi0, t.regs.rsi.toBitVec.toNat, t.regs.rdx.toBitVec.toNat, ws, x.wbase, g, x.lim⟩ : AbsArgs V)
        (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ NumCells s.regs.r14.toBitVec n ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ R
      case hd => lia
      case hmem =>
        simp only [absGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LiftCells, StoreCells2,
          HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [absGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hiok, hvok, h13v, h32d, h32k, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec,
          by rw [hcx]; exact hc,
          by rw [hdi, ← absTCut_lt (st := st0) (h := t.regs.rdi.toBitVec.toNat) hlt]; exact hcut,
          hwl, hnw, hmemo, hsg, hlim, ?_⟩
        intro hl
        have e : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e] at hl ⊢
        have := hstkb (by lia)
        lia
      case hacc =>
        simp only [absGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hvacc, hwA⟩
      case hstk =>
        show StackAt dd (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact rAbs_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        simp only [absGoC, GiveUpAt, Kept, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
        obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
        exact Runs.done (Or.inl (rAbs_end ⟨hg, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩ hm'
          (by xaf)))
      case hret =>
        intro s' _
        refine rAbs_openE fun st' => rAbs_openE fun img' => rAbs_openE fun vi' => rAbs_openE fun ws' =>
          rAbs_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', -, hsg', hlive'⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        rw [hdi, hcx] at hrun
        rw [h14] at hvacc'
        simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xend
        refine rAbs_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept (by lia) ?_
        refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_left (rAbs_post_of st' img' vi' g ws' n
            ⟨?_, hok', hvok', hvacc', hgr.comp hgr', hlen', hsg', fun k hk hn => (hlive k hk hn).trans (hlive' k hk hn), hno⟩)))) ?_
        · show _ = some (s'.regs.rax.toBitVec.toNat, st')
          exact rAbs_walk hiokX.wf hdecX hne hc h28d h28k (hrunL.symm.trans hrun)
        · simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
          xsep hm
    ·
      have hge : 8 ≤ t.regs.rsi.toBitVec.toNat := rAbs_ge8 h13v h32d ‹_›
      xcallHe hgoh with
        (⟨st0, img0, vi0, t.regs.rsi.toBitVec.toNat, t.regs.rdx.toBitVec.toNat, ws, x.wbase, g, x.lim⟩ : AbsArgs V)
        (frame := Fh)
      case Fh =>
        exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ NumCells s.regs.r14.toBitVec n ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ R
      case hd => lia
      case hmem =>
        simp only [absGoHC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LiftCells, StoreCells2,
          HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [absGoHC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hiok, hvok, h13v, h32d, h32k, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec,
          by rw [hcx]; exact hc, by rw [hdi]; exact absHCut_false hcut hge, hwl, hnw, hmemo, hsg, hlim, ?_⟩
        intro hl
        have e : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e] at hl ⊢
        have := hstkb (by lia)
        lia
      case hacc =>
        simp only [absGoHC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hvacc, hwA⟩
      case hstk =>
        show StackAt dd (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact rAbs_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        simp only [absGoHC, GiveUpAt, Kept, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
        obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
        exact Runs.done (Or.inl (rAbs_end ⟨hg, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩ hm'
          (by xaf)))
      case hret =>
        intro s' _
        refine rAbs_openE fun st' => rAbs_openE fun img' => rAbs_openE fun vi' => rAbs_openE fun ws' =>
          rAbs_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', -, hsg', hlive'⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        rw [hdi, hcx] at hrun
        rw [h14] at hvacc'
        simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xend
        refine rAbs_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept (by lia) ?_
        refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_left (rAbs_post_of st' img' vi' g ws' n
            ⟨?_, hok', hvok', hvacc', hgr.comp hgr', hlen', hsg', fun k hk hn => (hlive k hk hn).trans (hlive' k hk hn), hno⟩)))) ?_
        · show _ = some (s'.regs.rax.toBitVec.toNat, st')
          exact rAbs_walkE hiokX.wf hdecX hne hc h28d h28k (hrunE.symm.trans hrun)
        · simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
          xsep hm

/-! ## The contract is met -/

theorem absRange_meets_code {k : Nat} (hk : XInfixAt AbsCode.code k) {V : Tables2} {m dd : Nat} (hmk : 32 ≤ m)
    (hleaf : ∃ kl, XInfixAt leafCode kl)
    (hgn : ∀ d, MeetsW (absGnC V m d) (AbsGn.Full d) d (Kraken.Labels.label! "abs_gn"))
    (hgnh : ∀ d, MeetsW (absGnHC V m d) (AbsGnH.Full d) d (Kraken.Labels.label! "abs_gnh"))
    (hgo : (absGoC V m dd).Meets dd (Kraken.Labels.label! "abs_go"))
    (hgoh : (absGoHC V m dd).Meets dd (Kraken.Labels.label! "abs_goh"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hcl : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) :
    (walkAbsRangeC V m dd).Meets (dd + 16) (Kraken.Labels.label! "abs_range") := by
  rcases Nat.lt_or_ge (dd + 16) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨_, hf⟩ := hleaf
    exact (rangeCuts V m dd x R ra t).runs_label (fun
      | .entry => r_entry hk V m dd hwrap x R ra t
      | .run g ws => r_run hk V m dd hcl x R ra t g ws
      | .num g ws n => r_num hk hf V m dd hmk (hgn _) (hgnh _) x R ra t g ws n
      | .came st' img' vi' g ws' n' r => r_came hk V m dd x R ra t st' img' vi' g ws' n' r
      | .full st' img' vi' g ws' n' => r_full hk V m dd x R ra t st' img' vi' g ws' n'
      | .old st' img' vi' g ws' n' => r_old hk V m dd hgo hgoh x R ra t st' img' vi' g ws' n') .entry rfl
      ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hdd, hal⟩
      hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.AbsRange
