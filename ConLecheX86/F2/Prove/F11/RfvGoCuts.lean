import ConLecheX86.F2.Prove.F11.HoleMStable
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.Store.Bits
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Walk.AbsGoCuts
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM

open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv

/-! ## The ghost state -/

/-- The ghost state after a part of the walk: the store, its image, the other tables' image, the T14 area. -/
structure GS (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 64)

/-- The entry's ghost state. -/
def GS.ofA {V : Tables2} (x : RA V) : GS V := ⟨x.st, x.img, x.vi, x.ws⟩

/-- The ghost values of a recursive visit made from the ghost state `g` (same map, area base, generation, limit). -/
def RA.sub {V : Tables2} (x : RA V) (g : GS V) : RA V := ⟨g.st, g.img, g.vi, x.F, g.ws, x.wbase, x.gen, x.lim⟩

/-- What every ghost state reached from the entry `x` keeps. -/
structure GS.OK {V : Tables2} (x : RA V) (S : BitVec 64) (g : GS V) : Prop where
  img : StoreImgOK2 g.st g.img
  vok : V.ok g.st g.img g.vi
  vacc : V.acc S g.vi
  grow : Grow2 x.img g.img
  ext : Ext x.st g.st
  len : g.ws.length = aWords
  memo : MemoOK (RfvP x.F g.st) rfvKind x.gen g.ws
  stamps : StampsLe x.gen g.ws
  live : ∀ k, k < 16 → k ≠ rfvKind → LiveFrom k x.gen x.ws x.gen g.ws

variable [XHost]

/-! ## The entry's facts -/

/-- The visited handle, the map at the walk's level, the key and the slot address of the visit. -/
abbrev hOf (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat
abbrev lvOf (t : MachineData) : Nat := t.regs.r12.toBitVec.toNat
abbrev fOf {V : Tables2} (x : RA V) (t : MachineData) : FvMap := FvMap.atLevel x.F (lvOf t)
def keyOf (t : MachineData) : BitVec 64 := rfvKey (hOf t) (lvOf t)
def slotIx (t : MachineData) : Nat := kslot rfvKind (slotOf (keyOf t))
def slotAddr {V : Tables2} (x : RA V) (t : MachineData) : BitVec 64 := x.wbase + BitVec.ofNat 64 (16 * slotIx t)

/-- The entry's facts (the contract's arguments and access facts, the stack), field by field. -/
structure EF (V : Tables2) (dm dd : Nat) (x : RA V) (t : MachineData) : Prop where
  iok : StoreImgOK2 x.st x.img
  vok : V.ok x.st x.img x.vi
  fok : FvMapOK x.st x.F
  lvl : LevelOK x.F (lvOf t)
  r12 : lvOf t < 2 ^ 32
  wlen : x.ws.length = aWords
  wnw : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64
  memo : MemoOK (RfvP x.F x.st) rfvKind x.gen x.ws
  stamps : StampsLe x.gen x.ws
  lim48 : 48 + dm ≤ x.lim.toNat
  room : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat
  h32 : hOf t < 2 ^ 32
  hdec : (x.st.decodeE (hOf t)).isSome
  sacc : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  vacc : V.acc t.regs.r14.toBitVec x.vi
  r56 : RdOK (t.regs.r14.toBitVec + 56#64) 8
  w532 : WrOK (t.regs.r14.toBitVec + 532#64) 4
  r928 : RdOK (t.regs.r14.toBitVec + 928#64) 8
  wA : WrOK x.wbase (8 * aWords)
  stk : StackOK dd t
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  df : t.df = false
  dd64 : dd < 2 ^ 64

theorem EF.of {V : Tables2} {dm dd : Nat} {x : RA V} {t : MachineData} (ha : (goC V dm dd).args x t.noMem)
    (hc : (goC V dm dd).acc x t.noMem) (hs : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : t.df = false) (hd : dd < 2 ^ 64) : EF V dm dd x t := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, a12, a13⟩ := ha
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, c1, c2, c3, c4, c5, c6, hs, hal, hdf, hd⟩

/-- The entry's ghost state is OK. -/
theorem EF.gs {V : Tables2} {dm dd : Nat} {x : RA V} {t : MachineData} (h : EF V dm dd x t) :
    GS.OK x t.regs.r14.toBitVec (GS.ofA x) :=
  ⟨h.iok, h.vok, h.vacc, Grow2.refl _, Ext.refl _, h.wlen, h.memo, h.stamps, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩

/-- The map at the walk's level is OK at every store the walk reaches. -/
theorem EF.fok_at {V : Tables2} {dm dd : Nat} {x : RA V} {t : MachineData} (h : EF V dm dd x t) {st : Store}
    (hx : Ext x.st st) : FvMapOK st (fOf x t) := by
  have hf := h.fok.mono hx
  have hl := h.lvl
  unfold fOf
  revert hf hl
  cases x.F with
  | holeImg ctx prog n => intro hf hl; exact FvMapOK.atLevel hf hl
  | keyMap ds holes => intro hf _; exact hf
  | erase => intro hf _; exact hf
  | canon pfvs => intro hf _; exact hf

/-! ## The registers and the memory at the cuts -/

/-- The registers at a cut below `n` pushed bytes: the stack pointer, the registers the arms never write (`rbx`,
`r12`, `r14`, `r15`), DF clear, `Kept`. -/
def Frame (t s : MachineData) (n : Nat) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧ s.regs.rbx = t.regs.rbx ∧
    s.regs.r12 = t.regs.r12 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The words a compound arm pushed, below the return cell: `h`, the slot address, the key, the caller's
`rbp` and `r13`. -/
def Pushed5 {V : Tables2} (x : RA V) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ keyOf t) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r13.toBitVec)

/-- The cells of the call at a ghost state. -/
abbrev GCells {V : Tables2} (x : RA V) (t : MachineData) (g : GS V) : SepProp :=
  RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x g.img g.vi g.ws

/-- The memory at a cut with nothing pushed (the entry's). -/
def Mem0 {V : Tables2} (dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
    (GCells x t (GS.ofA x) ∗ R)

/-- The memory at a cut of a compound arm: the return cell, the five pushed words, the rest of the grant, the
ghost state's cells, the caller's frame. -/
def Mem5 {V : Tables2} (dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (g : GS V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed5 x t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 40) ∗ (GCells x t g ∗ R)

/-- A compound node (the tags the text sends to the memo). -/
def IsComp : NodeE → Prop
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True
  | _ => False

/-- The cuts. -/
inductive Cut (V : Tables2)
  | entry
  | fvar (i ty : Nat)
  | memo (v : NodeE)
  | miss (v : NodeE)
  | app (a b a2 : Nat) (st1 : Store) (g : GS V)
  | lam (a b a2 : Nat) (st1 : Store) (g : GS V)
  | lett (a b c : Nat)
  | proj (sn i e : Nat)
  | put (r : Nat) (g : GS V)

/-- At the entry of an arm with nothing pushed: the entry's registers, past the guard. -/
def At0 {V : Tables2} (dm dd : Nat) (x : RA V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    EF V dm dd x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- At a cut of a compound arm (five words pushed), past the guard. -/
def At5 {V : Tables2} (dm dd : Nat) (x : RA V) (t s : MachineData) : Prop :=
  Frame t s 40 ∧ EF V dm dd x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The two children of `app` / `lam` walked: `rdi` = the first's result, `rsi` = the second's. -/
def BinDone {V : Tables2} (x : RA V) (t s : MachineData) (a b a2 : Nat) (st1 : Store) (g : GS V) : Prop :=
  ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) a x.st = some (a2, st1) ∧ ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) b st1 = some (s.regs.rsi.toBitVec.toNat, g.st) ∧
    s.regs.rdi.toBitVec.toNat = a2 ∧ Ext st1 g.st ∧ (g.st.decodeE a2).isSome ∧
    (g.st.decodeE s.regs.rsi.toBitVec.toNat).isSome ∧ GS.OK x t.regs.r14.toBitVec g

def cuts (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "ib_replace_fvars_go" | .fvar .. => "ib_replace_fvars_go__fvar"
    | .memo .. => "ib_replace_fvars_go__memo" | .miss .. => "ib_replace_fvars_go__miss"
    | .app .. => "ib_replace_fvars_go__app" | .lam .. => "ib_replace_fvars_go__lam"
    | .lett .. => "ib_replace_fvars_go__let" | .proj .. => "ib_replace_fvars_go__proj"
    | .put .. => "ib_replace_fvars_go__put"
  pre
    | .entry => fun s => s = t ∧ EF V dm dd x t
    | .fvar i ty => fun s => At0 dm dd x t s ∧ x.st.viewE? (hOf t) = some (.fvar i ty)
    | .memo v => fun s => At0 dm dd x t s ∧ s.regs.rax.toBitVec = BitVec.setWidth 64 (x.img.us.getD (hOf t) 0#32) ∧
        x.st.viewE? (hOf t) = some v ∧ IsComp v
    | .miss v => fun s => At0 dm dd x t s ∧ s.regs.rax.toBitVec = BitVec.setWidth 64 (x.img.us.getD (hOf t) 0#32) ∧
        s.regs.rcx.toBitVec = slotAddr x t ∧ s.regs.rdx.toBitVec = keyOf t ∧ x.st.viewE? (hOf t) = some v ∧
        IsComp v
    | .app a b a2 st1 g => fun s => At5 dm dd x t s ∧ x.st.viewE? (hOf t) = some (.app a b) ∧
        BinDone x t s a b a2 st1 g
    | .lam a b a2 st1 g => fun s => At5 dm dd x t s ∧ x.st.viewE? (hOf t) = some (.lam a b) ∧
        BinDone x t s a b a2 st1 g
    | .lett a b c => fun s => At5 dm dd x t s ∧ s.regs.rdi = t.regs.rdi ∧
        x.st.viewE? (hOf t) = some (.letE a b c)
    | .proj sn i e => fun s => At5 dm dd x t s ∧ s.regs.rdi = t.regs.rdi ∧
        x.st.viewE? (hOf t) = some (.proj sn i e)
    | .put r g => fun s => At5 dm dd x t s ∧ ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (hOf t) x.st = some (r, g.st) ∧
        s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧ GS.OK x t.regs.r14.toBitVec g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((goC V dm dd).pre x t.noMem ∗ R))
    | .fvar .. | .memo .. | .miss .. => fun _ => SepProp.Satisfies (Mem0 dd x R ra t)
    | .lett .. | .proj .. => fun _ => SepProp.Satisfies (Mem5 dd x R ra t (GS.ofA x))
    | .app _ _ _ _ g | .lam _ _ _ _ g | .put _ g => fun _ => SepProp.Satisfies (Mem5 dd x R ra t g)
  meas
    | .entry => fun _ => 9 | .fvar .. => fun _ => 8 | .memo .. => fun _ => 8 | .miss .. => fun _ => 7
    | .lett .. => fun _ => 6 | .proj .. => fun _ => 6 | .app .. => fun _ => 5 | .lam .. => fun _ => 5
    | .put .. => fun _ => 1

/-- The contract's pre, unfolded (a `rfl` lemma for the regions). -/
theorem goC_pre (V : Tables2) (dm dd : Nat) (x : RA V) (t : MachineData) :
    (goC V dm dd).pre x t.noMem = GCells x t (GS.ofA x) := rfl

/-! ## How a region leaves the function -/

omit [XHost] in
theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

omit [XHost] in
theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `xaf`: `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
macro "xaf" : tactic => `(tactic| (repeat (first | exact af_base _ | refine af_cons ?_)))

/-- **A give-up**: the contract's end. -/
theorem go_end {V : Tables2} {dm dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (goC V dm dd).Outcome dd x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

/-- **The post** from the ghost values, the facts and the cells. -/
theorem post_of {V : Tables2} {dm dd : Nat} {x : RA V} {t st : MachineData} (g : GS V)
    (hp : ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (hOf t) x.st = some (st.regs.rax.toBitVec.toNat, g.st) ∧
      RAfter t.regs.r14.toBitVec x g.st g.img g.vi g.ws) :
    GCells x t g ⊢ (goC V dm dd).post x t.noMem st.noMem :=
  Entails.sepExists_right g.st (Entails.sepExists_right g.img (Entails.sepExists_right g.vi
    (Entails.sepExists_right g.ws (SepProp.pure_intro hp))))

omit [XHost] in
/-- The facts of `RAfter` from an OK ghost state. -/
theorem GS.OK.after {V : Tables2} {x : RA V} {S : BitVec 64} {g : GS V} (h : GS.OK x S g) :
    RAfter S x g.st g.img g.vi g.ws :=
  ⟨h.img, h.vok, h.vacc, h.grow, h.len, h.memo, h.stamps, h.live⟩

/-- **A return**: the return cell and the reservation back, the post beside `R`. -/
theorem go_ret {V : Tables2} {dm dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((goC V dm dd).post x t.noMem st.noMem ∗ R))) :
    (goC V dm dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-- **A return with the cells of a ghost state** (the common last step of the arms). -/
theorem go_ret' {V : Tables2} {dm dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t st : MachineData} (g : GS V)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hrun : ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (hOf t) x.st = some (st.regs.rax.toBitVec.toNat, g.st))
    (hg : GS.OK x t.regs.r14.toBitVec g)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (GCells x t g ∗ R))) :
    (goC V dm dd).Outcome dd x R ra t ⟨st, ra⟩ :=
  go_ret hrsp hdf hsaved hkept hdd (SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono_left (post_of g ⟨hrun, hg.after⟩)))) hm)

/-! ## The stack -/

/-- The top `n` bytes of a reservation and the return cell above them are readable and writable. -/
theorem stack_top {dd n : Nat} {r : BitVec 64} (h : StackAt dd r) (hn : n ≤ dd) :
    RdOK (r - BitVec.ofNat 64 n) (n + 8) ∧ WrOK (r - BitVec.ofNat 64 n) (n + 8) := by
  have key : ∀ j, j < n + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - n + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n).toNat + j) % 2 ^ 64 := by
    intro j _
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - n + j) (by omega); rwa [key j hj] at this
  · have := h.2 (dd - n + j) (by omega); rwa [key j hj] at this

omit [XHost] in
theorem addr_sub {r : BitVec 64} {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    r - BitVec.ofNat 64 a - BitVec.ofNat 64 (b - a) = r - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := r.isLt
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b - a < 2 ^ 64),
    Nat.mod_eq_of_lt hb]
  omega

/-- A callee's stack `j` bytes below the entry's return cell, inside the entry's reservation. -/
theorem stack_kid {dd j : Nat} {r0 r' : BitVec 64} (h : StackAt dd r0) (hj : j ≤ dd) (hd : dd < 2 ^ 64)
    (he : r' = r0 - BitVec.ofNat 64 j) : StackAt (dd - j) r' := by
  subst he
  have e : r0 - BitVec.ofNat 64 j - BitVec.ofNat 64 (dd - j) = r0 - BitVec.ofNat 64 dd := addr_sub hj hd
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-! ## The memo key and slot -/

omit [XHost] in
theorem key_or {rdi r12 : BitVec 64} (h1 : rdi.toNat < 2 ^ 32) (h2 : r12.toNat < 2 ^ 32) :
    (r12 <<< 32 ||| rdi) = rfvKey rdi.toNat r12.toNat :=
  key_regs rfl rfl h1 h2

omit [XHost] in
/-- The keys of two visits in range are equal only for the same visit. -/
theorem rfvKey_inj {e c e' c' : Nat} (he : e < 2 ^ 32) (hc : c < 2 ^ 32) (he' : e' < 2 ^ 32) (hc' : c' < 2 ^ 32)
    (h : rfvKey e c = rfvKey e' c') : e = e' ∧ c = c' := by
  have := congrArg BitVec.toNat h
  simp only [rfvKey, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

omit [XHost] in
theorem slotIx_lt (t : MachineData) : 2 * slotIx t + 1 < aWords := by
  have := slotOf_lt (keyOf t)
  unfold slotIx kslot rfvKind; simp only [kSlots, aWords, kWords] at *; omega

end ConLecheX86.F2.Prove.F11.Rfv.GoM

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv

/-! ## Opening a callee's post in the continuation -/

theorem sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem wpS_openE [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := sat_openE hm; h a m hm'

theorem sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem wpS_pure [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure hm; h hφ m hm'

/-! ## The fields the text reads -/

/-- A handle that decodes is in `[1, 2^32)`. -/
theorem dec_bounds [XHost] {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {r : Nat} (hd : (st.decodeE r).isSome) :
    1 ≤ r ∧ r < 2 ^ 32 ∧ r < img.us.length := by
  have h2 := MkApp.kid_facts2 hok hd
  exact ⟨by have := h2.1; omega, h2.2.2, by have := h2.2.1; omega⟩

theorem split16 [XHost] (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)) := by
  rw [region_top_split (n := 8) (by omega) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by omega) (by omega), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
    show dd - 8 - 8 = dd - 16 by omega]

/-- The slot address of a visit, as a number. -/
theorem slotAddr_toNat {V : Tables2} (x : RA V) (t : MachineData) (hw : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64) :
    (slotAddr x t).toNat = x.wbase.toNat + 16 * slotIx t := by
  have := slotOf_lt (keyOf t)
  unfold slotAddr slotIx kslot rfvKind at *
  simp only [kSlots, aWords, kWords] at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.wbase.isLt
  omega

/-- The key register of a visit. -/
theorem key_of {s t : MachineData} (hdi : s.regs.rdi = t.regs.rdi) (h12 : s.regs.r12 = t.regs.r12)
    (h1 : t.regs.rdi.toBitVec.toNat < 2 ^ 32) (h2 : t.regs.r12.toBitVec.toNat < 2 ^ 32) :
    (s.regs.r12.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) = keyOf t := by
  rw [hdi, h12, key_or h1 h2]; rfl

end ConLecheX86.F2.Prove.F11.Rfv.GoM
