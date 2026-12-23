import ConLecheX86.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.Prove.F9.PinsC.SubstMemo
import ConLecheX86.Prove.F9.PinsC.SubstAllCode
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Env.Step
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Heap.Vec
import X86WP.Heap.Extra
import X86WP.Attr
import X86WP.Rules.Gap.Stack
import X86WP.Rules.Gap.Norm
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.Prove.F9.PinsC.SCA

open ConLecheX86.Prove.F9.PinsC

/-! ## The contract proved -/

variable [XHost]

/-- **The contract proved for the induction** (`substConstAllC` with `T.acc` of the new image in the post). -/
def scaC (T : Tables) : Contract (QArgs T SC0Args) :=
  { substConstAllC T with
    post := fun c t s => ∃∗ x' : QX T, ⌜MakeStep c.x x' ∧ QRep x' ∧ T.acc x'.S x'.tv ∧ x'.gen = c.x.gen ∧
        MemoOK (ScaP c.a.n c.a.r x'.st) kSall x'.gen x'.ws ∧
        scaM c.a.n c.a.r c.x.st c.a.e = some (s.regs.rax.toBitVec.toNat, x'.st)⌝ ∗
      (QCells x' ∗ (sigSCA T).xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)) }

/-- `scaC` for the handles below `N`. -/
def scaB (T : Tables) (N : Nat) : Contract (QArgs T SC0Args) :=
  { scaC T with args := fun c t => (scaC T).args c t ∧ c.a.e < N }

/-! ## The hypotheses -/

def mkLetVC2 (T : Tables) : Contract (MkArgs T) :=
  mkVC T (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rsi.toBitVec.toNat).isSome ∧ (st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (fun st t => st.mkLetE t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat) [2]

def mkProjVC2 (T : Tables) : Contract (MkArgs T) :=
  mkVC T (fun st img t => DeclWordOK st img.ws ∧ (st.decodeN t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (fun st t => st.mkProj t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat) [2]

omit [XHost] in
def QStep (T : Tables) : Prop :=
  ∀ (x : QX T) (nd : NodeE) (st' : Store) (img' : StoreImg) (tv' : T.Img) (h : Handle),
    rKids nd = true → QRep x → x.st.internE nd = some (h, st') → StoreImgOK st' img' →
    T.ok st' img' tv' → Grow x.img img' → Fresh0 x.img img' h 2 →
    QRep { x with st := st', img := img', tv := tv' } ∧ StoreStepQ x.st st' x.img img'

/-- The compound nodes (the walk's memoised arms). -/
def Comp : NodeE → Prop
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True
  | _ => False

/-- **What the walk calls**, as hypotheses: the makers' contracts (`st_mk_app/lam/pi` at reservation 0 in `binC`,
`st_mk_let/proj` at reservation `dm` with the cache word), `TablesKeep T`, the declaration words, the QRep step. -/
structure Hyps (T : Tables) (dm : Nat) : Prop where
  keep : TablesKeep T
  decl : ∀ st img vi, T.ok st img vi → DeclWordOK st img.ws
  app : (binC Store.mkApp).Meets 0 (Kraken.Labels.label! "st_mk_app")
  lam : (binC Store.mkLam).Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : (binC Store.mkForallE).Meets 0 (Kraken.Labels.label! "st_mk_pi")
  letE : (mkLetVC2 T).Meets dm (Kraken.Labels.label! "st_mk_let")
  proj : (mkProjVC2 T).Meets dm (Kraken.Labels.label! "st_mk_proj")
  dm_le : dm + 128 ≤ cSlack
  qstep : QStep T

/-! ## The cut table -/

/-- The node at `e` is compound. -/
def IsComp (st : Store) (e : Handle) : Prop := ∃ v, st.viewE? e = some v ∧ Comp v

def EntryOK (T : Tables) (N : Nat) (x : QArgs T SC0Args) (t : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (scaB T N).args x t ∧ (scaB T N).acc x t ∧
    x.x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The registers at a cut of the compound arm: four words pushed and the 24-byte frame below them (`rsp` = the
entry's `- 56`), `rbx` = n, `rbp` = r, `r12` = e. -/
def Frame (T : Tables) (N : Nat) (x : QArgs T SC0Args) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ s.regs.rbx.toBitVec.toNat = x.a.n ∧ s.regs.rbp.toBitVec.toNat = x.a.r ∧
    s.regs.r12.toBitVec.toNat = x.a.e ∧ EntryOK T N x t ∧ IsComp x.x.st x.a.e

/-- The four words pushed by the compound arm (the caller's `rbx rbp r12 r13`). -/
def Pushed4 (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec)

/-- The 24-byte frame, unwritten: word 1's cell, word 3's cell, the two u32 results. -/
def FrM (t : MachineData) : SepProp :=
  memRegion (t.regs.rsp.toBitVec - 56#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 40#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 36#64) 4

/-- The frame with word 1 of the visited node written. -/
def FrW (t : MachineData) (w : BitVec 64) : SepProp :=
  ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 40#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 36#64) 4

/-- The memory at a cut of the compound arm: the return cell, the pushed words, the frame `F`, the stack area
below the frame, the cells of the ghost state `x'`, the caller's frame `R`. -/
def Mem7 {T : Tables} (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) (F : SepProp)
    (x' : QX T) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed4 t ∗ F ∗
    memRegion x.x.lo ((t.regs.rsp.toBitVec - 56#64).toNat - x.x.lo.toNat) ∗ (QCells x' ∗ R)

inductive Cut (T : Tables)
  | entry
  | comp
  | miss
  | lett (ty v b : Nat)
  | prj (sn i y : Nat)
  | put (x' : QX T) (e' : Nat)

def cuts (T : Tables) (N : Nat) (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab
    | .entry => "subst_const_all" | .comp => "subst_const_all__comp" | .miss => "subst_const_all__miss"
    | .lett .. => "subst_const_all__let" | .prj .. => "subst_const_all__proj" | .put .. => "subst_const_all__put"
  pre
    | .entry => fun s => s = t ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (scaB T N).args x s ∧ (scaB T N).acc x s
    | .comp => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ EntryOK T N x t ∧
        IsComp x.x.st x.a.e
    | .miss => fun s => Frame T N x t s
    | .lett ty v b => fun s => Frame T N x t s ∧ x.x.st.viewE? x.a.e = some (.letE ty v b)
    | .prj sn i y => fun s => Frame T N x t s ∧ x.x.st.viewE? x.a.e = some (.proj sn i y)
    | .put x' e' => fun s => Frame T N x t s ∧ s.regs.rax.toBitVec.toNat = e' ∧ e' < 2 ^ 32 ∧
        MakeStep x.x x' ∧ QRep x' ∧ T.acc x'.S x'.tv ∧ x'.gen = x.x.gen ∧
        MemoOK (ScaP x.a.n x.a.r x'.st) kSall x'.gen x'.ws ∧
        scaM x.a.n x.a.r x.x.st x.a.e = some (e', x'.st)
  mem
    | .entry | .comp => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((scaB T N).pre x t.noMem ∗ R))
    | .miss => fun _ => SepProp.Satisfies (Mem7 x R ra t (FrM t) x.x)
    | .lett ty v _ => fun _ => SepProp.Satisfies (Mem7 x R ra t (FrW t (pack ty v)) x.x)
    | .prj sn _ y => fun _ => SepProp.Satisfies (Mem7 x R ra t (FrW t (pack sn y)) x.x)
    | .put x' _ => fun _ => SepProp.Satisfies (Mem7 x R ra t (FrM t) x')
  meas
    | .entry => fun _ => 4 | .comp => fun _ => 3 | .miss => fun _ => 2 | .lett .. => fun _ => 1
    | .prj .. => fun _ => 1 | .put .. => fun _ => 0

/-! ## Shared facts -/

/-- `sat_open1`: the post of a call opened. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- `sat_open1` under a WP judgement. -/
theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

omit [XHost] in
theorem MakeStep.refl {T : Tables} (x : QX T) : MakeStep x x :=
  ⟨rfl, rfl, ⟨Store.Ext.refl _, Grow.refl _, (fun _ _ h1 h2 => by rw [h1] at h2; cases h2), rfl, rfl, rfl,
    ConLecheX86.Prove.View.StoreStepR.refl _⟩, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, id⟩

omit [XHost] in
/-- `Grow` composes. -/
theorem grow_tr {a b c : StoreImg} (h1 : Grow a b) (h2 : Grow b c) : Grow a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
  exact ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

omit [XHost] in
theorem cacheWordsQ_lt (v : Node) : ∀ w ∈ cacheWordsQ v, w < v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    simp [cacheWordsQ, Node.words] <;> (try split) <;> omega

omit [XHost] in
/-- **Two store steps compose** (the middle image stands for the middle store). -/
theorem MakeStep.trans {T : Tables} {x x1 x2 : QX T} (h1 : MakeStep x x1) (h2 : MakeStep x1 x2)
    (hq1 : QRep x1) : MakeStep x x2 := by
  obtain ⟨a1, b1, ⟨e1, g1, z1, d1, n1, s1, r1⟩, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := h1
  obtain ⟨a2, b2, ⟨e2, g2, z2, d2, n2, s2, r2⟩, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := h2
  refine ⟨a2.trans a1, b2.trans b1, ⟨Store.Ext.trans e1 e2, grow_tr g1 g2, ?_, d2.trans d1, n2.trans n1,
    s2.trans s1, ConLecheX86.Prove.View.StoreStepR.trans e1 d1 n1 s1 r1 r2⟩, f1.trans c1,
    f2.trans c2, f3.trans c3, f4.trans c4, Nat.le_trans f5 c5, f6.trans c6, f7.trans c7, f8.trans c8,
    fun h => f9 (c9 h)⟩
  intro h ent hn2 hn0 w hw
  cases hn1 : x1.st.nodes[h]? with
  | none => exact z2 h ent hn2 hn1 w hw
  | some ent1 =>
    have he : ent1 = ent := by
      have := e2.nodes h ent1 hn1; rw [hn2] at this; exact (Option.some.inj this).symm
    subst he
    have hsp := hq1.img.wf.span h ent1 hn1
    have hlt := cacheWordsQ_lt ent1.node w hw
    have htop := hq1.img.top
    have hsp2 := hsp.2
    have hlt2 : h + w < x1.img.top := by rw [htop]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt h) hsp2
    exact (g2.old (h + w) hlt2).trans (z1 h ent1 hn1 hn0 w hw)

end ConLecheX86.Prove.F9.PinsC.SCA
