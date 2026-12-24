import X86WP.Loop.Tactic
import ConLecheX86.Hand.F2.Prove.Kept.LpMark.C
import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Model
import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Code
import ConLecheX86.F2.Prove.F9.LpOut
import ConLecheX86.F2.Prove.F9.LpShape
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Lp (LpKind LpSpec PsOK names lpKind kidsW)
open ConLecheX86.F2.Prove.F9.Lp (LArgs LpCells)

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

/-- The ghost of the walk: the nodes met, the nodes that wait on the stack, the table's words, the stack pointer. -/
structure G where
  V : List Handle
  W : List Handle
  aws : List (BitVec 64)
  p : BitVec 64

/-- The table's slot of a handle. -/
def slot (c : Nat) : Nat := kslot lpKind (c % kSlots)

inductive Cut
  | entry
  | node (g : G) (c : Handle)
  | same (g : G) (c : Handle)
  | new (g : G) (c : Handle)
  | t (g : G) (c : Handle) (v : Node)
  | two (g : G) (c k1 k2 : Handle)
  | hi (g : G) (c k : Handle)
  | lo (g : G) (c k : Handle)
  | max (g : G) (c k1 k2 : Handle)
  | let (g : G) (c k1 k2 k3 : Handle)
  | both (g : G) (k1 k2 : Handle)
  | second (g : G) (k1 k2 : Handle)
  | only (g : G) (k : Handle)
  | one (g : G) (k : Handle)
  | pop (g : G)
  | param (g : G) (c n : Handle)
  | scan (g : G) (c n : Handle) (i : Nat)
  | list (g : G) (c : Handle) (ls : List Handle)
  | item (g : G) (c : Handle) (ls : List Handle) (i : Nat)
  | no (g : G)
  | out

/-- The table keeps what the post asks, and each stamp of the walk's number is a node of `V`. -/
def TabOK (x : LArgs) (V : List Handle) (aws : List (BitVec 64)) : Prop :=
  AreaOK x aws ∧ ∀ i, i < kSlots → wGen aws (kslot lpKind i) = x.gen → (wRes aws (kslot lpKind i)).toNat ∈ V

/-- The nodes that wait stand below the term. -/
def Low (x : LArgs) (W : List Handle) : Prop := ∀ k ∈ W, k < x.h

/-- A handle in the unit `o` behind a node. -/
def Fld (x : LArgs) (c o k : Nat) : Prop := c + o < x.us.length ∧ x.us.getD (c + o) 0#32 = BitVec.ofNat 32 k ∧ k < 2 ^ 32

/-- The memory: the return cell, the arena, the list, the limit, the number, the table, the free stack, the nodes that wait, the term, the frame. -/
def WMem (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ (ConLecheX86.Prove.F9.pointsToWords32RO x.ps x.pv ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ (((x.S + 532#64) ↦₃₂ x.gen) ∗ ((x.A ↦₆₄* g.aws) ∗
    (memRegion x.lo (g.p.toNat - x.lo.toNat) ∗ ((g.p ↦₆₄* (g.W.map (BitVec.ofNat 64))) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ R))))))))

variable [XHost]

/-- What the walk keeps from its entry `t`. -/
structure Stat (ans : Handle → Option Bool) (x : LArgs) (t : MachineData) : Prop where
  args : MkArgs ans x t
  acc : (lpMarkC ans).acc x t
  lim : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The registers inside the walk. -/
structure RegK (x : LArgs) (t s : MachineData) (g : G) : Prop where
  rsp : s.regs.rsp.toBitVec = g.p
  top : g.p.toNat + 8 * g.W.length + 8 = t.regs.rsp.toBitVec.toNat
  low : x.lo.toNat ≤ g.p.toNat
  rdx : s.regs.rdx = t.regs.rsp
  rsi : s.regs.rsi = t.regs.rdi
  r8 : s.regs.r8.toBitVec = BitVec.setWidth 64 x.gen
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false

/-- What every cut inside the walk says; `V` is what the table's stamps are held against. -/
structure Com (ans : Handle → Option Bool) (x : LArgs) (t s : MachineData) (g : G) (V : List Handle) : Prop where
  st : Stat ans x t
  rk : RegK x t s g
  tab : TabOK x V g.aws
  low : Low x g.W

/-- The law at the ghost of the call. -/
abbrev WInv (x : LArgs) (V W : List Handle) : Prop := Inv x.st (names x.pv) x.h V W

/-- The turns that are left, by the count and the words that wait. -/
def turns (g : G) (s : MachineData) : Nat := 16 * s.regs.r10.toBitVec.toNat + 4 * g.W.length

def cuts (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "lp_mark" | .node .. => "lp_mark__node" | .same .. => "lp_mark__same" | .new .. => "lp_mark__new" | .t .. => "lp_mark__t" | .two .. => "lp_mark__two" | .hi .. => "lp_mark__hi"
    | .lo .. => "lp_mark__lo" | .max .. => "lp_mark__max" | .let .. => "lp_mark__let" | .both .. => "lp_mark__both" | .second .. => "lp_mark__second" | .only .. => "lp_mark__only"
    | .one .. => "lp_mark__one" | .pop .. => "lp_mark__pop" | .param .. => "lp_mark__param" | .scan .. => "lp_mark__scan" | .list .. => "lp_mark__list" | .item .. => "lp_mark__item"
    | .no .. => "lp_mark__no" | .out => "lp_mark__no"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ MkArgs ans x t ∧ (lpMarkC ans).acc x t
    | .node g c => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (c :: g.W)
    | .same g c => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (c :: g.W) ∧ s.regs.rcx.toBitVec.toNat = 2 * (c % kSlots) ∧ wGen g.aws (slot c) = x.gen
    | .new g c => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (c :: g.W) ∧ s.regs.rcx.toBitVec.toNat = 2 * (c % kSlots)
    | .t g c v => fun s => Com ans x t s g (c :: g.V) ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (c :: g.W) ∧ x.st.node? c = some v ∧ LpKind v
    | .two g c k1 k2 => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (k1 :: k2 :: g.W) ∧ (Fld x c 1 k1 ∧ Fld x c 2 k2) ∧ k2 < x.h
    | .hi g c k => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (k :: g.W) ∧ Fld x c 3 k
    | .lo g c k => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (k :: g.W) ∧ Fld x c 2 k
    | .max g c k1 k2 => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (k1 :: k2 :: g.W) ∧ (Fld x c 2 k1 ∧ Fld x c 3 k2) ∧ k2 < x.h
    | .let g c k1 k2 k3 => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (k1 :: k2 :: k3 :: g.W) ∧ (Fld x c 2 k1 ∧ Fld x c 3 k2 ∧ Fld x c 6 k3) ∧ k2 < x.h ∧ k3 < x.h
    | .both g k1 k2 => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = k1 ∧ s.regs.rcx.toBitVec.toNat = k2 ∧ WInv x g.V (k1 :: k2 :: g.W) ∧ k2 < x.h
    | .second g k1 k2 => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = k1 ∧ s.regs.rcx.toBitVec.toNat = k2 ∧ WInv x g.V (k1 :: k2 :: g.W) ∧ k2 < x.h
    | .only g k => fun s => Com ans x t s g g.V ∧ s.regs.rcx.toBitVec.toNat = k ∧ WInv x g.V (k :: g.W)
    | .one g k => fun s => Com ans x t s g g.V ∧ s.regs.rdi.toBitVec.toNat = k ∧ WInv x g.V (k :: g.W)
    | .pop g => fun s => Com ans x t s g g.V ∧ WInv x g.V g.W
    | .param g c n => fun s => Com ans x t s g (c :: g.V) ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (c :: g.W) ∧ x.st.node? c = some (.l (.param n)) ∧ Fld x c 2 n
    | .scan g c n i => fun s => Com ans x t s g (c :: g.V) ∧ WInv x g.V (c :: g.W) ∧ x.st.node? c = some (.l (.param n)) ∧ s.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 n) ∧ n < 2 ^ 32 ∧
        s.regs.rcx.toBitVec.toNat = i ∧ i < x.pv.length
    | .list g c ls => fun s => Com ans x t s g (c :: g.V) ∧ s.regs.rdi.toBitVec.toNat = c ∧ WInv x g.V (c :: g.W) ∧ x.st.node? c = some (.ls ls)
    | .item g c ls i => fun s => Com ans x t s g (c :: g.V) ∧ WInv x g.V (c :: g.W) ∧ x.st.node? c = some (.ls ls) ∧ s.regs.rcx.toBitVec.toNat = i ∧ i ≤ ls.length ∧
        s.regs.r9.toBitVec = x.B + BitVec.ofNat 64 (4 * (c + 4)) ∧ ∀ j (hj : j < ls.length), i ≤ j → x.st.hasLP ls[j] = true → ls[j] ∈ g.W
    | .no g => fun s => Com ans x t s g g.V
    | .out => fun s => s.regs.rdx = t.regs.rsp ∧ (s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15) ∧ s.df = false ∧
        AreaOK x x.aws ∧ RdOK t.regs.rsp.toBitVec 8
  mem
    | .entry | .out => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (LpCells x x.aws t.regs.rsp.toBitVec ∗ R))
    | .node g _ | .same g _ | .new g _ | .t g _ _ | .two g _ _ _ | .hi g _ _ | .lo g _ _ | .max g _ _ _ | .let g _ _ _ _ | .both g _ _ | .second g _ _ | .only g _ | .one g _ | .pop g | .param g _ _ | .scan g _ _ _
    | .list g _ _ | .item g _ _ _ | .no g => fun _ => Satisfies (WMem x R ra t g)
  meas
    | .entry => fun s => 16 * s.regs.r10.toBitVec.toNat + 5
    | .node g _ => fun s => turns g s + 4 | .same g _ => fun s => turns g s + 3 | .new g _ => fun s => turns g s + 2 | .t g _ _ => fun s => turns g s + 17 | .two g _ _ _ => fun s => turns g s + 11
    | .hi g _ _ => fun s => turns g s + 6 | .lo g _ _ => fun s => turns g s + 6 | .max g _ _ _ => fun s => turns g s + 11 | .let g _ _ _ _ => fun s => turns g s + 16 | .both g _ _ => fun s => turns g s + 10
    | .second g _ _ => fun s => turns g s + 9 | .only g _ => fun s => turns g s + 5 | .one g _ => fun s => turns g s + 5 | .pop g => fun s => turns g s + 1 | .param g _ _ => fun s => turns g s + 7
    | .scan g _ _ i => fun s => turns g s + 8 * i + 2 | .list g _ _ => fun s => turns g s + 7 | .item g _ _ i => fun s => turns g s + 8 * i + 2 | .no .. => fun _ => 0 | .out => fun _ => 0

/-! ## The ways out -/

/-- A give-up. -/
theorem m_end {ans : Handle → Option Bool} {x : LArgs} {R : SepProp} {ra : Int64} {t s : MachineData} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false)
    (hm : s.dmem ⊨ anyHeap ∗ R) : (lpMarkC ans).Outcome 0 x R ra t ⟨s, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨⟨GiveUp.exhausted, h14, h15, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, rfl⟩, hm⟩

/-- A return. -/
theorem m_ret {ans : Handle → Option Bool} {x : LArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {aws : List (BitVec 64)} (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : s.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t s) (ha : AreaOK x aws) (hr : MkAns ans x.h s.regs)
    (hm : s.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (LpCells x aws t.regs.rsp.toBitVec ∗ R)) : (lpMarkC ans).Outcome 0 x R ra t ⟨s, ra⟩ := by
  refine .inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, Kept.intro, hr⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec) (sepConj_mono_left ?_)) hm
  exact fun h hp => ⟨aws, (pure_intro ha) h hp⟩

omit [XHost] in
/-- Words are bytes. -/
theorem words_region : ∀ (ws : List (BitVec 64)) (p : BitVec 64), 8 * ws.length ≤ 2 ^ 64 → (p ↦₆₄* ws) ⊢ memRegion p (8 * ws.length)
  | [], p, _ => by
    show emp ⊢ memRegion p 0
    rw [memRegion_zero]; exact entails_refl _
  | w :: ws, p, h => by
    rw [List.length_cons] at h
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega, memRegion_split p 8 (8 * ws.length) (by omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (words_region ws _ (by omega))

omit [XHost] in
/-- The stack given back. -/
theorem wmem_back {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {g : G} (ht : g.p.toNat + 8 * g.W.length + 8 = t.regs.rsp.toBitVec.toNat) (hl : x.lo.toNat ≤ g.p.toNat) :
    WMem x R ra t g ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (LpCells x g.aws t.regs.rsp.toBitVec ∗ R) := by
  unfold WMem LpCells
  generalize hr : t.regs.rsp.toBitVec = r at *
  have hrt := r.isLt
  have hlen : (g.W.map (BitVec.ofNat 64)).length = g.W.length := List.length_map _
  have e1 : memRegion x.lo (r.toNat - x.lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion x.lo ((r.toNat - 8) - x.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega)]
  have e2 : memRegion x.lo ((r.toNat - 8) - x.lo.toNat) = memRegion x.lo (g.p.toNat - x.lo.toNat) ∗ memRegion g.p (8 * g.W.length) := by
    rw [show (r.toNat - 8) - x.lo.toNat = (g.p.toNat - x.lo.toNat) + 8 * g.W.length by omega, memRegion_split _ _ _ (by omega)]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := g.p.isLt; omega
  rw [e1, e2]
  have h1 := words_region (g.W.map (BitVec.ofNat 64)) g.p (by omega)
  rw [hlen] at h1
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono h1 (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))) ?_
  exact Entails.of_eq (by ac_rfl)

omit [XHost] in
/-- The room for one word more. -/
theorem free_split {lo p : BitVec 64} (h : lo.toNat + 8 ≤ p.toNat) :
    memRegion lo (p.toNat - lo.toNat) = memRegion (p - 8#64) 8 ∗ memRegion lo ((p - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e8 : (p - 8#64).toNat = p.toNat - 8 := by
    have := p.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e8]

/-- The stack's words may be read and written. -/
theorem Stat.wr {ans : Handle → Option Bool} {x : LArgs} {t : MachineData} (h : Stat ans x t) {q : BitVec 64} (h1 : x.lo.toNat ≤ q.toNat) (h2 : q.toNat ≤ t.regs.rsp.toBitVec.toNat) : WrOK q 8 := by
  obtain ⟨_, _, hw⟩ := h.acc.2.2.2.2.2
  refine hw.within ?_
  have := q.isLt; have := x.lo.isLt
  rw [BitVec.toNat_sub]; omega

/-- **The way to `no`**, from any cut. -/
theorem Com.no {ans : Handle → Option Bool} {x : LArgs} {t s s' : MachineData} {g : G} {V : List Handle} (h : Com ans x t s g V)
    (hs : s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdx = s.regs.rdx ∧ s'.regs.rsi = s.regs.rsi ∧ s'.regs.r8 = s.regs.r8 ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧ s'.regs.r12 = s.regs.r12 ∧
      s'.regs.r13 = s.regs.r13 ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧ s'.df = s.df) : Com ans x t s' { g with V := V } V := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hs
  obtain ⟨b1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩, b3, b4⟩ := h
  exact ⟨b1, ⟨by rw [a1]; exact c1, c2, c3, a2.trans c4, a3.trans c5, by rw [a4]; exact c6, a5.trans c7, a6.trans c8, a7.trans c9, a8.trans c10, a9.trans c11, a10.trans c12, a11.trans c13⟩, b3, b4⟩

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
