import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.FrameMatesFacts
import ConLecheX86.Prove.F11.Nest.Code.IbNestGroup
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.Env.Halves
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.FrameMates

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.Proof.FrameMates
open_if_ns ConLecheX86.Prove.F11.Nest.Proof.FrameMates
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Proof

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK ListAt KindAt u32At listWords)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC)

/-! ## The model -/

section Link
variable [XHost]

structure ELink (V : ConLecheX86.F2.Prove.F7.KView) where
  img : V.Env → EnvImg
  cells : ∀ S B (e : V.Env), V.envCells S B e = EnvCells S (img e)
  ok : ∀ fe st im (e : V.Env), V.envOK fe st im e → EnvRep st fe im (img e)
  acc : ∀ S B (e : V.Env), V.envAcc S B e → EnvAcc (img e)

def ELink.withEnv (W : ConLecheX86.F2.Prove.F7.KView) : ELink (ConLecheX86.F2.Prove.F7.KView.withEnv W) :=
  ⟨id, fun _ _ _ => rfl, fun _ _ _ _ h => h.1, fun _ _ _ h => h⟩

/-- The link of a view equal to `KView.withEnv W`. -/
def ELink.ofEq {V W : ConLecheX86.F2.Prove.F7.KView} (h : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) : ELink V := h ▸ ELink.withEnv W

end Link

section Call
variable [XHost] (T : TierI) (L : ELink T.V)

/-- **`env_find` called from an F11 function**. -/
theorem wpS_callEnvFindI {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : envFindC.Meets 0 f)
    (y : IArgs T β) (x : KImg T.V) (σ : RState) (φ : Nat) (rt : BitVec 64) (xc : SepProp) (nm : Handle)
    (hmem : P ⊢ IAt T y x φ rt xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = nm) (hnm : ∃ v, σ.store.node? nm = some (.n v))
    (hrep : KRep T.V y.fe x σ) (hφ : φ < 2 ^ 64)
    (hacc : KAcc T.V y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (φ' : Nat), φ' ≤ φ → FindAns y.fe σ.store (L.img x.env) nm (afterCall s s') →
      (afterCall s s').regs.rdi = s.regs.rdi → (afterCall s s').regs.r9 = s.regs.r9 →
      (afterCall s s').regs.r10 = s.regs.r10 → (afterCall s s').regs.r11 = s.regs.r11 →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x φ' rt xc s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := rsp_sub8_toNat s.regs.rsp.toBitVec (by lia)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let fa : F2.Prove.Env.FindArgs :=
    { st := σ.store, V := y.fe, img := x.img, e := L.img x.env, n := nm, f := φ }
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = y.S := by rw [callEntry_r14]; exact h14
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e14' : (callEntry s 0).regs.r14.toBitVec = y.S := e14
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := fa)
    (F := T.V.T.cells y.S x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗
      T.V.keptCells y.S y.B x.kept ∗ LimitCell y.S y.lim ∗
      TowerCell y.S false ∗ IbRoom y.S y.rb rt y.rl ∗ xc ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (envFindC.pre fa (callEntry s 0).noMem ∗ _)
    simp only [envFindC, e14, e15, e14', e15', fa, IAt, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.Env.FuelCell]
    rw [hsplit, L.cells]
    xent
  ·
    refine ⟨⟨hrep.1, L.ok _ _ _ _ hrep.2.2.1, hnm, ?_⟩, hφ⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = nm
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [envFindC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hφ', hh1⟩ := hh1
    obtain ⟨hans, hdi, h9, h10, h11⟩ := hres
    have hdi' : (afterCall s s').regs.rdi = s.regs.rdi := by
      rw [show (afterCall s s').regs.rdi = (afterCall s s').noMem.regs.rdi from rfl, hdi]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    have h9' : (afterCall s s').regs.r9 = s.regs.r9 := by
      rw [show (afterCall s s').regs.r9 = (afterCall s s').noMem.regs.r9 from rfl, h9]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    have h10' : (afterCall s s').regs.r10 = s.regs.r10 := by
      rw [show (afterCall s s').regs.r10 = (afterCall s s').noMem.regs.r10 from rfl, h10]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    have h11' : (afterCall s s').regs.r11 = s.regs.r11 := by
      rw [show (afterCall s s').regs.r11 = (afterCall s s').noMem.regs.r11 from rfl, h11]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    refine hret s' φ' hφ' hans hdi' h9' h10' h11' mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [fa, e14, e15, e14', e15', IAt, ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.Env.FuelCell, Reg64s.get64]
    rw [hsplit, L.cells]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
      (any_absorb (any_absorb hm'))))))))
  ·
    refine ⟨?_, ?_⟩
    · rw [e14, e15]; exact hacc.1
    · exact L.acc _ _ _ hacc.2.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

end Call

/-- **A found record, either area**: the CREC at `rax` is word `o` of an area `base ↦₆₄* ws` of ENV's cells, its
list base `rdx` is `base`. -/
theorem crec_gen [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hc : CRecAt e c rax rdx) (hR : EnvRep st V img e) (hA : EnvAcc e) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Oth : SepProp),
      rax.toNat = base.toNat + 8 * o ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ 0 < base.toNat ∧ WrOK base (8 * ws.length) ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Oth := by
  obtain ⟨o, ⟨hax, hdx, hcr⟩ | ⟨hax, hdx, hcr⟩⟩ := hc
  · have hg := hR.eb_geom
    have hl := hR.et_le
    have h6 := hcr.1
    refine ⟨e.eb, e.ews, e.et, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_, hdx, hcr, hl, hg.2, hg.1, hA.1, ?_⟩
    · rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · simp only [EnvCells]; ac_rfl
  · have hg := hR.rb_geom
    have hl := hR.rt_le
    have h6 := hcr.1
    refine ⟨e.rb, e.rws, e.rt, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_, hdx, hcr, hl, (Nat.le_of_lt hg.2), hg.1, hA.2.2.2, ?_⟩
    · rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · simp only [EnvCells]; ac_rfl

/-! ## The block's names as u32 cells of the environment's words -/

open ConLecheX86.Prove.Env.Halves (halves length_halves words_halves)

section Helpers
variable [XHost]

end Helpers

/-! ## The cuts -/

section Cuts
variable [XHost] (T : TierI)

open ConLecheX86.Prove.F11.Nest.Code.IbNestGroup

/-- The block of the call's ghost. -/
abbrev blk (a : IArgs T NC) : List Handle := ConLecheX86.Prove.F11.Nest.Proof.FrameMates.blkOf a.fe a.σ.store a.a.C

/-- The facts every cut after the call of `env_find` holds. -/
def Com (nd : Nat) (a : IArgs T NC) (t s : MachineData) (φ : Nat) (cells : List (BitVec 32)) (Oth : SepProp) :
    Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
    ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x = X86WP.Heap.pointsToWords32 s.regs.rbx.toBitVec cells ∗ Oth ∧
    cells.map BitVec.toNat = blk T a ∧ RdOK s.regs.rbx.toBitVec (4 * cells.length) ∧
    s.regs.rbp.toBitVec.toNat = cells.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (frameMatesC T nd).args a s0 ∧ (frameMatesC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ φ ≤ a.φ ∧ a.a.C < 2 ^ 32 ∧ cells.length < 2 ^ 32

/-- The room's top after the function's own allocation. -/
abbrev top8 (a : IArgs T NC) : BitVec 64 := a.rt + BitVec.ofNat 64 (round8 (4 * (blk T a).length))

/-- The facts of the outer loop head after `g.i` names. -/
def LoopRegs (nd : Nat) (a : IArgs T NC) (t s : MachineData) (g : ConLecheX86.Prove.F11.Nest.Proof.FrameMates.GL) : Prop :=
  Com T nd a t s g.φ g.cells g.Oth ∧ s.regs.r12.toBitVec = a.rt ∧ s.regs.r13.toBitVec.toNat = g.out.length ∧
    g.i ≤ g.cells.length ∧ nestFrameMates.go a.a.C ((blk T a).take g.i) [] = g.out ∧ g.out.length ≤ g.i ∧
    (∀ h ∈ g.out, h < 2 ^ 32) ∧ a.rt.toNat + round8 (4 * (blk T a).length) ≤ a.rl.toNat ∧
    IbRoomOK a.rb (top8 T a) a.rl ∧ WrOK a.rt (round8 (4 * (blk T a).length))

/-- The memory of the loop heads. -/
def loopMem (a : IArgs T NC) (R : SepProp) (ra : Int64) (t s : MachineData) (g : ConLecheX86.Prove.F11.Nest.Proof.FrameMates.GL) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 a.a.C) ∗
    X86WP.Heap.pointsToWords32 s.regs.rbx.toBitVec g.cells ∗ g.Oth ∗ KnotWords a.S a.lim g.φ false ∗
    IbRoom a.S a.rb (top8 T a) a.rl ∗
    X86WP.Heap.pointsToWords32 s.regs.r12.toBitVec (g.out.map (BitVec.ofNat 32)) ∗
    memRegion (s.regs.r12.toBitVec + BitVec.ofNat 64 (4 * g.out.length))
      (round8 (4 * (blk T a).length) - 4 * g.out.length) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def allocMem (a : IArgs T NC) (R : SepProp) (ra : Int64) (t s : MachineData) (g : ConLecheX86.Prove.F11.Nest.Proof.FrameMates.GA) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 a.a.C) ∗
    X86WP.Heap.pointsToWords32 s.regs.rbx.toBitVec g.cells ∗ g.Oth ∗ KnotWords a.S a.lim g.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (nd : Nat) (a : IArgs T NC) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.F11.Nest.Proof.FrameMates.Cut where
  lab | .entry => "ib_nest_frame_mates" | .alloc _ => "ib_nest_frame_mates__alloc"
      | .loop _ => "ib_nest_frame_mates__loop" | .seen .. => "ib_nest_frame_mates__seen"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (frameMatesC T nd).args a s ∧ (frameMatesC T nd).acc a s
    | .alloc g => fun s => Com T nd a t s g.φ g.cells g.Oth
    | .loop g => fun s => LoopRegs T nd a t s g ∧ s.regs.rcx.toBitVec.toNat = g.i
    | .seen g j => fun s => LoopRegs T nd a t s g ∧ s.regs.rcx.toBitVec.toNat = g.i ∧
        ∃ hi : g.i < g.cells.length, s.regs.rax.toBitVec = BitVec.setWidth 64 g.cells[g.i] ∧
          g.cells[g.i].toNat ≠ a.a.C ∧ s.regs.rdx.toBitVec.toNat = j ∧ j ≤ g.out.length ∧
          ∀ q (hq : q < g.out.length), q < j → g.out[q] ≠ g.cells[g.i].toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((frameMatesC T nd).pre a t.noMem ∗ R))
    | .alloc g => fun s => SepProp.Satisfies (allocMem T a R ra t s g)
    | .loop g => fun s => SepProp.Satisfies (loopMem T a R ra t s g)
    | .seen g _ => fun s => SepProp.Satisfies (loopMem T a R ra t s g)
  meas
    | .entry => fun _ => ((blk T a).length + 2) * ((blk T a).length + 3)
    | .alloc _ => fun _ => ((blk T a).length + 2) * ((blk T a).length + 2)
    | .loop g => fun _ => ((blk T a).length + 2) * ((blk T a).length - g.i) + 1
    | .seen g j => fun _ => ((blk T a).length + 2) * ((blk T a).length - g.i - 1) + (g.out.length - j) + 2

theorem com_intro {nd : Nat} {a : IArgs T NC} {t s s3 : MachineData} {φ : Nat} {cells : List (BitVec 32)}
    {Oth : SepProp} (hsp3 : s3.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64) (hsp : s.regs.rsp = t.regs.rsp)
    (hK : ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x = X86WP.Heap.pointsToWords32 s3.regs.rbx.toBitVec cells ∗ Oth)
    (hc : cells.map BitVec.toNat = blk T a) (hrd : RdOK s3.regs.rbx.toBitVec (4 * cells.length))
    (hbp : s3.regs.rbp.toBitVec.toNat = cells.length) (h14 : s3.regs.r14 = t.regs.r14)
    (h15 : s3.regs.r15 = t.regs.r15) (hdf : s3.df = false) (hk : Kept t s3) (hS : t.regs.r14.toBitVec = a.S)
    (hB : t.regs.r15.toBitVec = a.B)
    (hs0 : ∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (frameMatesC T nd).args a s0 ∧ (frameMatesC T nd).acc a s0)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hφ : φ ≤ a.φ) (hC : a.a.C < 2 ^ 32)
    (hlen : cells.length < 2 ^ 32) :
    Com T nd a t s3 φ cells Oth :=
  ⟨by rw [hsp3, ← hsp]; exact (BitVec.sub_add_cancel _ _).symm, hK, hc, hrd, hbp, h14, h15, hdf, hk, hS, hB, hs0,
    hal, hφ, hC, hlen⟩

theorem alloc_ent {a : IArgs T NC} {R : SepProp} {ra : Int64} {t s3 : MachineData} {r vC vbx vbp v12 v13 : BitVec 64}
    {φ : Nat} {cells : List (BitVec 32)} {Oth : SepProp}
    (hsp3 : s3.regs.rsp.toBitVec = r - 40#64) (hr : 40 ≤ r.toNat)
    (hK : ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x = X86WP.Heap.pointsToWords32 s3.regs.rbx.toBitVec cells ∗ Oth)
    (hC : vC = BitVec.ofNat 64 a.a.C) (hbx : vbx = t.regs.rbx.toBitVec) (hbp : vbp = t.regs.rbp.toBitVec)
    (h12 : v12 = t.regs.r12.toBitVec) (h13 : v13 = t.regs.r13.toBitVec) :
    ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      memRegion a.lo ((r - 40#64).toNat - a.lo.toNat) ∗ ((r - 40#64) ↦₆₄ vC) ∗ ((r - 32#64) ↦₆₄ v13) ∗
        ((r - 24#64) ↦₆₄ v12) ∗ ((r - 16#64) ↦₆₄ vbp) ∗ ((r - 8#64) ↦₆₄ vbx) ∗ (r ↦₆₄ ra.toBitVec) ∗ R ⊢
      allocMem T a R ra t s3 ⟨φ, cells, Oth⟩ := by
  subst hC hbx hbp h12 h13
  unfold allocMem
  dsimp only
  rw [hsp3, ← sepConj_assoc (X86WP.Heap.pointsToWords32 _ _) Oth, ← hK]
  have e1 : r - 40#64 + 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 40#64 + 32#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 40#64 + 24#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + 16#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 40#64 + 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]
  xent

end Cuts

end ConLecheX86.F2.Prove.F11.Nest.Proof.FrameMates
