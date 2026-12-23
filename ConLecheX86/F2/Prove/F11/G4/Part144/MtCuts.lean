import ConLecheX86.F2.Prove.F11.G4.Part144.MtModel
import ConLecheX86.Prove.F11.G4.Part144.MtFrame
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.Prove.F11.G4.P6RO
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F7.OffCycle
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part144.MtCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.Part144.Mt

/-- The code is the one the tree reads from the pinned text: the name is written out so that
the stepping tactics see the blocks (they unfold the code's definition one step). -/
scoped notation "mtCodeF2" => F2.Prove.F11.G4.P6.MinorTy.code

theorem code_eq_text : mtCodeF2 = ConLecheX86.Text.F2.fn.ib_class_minor_ty :=
  F2.Prove.F11.G4.P6.MinorTy.code_eq_text

variable [XHost] (T : TierI)

/-! ## The ghost of a cut -/

/-- The ghost of a cut inside the function: the first four steps' results, the field loop's place (`i` fields
done, `l` recursive ones with their hypotheses `ihs`), and the reduction state (model state, image, fuel word,
room top). -/
structure GH extends ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4 where
  i : Nat
  l : Nat
  ihs : List Handle
  /-- The model state the field loop starts from: the three opening steps have run (`Opened`). -/
  σ0 : RState
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

/-- The ghost of the `cp1` / `cp2` cuts: the conclusion's results beside the field loop's. -/
structure GC extends GH T where
  allA : BitVec 64
  concl : Handle
  bs : List Handle

inductive Cut (T : TierI)
  | entry
  | loop (g : GH T)
  | concl (g : GH T)
  | cp1 (g : GC T) (j : Nat)
  | cp2 (g : GC T) (j : Nat)
  | ret (g : GH T) (v : Option Handle)

/-- **The three opening steps have run**: the model's `targetMajorAt`, `openPisAtFvarsF` and
`targetPiDomsWith` (steps 1-3 of `minorTy_eq`), from the call's state `a.σ` to the field loop's first state
`σ0`, with the results the ghost carries. The entry region proves it out of its three calls; the conclusion's
region is what turns it, with `IDone.last` and the conclusion's own runs, into `CDone`. The field loop's
invariant `IDone` starts at `σ0`, NOT at `a.σ`: `openPisAtFvarsF` makes free variables and instantiates, so the store moves between them. -/
def Opened (a : IArgs T MtA) (p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4) (σ0 : RState) : Prop :=
  haveI := T.I
  ∃ σ1 σ2 : RState,
    (targetMajorAtF2 a.a.g.cls a.a.c : AM RState _).run a.σ = .ok (p.ci, σ1) ∧
    (openPisAtFvarsFF2 a.a.x.nF a.a.x.tyD a.a.d : AM RState _).run σ1 = .ok (some (p.fvs, p.res), σ2) ∧
    (targetPiDomsWithF2 p.fvs a.a.x.tyN : AM RState _).run σ2 = .ok (some p.ws, σ0)

/-- The room's top after `ib_tmaj_at`: unchanged in range, 64 bytes higher out of range. -/
def tmTop (a : IArgs T MtA) : BitVec 64 :=
  if a.a.c < a.a.g.cls.length then a.rt else a.rt + 64#64

def TmHeld (a : IArgs T MtA) (p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4) : SepProp :=
  if a.a.c < a.a.g.cls.length then emp
  else (p.ciA ↦₆₄* P1.tmDefaultWords p.ci.ind p.ci.lvls)

/-- Where the target major is, and what its words say. -/
def TmAt (a : IArgs T MtA) (p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4) : Prop :=
  if a.a.c < a.a.g.cls.length then p.ciA = gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c)
  else p.ciA = a.rt ∧ a.rt.toNat + 64 ≤ p.fvsA.toNat ∧
    TmOK p.ci (P1.tmDefaultWords p.ci.ind p.ci.lvls)

/-- The addresses of the records the function keeps, in order inside the room. -/
structure Addrs (a : IArgs T MtA) (p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4) (rt : BitVec 64) : Prop where
  fvs1 : (tmTop T a).toNat ≤ p.fvsA.toNat
  fvs2 : p.fvsA.toNat + 4 * p.fvs.length ≤ p.wsA.toNat
  ws2 : p.wsA.toNat + 4 * p.ws.length ≤ p.ihsA.toNat
  ihs2 : p.ihsA.toNat + 4 * a.a.x.nF ≤ rt.toNat

/-- **Write access to a span the function made in the room**, out of the entry state's `acc`. -/
theorem room_wr {nd : Nat} {a : IArgs T MtA} {s0 : MachineData} (hacc : (mtC T nd).acc a s0)
    {p : BitVec 64} {n : Nat} (h1 : a.rt.toNat ≤ p.toNat) (h2 : p.toNat + n ≤ a.rl.toNat) : WrOK p n := by
  obtain ⟨-, hroom, -, -⟩ := hacc
  refine (hroom.2.2.2).within ?_
  have := p.isLt; have := a.rt.isLt; have := a.rl.isLt
  rw [BitVec.toNat_sub]
  omega

/-- **Read access to a span the function made in the room.** -/
theorem room_rd {nd : Nat} {a : IArgs T MtA} {s0 : MachineData} (hacc : (mtC T nd).acc a s0)
    {p : BitVec 64} {n : Nat} (h1 : a.rt.toNat ≤ p.toNat) (h2 : p.toNat + n ≤ a.rl.toNat) : RdOK p n :=
  RdOK.of_wr (room_wr T hacc h1 h2)

/-- The records of the room at a cut: the `fvs` list, the `ws` list, the ihs array with `l` cells written, the
junk between them and above. -/
def RoomRecs (a : IArgs T MtA) (p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4) (l : Nat) (ihs : List Handle) (rt : BitVec 64) : SepProp :=
  TmHeld T a p ∗
    (memRegion (tmTop T a) (p.fvsA.toNat - (tmTop T a).toNat) ∗
    (IbList p.fvsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.fvs) ∗
      (memRegion (p.fvsA + BitVec.ofNat 64 (4 * p.fvs.length))
          (p.wsA.toNat - (p.fvsA.toNat + 4 * p.fvs.length)) ∗
        (IbList p.wsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.ws) ∗
          (memRegion (p.wsA + BitVec.ofNat 64 (4 * p.ws.length))
              (p.ihsA.toNat - (p.wsA.toNat + 4 * p.ws.length)) ∗
            (IbList p.ihsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s ihs) ∗
              (memRegion (p.ihsA + BitVec.ofNat 64 (4 * l)) (4 * a.a.x.nF - 4 * l) ∗
                memRegion (p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF))
                  (rt.toNat - (p.ihsA.toNat + 4 * a.a.x.nF)))))))))

/-- The thirteen slots of the frame at a cut inside the loop: the first seven hold the steps' results, the six
above them are scratch. -/
def LoopSlots (a : IArgs T MtA) (p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4) (sp : BitVec 64) : SepProp :=
  (sp ↦₆₄ BitVec.ofNat 64 a.a.c) ∗ ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.d) ∗
    ((sp + 16#64) ↦₆₄ p.ciA) ∗ ((sp + 24#64) ↦₆₄ p.fvsA) ∗
    ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 p.res) ∗ ((sp + 40#64) ↦₆₄ p.wsA) ∗
    ((sp + 48#64) ↦₆₄ p.ihsA) ∗ cellsDown (sp + 56#64) 6

/-- The thirteen slots at the `cp1` and `cp2` cuts: the seven of the first four steps, the `all` array's
address at `[56]`, the conclusion in the low half of `[80]` (a `movl`), the other four scratch words any. -/
def ConclSlots (a : IArgs T MtA) (p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4) (allA : BitVec 64) (concl : Handle) (sp : BitVec 64) : SepProp :=
  (sp ↦₆₄ BitVec.ofNat 64 a.a.c) ∗ ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.d) ∗
    ((sp + 16#64) ↦₆₄ p.ciA) ∗ ((sp + 24#64) ↦₆₄ p.fvsA) ∗
    ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 p.res) ∗ ((sp + 40#64) ↦₆₄ p.wsA) ∗
    ((sp + 48#64) ↦₆₄ p.ihsA) ∗ ((sp + 56#64) ↦₆₄ allA) ∗ cellsDown (sp + 64#64) 2 ∗
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.slotLo (sp + 80#64) (BitVec.ofNat 32 concl) ∗ cellsDown (sp + 88#64) 2

/-- **The room's records given back**: every byte the function took from the room, as the one junk region the
`ret` cut asks for. Every region that reaches `ret` (the three `none` paths and `r_cp2`) ends with this. -/
theorem roomRecs_give {a : IArgs T MtA} {p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4} {l : Nat} {ihs : List Handle} {rt : BitVec 64}
    (h : Addrs T a p rt) (hat : TmAt T a p) (hihs : ihs.length = l) (hl : l ≤ a.a.x.nF) :
    RoomRecs T a p l ihs rt ⊢ memRegion a.rt (rt.toNat - a.rt.toNat) := by
  obtain ⟨b1, b2, b3, b4⟩ := h
  have hw := p.wsA.isLt
  have hi := p.ihsA.isLt
  have hr := rt.isLt
  have lf : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.fvs).length = p.fvs.length := List.length_map ..
  have lw : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.ws).length = p.ws.length := List.length_map ..
  have li : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s ihs).length = l := by rw [List.length_map]; exact hihs
  have ef : (p.fvsA + BitVec.ofNat 64 (4 * p.fvs.length)).toNat = p.fvsA.toNat + 4 * p.fvs.length :=
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by omega)
  have ew : (p.wsA + BitVec.ofNat 64 (4 * p.ws.length)).toNat = p.wsA.toNat + 4 * p.ws.length :=
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by omega)
  have el : (p.ihsA + BitVec.ofNat 64 (4 * l)).toNat = p.ihsA.toNat + 4 * l := ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by omega)
  have en : (p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF)).toNat = p.ihsA.toNat + 4 * a.a.x.nF :=
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by omega)
  have hlen8 : (P1.tmDefaultWords p.ci.ind p.ci.lvls).length = 8 := rfl
  have htm : TmHeld T a p ⊢ memRegion a.rt ((tmTop T a).toNat - a.rt.toNat) := by
    by_cases hc : a.a.c < a.a.g.cls.length
    · simp only [TmHeld, tmTop, if_pos hc]
      rw [show a.rt.toNat - a.rt.toNat = 0 from by omega, memRegion_zero]
      exact Entails.refl _
    · have hout : p.ciA = a.rt ∧ a.rt.toNat + 64 ≤ p.fvsA.toNat ∧
          TmOK p.ci (P1.tmDefaultWords p.ci.ind p.ci.lvls) := by
        simpa only [TmAt, if_neg hc] using hat
      have e64 : (a.rt + 64#64).toNat = a.rt.toNat + 64 :=
        ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by have := p.fvsA.isLt; omega)
      simp only [TmHeld, tmTop, if_neg hc]
      rw [hout.1, e64, show a.rt.toNat + 64 - a.rt.toNat = 8 * 8 from by omega, ← hlen8]
      exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.words64_memRegion _ _ (by rw [hlen8]; omega)
  have hrt : a.rt.toNat ≤ (tmTop T a).toNat := by
    by_cases hc : a.a.c < a.a.g.cls.length
    · simp only [tmTop, if_pos hc]
      omega
    · have hout : p.ciA = a.rt ∧ a.rt.toNat + 64 ≤ p.fvsA.toNat ∧
          TmOK p.ci (P1.tmDefaultWords p.ci.ind p.ci.lvls) := by
        simpa only [TmAt, if_neg hc] using hat
      simp only [tmTop, if_neg hc]
      rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by have := p.fvsA.isLt; omega)]
      omega
  have htop : (tmTop T a).toNat ≤ p.fvsA.toNat := b1
  have cf : IbList p.fvsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.fvs) ⊢
      memRegion p.fvsA ((p.fvsA + BitVec.ofNat 64 (4 * p.fvs.length)).toNat - p.fvsA.toNat) := by
    rw [ef, show p.fvsA.toNat + 4 * p.fvs.length - p.fvsA.toNat = 4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.fvs).length from by
      rw [lf]; omega]
    exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.ibList_memRegion _ _ (by rw [lf]; omega)
  have cw : IbList p.wsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.ws) ⊢
      memRegion p.wsA ((p.wsA + BitVec.ofNat 64 (4 * p.ws.length)).toNat - p.wsA.toNat) := by
    rw [ew, show p.wsA.toNat + 4 * p.ws.length - p.wsA.toNat = 4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.ws).length from by rw [lw]; omega]
    exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.ibList_memRegion _ _ (by rw [lw]; omega)
  have ci2 : IbList p.ihsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s ihs) ⊢
      memRegion p.ihsA ((p.ihsA + BitVec.ofNat 64 (4 * l)).toNat - p.ihsA.toNat) := by
    rw [el, show p.ihsA.toNat + 4 * l - p.ihsA.toNat = 4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s ihs).length from by rw [li]; omega]
    exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.ibList_memRegion _ _ (by rw [li]; omega)
  have cn : memRegion (p.ihsA + BitVec.ofNat 64 (4 * l)) (4 * a.a.x.nF - 4 * l) =
      memRegion (p.ihsA + BitVec.ofNat 64 (4 * l))
        ((p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF)).toNat - (p.ihsA + BitVec.ofNat 64 (4 * l)).toNat) := by
    congr 1
    omega
  unfold RoomRecs
  rw [cn, ← ef, ← ew, ← en]
  refine Entails.trans (sepConj_mono htm (sepConj_mono_right (sepConj_mono cf (sepConj_mono_right
    (sepConj_mono cw (sepConj_mono_right (sepConj_mono_left ci2))))))) ?_
  refine Entails.trans (ConLecheX86.Prove.F11.G4.Part144.MinorTy.regions_join_left hrt htop) ?_
  refine Entails.trans (ConLecheX86.Prove.F11.G4.Part144.MinorTy.regions_join_left (by omega) (by omega)) ?_
  refine Entails.trans (ConLecheX86.Prove.F11.G4.Part144.MinorTy.regions_join_left (by omega) (by omega)) ?_
  refine Entails.trans (ConLecheX86.Prove.F11.G4.Part144.MinorTy.regions_join_left (by omega) (by omega)) ?_
  refine Entails.trans (ConLecheX86.Prove.F11.G4.Part144.MinorTy.regions_join_left (by omega) (by omega)) ?_
  refine Entails.trans (ConLecheX86.Prove.F11.G4.Part144.MinorTy.regions_join_left (by omega) (by omega)) ?_
  refine Entails.trans (ConLecheX86.Prove.F11.G4.Part144.MinorTy.regions_join_left (by omega) (by omega)) ?_
  rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (by omega : a.rt.toNat ≤ (p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF)).toNat)
    (by omega : (p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF)).toNat ≤ rt.toNat)]
  exact Entails.refl _

theorem rt_le_tmTop {a : IArgs T MtA} {p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4} (hat : TmAt T a p) :
    a.rt.toNat ≤ (tmTop T a).toNat := by
  by_cases hc : a.a.c < a.a.g.cls.length
  · simp only [tmTop, if_pos hc]
    omega
  · have hout : p.ciA = a.rt ∧ a.rt.toNat + 64 ≤ p.fvsA.toNat ∧
        TmOK p.ci (P1.tmDefaultWords p.ci.ind p.ci.lvls) := by
      simpa only [TmAt, if_neg hc] using hat
    simp only [tmTop, if_neg hc]
    rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by have := p.fvsA.isLt; omega)]
    omega

/-! ## The loop head -/

/-- The registers and facts at `ib_class_minor_ty__loop` after `g.i` fields, `g.l` of them recursive. -/
def LoopRegs (nd : Nat) (a : IArgs T MtA) (t s : MachineData) (g : GH T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64 ∧
    s.regs.rbx.toBitVec = a.a.G ∧ s.regs.r12.toBitVec = a.a.X ∧
    s.regs.r13.toBitVec.toNat = g.i ∧ s.regs.rbp.toBitVec.toNat = g.l ∧
    g.i ≤ a.a.x.nF ∧ g.l = (ConLecheX86.Prove.F11.G4.Part144.Mt.recsUpto a.a.x g.i).length ∧ g.ihs.length = g.l ∧
    g.fvs.length = a.a.x.nF ∧ g.ws.length = a.a.x.nF ∧ TmAt T a g.toPre4 ∧
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.GhLive g.σ.store g.toPre4 g.ihs ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (mtC T (nd + 64)).args a s0 ∧ (mtC T (nd + 64)).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    Opened T a g.toPre4 g.σ0 ∧
    @IDone RState T.I a.a.g a.a.x a.a.d g.fvs g.ws g.σ0 g.l g.σ g.ihs ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧
    g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧ a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧ Addrs T a g.toPre4 g.rt

def ConclRegs (nd : Nat) (a : IArgs T MtA) (t s : MachineData) (g : GC T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64 ∧
    s.regs.rbx.toBitVec = a.a.G ∧ s.regs.r12.toBitVec = a.a.X ∧
    s.regs.rbp.toBitVec.toNat = g.l ∧
    g.l = (ConLecheX86.Prove.F11.G4.Part144.Mt.recsUpto a.a.x a.a.x.nF).length ∧ g.ihs.length = g.l ∧
    g.fvs.length = a.a.x.nF ∧ g.bs.length = a.a.x.nF ∧ TmAt T a g.toPre4 ∧
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.GhLive g.σ.store g.toPre4 g.ihs ∧ LiveE g.σ.store g.concl ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (mtC T (nd + 64)).args a s0 ∧ (mtC T (nd + 64)).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    @CDone RState T.I a.a.g a.a.c a.a.x a.a.d a.σ g.bs g.ihs g.concl g.σ ∧
    g.bs = g.fvs.map (Dread.fvarTyP g.σ.store) ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧
    g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧ a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧ Addrs T a g.toPre4 g.allA ∧
    g.allA.toNat + 4 * (a.a.x.nF + g.l) ≤ g.rt.toNat

/-! ## The cuts -/

def cuts2 (nd : Nat) (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_class_minor_ty"
    | .loop _ => "ib_class_minor_ty__loop"
    | .concl _ => "ib_class_minor_ty__concl"
    | .cp1 _ _ => "ib_class_minor_ty__cp1"
    | .cp2 _ _ => "ib_class_minor_ty__cp2"
    | .ret _ _ => "ib_class_minor_ty__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mtC T (nd + 64)).args a s ∧ (mtC T (nd + 64)).acc a s
    | .loop g => fun s => LoopRegs T nd a t s g
    | .concl g => fun s => LoopRegs T nd a t s g ∧ g.i = a.a.x.nF
    | .cp1 g j => fun s => ConclRegs T nd a t s g ∧ j ≤ a.a.x.nF ∧
        s.regs.rcx.toBitVec.toNat = j ∧ s.regs.rax.toBitVec = g.allA
    | .cp2 g j => fun s => ConclRegs T nd a t s g ∧ j ≤ g.l ∧
        s.regs.rcx.toBitVec.toNat = j ∧ s.regs.rax.toBitVec = g.allA ∧
        s.regs.r8.toBitVec = g.allA + BitVec.ofNat 64 (4 * a.a.x.nF)
    | .ret g v => fun s => s.regs.rsp.toBitVec + 136#64 = t.regs.rsp.toBitVec ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (mtC T (nd + 64)).args a s0 ∧
          (mtC T (nd + 64)).acc a s0) ∧
        (mtSig (nd + 64)).res v g.σ s ∧
        (@ClassGen.minorTyF2 RState T.I a.a.g a.a.c a.a.x a.a.d) a.σ = .ok (v, g.σ) ∧
        KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧
        g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧ a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((mtC T (nd + 64)).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (
        ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots s.regs.rsp.toBitVec ra t ∗ LoopSlots T a g.toPre4 s.regs.rsp.toBitVec ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        (GRO a.a.G a.a.g a.a.q ∗ CctRO a.a.X a.a.x) ∗ RoomRecs T a g.toPre4 g.l g.ihs g.rt ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .concl g => fun s => SepProp.Satisfies (
        ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots s.regs.rsp.toBitVec ra t ∗ LoopSlots T a g.toPre4 s.regs.rsp.toBitVec ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        (GRO a.a.G a.a.g a.a.q ∗ CctRO a.a.X a.a.x) ∗ RoomRecs T a g.toPre4 g.l g.ihs g.rt ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .cp1 g j => fun s => SepProp.Satisfies (
        ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots s.regs.rsp.toBitVec ra t ∗
        ConclSlots T a g.toPre4 g.allA g.concl s.regs.rsp.toBitVec ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        (GRO a.a.G a.a.g a.a.q ∗ CctRO a.a.X a.a.x) ∗ RoomRecs T a g.toPre4 g.l g.ihs g.allA ∗
        (IbList g.allA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (g.bs.take j)) ∗
          memRegion (g.allA + BitVec.ofNat 64 (4 * j)) (4 * (a.a.x.nF + g.l) - 4 * j)) ∗
        memRegion (g.allA + BitVec.ofNat 64 (4 * (a.a.x.nF + g.l)))
          (g.rt.toNat - (g.allA.toNat + 4 * (a.a.x.nF + g.l))) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .cp2 g j => fun s => SepProp.Satisfies (
        ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots s.regs.rsp.toBitVec ra t ∗
        ConclSlots T a g.toPre4 g.allA g.concl s.regs.rsp.toBitVec ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        (GRO a.a.G a.a.g a.a.q ∗ CctRO a.a.X a.a.x) ∗ RoomRecs T a g.toPre4 g.l g.ihs g.allA ∗
        (IbList g.allA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (g.bs ++ g.ihs.take j)) ∗
          memRegion (g.allA + BitVec.ofNat 64 (4 * (a.a.x.nF + j))) (4 * g.l - 4 * j)) ∗
        memRegion (g.allA + BitVec.ofNat 64 (4 * (a.a.x.nF + g.l)))
          (g.rt.toNat - (g.allA.toNat + 4 * (a.a.x.nF + g.l))) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .ret g v => fun s => SepProp.Satisfies (
        ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots s.regs.rsp.toBitVec ra t ∗ cellsDown s.regs.rsp.toBitVec 13 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        (GRO a.a.G a.a.g a.a.q ∗ CctRO a.a.X a.a.x) ∗
        memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 3 * a.a.x.nF + 5
    | .loop g => fun _ => 2 * (a.a.x.nF - g.i) + a.a.x.nF + g.l + 4
    | .concl g => fun _ => a.a.x.nF + g.l + 3
    | .cp1 g j => fun _ => (a.a.x.nF - j) + g.l + 2
    | .cp2 g j => fun _ => (g.l - j) + 1
    | .ret _ _ => fun _ => 0

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
