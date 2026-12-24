import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.Prove.F11.Nest.FrameForms
import ConLecheX86.Prove.F11.Nest.NestLemmas
import ConLecheX86.Prove.F11.Leaf.FieldSorts
import ConLecheX86.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.F0.Exits
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.FieldSortsCode
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F11.Nest.ContKey
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Fields
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.Leaf.FieldSorts (area_split72 locals_split split8 ret_mem72 fvar_idx_lt out_xa
  weaken_cell)
open ConLecheX86.Prove.F11.Leaf.CloseTele (region_words32 words32_region)
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestFields)

/-- The code of `ib_nest_fields`: its three blocks of the file's reading, written out so that the stepping
tactic sees the blocks (it unfolds one level of `++`). It IS `PosFileCode.fnIbNestFields` by `rfl`. -/
abbrev code : Program := ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b51 ++ ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b52 ++ ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b53

/-- The knot form's cells without the arena units (`KCells` is the arena units and these). -/
def KRest2 (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S x.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem KCells_eq2 (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRest2 V S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRest2, sepConj_assoc]

/-- A live expression node is not handle 0 and lies below `2^32`, its first three units inside the arena. -/
theorem live_factsF {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, h3, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hc := hok.wf2.cap_le
  have hl' := hok.arena.len
  refine ⟨by lia, h3, by lia, by lia, h32⟩

/-- A child unit of a 12-byte node, zero-extended by `movl`: its handle. -/
theorem unit_val {us : List (BitVec 32)} {j v : Nat} (h : us.getD j 0 = BitVec.ofNat 32 v) (hv : v < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = v := by
  have h' : us.getD j 0#32 = BitVec.ofNat 32 v := h
  rw [h', BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  exact Nat.mod_eq_of_lt (by lia)

section Regions

variable (T : TierI) [XHost] (c nd f : Nat)

/-! ## The model's runs -/

/-- The whole run: `nestFields` from `j = 0` with empty accumulators (`nfdC`'s model). -/
noncomputable abbrev MS (x : IArgs T NFdA) : RM (List NestFieldKind × List Handle × Handle × NestState) :=
  @nestFieldsF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.fr.hi x.a.nF 0 x.a.cur x.a.ns [] []

/-- The rest at the loop head: `rem` fields left, the index `j`, the current term, state and accumulators. -/
noncomputable abbrev restF (x : IArgs T NFdA) (rem j : Nat) (cur : Handle) (ns : NestState)
    (ks : List NestFieldKind) (nds : List Handle) :
    RM (List NestFieldKind × List Handle × Handle × NestState) :=
  @nestFieldsF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.fr.hi rem j cur ns ks nds

/-! ## The cut table -/

inductive Cut (V : ConLecheX86.F2.Prove.F7.KView) where
  | entry
  /-- the loop head after `j` fields -/
  | loop (j : Nat) (σj : RState) (xj : KImg V) (φj : Nat) (rtj : BitVec 64) (curj : Handle)
      (nsj : NestState) (ksj : List NestFieldKind) (ndsj : List Handle)
      (wsK wsN : List (BitVec 32))

/-- The frame: the return cell, the four saved registers, the five slots. -/
def FrameL (ra : Int64) (t : MachineData) (x : IArgs T NFdA) (b : BitVec 64) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ BitVec.ofNat 64 x.a.fuel) ∗
    ((b + 8#64) ↦₆₄ BitVec.ofNat 64 x.a.nF) ∗ ((b + 16#64) ↦₆₄ x.a.Kp) ∗ ((b + 24#64) ↦₆₄ x.a.Np) ∗
    memRegion (b + 32#64) 8

/-- The argument records, handed back unchanged (`nfdSig.xcells`). -/
abbrev XC (x : IArgs T NFdA) : SepProp :=
  FrameCells x.a.F x.a.C x.a.P x.a.fr ∗ NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog

/-- What holds at the loop head of every state. -/
def Common (x : IArgs T NFdA) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
    x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ fuelTop ∧ KAcc T.V x.S x.B x.x ∧
    IbRoomOK x.rb x.rt x.rl ∧ IbRoomAcc x.S x.rt x.rl ∧ x.a.fuel < 2 ^ 64 ∧
    NsAcc x.a.C ∧ WrOK x.a.Kp (4 * x.a.nF) ∧ WrOK x.a.Np (4 * x.a.nF) ∧
    x.a.nF < 2 ^ 32 ∧ 0 < x.rb.toNat ∧
    x.a.ctx.nP + x.a.ctx.names.length + x.a.prog.length < 2 ^ 64

/-- The registers at the loop head. -/
def Regs (x : IArgs T NFdA) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbx.toBitVec = x.a.F ∧
    s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 72#64

/-- The model state reached at the cut. -/
def Reached (x : IArgs T NFdA) (σj : RState) (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) : Prop :=
  KRep T.V x.fe xj σj ∧ IGeom T x.x xj ∧ x.σ.store.Ext σj.store ∧ φj ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σj.store x.x.img xj.img ∧
    KAcc T.V x.S x.B xj ∧ x.rt.toNat ≤ rtj.toNat ∧ IbRoomOK x.rb rtj x.rl ∧ xj.env = x.x.env ∧
    FvMapOK σj.store (.holeImg x.a.ctx x.a.prog x.a.prog.length) ∧ Leaf.LiveL σj.store x.a.ctx.sort

/-- The loop head's own facts. -/
def LoopPre (x : IArgs T NFdA) (t : MachineData) (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat)
    (rtj : BitVec 64) (curj : Handle) (nsj : NestState) (ksj : List NestFieldKind) (ndsj : List Handle)
    (wsK wsN : List (BitVec 32)) (s : MachineData) : Prop :=
  Regs T x t s ∧ Common T x t ∧
    s.regs.r12.toBitVec.toNat = j ∧ j ≤ x.a.nF ∧ s.regs.r13.toBitVec.toNat = curj ∧
    LiveE σj.store curj ∧ ksj.length = j ∧ ndsj.length = j ∧
    (∀ h ∈ ndsj, LiveE σj.store h) ∧
    wsK.length = x.a.nF ∧ wsN.length = x.a.nF ∧
    wsK.take j = ksj.map (fun kk => BitVec.ofNat 32 (nkCode kk)) ∧
    wsN.take j = ndsj.map (BitVec.ofNat 32) ∧
    MS T x x.σ = restF T x (x.a.nF - j) j curj nsj ksj ndsj σj ∧ NsRoomOK nsj rtj ∧
    Reached T x σj xj φj rtj

def cuts2 (x : IArgs T NFdA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T.V) where
  lab
    | .entry => "ib_nest_fields"
    | .loop .. => "ib_nest_fields__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (nfdCf T nd f).args x s ∧ (nfdCf T nd f).acc x s
    | .loop j σj xj φj rtj curj nsj ksj ndsj wsK wsN =>
        LoopPre T x t j σj xj φj rtj curj nsj ksj ndsj wsK wsN
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((nfdCf T nd f).pre x t.noMem ∗ R))
    | .loop _ σj xj φj rtj _ nsj _ _ wsK wsN => fun s => SepProp.Satisfies
        (FrameL T ra t x s.regs.rsp.toBitVec ∗
          ((KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj false ∗ IbRoom x.S x.rb rtj x.rl ∗
            XC T x ∗ NsCells x.a.C nsj ∗ RoomBytes x.rt (rtj.toNat - x.rt.toNat) ∗
            X86WP.Heap.pointsToWords32 x.a.Kp wsK ∗ X86WP.Heap.pointsToWords32 x.a.Np wsN ∗
            memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop j .. => fun _ => x.a.nF - j

/-! ## The entry -/

/-- A restriction of the arguments (`restrictC`, the fuel index) leaves the outcomes as they were: `Outcome`
reads `post`, `res` and `ends`, never `args`. -/
theorem restrict_outcome {α : Type} (cc : Contract α) (P : α → Prop) (d : Nat) (a : α) (F : SepProp)
    (ra : Int64) (t : MachineData) (st : MachineState) :
    (restrictC cc P).Outcome d a F ra t st = cc.Outcome d a F ra t st := rfl

theorem room_join_head {m : DataMem} {a b c : BitVec 64} {Rr : SepProp}
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat)
    (hm : m ⊨ RoomBytes a (b.toNat - a.toNat) ∗ RoomBytes b (c.toNat - b.toNat) ∗ Rr) :
    m ⊨ RoomBytes a (c.toNat - a.toNat) ∗ Rr := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (sepConj_mono_left (roomSpan_join h1 h2)) hm

theorem frame72_split {b r : BitVec 64} (hb : b = r - 72#64) (h : b.toNat + 72 < 2 ^ 64) :
    memRegion b 72 = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (r - 32#64) 32 := by
  have e : b + 40#64 = r - 32#64 := by subst hb; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [split8 (a := b) (a' := b + 8#64) (m := 72) (n := 64) rfl rfl (by decide),
    split8 (a := b + 8#64) (a' := b + 16#64) (m := 64) (n := 56) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    split8 (a := b + 16#64) (a' := b + 24#64) (m := 56) (n := 48) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    split8 (a := b + 24#64) (a' := b + 32#64) (m := 48) (n := 40) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    split8 (a := b + 32#64) (a' := b + 40#64) (m := 40) (n := 32) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide), e]

/-- **A `4 n`-byte buffer of the precondition as `n` 32-bit cells** (as `CloseTele.wpS_carve`, for a buffer
that is already a region at a known base): the words are any `n`. -/
theorem wpS_words [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a : BitVec 64} {n : Nat} (hn : 4 * n ≤ 2 ^ 64)
    (hP : P ⊢ memRegion a (4 * n) ∗ F)
    (hw : ∀ ws : List (BitVec 32), ws.length = n →
      wpS p Q E s (SepProp.Satisfies (X86WP.Heap.pointsToWords32 a ws ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono (entails_trans hP (sepConj_mono_left (region_words32 a n hn))) hm
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨ws, hws⟩, hk⟩ := hm'
  dsimp only at hws
  rw [sepConj_assoc, pure_sepConj] at hws
  exact hw ws hws.1 m ⟨hh, hws.2, hk⟩

/-- **The 40 local bytes as five cells** (`frame72_split`'s left half), for the return: what the frame gives
back to the stack area is a region, so the five cells are weakened and joined again. -/
theorem region40_eq {b : BitVec 64} :
    memRegion b 40 = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 := by
  rw [split8 (a := b) (a' := b + 8#64) (m := 40) (n := 32) rfl rfl (by decide),
    split8 (a := b + 8#64) (a' := b + 16#64) (m := 32) (n := 24) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    split8 (a := b + 16#64) (a' := b + 24#64) (m := 24) (n := 16) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    split8 (a := b + 24#64) (a' := b + 32#64) (m := 16) (n := 8) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]

/-- The four local cells and the slot region joined back into the frame's 40 local bytes. -/
theorem locals40 {b v0 v1 v2 v3 : BitVec 64} :
    ((b ↦₆₄ v0) ∗ ((b + 8#64) ↦₆₄ v1) ∗ ((b + 16#64) ↦₆₄ v2) ∗ ((b + 24#64) ↦₆₄ v3) ∗
      memRegion (b + 32#64) 8) ⊢ memRegion b 40 := by
  rw [region40_eq]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (entails_refl _))))

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hc : c + 128 ≤ cStackSlack)
    (x : IArgs T NFdA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T nd f x R ra t).Region ((nfdCf T nd f).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal,
    ⟨⟨⟨h14, h15, hregs, hrep, hφt, hlim, hneed, hroom⟩, hrb, hnsroom⟩, hfuelf⟩,
    ⟨hacc, hracc, hxacc, harea⟩⟩ := hpre
  obtain ⟨hdi, hsi, hdx, hcx, hr8, hr9, hnF32, hcurl, hhole, hfvm, hsort, -⟩ := hregs
  obtain ⟨hnsacc, hKw, hNw⟩ := hxacc
  have hnF : 4 * x.a.nF ≤ 2 ^ 64 := by lia
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
    ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 (Bool.toNat false)) ∗ KCells T.V x.S x.B x.x ∗
    IbRoom x.S x.rb x.rt x.rl ∗ XC T x ∗ NsCells x.a.C x.a.ns ∗
    memRegion x.a.Kp (4 * x.a.nF) ∗ memRegion x.a.Np (4 * x.a.nF) ∗
    memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) ?_ ?_
  · simp only [nfdCf, restrictC, nfdC, ibKWC, ibWC, ibC, nfdSig, KnotWords, LimitCell, FuelCell,
      TowerCell, h14]
    rw [show t.noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec from hrt]
    xent
  xstep
  · xend
    simp only [nfdCf, restrict_outcome, nfdC]
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ ?_
    · exact hsaved.2.2.2.2.1
    · exact hsaved.2.2.2.2.2
    · exact hdf
    · exact hkept
    · exact Whnf.end_any hm (by xent)
  have hlt1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt1
  have h72 : x.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlim; lia
  have hsub : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := s.regs.rsp.toBitVec.isLt; lia
  have hcur32 : x.a.cur < 2 ^ 32 := (live_factsF hrep.1 hcurl).2.2.2.2
  obtain ⟨hsr, hsw⟩ : StackAt 72 s.regs.rsp.toBitVec := harea.guard (by lia)
  refine wpS_words (a := x.a.Kp) (n := x.a.nF) hnF (by xent) fun wsK hwK => ?_
  refine wpS_words (a := x.a.Np) (n := x.a.nF) hnF (by xent) fun wsN hwN => ?_
  refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - 32#64) 32 ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 72#64 + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 72#64 + 16#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 72#64 + 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 72#64 + 32#64) 8 ∗
    (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
      ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 (Bool.toNat false)) ∗ KCells T.V x.S x.B x.x ∗
      IbRoom x.S x.rb x.rt x.rl ∗ XC T x ∗ NsCells x.a.C x.a.ns ∗
      X86WP.Heap.pointsToWords32 x.a.Kp wsK ∗ X86WP.Heap.pointsToWords32 x.a.Np wsN ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat)) ∗ R) ?_ ?_
  · rw [area_split72 h72, frame72_split (r := s.regs.rsp.toBitVec) rfl (by lia)]
    xent
  xrun hk
  xcut (.loop 0 x.σ x.x x.φ x.rt x.a.cur x.a.ns [] [] wsK wsN)
  case pre =>
    refine ⟨⟨by rw [hrt], hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, by rw [hrt]⟩, ?_,
      rfl, Nat.zero_le _, ?_, hcurl, rfl, rfl, (by simp), hwK, hwN, rfl, rfl, rfl, hnsroom, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, hlim, hφt, hacc, hroom, hracc, ?_, hnsacc, hKw, hNw, hnF32, hrb,
        hhole⟩
      · show t.regs.r14.toBitVec = x.S
        rw [← hsaved.2.2.2.2.1]; exact h14
      · show t.regs.r15.toBitVec = x.B
        rw [← hsaved.2.2.2.2.2]; exact h15
      · show t.regs.rsp.toBitVec.toNat % 16 = 8
        rw [hrt]; exact hal
      · show x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat
        rw [hrt]; lia
      · show StackArea x.lo t.regs.rsp.toBitVec
        rw [hrt]; exact harea
      · show x.a.fuel < 2 ^ 64
        have := t.regs.rsi.toBitVec.isLt; lia
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = x.a.cur
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hcx]
      rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
    · exact ⟨hrep, ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩, Store.Ext.refl _,
        Nat.le_refl _, fun _ _ _ => rfl, hacc, Nat.le_refl _, hroom, rfl, hfvm, hsort⟩
  case mem =>
    have hfuelw : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.fuel := by
      rw [← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hnFw : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.a.nF := by
      rw [← hdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hfuelw, hnFw, hr8, hr9, h14, hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1] at hm
    have e72 : s.regs.rsp.toBitVec - 72#64 + 72#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e64 : s.regs.rsp.toBitVec - 72#64 + 64#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e56 : s.regs.rsp.toBitVec - 72#64 + 56#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e48 : s.regs.rsp.toBitVec - 72#64 + 48#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e40 : s.regs.rsp.toBitVec - 72#64 + 40#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e32 : s.regs.rsp.toBitVec - 72#64 + 32#64 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e24 : s.regs.rsp.toBitVec - 72#64 + 24#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e16 : s.regs.rsp.toBitVec - 72#64 + 16#64 = s.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e08 : s.regs.rsp.toBitVec - 72#64 + 8#64 = s.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    simp only [FrameL, KnotWords, LimitCell, FuelCell, TowerCell, e72, e64, e56, e48, e40, e32, e24,
      e16, e08, Nat.sub_self, roomBytes_zero, SepProp.emp_sepConj]
    xsep hm
  case meas => lia

/-- **Everything but the caller's own frame absorbed into `anyHeap`** (what a give-up's memory asks for;
`F1.Apply.any_absorb`, here without that import). -/
theorem any_absorb {A Rr : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ Rr)) :
    m ⊨ anyHeap ∗ Rr := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem np_meets (nd f : Nat) {e : Int64} (h : (npCf T nd f).Meets 0 e) :
    (ibKWC T (npSig nd) (fun y : NPA => NsCells y.C y.ns)
      (fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
      (fun a => nestW T (fun y : NPA => y.ns) a ∧ a.a.fuel ≤ f)).Meets 0 e :=
  fun y R ra t hcall hargs hacc hstk => h y R ra t hcall ⟨⟨hargs.1, hargs.2.1⟩, hargs.2.2⟩ hacc hstk

/-- **`IGeom` composes** (there is no `IGeom.trans` beside `KGeom.trans`). -/
theorem igeom_trans {x y z : KImg T.V} (h1 : IGeom T x y) (h2 : IGeom T y z) : IGeom T x z :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-- A knot call's `KGeom` step on top of an `IGeom`. -/
theorem igeom_kstep {x y z : KImg T.V} (h1 : IGeom T x y) (h2 : KGeom T.V y z) : IGeom T x z :=
  igeom_trans T h1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T h2)

/-- **One more word taken after a write at the boundary.** -/
theorem take_set_succ {α : Type} : ∀ (l : List α) (j : Nat) (v : α), j < l.length →
    (l.set j v).take (j + 1) = l.take j ++ [v]
  | [], _, _, h => absurd h (by simp)
  | _ :: _, 0, _, _ => by simp
  | a :: l, j + 1, v, h => by
    have h' : j < l.length := by simpa using h
    simp only [List.set_cons_succ, List.take_succ_cons, take_set_succ l j v h', List.cons_append]

/-- **One field of the model's run**: the tag is `forallE`, `ib_nest_pos` answers `(k, nd, ns2)`, the fvar of
the field is made and the body instantiated at it; the rest runs from `j + 1`. -/
theorem restF_step (x : IArgs T NFdA) (rem j : Nat) (cur : Handle) (ns : NestState)
    (ks : List NestFieldKind) (nds : List Handle) {σ σ1 σ2 σ3 : RState}
    {dm bd fv b2 ndh : Handle} {kk : NestFieldKind} {ns2 : NestState}
    (hv : σ.store.viewE? cur = some (.forallE dm bd))
    (h1 : @nestPosF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog (x.a.fr.hi + j) 0 dm ns σ =
      .ok ((kk, ndh, ns2), σ1))
    (h2 : @internFVarEF2 RState T.I (x.a.fr.hi + j) dm σ1 = .ok (fv, σ2))
    (h3 : @instantiate1FastF2 RState T.I coreWalkFuel bd fv 0 σ2 = .ok (b2, σ3)) :
    restF T x (rem + 1) j cur ns ks nds σ =
      restF T x rem (j + 1) b2 ns2 (ks ++ [kk]) (nds ++ [ndh]) σ3 := by
  simp only [restF, nestFieldsF2]
  rw [RM.bind_ok (ConLecheX86.F2.Prove.F11.InstPis.tier_tagOf T hv)]
  have hb : (InstPis.tagE (NodeE.forallE dm bd) == ETag.forallE) = true := rfl
  simp only [hb, ↓reduceIte]
  rw [RM.bind_ok (ConLecheX86.F2.Prove.F11.InstPis.tier_viewBind_pi T hv)]
  dsimp only
  rw [RM.bind_ok h1]
  dsimp only
  rw [RM.bind_ok h2, RM.bind_ok h3]

/-- The tag byte of unit `r` (`(%r15,%r,4)`, a byte), its value and its access stated before the steps that read it. -/
theorem wpS_unit8 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {B r : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat < us.length)
    (hw : RdOK B (4 * us.length))
    (k : MemRd (Satisfies P) (B + r * 4#64) .W8 (BitVec.setWidth 8 (us.getD r.toNat 0#32)) →
      RdOK (B + r * 4#64) 1 → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  refine k ?_ (RdOK.within hw (by
    have := B.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia))
  have h1 := MemRd.of_words32_ix_lowU (c := 0) (w := .W8) rfl (IxForm.intro B r 4 0) rfl rfl h (by decide) hi
  rwa [show B + r * BitVec.ofNat 64 4 + BitVec.ofNat 64 0 = B + r * 4#64 from BitVec.add_zero _] at h1

/-- Unit `r + i` (`4i(%r15,%r,4)`), its value and its access stated before the steps that read it. -/
theorem wpS_unit32 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {B r : BitVec 64} {us : List (BitVec 32)} (i : Nat) (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat + i < us.length)
    (hw : RdOK B (4 * us.length))
    (k : MemRd (Satisfies P) (B + r * 4#64 + BitVec.ofNat 64 (4 * i)) .W32 (us.getD (r.toNat + i) 0#32) →
      RdOK (B + r * 4#64 + BitVec.ofNat 64 (4 * i)) 4 → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  k (MemRd.of_words32_ix (c := 4 * i) rfl (IxForm.intro B r 4 (4 * i)) (by lia) (by lia) h hi)
    (RdOK.within hw (by
      have := B.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia))

theorem frame_fold {F C P : BitVec 64} {fr : NFrame}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : BitVec 64}
    (hC : w0 = C) (hP : w1 = P) (hhi : w2.toNat = fr.hi) (hus : w3.toNat = fr.us)
    (hds : w5.toNat = fr.ds.length) (hnm : w7.toNat = fr.names.length)
    (hhl : fr.holes.length = fr.names.length) (hfu : w9.toNat = fr.fuel)
    (hrt : w10 = (if fr.root then 1#64 else 0#64)) (hFr : RdOK F 128) :
    ((F ↦₆₄ w0) ∗
      ((F + 8#64) ↦₆₄ w1) ∗
      ((F + 16#64) ↦₆₄ w2) ∗
      ((F + 24#64) ↦₆₄ w3) ∗
      ((F + 32#64) ↦₆₄ w4) ∗
      ((F + 40#64) ↦₆₄ w5) ∗
      ((F + 48#64) ↦₆₄ w6) ∗
      ((F + 56#64) ↦₆₄ w7) ∗
      ((F + 64#64) ↦₆₄ w8) ∗
      ((F + 72#64) ↦₆₄ w9) ∗
      ((F + 80#64) ↦₆₄ w10) ∗
      HsRO w4 fr.ds ∗ HsRO w6 fr.names ∗ HsRO w8 fr.holes ∗
      Rfv.FvOwn (F + 88#64) (.keyMap fr.ds fr.holes)) ⊢ FrameCells F C P fr := by
  refine SepProp.entails_trans ?_
    (sepExists_intro (α := List (BitVec 64)) [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10])
  rw [pure_sepConj_of_true (by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, hhl, ?_, ?_, hFr⟩ <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
      first
        | exact hC
        | exact hP
        | exact hhi
        | exact hus
        | exact hds
        | exact hnm
        | exact hfu
        | exact hrt)]
  simp only [pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp,
    show F + 8#64 + 8#64 = F + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show F + 16#64 + 8#64 = F + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show F + 24#64 + 8#64 = F + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show F + 32#64 + 8#64 = F + 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show F + 40#64 + 8#64 = F + 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show F + 48#64 + 8#64 = F + 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show F + 56#64 + 8#64 = F + 64#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show F + 64#64 + 8#64 = F + 72#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show F + 72#64 + 8#64 = F + 80#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    List.getD_cons_zero, List.getD_cons_succ, sepConj_assoc]
  xent

/-! ## The loop -/

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (hc : c + 128 ≤ cStackSlack)
    (hcd : nd + 128 ≤ cStackSlack)
    (hnp : (npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    (hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (x : IArgs T NFdA) (hfuelf : x.a.fuel ≤ f) (hhij : x.a.fr.hi + x.a.nF < 2 ^ 64)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) (curj : Handle)
    (nsj : NestState) (ksj : List NestFieldKind) (ndsj : List Handle) (wsK wsN : List (BitVec 32)) :
    (cuts2 T nd f x R ra t).Region ((nfdCf T nd f).Outcome 0 x R ra t)
      (.loop j σj xj φj rtj curj nsj ksj ndsj wsK wsN) := by
  xenter hk
  obtain ⟨hR, hC, h12, hjn, h13, hcurl, hksl, hndsl, hlive, hwKl, hwNl, hwKt, hwNt, hrun, hnsroom,
    hre⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h14s, h15s, hbx, hbp⟩ := id hR
  obtain ⟨h14, h15, hal, hneed, harea, hlim, hφt, hacc, hroom, hracc, hfu64, hnsacc, hKw, hNw, hnF32,
    hrb, hhole⟩ := id hC
  obtain ⟨hrep, hgeo, hext, hφ, hext_pk, haccj, hrtj, hroomj, henv, hfvm, hsort⟩ := id hre
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by lia)
  have hbs : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by rw [hsp, hbp]
  have hsr' : RdOK s.regs.rbp.toBitVec 80 := by rw [hbp]; exact hsr
  have hsw' : WrOK s.regs.rbp.toBitVec 80 := by rw [hbp]; exact hsw
  rw [hbs]
  simp only [FrameL]
  have hbt : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 72#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xstep 3
  ·
    xrun hk
    xend
    have hbnd : s.regs.r12.toBitVec.ult (BitVec.ofNat 64 x.a.nF) = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show x.a.nF < 2 ^ 64 by lia)] at hbnd
    have hjeq : j = x.a.nF := by lia
    have hcur32 : curj < 2 ^ 32 := (live_factsF hrep.1 hcurl).2.2.2.2
    have hwK : wsK = ksj.map (fun kk => BitVec.ofNat 32 (nkCode kk)) := by
      rw [← hwKt, hjeq, ← hwKl, List.take_length]
    have hwN : wsN = ndsj.map (BitVec.ofNat 32) := by
      rw [← hwNt, hjeq, ← hwNl, List.take_length]
    subst hwK; subst hwN
    simp only [nfdCf, restrict_outcome, nfdC]
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T (ksj, ndsj, curj, nsj) σj xj φj rtj ?_ hdf ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩
      hkept ⟨?_, ⟨?_, hcurl, hlive⟩, hrep, hgeo, haccj, hext, hφ, hext_pk, hrtj, hroomj⟩ henv ?_
    · rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show MS T x x.σ = Except.ok ((ksj, ndsj, curj, nsj), σj)
      rw [hrun, hjeq, Nat.sub_self]
      simp only [restF, nestFieldsF2]
      rfl
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = curj
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h13, Nat.mod_eq_of_lt (by lia),
        Nat.mod_eq_of_lt (by lia)]
    · rw [hbt]
      simp only [nfdSig, nsOutR,
        sepConj_comm (NsCells x.a.C nsj ∗ RoomBytes x.rt (rtj.toNat - x.rt.toNat))
          (⌜NsRoomOK nsj rtj⌝ : SepProp),
        pure_sepConj_of_true hnsroom]
      have hm1 := SepProp.Satisfies.mono (sepConj_mono_left (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right locals40)))))) hm
      exact Frame.ret_mem_b72 (by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (SepProp.Satisfies.mono (by xent) hm1)
  ·
    have hB : x.B = s.regs.r15.toBitVec := by rw [h15s, h15]
    have hBw : RdOK s.regs.r15.toBitVec (4 * xj.img.us.length) := by rw [← hB]; exact haccj.1.2.1
    have hBr : RdOK s.regs.r15.toBitVec (4 * xj.img.us.length) := hBw
    obtain ⟨hc0, hc3, hcwl, hcfl, hcur32⟩ := live_factsF hrep.1 hcurl
    simp only [KCells_eq2]
    rw [show X86WP.Heap.pointsToWords32 x.B xj.img.us = X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec xj.img.us by rw [hB]]
    refine wpS_unit8 (r := s.regs.r13.toBitVec) (us := xj.img.us) (by xent) (by rw [h13]; lia) hBr (fun _ _ => ?_)
    xstep 2
    ·
      xend
      simp only [nfdCf, restrict_outcome, nfdC]
      exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14s h15s hdf hkept
        (Whnf.end_any hm (by xent))
    ·
      simp only [XC, FrameCells, sepExists_sepConj, sepConj_sepExists, sepConj_assoc]
      refine wpS_sepEx fun fw => ?_
      simp only [sepConj_pure_left_comm]
      refine wpS_pureL fun hfw => ?_
      obtain ⟨hfwl, hfC, hfP, hfhi, hfus, hfds, hfnm, hfhl, hffu, hfrt, hFr⟩ := hfw
      obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, rfl⟩ :
          ∃ a b c d e g h i l n o, fw = [a, b, c, d, e, g, h, i, l, n, o] := by
        match fw, hfwl with
        | [a, b, c, d, e, g, h, i, l, n, o], _ => exact ⟨a, b, c, d, e, g, h, i, l, n, o, rfl⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hfC hfP hfhi hfus hfds hfnm hffu hfrt
      simp only [pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp, sepConj_assoc]
      rw [show x.a.F = s.regs.rbx.toBitVec from hbx.symm]
      simp only [show s.regs.rbx.toBitVec + 8#64 + 8#64 = s.regs.rbx.toBitVec + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      have hFrb : RdOK s.regs.rbx.toBitVec 128 := by rw [hbx]; exact hFr
      xstep 6
      refine wpS_unit32 (r := s.regs.r13.toBitVec) (us := xj.img.us) 1 (by xent) (by rw [h13]; lia) hBr (fun hl1 ha1 => ?_)
      xstep 1
      have htagc : BitVec.setWidth 8 (xj.img.us.getD curj 0#32) = 7#8 := by rw [← h13]; assumption
      obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.1 hcurl
      have htag : (xj.img.us.getD curj 0#32).toNat % 256 = Store.tagOf (.e vv) :=
        viewE_tag hrep.1.arena hvv
      have h7 : (xj.img.us.getD curj 0#32).toNat % 256 = 7 := by
        have h' := congrArg BitVec.toNat htagc
        rw [BitVec.toNat_setWidth] at h'
        simpa using h'
      rw [h7] at htag
      obtain ⟨dm, bd, rfl⟩ : ∃ d b, vv = .forallE d b := by
        cases vv <;> simp only [Store.tagOf] at htag <;>
          first
            | exact ⟨_, _, rfl⟩
            | lia
      obtain ⟨hgd, hgb⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hrep.1.wf hvv
      have hfld : xj.img.us.getD (curj + 1) 0 = BitVec.ofNat 32 dm ∧ xj.img.us.getD (curj + 2) 0 = BitVec.ofNat 32 bd :=
        viewE_fields hrep.1.arena hvv
      have hdm32 : dm < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right dm 3) hgd.2) hcur32
      have hbd32 : bd < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right bd 3) hgb.2) hcur32
      simp only [List.getD_cons_zero, List.getD_cons_succ,
        show s.regs.rbx.toBitVec + 16#64 + 8#64 = s.regs.rbx.toBitVec + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rbx.toBitVec + 24#64 + 8#64 = s.regs.rbx.toBitVec + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rbx.toBitVec + 32#64 + 8#64 = s.regs.rbx.toBitVec + 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rbx.toBitVec + 40#64 + 8#64 = s.regs.rbx.toBitVec + 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rbx.toBitVec + 48#64 + 8#64 = s.regs.rbx.toBitVec + 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rbx.toBitVec + 56#64 + 8#64 = s.regs.rbx.toBitVec + 64#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rbx.toBitVec + 64#64 + 8#64 = s.regs.rbx.toBitVec + 72#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rbx.toBitVec + 72#64 + 8#64 = s.regs.rbx.toBitVec + 80#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rbx.toBitVec + 72#64 + 8#64 = s.regs.rbx.toBitVec + 80#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      rw [show s.regs.r15.toBitVec = x.B from hB.symm,
        ← sepConj_assoc (X86WP.Heap.pointsToWords32 x.B xj.img.us) (KRest2 T.V x.S x.B xj) _,
        ← KCells_eq2]
      rw [← hbs]
      refine wpS_callKWC T
        (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.fuel) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 x.a.nF) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ x.a.Kp) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ x.a.Np) ∗
          memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗
          (s.regs.rbx.toBitVec ↦₆₄ w0) ∗ ((s.regs.rbx.toBitVec + 8#64) ↦₆₄ w1) ∗
          ((s.regs.rbx.toBitVec + 16#64) ↦₆₄ w2) ∗ ((s.regs.rbx.toBitVec + 24#64) ↦₆₄ w3) ∗
          ((s.regs.rbx.toBitVec + 32#64) ↦₆₄ w4) ∗ ((s.regs.rbx.toBitVec + 40#64) ↦₆₄ w5) ∗
          ((s.regs.rbx.toBitVec + 48#64) ↦₆₄ w6) ∗ ((s.regs.rbx.toBitVec + 56#64) ↦₆₄ w7) ∗
          ((s.regs.rbx.toBitVec + 64#64) ↦₆₄ w8) ∗ ((s.regs.rbx.toBitVec + 72#64) ↦₆₄ w9) ∗
          ((s.regs.rbx.toBitVec + 80#64) ↦₆₄ w10) ∗
          HsRO w4 x.a.fr.ds ∗ HsRO w6 x.a.fr.names ∗ HsRO w8 x.a.fr.holes ∗
          Rfv.FvOwn (s.regs.rbx.toBitVec + 88#64) (FvMap.keyMap x.a.fr.ds x.a.fr.holes) ∗
          RoomBytes x.rt (rtj.toNat - x.rt.toNat) ∗
          X86WP.Heap.pointsToWords32 x.a.Kp wsK ∗ X86WP.Heap.pointsToWords32 x.a.Np wsN ∗ R)
        (by xtgt) (np_meets T nd f hnp)
        (⟨x.S, x.B, x.fe, xj, σj, φj, x.lo, x.lim, x.rb, rtj, x.rl,
          ⟨x.a.mode, x.a.C, x.a.ctx, x.a.nh, x.a.P, x.a.prog, x.a.fuel, x.a.fr.hi + j, 0, dm, nsj⟩⟩ :
          IArgs T NPA)
        ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
        ?hret ?hend
      case hmem => delta IAt npSig; dsimp only; xent
      case h14 => rw [h14s]; exact h14
      case h15 => rw [h15s]; exact h15
      case hrep => exact hrep
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hroom => exact hroomj
      case hacc => exact haccj
      case hxacc => exact hnsacc
      case hdf => exact hdf
      case hregs =>
        refine ⟨hfC, ?_, hfP, ?_, rfl, ?_, hgd.1, ?_, hhole, hfvm, hsort⟩
        · show (BitVec.ofNat 64 x.a.fuel).toNat = x.a.fuel
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfu64]
        · show (s.regs.r12.toBitVec + w2).toNat = x.a.fr.hi + j
          rw [BitVec.toNat_add, h12, hfhi]
          lia
        ·
          rw [h13]; exact unit_val hfld.1 hdm32
        ·
          show 0 + x.a.fuel < 2 ^ 64
          rw [Nat.zero_add]; exact hfu64
      case hneed =>
        show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
        rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      case hw => exact ⟨⟨hrb, hnsroom⟩, hfuelf⟩
      case hracc =>
        refine ⟨hracc.1, hracc.2.1, hracc.2.2.1, WrOK.within hracc.2.2.2 ?_⟩
        have h1 := hroomj.le1; have h2 := hroomj.le2
        have h3 := hroom.le1; have h4 := hroom.le2
        have h5 := hrtj
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case harea =>
        have hb := harea.below (n := 80) (by lia)
        have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 := by
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rwa [e] at hb
      case hal =>
        rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl ?_)
        simp only [nfdCf, restrict_outcome, nfdC]
        refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))))))))))))))))))))))
        · rw [F7.callEntry_r14]; exact h14s
        · rw [F7.callEntry_r15]; exact h15s
      case hret =>
        intro s' v σ' x' φ' rt' hM hres' hrep' hgeo' hka' hext' hφ' hext'_pk hrt' hroom' henv'
        obtain ⟨kk, ndh, ns2⟩ := v
        simp only [IAt, npSig, nsOutR]
        rw [sepConj_comm (NsCells x.a.C ns2 ∗ RoomBytes rtj (rt'.toNat - rtj.toNat))
          (⌜NsRoomOK ns2 rt'⌝ : SepProp)]
        simp only [sepConj_assoc, sepConj_pure_left_comm]
        refine wpS_pureL fun hnsroom2 => ?_
        have hcurl' : LiveE σ'.store curj := LiveE.ext hext' hcurl
        obtain ⟨hc0', hc3', hcwl', hcfl', hcur32'⟩ := live_factsF hrep'.1 hcurl'
        have hvv' : σ'.store.viewE? curj = some (.forallE dm bd) := hext'.viewE? hvv
        have hfld' : x'.img.us.getD (curj + 1) 0 = BitVec.ofNat 32 dm ∧ x'.img.us.getD (curj + 2) 0 = BitVec.ofNat 32 bd :=
          viewE_fields hrep'.1.arena hvv'
        have hBw' : RdOK s.regs.r15.toBitVec (4 * x'.img.us.length) := by
          rw [← hB]; exact hka'.1.2.1
        have hBr' : RdOK s.regs.r15.toBitVec (4 * x'.img.us.length) := hBw'
        simp only [KCells_eq2]
        rw [show X86WP.Heap.pointsToWords32 x.B x'.img.us = X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x'.img.us by rw [hB]]
        rw [hbs]
        have hjlt : j < x.a.nF := by
          have hult : s.regs.r12.toBitVec.ult (BitVec.ofNat 64 x.a.nF) = true := by assumption
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show x.a.nF < 2 ^ 64 by lia)] at hult
          lia
        xstep 6
        refine wpS_unit32 (r := s.regs.r13.toBitVec) (us := x'.img.us) 1 (by xent) (by rw [h13]; lia) hBr' (fun hl2 ha2 => ?_)
        xstep 1
        rw [show s.regs.r15.toBitVec = x.B from hB.symm, ← KCells_eq2]
        rw [← hbs]
        refine wpS_callK T.V
          (F := X86WP.Heap.pointsToWords32 x.a.Np
              (wsN.set s.regs.r12.toBitVec.toNat (BitVec.setWidth 32 s'.regs.rdx.toBitVec)) ∗
            X86WP.Heap.pointsToWords32 x.a.Kp
              (wsK.set s.regs.r12.toBitVec.toNat (BitVec.setWidth 32 s'.regs.rax.toBitVec)) ∗
            IbRoom x.S x.rb rt' x.rl ∗
            ((NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog) ∗
              (NsCells x.a.C ns2 ∗ RoomBytes rtj (rt'.toNat - rtj.toNat))) ∗
            ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
            (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.fuel) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 x.a.nF) ∗
            ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ x.a.Kp) ∗
            ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ x.a.Np) ∗
            memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗
            (s.regs.rbx.toBitVec ↦₆₄ w0) ∗ ((s.regs.rbx.toBitVec + 8#64) ↦₆₄ w1) ∗
            ((s.regs.rbx.toBitVec + 16#64) ↦₆₄ w2) ∗ ((s.regs.rbx.toBitVec + 24#64) ↦₆₄ w3) ∗
            ((s.regs.rbx.toBitVec + 32#64) ↦₆₄ w4) ∗ ((s.regs.rbx.toBitVec + 40#64) ↦₆₄ w5) ∗
            ((s.regs.rbx.toBitVec + 48#64) ↦₆₄ w6) ∗ ((s.regs.rbx.toBitVec + 56#64) ↦₆₄ w7) ∗
            ((s.regs.rbx.toBitVec + 64#64) ↦₆₄ w8) ∗ ((s.regs.rbx.toBitVec + 72#64) ↦₆₄ w9) ∗
            ((s.regs.rbx.toBitVec + 80#64) ↦₆₄ w10) ∗
            HsRO w4 x.a.fr.ds ∗ HsRO w6 x.a.fr.names ∗ HsRO w8 x.a.fr.holes ∗
            Rfv.FvOwn (s.regs.rbx.toBitVec + 88#64) (FvMap.keyMap x.a.fr.ds x.a.fr.holes) ∗
            RoomBytes x.rt (rtj.toNat - x.rt.toNat) ∗ R)
          (by xtgt) hfv
          (⟨x.S, x.B, x.fe, x', σ', φ', false, x.lo, x.lim, ⟨x.a.fr.hi + j, dm⟩⟩ : KArgs T.V NH)
          ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
        case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
        case h14 => show s.regs.r14.toBitVec = x.S
                    rw [h14s]; exact h14
        case h15 => show s.regs.r15.toBitVec = x.B
                    rw [h15s]; exact h15
        case hrep => exact hrep'
        case hn => exact Nat.le_trans hφ' (Nat.le_trans hφ hφt)
        case htop => exact Nat.le_trans hφ' (Nat.le_trans hφ hφt)
        case hlo => exact hlim
        case hacc => exact hka'
        case hxacc => trivial
        case hdf => rfl
        case hregs =>
          refine ⟨?_, ?_, LiveE.ext hext' hgd.1⟩
          · show (s.regs.r12.toBitVec + w2).toNat = x.a.fr.hi + j
            rw [BitVec.toNat_add, h12, hfhi]
            lia
          ·
            rw [h13]; exact unit_val hfld'.1 hdm32
        case hneed =>
          show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat
          rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        case harea =>
          have hb := harea.below (n := 80) (by lia)
          have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 := by
            rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rwa [e] at hb
        case hal =>
          rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        case hend =>
          intro ra' a' s'' hg' hm'
          refine Runs.done (Or.inl ?_)
          simp only [nfdCf, restrict_outcome, nfdC]
          refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept (SepProp.Satisfies.mono ?_ hm')
          · rw [F7.callEntry_r14]; exact h14s
          · rw [F7.callEntry_r15]; exact h15s
          ·
            simp only [← sepConj_assoc]
            exact sepConj_mono_left (entails_anyHeap _)
        case hret =>
          intro s2 fv σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          have hcurl2 : LiveE σ2.store curj := LiveE.ext hext2 hcurl'
          have hvv2 : σ2.store.viewE? curj = some (.forallE dm bd) := hext2.viewE? hvv'
          have hfld2 : x2.img.us.getD (curj + 1) 0 = BitVec.ofNat 32 dm ∧ x2.img.us.getD (curj + 2) 0 = BitVec.ofNat 32 bd :=
            viewE_fields hrep2.1.arena hvv2
          have hka2 : KAcc T.V x.S x.B x2 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka' hgeo2
          obtain ⟨hc02, hc32, hcwl2, hcfl2, hcur322⟩ := live_factsF hrep2.1 hcurl2
          have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
            rw [← hB]; exact hka2.1.2.1
          have hBr2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hBw2
          simp only [ConLecheX86.F2.Prove.F7.KAt, KCells_eq2]
          rw [show X86WP.Heap.pointsToWords32 x.B x2.img.us = X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x2.img.us by rw [hB]]
          refine wpS_unit32 (r := s.regs.r13.toBitVec) (us := x2.img.us) 2 (by xent) (by rw [h13]; lia) hBr2 (fun hl3 ha3 => ?_)
          xstep 3
          rw [show s.regs.r15.toBitVec = x.B from hB.symm, ← KCells_eq2]
          refine wpS_callK T.V
            (F := X86WP.Heap.pointsToWords32 x.a.Np
                (wsN.set s.regs.r12.toBitVec.toNat (BitVec.setWidth 32 s'.regs.rdx.toBitVec)) ∗
              X86WP.Heap.pointsToWords32 x.a.Kp
                (wsK.set s.regs.r12.toBitVec.toNat (BitVec.setWidth 32 s'.regs.rax.toBitVec)) ∗
              IbRoom x.S x.rb rt' x.rl ∗
              ((NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog) ∗
                (NsCells x.a.C ns2 ∗ RoomBytes rtj (rt'.toNat - rtj.toNat))) ∗
              ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
              (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.fuel) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 x.a.nF) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ x.a.Kp) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ x.a.Np) ∗
              memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗
              (s.regs.rbx.toBitVec ↦₆₄ w0) ∗ ((s.regs.rbx.toBitVec + 8#64) ↦₆₄ w1) ∗
              ((s.regs.rbx.toBitVec + 16#64) ↦₆₄ w2) ∗ ((s.regs.rbx.toBitVec + 24#64) ↦₆₄ w3) ∗
              ((s.regs.rbx.toBitVec + 32#64) ↦₆₄ w4) ∗ ((s.regs.rbx.toBitVec + 40#64) ↦₆₄ w5) ∗
              ((s.regs.rbx.toBitVec + 48#64) ↦₆₄ w6) ∗ ((s.regs.rbx.toBitVec + 56#64) ↦₆₄ w7) ∗
              ((s.regs.rbx.toBitVec + 64#64) ↦₆₄ w8) ∗ ((s.regs.rbx.toBitVec + 72#64) ↦₆₄ w9) ∗
              ((s.regs.rbx.toBitVec + 80#64) ↦₆₄ w10) ∗
              HsRO w4 x.a.fr.ds ∗ HsRO w6 x.a.fr.names ∗ HsRO w8 x.a.fr.holes ∗
              Rfv.FvOwn (s.regs.rbx.toBitVec + 88#64) (FvMap.keyMap x.a.fr.ds x.a.fr.holes) ∗
              RoomBytes x.rt (rtj.toNat - x.rt.toNat) ∗ R)
            (by xtgt) hin1
            (⟨x.S, x.B, x.fe, x2, σ2, φ2, false, x.lo, x.lim, ⟨bd, fv, 0⟩⟩ : KArgs T.V HHN)
            ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret
            ?hend
          case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
          case h14 => show s.regs.r14.toBitVec = x.S
                      rw [h14s]; exact h14
          case h15 => show s.regs.r15.toBitVec = x.B
                      rw [h15s]; exact h15
          case hrep => exact hrep2
          case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ' (Nat.le_trans hφ hφt))
          case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ' (Nat.le_trans hφ hφt))
          case hlo => exact hlim
          case hacc => exact hka2
          case hxacc => trivial
          case hdf => rfl
          case hregs =>
            obtain ⟨-, -, -, -, hfv32⟩ := live_factsF hrep2.1 hres2.2
            refine ⟨?_, ?_, rfl, LiveE.ext hext2 (LiveE.ext hext' hgb.1), hres2.2⟩
            ·
              rw [h13]; exact unit_val hfld2.2 hbd32
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = fv
              rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
                show s2.regs.rax.toBitVec.toNat = fv from hres2.1, Nat.mod_eq_of_lt hfv32,
                Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hfv32 (by decide : (2 : Nat) ^ 32 ≤ 2 ^ 64))]
          case hneed =>
            show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat
            rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
          case harea =>
            have hb := harea.below (n := 80) (by lia)
            have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 := by
              rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            rwa [e] at hb
          case hal =>
            rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
          case hend =>
            intro ra' a' s'' hg' hm'
            refine Runs.done (Or.inl ?_)
            simp only [nfdCf, restrict_outcome, nfdC]
            refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept (SepProp.Satisfies.mono ?_ hm')
            · rw [F7.callEntry_r14]; exact h14s
            · rw [F7.callEntry_r15]; exact h15s
            · simp only [← sepConj_assoc]
              exact sepConj_mono_left (entails_anyHeap _)
          case hret =>
            intro s3 b2 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            obtain ⟨-, -, -, -, hb232⟩ := live_factsF hrep3.1 hres3.2
            have hkv : BitVec.setWidth 32 s'.regs.rax.toBitVec = BitVec.ofNat 32 (nkCode kk) := by
              rw [show nkCode kk = s'.regs.rax.toBitVec.toNat from hres'.1.symm, BitVec.ofNat_toNat]
            have hnv : BitVec.setWidth 32 s'.regs.rdx.toBitVec = BitVec.ofNat 32 ndh := by
              rw [show ndh = s'.regs.rdx.toBitVec.toNat from hres'.2.1.symm, BitVec.ofNat_toNat]
            simp only [ConLecheX86.F2.Prove.F7.KAt]
            xrun hk
            xcut (.loop (j + 1) σ3 x3 φ3 rt' b2 ns2 (ksj ++ [kk]) (ndsj ++ [ndh])
              (wsK.set s.regs.r12.toBitVec.toNat (BitVec.setWidth 32 s'.regs.rax.toBitVec)) (wsN.set s.regs.r12.toBitVec.toNat (BitVec.setWidth 32 s'.regs.rdx.toBitVec)))
            case pre =>
              refine ⟨⟨hsp, rfl, hkept, h14s, h15s, hbx, hbp⟩, hC, ?_, hjlt, ?_, hres3.2, ?_, ?_,
                ?_, ?_, ?_, ?_, ?_, ?_, hnsroom2, ?_⟩
              · show (s.regs.r12.toBitVec + 1#64).toNat = j + 1
                rw [BitVec.toNat_add, h12, BitVec.toNat_ofNat]
                lia
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = b2
                rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
                  show s3.regs.rax.toBitVec.toNat = b2 from hres3.1, Nat.mod_eq_of_lt hb232,
                  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb232 (by decide : (2 : Nat) ^ 32 ≤ 2 ^ 64))]
              · simp [hksl]
              · simp [hndsl]
              · intro h hmem
                rcases List.mem_append.1 hmem with hmem | hmem
                · exact LiveE.ext hext3 (LiveE.ext hext2 (LiveE.ext hext' (hlive h hmem)))
                · have he : h = ndh := by simpa using hmem
                  subst he
                  exact LiveE.ext hext3 (LiveE.ext hext2 hres'.2.2)
              · rw [List.length_set]; exact hwKl
              · rw [List.length_set]; exact hwNl
              · rw [h12, take_set_succ _ _ _ (by lia), hwKt, hkv]
                simp
              · rw [h12, take_set_succ _ _ _ (by lia), hwNt, hnv]
                simp
              · rw [hrun, show x.a.nF - j = (x.a.nF - (j + 1)) + 1 from by lia]
                exact restF_step T x (x.a.nF - (j + 1)) j curj nsj ksj ndsj hvv hM hM2 hM3
              · exact ⟨hrep3, igeom_kstep T (igeom_kstep T (igeom_trans T hgeo hgeo') hgeo2) hgeo3,
                  hext.trans (hext'.trans (hext2.trans hext3)),
                  Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ' hφ)), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext'.trans (hext2.trans hext3)) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext' (hext2.trans hext3) hext'_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk))),
                  ConLecheX86.F2.Prove.F7.KAcc.of_geom hka2 hgeo3, Nat.le_trans hrtj hrt', hroom',
                  hgeo3.2.2.1.trans (hgeo2.2.2.1.trans (henv'.trans henv)),
                  FvMapOK.mono hext3 (FvMapOK.mono hext2 (FvMapOK.mono hext' hfvm)),
                  Leaf.LiveL.ext hext3 (Leaf.LiveL.ext hext2 (Leaf.LiveL.ext hext' hsort))⟩
            case mem =>
              simp only [FrameL, XC]
              rw [hbx] at hm
              refine SepProp.Satisfies.mono (by xent)
                (SepProp.Satisfies.mono
                    (sepConj_mono_right (sepConj_mono_left
                      (frame_fold (w4 := w4) (w6 := w6) (w8 := w8) hfC hfP hfhi hfus hfds hfnm
                        hfhl hffu hfrt hFr)))
                  (room_join_head hrtj hrt' (SepProp.Satisfies.mono (by xent) hm)) : _ ⊨
            RoomBytes x.rt (rt'.toNat - x.rt.toNat) ∗ FrameCells x.a.F x.a.C x.a.P x.a.fr ∗
              (KCells T.V x.S x.B x3 ∗ KnotWords x.S x.lim φ3 false ∗
                IbRoom x.S x.rb rt' x.rl ∗ NctxFix x.a.C x.a.ctx x.a.nh ∗
                ProgRO x.a.P x.a.prog ∗ NsCells x.a.C ns2 ∗
                X86WP.Heap.pointsToWords32 x.a.Kp (wsK.set s.regs.r12.toBitVec.toNat (BitVec.setWidth 32 s'.regs.rax.toBitVec)) ∗
                X86WP.Heap.pointsToWords32 x.a.Np (wsN.set s.regs.r12.toBitVec.toNat (BitVec.setWidth 32 s'.regs.rdx.toBitVec)) ∗
                memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
                ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
                (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.fuel) ∗
                ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 x.a.nF) ∗
                ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ x.a.Kp) ∗
                ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ x.a.Np) ∗
                memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗ R))
            case meas => lia

end Regions

end ConLecheX86.F2.Prove.F11.Nest.Fields
