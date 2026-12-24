import ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
import ConLecheX86.Prove.F11.Nest.CtorsResLemmas
import ConLecheX86.Prove.F11.Nest.CtorsResModel
import ConLecheX86.Prove.F11.Nest.GetAppArgsOk
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.CtorsRes
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestCtors)
open ConLecheX86.Prove.F11.Nest.CtorsResL
open ConLecheX86.F2.Prove.F11 (viewE_tag viewE_span)
open ConLecheX86.Prove.F11 (words_e_ge)
open ConLecheX86.Prove.F11.Dread (appArgsP tagE)

variable [XHost] (T : TierI)

/-! ## The frame from the slot base -/

/-- `FrameC` from the slot base `b` (`rbp` inside the function). -/
def FrameCb (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (b : BitVec 64) : SepProp :=
  ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ sl.getD 0 0#64) ∗
    ((b + 8#64) ↦₆₄ sl.getD 1 0#64) ∗ ((b + 16#64) ↦₆₄ sl.getD 2 0#64) ∗ ((b + 24#64) ↦₆₄ sl.getD 3 0#64) ∗
    ((b + 32#64) ↦₆₄ sl.getD 4 0#64) ∗ ((b + 40#64) ↦₆₄ sl.getD 5 0#64) ∗ ((b + 48#64) ↦₆₄ sl.getD 6 0#64) ∗
    ((b + 56#64) ↦₆₄ sl.getD 7 0#64) ∗ ((b + 64#64) ↦₆₄ sl.getD 8 0#64)

omit [XHost] in
theorem FrameC_rel {ra : Int64} {t : MachineData} {sl : List (BitVec 64)} {b : BitVec 64}
    (hb : t.regs.rsp.toBitVec = b + 104#64) : FrameC ra t sl = FrameCb ra t sl b := by
  have e1 : b + 104#64 - 8#64 = b + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 104#64 - 16#64 = b + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 104#64 - 24#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 104#64 - 32#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 104#64 - 104#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 104#64 - 96#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 104#64 - 88#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 104#64 - 80#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 104#64 - 72#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : b + 104#64 - 64#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : b + 104#64 - 56#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : b + 104#64 - 48#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e13 : b + 104#64 - 40#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameC, FrameCb, hb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

/-! ## The slot words -/

omit [XHost] in
theorem getD_set_eq (l : List (BitVec 64)) (i : Nat) (w : BitVec 64) (h : i < l.length) :
    (l.set i w).getD i 0#64 = w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

omit [XHost] in
theorem getD_set_ne2 (l : List (BitVec 64)) (i j : Nat) (w : BitVec 64) (h : j ≠ i) :
    (l.set i w).getD j 0#64 = l.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

/-- The image at the buffer's base with the buffer's cells is the image at the frame's bottom `r`. -/
theorem img_uncarve (nd : Nat) (x : IArgs T NCsA) (g : Gh T.V) (i nF : Nat) {r : BitVec 64} {n cn : Nat}
    {ws : List (BitVec 32)} (hc : 4 * n ≤ cn) (h : x.lo.toNat + cn ≤ r.toNat) (hl : ws.length = n) (A R : SepProp) :
    ((ImgU T nd x g i nF (r - BitVec.ofNat 64 cn) ∗ A) ∗ R) ∗
        (X86WP.Heap.pointsToWords32 (r - BitVec.ofNat 64 cn) ws ∗
          memRegion (r - BitVec.ofNat 64 cn + BitVec.ofNat 64 (4 * n)) (cn - 4 * n)) ⊢
      (ImgU T nd x g i nF r ∗ A) ∗ R := by
  simp only [ImgU]
  generalize KCells T.V x.S x.B g.xc = K
  generalize KnotWords x.S x.lim g.φc false = KW
  generalize IbRoom x.S x.rb g.rtc x.rl = RM
  generalize (ncsSig nd).xcells x.a = XC
  generalize NsCells x.a.C g.ns = NS
  generalize OutsPart T x i g.outs = OP
  generalize SpanU T x g nF = SP
  refine entails_trans (Q := (X86WP.Heap.pointsToWords32 (r - BitVec.ofNat 64 cn) ws ∗
      memRegion (r - BitVec.ofNat 64 cn + BitVec.ofNat 64 (4 * n)) (cn - 4 * n) ∗
      memRegion x.lo ((r - BitVec.ofNat 64 cn).toNat - x.lo.toNat)) ∗
      (K ∗ KW ∗ RM ∗ XC ∗ NS ∗ OP ∗ SP ∗ A ∗ R)) (by xent) ?_
  refine entails_trans (sepConj_mono_left (uncarve4 hc h hl)) ?_
  xent

/-! ## Facts of the memory, the model's `anyM` step -/

/-- Opening an existential of the precondition. -/
theorem wpS_sepExists {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

/-- A pure fact of the precondition. -/
theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- A fact every memory of the precondition has may be assumed. -/
theorem wpS_fact {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {φ : Prop} (h : ∀ m, m ⊨ P → φ) (k : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies P) :=
  fun m hm => k (h m hm) m hm

omit [XHost] in
/-- One step of `anyM` under a bind, the head answering `false`. -/
theorem anyM_bind_false {σ β : Type} [IndCtx σ] {f : Nat → AM σ Bool} {b : Nat} {rest : List Nat}
    {k : Bool → AM σ β} {s s' : σ} (hf : f b s = .ok (false, s')) :
    (List.anyM f (b :: rest) >>= k) s = (List.anyM f rest >>= k) s' := by
  simp only [List.anyM, bind, StateT.bind, hf]
  rfl

/-- **`afterU` at a head that is an `fvar`**: the arguments' occurrence test, then `kR` (the `.rocc` cut's run at
`u = 0`). -/
theorem afterU_fvar (x : IArgs T NCsA) (cv : CValH) (cs' : List (CValH × Nat))
    (outs : List (List NestFieldKind × Handle)) (ks : List NestFieldKind) (cur : Handle) (ns2 : NestState)
    (closed : Handle) (σ0 : RState) (args : List Handle)
    (hhd : (@nestResHead RState T.I cur) σ0 = .ok (true, σ0))
    (hga : (@getAppArgs RState T.I coreWalkFuel cur) σ0 = .ok (args, σ0)) :
    (@afterU RState T.I (px T x) cv cs' outs ks cur ns2 closed) σ0 =
      (((args.drop 0).anyM fun e => @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP x.a.fr.hi e) >>= fun occ =>
        (pure (!occ) : RM Bool) >>= @kR RState T.I (px T x) cv cs' outs ks ns2 closed) σ0 := by
  unfold afterU
  rw [rm_bind_ok hhd]
  rw [if_pos rfl, rm_bind_ok hga, List.drop_zero]
  rfl

theorem wpS_callSpineLenG (V : ConLecheX86.F2.Prove.F7.KView) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (e : Handle)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec F)
    (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = e) (he : (σ.store.viewE? e).isSome)
    (hrep : KRep V y.fe x σ)
    (hacc : KAcc V y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData),
      (∃ k h : Nat, Red.numArgsS σ.store e 0 = some k ∧ Red.appFnS σ.store e = some h ∧
        (afterCall s s').regs.rax.toBitVec.toNat = k ∧ (afterCall s s').regs.rdx.toBitVec.toNat = h ∧
        (σ.store.viewE? h).isSome) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let sa : ConLecheX86.F2.Prove.F5.Spine.SpArgs := { st := σ.store, img := x.img, e := e }
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [F7.callEntry_r15]; exact h15
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := sa)
    (F := ((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      ConLecheX86.Prove.Store.HotCellsApp2 y.S x.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 y.S x.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 y.S x.img.tpi ∗
      V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ V.keptCells y.S y.B x.kept ∗
      KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (ConLecheX86.F2.Prove.F5.Spine.spineLenC2.pre sa (callEntry s 0).noMem ∗ _)
    simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, e15, e15', sa, ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2]
    rw [hsplit]
    xent
  · refine ⟨hrep.1, he, ?_⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = e
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  · intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    refine hret s' hres mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, sa, e15, e15', ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2,
      Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg _
    exact hg.elim
  · show RdOK (callEntry s 0).noMem.regs.r15.toBitVec (4 * x.img.us.length)
    rw [e15]
    exact hacc.1.2.1
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

omit [XHost] in
/-- Every expression node takes at least 3 units. -/
theorem units_e_ge3 (v : NodeE) : 3 ≤ (Node.e v).units := by
  have := ConLecheX86.Prove.F11.words_e_ge v
  unfold Node.units; split <;> lia

omit [XHost] in
theorem tag2_true32 {v : NodeE} {w : BitVec 32} (ht : w.toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (he : BitVec.setWidth 8 w = 2#8) : (tagE v == ETag.fvar) = true := by
  refine CtorsResM.tag2_true (w := BitVec.setWidth 64 w) ?_ ?_
  · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide))]; exact ht
  · rw [BitVec.setWidth_setWidth_of_le _ (by decide)]; exact he

theorem tie_keep {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {lk : NLk} {x x' : KImg T.V} (h : x'.env = x.env)
    (ht : ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL lk x) : ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL lk x' := by
  cases lk with
  | blk b => trivial
  | env E => show EL.img x'.env = E; rw [h]; exact ht

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_rocc (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (root : Bool) (Fb : Nat) : Stmt.r_rocc T EL nd c root Fb := by
  unfold Stmt.r_rocc
  intro k hk hc hno x R ra t i u g cv nF cs' ks cur ns2 closed kw nl args
  xenter hk
  obtain ⟨⟨hregs, hcom, hre, hr12, hile, hr13, houts, hlen, hs0, hs1⟩, hent, hsle, hlc, haok, harr, hns, hs8, hs3,
    hun, hn32, hlive, hrsp, hlimb, hrun⟩ := hpre
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 := by rw [hregs.rbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hslack : cStackSlack = 331776 := rfl
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hcom.guard; have := hcom.slack; lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hcom.area.guard h104
  have hrb : RdOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsr
  have hwb : WrOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsw
  rw [FrameC_rel hb]
  simp only [FrameCb]
  by_cases hu : u < args.length
  ·
    have hcl := cOfA_le args.length
    have hcg := cOfA_ge args.length
    have hlo : x.lo.toNat + cOfA args.length ≤ (t.regs.rsp.toBitVec - 104#64).toNat := by
      have := hcom.slack; lia
    have hwf : g.σc.store.WF := hre.rep.1.wf
    have hau : LiveE g.σc.store args[u] := hlive _ (List.getElem_mem hu)
    have ha32 : args[u] < 2 ^ 32 := hau.lt32 hwf
    have hj3 : (g.sl.getD 3 0#64).toNat = u := by rw [hs3, BitVec.toNat_ofNat]; lia
    have hjv : (g.sl.getD 3 0#64).toNat < (args.map (BitVec.ofNat 32)).length := by
      rw [hj3, List.length_map]; exact hu
    have hb4 : 4 * (args.map (BitVec.ofNat 32)).length < 2 ^ 64 := by rw [List.length_map]; lia
    have ht104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hbufN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 - cOfA args.length := by
      rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := cOfA args.length) (by lia)]
      have := (t.regs.rsp.toBitVec - 104#64).isLt
      lia
    have hea : (s.regs.rsp.toBitVec + g.sl.getD 3 0#64 * 4#64).toNat = s.regs.rsp.toBitVec.toNat + 4 * u := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hj3]; lia
    have hrbuf : RdOK (s.regs.rsp.toBitVec + g.sl.getD 3 0#64 * 4#64) 4 := by
      obtain ⟨h1, h2, h3⟩ := hcom.area
      refine RdOK.within_wr h3 ?_
      have hle : x.lo ≤ s.regs.rsp.toBitVec + g.sl.getD 3 0#64 * 4#64 := by
        rw [BitVec.le_def, hea]; lia
      rw [BitVec.toNat_sub_of_le hle, hea]
      lia
    rw [words32_cellB _ _ _ hjv hb4]
    simp only [ImgU, ncsSig, FrameCells, NctxFix, sepExists_sepConj_left, sepExists_sepConj_right]
    refine wpS_sepExists fun cw => wpS_sepExists fun fw => ?_
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm _ (List.length fw = 11 ∧ _)]
    refine wpS_pureL fun hA => ?_
    simp only [sepConj_pure_left_comm _ (List.length cw = 11 ∧ _)]
    refine wpS_pureL fun hB => ?_
    obtain ⟨hfl, hf0, hf1, hf2, -, -, -, -, -, -, hFrd⟩ := id hA
    obtain ⟨hcwl, hc0lo, hc0hi, -, -, -, -, -, -, -, -, -, hCrd⟩ := id hB
    refine wpS_fact (φ := (∀ h ∈ x.a.ctx.names, h < 2 ^ 32) ∧ RdOK (cw.getD 1 0#64) (4 * x.a.ctx.names.length))
      (fun m hm => hsRO_facts (SepProp.Satisfies.mono (by xent) hm)) fun ⟨hnm32, hnrd⟩ => ?_
    rw [fw_at012 _ _ hfl, cw_at01 _ _ hcwl, hf0, ← hregs.rbx]
    have hFrd' : RdOK s.regs.rbx.toBitVec 128 := by rw [hregs.rbx]; exact hFrd
    xrun hk
    ·
      exfalso
      have hge : (g.sl.getD 3 0#64).ult (g.sl.getD 8 0#64) = false := by assumption
      rw [hs3, hs8] at hge
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hge
      lia
    ·
      have hall32 : ∀ e ∈ args, e < 2 ^ 32 := fun e he => (hlive e he).lt32 hwf
      have hhs : IbList.hs (x.a.ctx.names.map (BitVec.ofNat 32)) = x.a.ctx.names := hs_cells hnm32
      have hbuf8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
        have := hcom.slack; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
        have := hcom.slack
        have h := hcom.area.below (n := 112 + cOfA args.length) (by lia)
        have hcl64 : cOfA args.length < 2 ^ 64 := by lia
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (112 + cOfA args.length) = s.regs.rsp.toBitVec - 8#64 by
          rw [hrsp]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia] at h
      xcallK hno with (⟨x.S, x.B, x.fe, g.xc, g.σc, g.φc, false, x.lo, x.lim,
          ⟨cw.getD 1 0#64, x.a.ctx.names.map (BitVec.ofNat 32), x.a.ctx.nP, x.a.fr.hi, args[u]⟩⟩ :
          KArgs T.V NestOccRArgs) (frame := F)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt, hhs]
        xent
      case h14 => show s.regs.r14.toBitVec = x.S; rw [hregs.r14]; exact hcom.r14
      case h15 => show s.regs.r15.toBitVec = x.B; rw [hregs.r15]; exact hcom.r15
      case hregs =>
        refine ⟨rfl, ?_, ?_, ?_, ?_, hau, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64))).toNat = _
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), List.length_map]
          exact hc0lo
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = _
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
          exact hc0hi
        · show (fw.getD 2 0#64).toNat = _; exact hf2
        · show (BitVec.setWidth 64 ((args.map (BitVec.ofNat 32)).getD (g.sl.getD 3 0#64).toNat 0#32)).toNat = _
          rw [hj3]; exact cell_handle args u hu hall32
        · show (x.a.ctx.names.map (BitVec.ofNat 32)).length < 2 ^ 60
          rw [List.length_map, ← hc0lo]
          exact Nat.lt_trans (BitVec.isLt _) (by decide)
      case hrep => exact hre.rep
      case hn => exact Nat.le_trans hre.fuel hcom.fuel
      case htop => exact Nat.le_trans hre.fuel hcom.fuel
      case hlo => exact hcom.slack
      case hneed =>
        show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat
        have := hcom.slack; lia
      case hacc => exact hre.acc
      case hxacc => show RdOK _ (4 * (x.a.ctx.names.map (BitVec.ofNat 32)).length); rw [List.length_map]; exact hnrd
      case harea => exact harea'
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        have := hcom.al; have := cOfA_mod args.length; lia
      case hdf => first | rfl | exact hregs.df
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl ?_)
        rw [out_eq]
        refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ ?_ ?_
        · rw [F7.callEntry_r14]; exact hregs.r14
        · rw [F7.callEntry_r15]; exact hregs.r15
        · exact hregs.kept
        · exact end_any hm' (by xent)
      case hret =>
        intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt, hhs]
        have hnrun := @nestOcc_run RState T.I g.σc (by rw [T.store_eq]; exact hwf) x.a.ctx.names x.a.ctx.nP
          x.a.fr.hi args[u] (by rw [T.store_eq]; exact hau) ha32
        have hM1' : (@nestOcc RState T.I x.a.ctx.names x.a.ctx.nP x.a.fr.hi args[u]) g.σc = .ok (v, σ1) := by
          have := hM1; simp only [hhs] at this; exact this
        rw [show (@nestOcc RState T.I x.a.ctx.names x.a.ctx.nP x.a.fr.hi args[u]) g.σc =
          (@nestOcc RState T.I x.a.ctx.names x.a.ctx.nP x.a.fr.hi args[u]).run g.σc from rfl, hnrun] at hM1'
        obtain ⟨hv, hσ⟩ := Prod.mk.inj (Except.ok.inj hM1')
        subst hσ
        xrun hk
        ·
          xend
          rw [out_eq]
          exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T GiveUp.reject hregs.r14 hregs.r15 (by first | rfl | exact hregs.df) hregs.kept
            (end_any hm (by xent))
        ·
          have hz' : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
          have hvf : v = false := by
            have h2 : s1.regs.rax.toBitVec.toNat = v.toNat := hres1
            cases v with
            | false => rfl
            | true =>
              exfalso
              have h3 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = 0 := by rw [hz']; rfl
              rw [BitVec.toNat_setWidth, h2] at h3
              simp at h3
          subst hvf
          have hf : (@nestOcc RState T.I x.a.ctx.names x.a.ctx.nP x.a.fr.hi args[u]) g.σc = .ok (false, g.σc) := by
            rw [show (@nestOcc RState T.I x.a.ctx.names x.a.ctx.nP x.a.fr.hi args[u]) g.σc =
              (@nestOcc RState T.I x.a.ctx.names x.a.ctx.nP x.a.fr.hi args[u]).run g.σc from rfl, hnrun, ← hv]
          have h3l : 3 < g.sl.length := by lia
          have hsl : ∀ j, j ≠ 3 → (g.sl.set 3 (g.sl.getD 3 0#64 + 1#64)).getD j 0#64 = g.sl.getD j 0#64 :=
            fun j hj => getD_set_ne2 _ _ _ _ hj
          have hsl3 : (g.sl.set 3 (g.sl.getD 3 0#64 + 1#64)).getD 3 0#64 = g.sl.getD 3 0#64 + 1#64 :=
            getD_set_eq _ _ _ h3l
          xcut (.rocc i (u + 1) ⟨g.σc, x1, φ1, g.rtc, g.sl.set 3 (g.sl.getD 3 0#64 + 1#64), g.outs, g.ns⟩ cv nF cs'
            ks cur ns2 closed kw nl args)
          · refine ⟨⟨⟨by first | rfl | exact hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩, hcom,
              ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hre.geom (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hre.ext, Nat.le_trans hφ1 hre.fuel,
                ConLecheX86.F2.Prove.F7.KPadsKept.trans hre.ext hext1 hre.ext_pk hext1_pk,
                hre.acc.of_geom hgeo1, hre.rtle, hre.roomOK, hre.racc, hre.nsroom, hre.olive, tie_keep T hgeo1.2.2.1 hre.tie, hgeo1.2.2.1.trans hre.env⟩, hr12, hile, hr13, houts,
              by rw [List.length_set]; exact hlen, by rw [hsl 0 (by decide)]; exact hs0,
              by rw [hsl 1 (by decide)]; exact hs1⟩, hent, ?_, hlc, haok,
              (by show WrOK ((g.sl.set 3 _).getD 4 0#64) (4 * nF) ∧ WrOK ((g.sl.set 3 _).getD 5 0#64) (4 * nF)
                  rw [hsl 4 (by decide), hsl 5 (by decide)]; exact harr), hns, ?_, ?_, by lia, hn32, hlive, hrsp,
              hlimb, ?_⟩
            · show (g.sl.set 3 _).getD 6 0#64 = _ ∧ (g.sl.set 3 _).getD 7 0#64 = _
              rw [hsl 6 (by decide), hsl 7 (by decide)]; exact hsle
            · show (g.sl.set 3 _).getD 8 0#64 = _
              rw [hsl 8 (by decide)]; exact hs8
            · show (g.sl.set 3 _).getD 3 0#64 = _
              rw [hsl3, hs3, BitVec.ofNat_add]
            · show MS T x x.σ = _
              rw [hrun, List.drop_eq_getElem_cons hu, @anyM_bind_false RState _ T.I _ _ _ _ _ _ hf]
          · rw [FrameC_rel hb]
            simp only [FrameCb, hsl3, hsl 0 (by decide), hsl 1 (by decide), hsl 2 (by decide), hsl 4 (by decide),
              hsl 5 (by decide), hsl 6 (by decide), hsl 7 (by decide), hsl 8 (by decide), Arrays]
            rw [words32_cellB _ _ _ hjv hb4]
            simp only [ImgU, ncsSig, FrameCells, NctxFix, sepExists_sepConj_left, sepExists_sepConj_right]
            refine sat_intro cw (sat_intro fw ?_)
            simp only [sepConj_assoc]
            simp only [sepConj_pure_left_comm _ (List.length fw = 11 ∧ _)]
            rw [pure_sep_of hA]
            simp only [sepConj_pure_left_comm _ (List.length cw = 11 ∧ _)]
            rw [pure_sep_of hB]
            rw [fw_at012 _ _ hfl, cw_at01 _ _ hcwl, hf0, ← hregs.rbx,
              spanU_mk T x g nF (hsl 4 (by decide)) (hsl 5 (by decide)) rfl]
            simp only [Arrays] at hm
            xsep hm
          · simp only [meas]; lia
  ·
    have hue : u = args.length := by lia
    have hcl := cOfA_le args.length
    have hcg := cOfA_ge args.length
    have hlo : x.lo.toNat + cOfA args.length ≤ (t.regs.rsp.toBitVec - 104#64).toNat := by
      have := hcom.slack; lia
    xstep 3
    xstep 1
    · xcut (.nf i g cv nF cs' ks cur ns2 closed kw nl args.length)
      · refine ⟨⟨⟨hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩, hcom, hre, hr12, hile, hr13,
          houts, hlen, hs0, hs1⟩, hent, hsle, hlc, haok, harr, hns, hs8, ?_⟩
        rw [hrun, List.drop_eq_nil_of_le (by lia)]
        rfl
      · rw [FrameC_rel hb]
        simp only [FrameCb]
        rw [hrsp] at hm
        refine SepProp.Satisfies.mono (sepConj_mono_right ?_) hm
        exact img_uncarve T nd x g i nF hcg hlo (List.length_map _) _ _
      · simp only [meas]; lia
    · exfalso
      rename_i hlt
      rw [hs3, hs8] at hlt
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlt
      lia

set_option maxHeartbeats 4000000 in
theorem r_res (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (root : Bool) (Fb : Nat) : Stmt.r_res T EL nd c root Fb := by
  unfold Stmt.r_res
  intro k hk hc hsl hsf x R ra t i g cv nF cs' ks cur ns2 closed kw nl
  xenter hk
  obtain ⟨⟨hregs, hcom, hre, hr12, hile, hr13, houts, hlen, hs0, hs1⟩, hat, hent, hsle, hlcur, hlc, haok, harr, hns,
    hrun⟩ := hpre
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 := by rw [hregs.rbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hslack : cStackSlack = 331776 := rfl
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hcom.guard; have := hcom.slack; lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hcom.area.guard h104
  have hrb : RdOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsr
  have hwb : WrOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsw
  have hwf : g.σc.store.WF := hre.rep.1.wf
  have hcur32 : (cur : Nat) < 2 ^ 32 := hlcur.lt32 hwf
  have ht104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by rw [hat, ht104]
  have hg1 : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := hcom.guard
  have hg2 : x.lo.toNat + 331776 ≤ x.lim.toNat := hcom.slack
  have hal8 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hcom.al
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hregs.r14]; exact hcom.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hregs.r15]; exact hcom.r15
  rw [FrameC_rel hb]
  simp only [FrameCb]
  xrun hk
  refine wpS_callSpineLenG T.V (F := ?F) (by xtgt) hsl
    (⟨x.S, x.B, x.fe, g.xc, g.σc, g.φc, false, x.lo, x.lim, ()⟩ : KArgs T.V Unit) g.xc g.σc g.φc emp cur
    ?hmem h15 ?hrdi hlcur hre.rep hre.acc ?harea ?hlo8 ?hal (by first | rfl | exact hregs.df) ?hret
  case hmem =>
    simp only [ImgU, ConLecheX86.F2.Prove.F7.KAt]
    xent
  case hrdi =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.sl.getD 6 0#64))).toNat = cur
    rw [hsle.1]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hcur32 (by decide)), Nat.mod_eq_of_lt hcur32,
      Nat.mod_eq_of_lt (Nat.lt_trans hcur32 (by decide))]
  case harea =>
    have h := hcom.area.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hat]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  case hlo8 =>
    show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat
    lia
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    lia
  case hret =>
    intro s1 ⟨kk, hh, hkk, hhh, hrax, hrdx, hhv⟩
    have hrax1 : s1.regs.rax.toBitVec.toNat = kk := hrax
    have hrdx1 : s1.regs.rdx.toBitVec.toNat = hh := hrdx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hhv
    have hwf2 : g.σc.store.WF2 := hre.rep.1.wf2
    have hspan := viewE_span hwf2 hre.rep.1.arena hv
    have hw3 := units_e_ge3 v
    have htag : (g.xc.img.us.getD hh 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) :=
      viewE_tag hre.rep.1.arena hv
    have hh32 : (hh : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hhv
    have hhl : (hh : Nat) < g.xc.img.us.length := by
      have h1 : hh + (Node.e v).units ≤ g.xc.img.us.length := hspan.2
      lia
    have hidx : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat = hh := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrdx1, Nat.mod_eq_of_lt hh32,
        Nat.mod_eq_of_lt (Nat.lt_trans hh32 (by decide))]
    have hidx' : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat < g.xc.img.us.length := by
      rw [hidx]; exact hhl
    have hB : RdOK s.regs.r15.toBitVec (4 * g.xc.img.us.length) := by rw [h15]; exact hre.acc.1.2.1
    have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hre.acc.1.1
    simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2, KnotWords, LimitCell]
    rw [← h15, ← h14]
    xrun hk
    ·
      xend
      rw [out_eq]
      exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T GiveUp.reject hregs.r14 hregs.r15 rfl hregs.kept (end_any hm (by xent))
    ·
      xend
      rw [out_eq]
      exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T GiveUp.exhausted hregs.r14 hregs.r15 rfl hregs.kept (end_any hm (by xent))
    ·
      xend
      rw [out_eq]
      exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T GiveUp.exhausted hregs.r14 hregs.r15 rfl hregs.kept (end_any hm (by xent))
    ·
      have hb8 : BitVec.setWidth 8 (g.xc.img.us.getD
          (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat 0#32) = 2#8 := by assumption
      have ht1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
      have ht2 : BitVec.ult (s.regs.rsp.toBitVec - x.lim)
          (s1.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) = false := by assumption
      rw [hidx] at hb8
      have hfv : (tagE v == ETag.fvar) = true := tag2_true32 htag hb8
      have hkl : kk = (appArgsP g.σc.store cur).length := CtorsResM.len_eq hwf hlcur hkk
      have hk3 : 3 * (kk - 0) ≤ cur := (GetAppArgsOk.numArgsS_three g.σc.store hwf cur 0 kk hkk).1
      have hk32 : kk < 2 ^ 32 := by
        have h1 : 3 * (kk - 0) ≤ (cur : Nat) := hk3
        have h2 : (cur : Nat) < 2 ^ 32 := hcur32
        simp only [Handle] at h1 h2
        lia
      have hsz := size_bv s1.regs.rax.toBitVec kk hrax1 (by lia)
      rw [show 16 * ((4 * kk + 15) / 16) = cOfA kk from rfl] at hsz
      rw [hsz] at ht2
      rw [hsz]
      have hcl := cOfA_le kk
      have hcg := cOfA_ge kk
      have hcm := cOfA_mod kk
      have hc64 : (BitVec.ofNat 64 (cOfA kk)).toNat = cOfA kk := ofNat_toNat_small (by lia)
      obtain ⟨hst1, hst2⟩ := stack_tests ht1 ht2
      rw [hc64] at hst1 hst2
      have hlo1 : x.lo.toNat + cOfA kk ≤ s.regs.rsp.toBitVec.toNat := by lia
      refine wpS_carve4 (lo := x.lo) (r := s.regs.rsp.toBitVec) (n := kk) (cn := cOfA kk) (F := ?Fc) hcg hlo1 rfl
        ?hP ?hw
      case hP => xent
      case hw =>
        have hgl : @getAppArgs RState T.I coreWalkFuel cur g.σc = .ok (appArgsP g.σc.store cur, g.σc) := by
          have h := @CtorsResM.getAppArgs_runP RState T.I g.σc (by rw [T.store_eq]; exact hwf) cur
            (by rw [T.store_eq]; exact hlcur) hcur32
          rw [T.store_eq] at h
          exact h
        refine F2.Prove.F11.wpS_callKO T.V (F := ?F2) (by xtgt) hsf
          (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.fe, g.xc, g.σc, g.φc, false, x.lo, x.lim,
            ⟨cur, s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOfA kk), appArgsP g.σc.store cur⟩⟩ : KArgs T.V G2.SfA)
          ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?hiacc ?harea ?hal ?hdf ?hret ?hend
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2, KnotWords, LimitCell, ConLecheX86.F2.Prove.F11.G2.spineFillG]
          rw [← hkl]
          xent
        case h14 => rfl
        case h15 => rfl
        case hregs =>
          refine ⟨?_, rfl, ?_, hlcur, hgl, ?_⟩
          rotate_left 2
          · show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOfA kk)).toNat +
              4 * (appArgsP g.σc.store cur).length ≤ 2 ^ 64
            have hrl := s.regs.rsp.toBitVec.isLt
            rw [hst2, ← hkl]; lia
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.sl.getD 6 0#64))).toNat = cur
            rw [hsle.1]
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (Nat.lt_trans hcur32 (by decide)), Nat.mod_eq_of_lt hcur32,
              Nat.mod_eq_of_lt (Nat.lt_trans hcur32 (by decide))]
          · show s1.regs.rax.toBitVec.toNat = _
            rw [hrax1, hkl]
        case hrep => exact hre.rep
        case hn => exact Nat.le_trans hre.fuel hcom.fuel
        case htop => exact Nat.le_trans hre.fuel hcom.fuel
        case hlo => exact hcom.slack
        case hneed =>
          show x.lo.toNat + c + 8 ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOfA kk)).toNat
          rw [hst2]; lia
        case hacc => show KAcc T.V s.regs.r14.toBitVec s.regs.r15.toBitVec g.xc; rw [h14, h15]; exact hre.acc
        case hxacc => trivial
        case hiacc =>
          show WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOfA kk)) (4 * (appArgsP g.σc.store cur).length)
          obtain ⟨-, -, hw⟩ := hcom.area
          refine WrOK.within hw ?_
          have hle : x.lo ≤ s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOfA kk) := by
            rw [BitVec.le_def, hst2]; lia
          rw [BitVec.toNat_sub_of_le hle, hst2, ← hkl]
          lia
        case harea =>
          have h := hcom.area.below (n := 112 + cOfA kk) (by lia)
          rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (112 + cOfA kk) =
              s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOfA kk) - 8#64 by
            rw [hat]; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia] at h
        case hal =>
          show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOfA kk)).toNat % 16 = 0
          rw [hst2]; lia
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl ?_)
          rw [out_eq]
          refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ ?_ ?_
          · rw [F7.callEntry_r14]; exact hregs.r14
          · rw [F7.callEntry_r15]; exact hregs.r15
          · exact hregs.kept
          · exact end_any hm' (by xent)
        case hret =>
          intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          have hM2' : (Except.ok ((), g.σc) : Except Exit (Unit × RState)) = .ok (v2, σ2) := hM2
          obtain ⟨-, hσ2⟩ := Prod.mk.inj (Except.ok.inj hM2')
          subst hσ2
          simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F11.G2.spineFillG]
          xrun hk
          have hsl : ∀ j, j ≠ 3 → j ≠ 8 →
              ((g.sl.set 8 s1.regs.rax.toBitVec).set 3 0#64).getD j 0#64 = g.sl.getD j 0#64 := by
            intro j h3 h8
            rw [getD_set_ne2 _ _ _ _ h3, getD_set_ne2 _ _ _ _ h8]
          have hsl3 : ((g.sl.set 8 s1.regs.rax.toBitVec).set 3 0#64).getD 3 0#64 = 0#64 :=
            getD_set_eq _ _ _ (by rw [List.length_set]; lia)
          have hsl8 : ((g.sl.set 8 s1.regs.rax.toBitVec).set 3 0#64).getD 8 0#64 = s1.regs.rax.toBitVec := by
            rw [getD_set_ne2 _ _ _ _ (by decide), getD_set_eq _ _ _ (by lia)]
          have hhd : (@nestResHead RState T.I cur) g.σc = .ok (true, g.σc) := by
            have h := @CtorsResM.nestResHead_run RState T.I g.σc (by rw [T.store_eq]; exact hwf) cur
              (by rw [T.store_eq]; exact hlcur) hcur32 hh (by rw [T.store_eq]; exact hhh) v
              (by rw [T.store_eq]; exact hv)
            rw [hfv] at h
            exact h
          xcut (.rocc i 0 ⟨g.σc, x2, φ2, g.rtc, (g.sl.set 8 s1.regs.rax.toBitVec).set 3 0#64, g.outs, g.ns⟩ cv nF cs'
            ks cur ns2 closed kw nl (appArgsP g.σc.store cur))
          · refine ⟨⟨⟨by first | rfl | exact hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩, hcom,
              ⟨hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hre.geom (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2), hre.ext, Nat.le_trans hφ2 hre.fuel,
                ConLecheX86.F2.Prove.F7.KPadsKept.trans hre.ext hext2 hre.ext_pk hext2_pk,
                hre.acc.of_geom hgeo2, hre.rtle, hre.roomOK, hre.racc, hre.nsroom, hre.olive, tie_keep T hgeo2.2.2.1 hre.tie, hgeo2.2.2.1.trans hre.env⟩, hr12, hile, hr13, houts,
              by simp only [List.length_set]; exact hlen, by rw [hsl 0 (by decide) (by decide)]; exact hs0,
              by rw [hsl 1 (by decide) (by decide)]; exact hs1⟩, hent, ?_, hlc, haok,
              (by show WrOK (((g.sl.set 8 _).set 3 _).getD 4 0#64) (4 * nF) ∧
                    WrOK (((g.sl.set 8 _).set 3 _).getD 5 0#64) (4 * nF)
                  rw [hsl 4 (by decide) (by decide), hsl 5 (by decide) (by decide)]; exact harr), hns, ?_, ?_,
              Nat.zero_le _,
              by rw [← hkl]; exact hk32, fun e he => CtorsResM.appArgsP_live hwf cur hlcur e he, ?_, ?_, ?_⟩
            · show ((g.sl.set 8 _).set 3 _).getD 6 0#64 = _ ∧ ((g.sl.set 8 _).set 3 _).getD 7 0#64 = _
              rw [hsl 6 (by decide) (by decide), hsl 7 (by decide) (by decide)]; exact hsle
            · show ((g.sl.set 8 _).set 3 _).getD 8 0#64 = _
              rw [hsl8, ← hkl]
              apply BitVec.eq_of_toNat_eq
              rw [hrax1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
            · show ((g.sl.set 8 _).set 3 _).getD 3 0#64 = _
              rw [hsl3]
            · show s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOfA kk) = _
              rw [hat, ← hkl]
            · show x.lim.toNat + cOfA (appArgsP g.σc.store cur).length ≤ (t.regs.rsp.toBitVec - 104#64).toNat
              rw [← hkl, ht104]; lia
            · show MS T x x.σ = _
              rw [hrun]
              exact afterU_fvar T x cv cs' g.outs ks cur ns2 closed g.σc _ hhd hgl
          · rw [FrameC_rel hb]
            simp only [FrameCb, hsl3, hsl8, hsl 0 (by decide) (by decide), hsl 1 (by decide) (by decide),
              hsl 2 (by decide) (by decide), hsl 4 (by decide) (by decide), hsl 5 (by decide) (by decide),
              hsl 6 (by decide) (by decide), hsl 7 (by decide) (by decide), ImgU, Arrays, ← hkl]
            rw [spanU_mk T x g nF (hsl 4 (by decide) (by decide)) (hsl 5 (by decide) (by decide)) rfl]
            rw [h14, h15] at hm
            simp only [IbList, Leaf.u32s, Arrays] at hm
            xsep hm
          · simp only [meas]; omega

end ConLecheX86.F2.Prove.F11.Nest.CtorsRes
