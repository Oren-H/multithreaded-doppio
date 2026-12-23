import ConLecheX86.F2.Prove.F11.Leaf.StructDomsCode
import ConLecheX86.Prove.F11.Leaf.StructDomsModel
import ConLecheX86.Prove.F11.Leaf.StructDoms
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC inferC defeqC
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf.StructDoms

open ConLecheX86.Prove.F11.Leaf
open ConLecheX86.F2.Prove.F11.Leaf.StructDomsCode (code)
open ConLecheX86.Prove.F7.Whnf (FrameCells FrameS frame_rel t_of_s sub40_toNat area_split40 ret_mem_b)
open ConLecheX86.Prove.F11.Leaf.StructDoms
open ConLecheX86.F2.Roots.ViewE (tag8_2 fields_of_view2)

/-- `tag8_2` at the literal `0#32` of the stepper's reads. -/
theorem tag8F {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {e : NodeE}
    (hv : st.viewE? h = some e) : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e e)) :=
  tag8_2 har hv

/-- The cells of a knot image besides the arena. -/
def KRestF [XHost] (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

/-- `KCells` as the arena's units and the rest. -/
theorem KCells_eqF [XHost] (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRestF V S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRestF, sepConj_assoc]

/-- A live expression node lies inside the arena (units). -/
theorem live_factsF {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, h3, h4⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hu : 3 ≤ (Node.e e).units := by
    unfold Node.units; split
    · omega
    · have : 3 ≤ (Node.e e).words := by
        cases e <;> simp only [Node.words] <;> (try split) <;> omega
      omega
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by omega, by omega, by omega, by omega, h4⟩

/-- The tag byte 2 (`E_FVAR`): unit `h + 3` (the high half of the field `u64At us (h + 2)`) is the fvar's type. -/
theorem ty_of_tag2 {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat}
    (hl : LiveE st h) (ht : BitVec.setWidth 8 (us.getD h 0#32) = 2#8) :
    (us.getD (h + 3) 0#32).toNat = fvarTy st h := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [tag8F har hv] at ht
  cases e with
  | fvar i ty =>
    rw [fvarTy_of_fvar hv]
    have hf : FieldsOK2 us h (.e (.fvar i ty)) := fields_of_view2 har hv
    simp only [FieldsOK2] at hf
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have hfit := hwf.fits h ent he
    rw [hn] at hfit
    simp only [Node.fits, decide_eq_true_eq] at hfit
    have hty : ty < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf (echildF hwf.toWF hv).1
    have hi : i < 2 ^ 32 := by omega
    have e3 : (u64At us (h + 2)).extractLsb' 32 32 = us.getD (h + 3) 0#32 := ConLecheX86.Prove.Store.WordsU.u64At_hi us (h + 2)
    rw [← e3, hf, BitVec.extractLsb'_toNat, pack_toNat hi hty, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt hi, Nat.zero_add, Nat.mod_eq_of_lt hty]
  | _ => simp only [ConLecheX86.Prove.Store.tagOf] at ht; exact absurd ht (by decide)

/-- A tag byte other than 2: the handle is no fvar, its own type in the walk. -/
theorem ty_of_tagne {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} (hl : LiveE st h)
    (ht : ¬ BitVec.setWidth 8 (us.getD h 0#32) = 2#8) : fvarTy st h = h := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [tag8F har hv] at ht
  apply fvarTy_of_not hv
  intro i ty he
  subst he
  exact ht rfl

/-- **The split of a live node at the tag byte**: an fvar (tag 2), whose units reach `h + 4`, or a tag byte other
than 2. -/
theorem fvar_split {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    (BitVec.setWidth 8 (img.us.getD h 0#32) = 2#8 ∧ h + 4 ≤ img.us.length) ∨
      ¬ BitVec.setWidth 8 (img.us.getD h 0#32) = 2#8 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.mp hl
  by_cases hf : ∃ i ty, e = .fvar i ty
  · obtain ⟨i, ty, rfl⟩ := hf
    left
    refine ⟨by rw [tag8F hok.arena hv]; rfl, ?_⟩
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have hs : (h : Nat) + ent.node.units ≤ st.top := (hok.wf2.span h ent he).2
    have hw : 4 ≤ ent.node.units := by
      rw [hn]; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte]; omega
    have := hok.wf2.top_le
    rw [hok.arena.len]; omega
  · right
    rw [tag8F hok.arena hv]
    intro h2
    apply hf
    cases e with
    | fvar i ty => exact ⟨i, ty, rfl⟩
    | _ => simp only [ConLecheX86.Prove.Store.tagOf] at h2; exact absurd h2 (by decide)

section Proof

variable [XHost] (T : TierI)

/-- The tier's context at the tower `e` (`T.I` at `e = false`, `T.I_eq`). -/
noncomputable abbrev Ie (e : Bool) : IndCtx RState := indCtxK T.K T.I.checkConstantVal e

/-- **`structDomsG` with the model at the tower of the call** (the text's `defeq` runs at the tower word). -/
noncomputable def structDomsGe (nd : Nat) : Contract (KArgs T.V DomsA) :=
  rmC T.V { regs := DomsA.regs, res := resB,
            xcells := fun x => IbList x.F (u32s x.fvs) ∗ IbList x.G (u32s x.gs),
            xacc := fun x => RdOK x.F (4 * x.fvs.length) ∧ RdOK x.G (4 * x.gs.length), need := nd }
    (fun x fe e => @structDomsM RState (Ie T e) x.mode fe x.off x.fvs x.gs x.n) fuelTop

omit [XHost] in
/-- At the plain tower the model is `structDomsG`'s. -/
theorem structDomsGe_model_false (mode : ConLeche.CheckMode) (fe : EnvV) (off : Nat) (fvs gs : List Handle)
    (n : Nat) : @structDomsM RState (Ie T false) mode fe off fvs gs n = @structDomsM RState T.I mode fe off fvs gs n := by
  rw [Ie, ← T.I_eq]

/-- The model's run of `structDomsB` at the tower `e`. -/
noncomputable abbrev walkB (e : Bool) (x : DomsA) (fe : EnvV) (doms : List Handle) (j : Nat) : RM Bool :=
  @structDomsB RState (Ie T e) x.mode fe x.off x.fvs doms j

/-- The model's run of `structDomsM` at the tower `e`. -/
noncomputable abbrev walkM (e : Bool) (x : DomsA) (fe : EnvV) : RM Bool :=
  @structDomsM RState (Ie T e) x.mode fe x.off x.fvs x.gs x.n

inductive Cut (T : TierI) where
  | entry
  /-- the loop head: `r13 = j`, the model state, the image, `S_FUEL` -/
  | loop (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat)
  | a (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat)
  | b (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat)

/-- What holds at every cut after the entry, besides `r13`, `rdi`, `rsi` and the memory. -/
def Inv (y : KArgs T.V DomsA) (t : MachineData) (σj : RState) (xj : KImg T.V) (φj : Nat) (s : MachineData) :
    Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbp.toBitVec = y.a.F ∧ s.regs.r12.toBitVec = y.a.G ∧ s.regs.rbx.toBitVec.toNat = y.a.off ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  y.a.n ≤ y.a.fvs.length ∧ y.a.n ≤ y.a.gs.length ∧ (∀ h ∈ y.a.fvs, LiveE y.σ.store h) ∧
  (∀ h ∈ y.a.gs, LiveE y.σ.store h) ∧ y.a.off + y.a.n < 2 ^ 62 ∧
  KRep T.V y.fe xj σj ∧ KGeom T.V y.x xj ∧ y.σ.store.Ext σj.store ∧ φj ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σj.store y.x.img xj.img ∧ KAcc T.V y.S y.B xj ∧
  RdOK y.a.F (4 * y.a.fvs.length) ∧ RdOK y.a.G (4 * y.a.gs.length)

/-- The memory at every cut after the entry: the frame (return cell, the four saved words, the pad), the knot's
state at the image `xj` and fuel `φj`, the two lists, the stack area below the frame, the caller's frame. -/
def CutP (y : KArgs T.V DomsA) (R : SepProp) (ra : Int64) (t : MachineData) (xj : KImg T.V) (φj : Nat) :
    SepProp :=
  FrameCells ra t ∗
    ((KCells T.V y.S y.B xj ∗ KnotWords y.S y.lim φj y.e ∗
      (IbList y.a.F (u32s y.a.fvs) ∗ IbList y.a.G (u32s y.a.gs)) ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R)

/-- The memory of a region that reads the arena and the lists: all of it at the region's registers. -/
def RegA (y : KArgs T.V DomsA) (R : SepProp) (ra : Int64) (t : MachineData) (xj : KImg T.V) (φj : Nat)
    (s : MachineData) : SepProp :=
  FrameS ra t s.regs.rsp.toBitVec ∗
    (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec xj.img.us) ∗ KRestF T.V y.S y.B xj ∗ KnotWords y.S y.lim φj y.e ∗
      (IbList s.regs.rbp.toBitVec (u32s y.a.fvs) ∗ IbList s.regs.r12.toBitVec (u32s y.a.gs)) ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)

def cuts (y : KArgs T.V DomsA) (nd : Nat) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_check_struct_doms"
    | .loop .. => "ib_check_struct_doms__loop"
    | .a .. => "ib_check_struct_doms__a"
    | .b .. => "ib_check_struct_doms__b"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (structDomsGe T nd).args y s ∧ (structDomsGe T nd).acc y s
    | .loop j σj xj φj => fun s => Inv T y t σj xj φj s ∧ s.regs.r13.toBitVec.toNat = j ∧ j ≤ y.a.n ∧
        walkM T y.e y.a y.fe y.σ = walkB T y.e y.a y.fe (y.a.gs.map (fvarTy y.σ.store)) j σj
    | .a j σj xj φj => fun s => Inv T y t σj xj φj s ∧ s.regs.r13.toBitVec.toNat = j ∧ j < y.a.n ∧
        walkM T y.e y.a y.fe y.σ = walkB T y.e y.a y.fe (y.a.gs.map (fvarTy y.σ.store)) (j + 1) σj ∧
        s.regs.rdi.toBitVec.toNat = fvarTy σj.store (y.a.fvs.getD j 0)
    | .b j σj xj φj => fun s => Inv T y t σj xj φj s ∧ s.regs.r13.toBitVec.toNat = j ∧ j < y.a.n ∧
        walkM T y.e y.a y.fe y.σ = walkB T y.e y.a y.fe (y.a.gs.map (fvarTy y.σ.store)) (j + 1) σj ∧
        s.regs.rdi.toBitVec.toNat = fvarTy σj.store (y.a.fvs.getD j 0) ∧
        s.regs.rsi.toBitVec.toNat = fvarTy σj.store (y.a.gs.getD j 0)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((structDomsGe T nd).pre y t.noMem ∗ R))
    | .loop _ _ xj φj => fun _ => SepProp.Satisfies (CutP T y R ra t xj φj)
    | .a _ _ xj φj => fun _ => SepProp.Satisfies (CutP T y R ra t xj φj)
    | .b _ _ xj φj => fun _ => SepProp.Satisfies (CutP T y R ra t xj φj)
  meas
    | .entry => fun _ => 2 ^ 66
    | .loop j .. => fun _ => 3 * j
    | .a j .. => fun _ => 3 * j + 2
    | .b j .. => fun _ => 3 * j + 1

/-- The region memory of an arena-reading region gives the cut memory back. -/
theorem cut_of_regA {y : KArgs T.V DomsA} {R : SepProp} {ra : Int64} {t s : MachineData} {xj : KImg T.V}
    {φj : Nat} {m : DataMem} (hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64)
    (hB : y.B = s.regs.r15.toBitVec) (hbp : s.regs.rbp.toBitVec = y.a.F) (h12 : s.regs.r12.toBitVec = y.a.G)
    (hm : m ⊨ RegA T y R ra t xj φj s) : m ⊨ CutP T y R ra t xj φj := by
  unfold RegA at hm
  unfold CutP
  rw [← hB, hbp, h12] at hm
  have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [hb]; bv_omega
  rw [frame_rel hb, e40, KCells_eqF]
  exact SepProp.Satisfies.mono (by xent) hm

/-- The cut memory at the registers of an arena-reading region. -/
theorem regA_of_cut {y : KArgs T.V DomsA} {R : SepProp} {ra : Int64} {t s : MachineData} {xj : KImg T.V}
    {φj : Nat} (hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64)
    (hB : y.B = s.regs.r15.toBitVec) (hbp : s.regs.rbp.toBitVec = y.a.F) (h12 : s.regs.r12.toBitVec = y.a.G) :
    CutP T y R ra t xj φj ⊢ RegA T y R ra t xj φj s := by
  unfold RegA CutP
  have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [hb]; bv_omega
  rw [frame_rel hb, e40, KCells_eqF, hB, ← hbp, ← h12]
  xent

/-- **The return** (from the frame at the region's `rsp = b`): the model's run, the frame given back. -/
theorem sd_ret {nd : Nat} {y : KArgs T.V DomsA} {R : SepProp} {ra : Int64} {t st : MachineData} {b : BitVec 64}
    (v : Bool) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 40#64) (hneed : y.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : walkM T y.e y.a y.fe y.σ = .ok (v, σ')) (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep T.V y.fe x' σ') (hgeo : KGeom T.V y.x x') (hext : y.σ.store.Ext σ'.store) (hφ : φ' ≤ y.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img)
    (hm : st.dmem ⊨ FrameS ra t b ∗ ((KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗
      (IbList y.a.F (u32s y.a.fvs) ∗ IbList y.a.G (u32s y.a.gs)) ∗ memRegion y.lo (b.toNat - y.lo.toNat)) ∗ R)) :
    (structDomsGe T nd).Outcome 0 y R ra t ⟨st, ra⟩ := by
  have htl := t.regs.rsp.toBitVec.isLt
  have hbn : b.toNat + 40 < 2 ^ 64 := by
    have h1 := congrArg BitVec.toNat hb
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have := b.isLt
    omega
  refine rmC.out_ret T.V v σ' x' φ' ?_ hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  · rw [hrsp, hb]; bv_omega
  · rw [hb]
    refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
      (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
      (A := KCells T.V y.S y.B x') (B := KnotWords y.S y.lim φ' y.e)
      (C := IbList y.a.F (u32s y.a.fvs) ∗ IbList y.a.G (u32s y.a.gs)) (by rw [← hb]; omega) hbn
      (SepProp.Satisfies.mono ?_ hm)
    simp only [FrameS]
    xent

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {nd : Nat} (hnd : 48 ≤ nd) (y : KArgs T.V DomsA) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts T y nd R ra t).Region ((structDomsGe T nd).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hnf, hng, hlf, hlg, hoff⟩, hrep, hn,
    htop, hlo, hneed⟩, ⟨hacc, ⟨hxF, hxG⟩, harea⟩⟩ := hpre
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hneed' : y.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by
    have : y.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
    omega
  obtain ⟨hsr, hsw⟩ : StackAt 40 s.regs.rsp.toBitVec := harea.guard (by omega)
  have hlo' : y.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 40 ∗
    ((KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
      (IbList y.a.F (u32s y.a.fvs) ∗ IbList y.a.G (u32s y.a.gs)) ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [structDomsGe, rmC]
    rw [hrt, area_split40 (r := s.regs.rsp.toBitVec) hlo']
    xent
  xrun hk
  xcut (.loop y.a.n y.σ y.x y.φ)
  · refine ⟨⟨by rw [hrt], hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, hsi, hcx, ?_, ?_, by rw [hrt]; exact hal,
      by rw [hrt]; exact hneed', by rw [hrt]; exact harea, hlo, htop, hnf, hng, hlf, hlg, hoff, hrep, KGeom.refl _,
      Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hacc, hxF, hxG⟩, hdx, Nat.le_refl _, ?_⟩
    · rw [← hsaved.2.2.2.2.1]; exact h14
    · rw [← hsaved.2.2.2.2.2]; exact h15
    · exact @structDomsM_live RState (Ie T y.e) _ _ _ _ _ _ y.σ hlg
  · simp only [CutP, FrameCells]
    rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
    xsep hm
  · have := s.regs.rdx.toBitVec.isLt
    omega

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) {nd : Nat} (y : KArgs T.V DomsA) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) :
    (cuts T y nd R ra t).Region ((structDomsGe T nd).Outcome 0 y R ra t) (.loop j σj xj φj) := by
  xenter hk
  obtain ⟨hinv, h13, hjn, hrun⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h14, h15, hbp, h12, hbx, hS14, hB15, hal, hneed, harea, hlo, htop, hnf, hng, hlf, hlg,
    hoff, hrep, hgeo, hext, hφ, hext_pk, hacc, hxF, hxG⟩ := id hinv
  have hb := t_of_s hsp
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine Whnf.wpS_ent (P' := RegA T y R ra t xj φj s) (regA_of_cut T hb hB hbp h12) ?_
  simp only [RegA, FrameS]
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [hb] at hsr hsw
  have hBw : WrOK s.regs.r15.toBitVec (4 * xj.img.us.length) := hB ▸ hacc.1.2.1
  have hFr : RdOK s.regs.rbp.toBitVec (4 * (u32s y.a.fvs).length) := by rw [hbp, List.length_map]; exact hxF
  have hGr : RdOK s.regs.r12.toBitVec (4 * (u32s y.a.gs).length) := by rw [h12, List.length_map]; exact hxG
  have htl := t.regs.rsp.toBitVec.isLt
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40_toNat (by omega)
  rcases j with _ | j
  ·
    have hz : s.regs.r13.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h13)
    xrun hk
    all_goals try (exfalso; have hne : (s.regs.r13.toBitVec == 0#64) = false := by assumption
                   rw [hz] at hne; simp at hne)
    xend
    refine sd_ret T true σj xj φj hb hneed (by rfl) hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      (hrun.trans (@structDomsB_zero RState (Ie T y.e) _ _ _ _ _ σj)) rfl hrep hgeo hext hφ hext_pk ?_
    simp only [FrameS]
    rw [← hB, hbp, h12] at hm
    rw [KCells_eqF]
    exact SepProp.Satisfies.mono (by xent) hm
  ·
    have h1 : (s.regs.r13.toBitVec - 1#64).toNat = j := by
      have := s.regs.r13.toBitVec.isLt
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hjF : j < (u32s y.a.fvs).length := by rw [List.length_map]; omega
    have hjf : j < y.a.fvs.length := by omega
    have hla : LiveE σj.store (y.a.fvs.getD j 0) := (hlf _ (getD_mem hjf)).ext hext
    obtain ⟨-, ha3, -, -, ha32⟩ := live_factsF hrep.1 hla
    have hA : (BitVec.setWidth 64 ((u32s y.a.fvs).getD (s.regs.r13.toBitVec - 1#64).toNat 0#32)).toNat =
        y.a.fvs.getD j 0 := by
      rw [h1]; exact u32s_getD_toNat hjf ha32
    have hr1 : (18446744073709551615 + s.regs.r13.toBitVec.toNat) % 18446744073709551616 = j := by omega
    have hA' : (BitVec.setWidth 64 ((u32s y.a.fvs).getD
        ((18446744073709551615 + s.regs.r13.toBitVec.toNat) % 18446744073709551616) 0#32)).toNat =
        y.a.fvs.getD j 0 := by
      rw [hr1]; exact u32s_getD_toNat hjf ha32
    rcases fvar_split hrep.1 hla with ⟨htag, h4⟩ | htag
    ·
      xrun hk
      all_goals try (exfalso; have hz : s.regs.r13.toBitVec = 0#64 := by assumption
                     rw [hz] at h13; simp at h13)
      ·
        rename_i hne
        exact absurd (show BitVec.setWidth 8 (xj.img.us.getD (y.a.fvs.getD j 0) 0#32) = 2#8 from htag)
          (by rw [← hA]; exact ne_of_beq_false hne)
      ·
        rename_i heq
        xcut (.a j σj xj φj)
        · refine ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hbx, hS14, hB15, hal, hneed, harea, hlo, htop, hnf, hng, hlf,
            hlg, hoff, hrep, hgeo, hext, hφ, hext_pk, hacc, hxF, hxG⟩, h1, by omega, hrun, ?_⟩
          have heq' : BitVec.setWidth 8 (xj.img.us.getD (y.a.fvs.getD j 0) 0#32) = 2#8 := by
            rw [← hA]; exact heq
          rw [hA, zx64_32]
          exact ty_of_tag2 hrep.1.wf2 hrep.1.arena hla heq'
        · exact cut_of_regA T hb hB hbp h12 hm
        · omega
    ·
      xrun hk
      all_goals try (exfalso; have hz : s.regs.r13.toBitVec = 0#64 := by assumption
                     rw [hz] at h13; simp at h13)
      ·
        rename_i hne
        xcut (.a j σj xj φj)
        · refine ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hbx, hS14, hB15, hal, hneed, harea, hlo, htop, hnf, hng, hlf,
            hlg, hoff, hrep, hgeo, hext, hφ, hext_pk, hacc, hxF, hxG⟩, h1, by omega, hrun, ?_⟩
          have hne' : ¬ BitVec.setWidth 8 (xj.img.us.getD (y.a.fvs.getD j 0) 0#32) = 2#8 := by
            rw [← hA]; exact ne_of_beq_false hne
          rw [hA]
          exact (ty_of_tagne hrep.1.arena hla hne').symm
        · exact cut_of_regA T hb hB hbp h12 hm
        · omega
      ·
        rename_i heq
        exact absurd (show BitVec.setWidth 8 (xj.img.us.getD (y.a.fvs.getD j 0) 0#32) = 2#8 by rw [← hA]; exact heq) htag

set_option maxHeartbeats 8000000 in
theorem r_a {k : Nat} (hk : XInfixAt code k) {nd : Nat} (y : KArgs T.V DomsA) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) :
    (cuts T y nd R ra t).Region ((structDomsGe T nd).Outcome 0 y R ra t) (.a j σj xj φj) := by
  xenter hk
  obtain ⟨hinv, h13, hjn, hrun, hdi⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h14, h15, hbp, h12, hbx, hS14, hB15, hal, hneed, harea, hlo, htop, hnf, hng, hlf, hlg,
    hoff, hrep, hgeo, hext, hφ, hext_pk, hacc, hxF, hxG⟩ := id hinv
  have hb := t_of_s hsp
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine Whnf.wpS_ent (P' := RegA T y R ra t xj φj s) (regA_of_cut T hb hB hbp h12) ?_
  simp only [RegA, FrameS]
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [hb] at hsr hsw
  have hBw : WrOK s.regs.r15.toBitVec (4 * xj.img.us.length) := hB ▸ hacc.1.2.1
  have hFr : RdOK s.regs.rbp.toBitVec (4 * (u32s y.a.fvs).length) := by rw [hbp, List.length_map]; exact hxF
  have hGr : RdOK s.regs.r12.toBitVec (4 * (u32s y.a.gs).length) := by rw [h12, List.length_map]; exact hxG
  have htl := t.regs.rsp.toBitVec.isLt
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40_toNat (by omega)
  have hjG : j < (u32s y.a.gs).length := by rw [List.length_map]; omega
  have hjg : j < y.a.gs.length := by omega
  have hlb : LiveE σj.store (y.a.gs.getD j 0) := (hlg _ (getD_mem hjg)).ext hext
  obtain ⟨-, hb3, -, -, hb32⟩ := live_factsF hrep.1 hlb
  have hG : (BitVec.setWidth 64 ((u32s y.a.gs).getD s.regs.r13.toBitVec.toNat 0#32)).toNat = y.a.gs.getD j 0 := by
    rw [h13]; exact u32s_getD_toNat hjg hb32
  rcases fvar_split hrep.1 hlb with ⟨htag, h4⟩ | htag
  ·
    xrun hk
    ·
      rename_i hne
      exact absurd (show BitVec.setWidth 8 (xj.img.us.getD (y.a.gs.getD j 0) 0#32) = 2#8 from htag)
        (by rw [← hG]; exact ne_of_beq_false hne)
    ·
      rename_i heq
      xcut (.b j σj xj φj)
      · refine ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hbx, hS14, hB15, hal, hneed, harea, hlo, htop, hnf, hng, hlf,
          hlg, hoff, hrep, hgeo, hext, hφ, hext_pk, hacc, hxF, hxG⟩, h13, hjn, hrun, hdi, ?_⟩
        have heq' : BitVec.setWidth 8 (xj.img.us.getD (y.a.gs.getD j 0) 0#32) = 2#8 := by
          rw [← hG]; exact heq
        rw [hG, zx64_32]
        exact ty_of_tag2 hrep.1.wf2 hrep.1.arena hlb heq'
      · exact cut_of_regA T hb hB hbp h12 hm
      · omega
  ·
    xrun hk
    ·
      rename_i hne
      xcut (.b j σj xj φj)
      · refine ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hbx, hS14, hB15, hal, hneed, harea, hlo, htop, hnf, hng, hlf,
          hlg, hoff, hrep, hgeo, hext, hφ, hext_pk, hacc, hxF, hxG⟩, h13, hjn, hrun, hdi, ?_⟩
        have hne' : ¬ BitVec.setWidth 8 (xj.img.us.getD (y.a.gs.getD j 0) 0#32) = 2#8 := by
          rw [← hG]; exact ne_of_beq_false hne
        rw [hG]
        exact (ty_of_tagne hrep.1.arena hlb hne').symm
      · exact cut_of_regA T hb hB hbp h12 hm
      · omega
    ·
      rename_i heq
      exact absurd (show BitVec.setWidth 8 (xj.img.us.getD (y.a.gs.getD j 0) 0#32) = 2#8 by rw [← hG]; exact heq) htag

set_option maxHeartbeats 8000000 in
theorem r_b {k : Nat} (hk : XInfixAt code k) {nd : Nat}
    (hdefeq : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq")) (y : KArgs T.V DomsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) :
    (cuts T y nd R ra t).Region ((structDomsGe T nd).Outcome 0 y R ra t) (.b j σj xj φj) := by
  xenter hk
  obtain ⟨hinv, h13, hjn, hrun, hdi, hsi⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h14, h15, hbp, h12, hbx, hS14, hB15, hal, hneed, harea, hlo, htop, hnf, hng, hlf, hlg,
    hoff, hrep, hgeo, hext, hφ, hext_pk, hacc, hxF, hxG⟩ := id hinv
  have hb := t_of_s hsp
  have htl := t.regs.rsp.toBitVec.isLt
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40_toNat (by omega)
  have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [hb]; bv_omega
  refine Whnf.wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells T.V y.S y.B xj ∗
      KnotWords y.S y.lim φj y.e ∗ (IbList y.a.F (u32s y.a.fvs) ∗ IbList y.a.G (u32s y.a.gs)) ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · unfold CutP
    rw [frame_rel hb, e40]
    exact SepProp.entails_refl _
  simp only [FrameS]
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [hb] at hsr hsw
  have hjf : j < y.a.fvs.length := by omega
  have hjg : j < y.a.gs.length := by omega
  have hla : LiveE σj.store (y.a.fvs.getD j 0) := (hlf _ (getD_mem hjf)).ext hext
  have hlg0 : LiveE y.σ.store (y.a.gs.getD j 0) := hlg _ (getD_mem hjg)
  have hlb : LiveE σj.store (y.a.gs.getD j 0) := hlg0.ext hext
  have hTa := fvarTy_live hrep.1.wf hla
  have hTb := fvarTy_live hrep.1.wf hlb
  have hgT : fvarTy σj.store (y.a.gs.getD j 0) = fvarTy y.σ.store (y.a.gs.getD j 0) := fvarTy_ext hext hlg0
  have hdx : (s.regs.rbx.toBitVec + s.regs.r13.toBitVec).toNat = y.a.off + j := by
    rw [BitVec.toNat_add, hbx, h13]; omega
  xrun hk
  xcallK hdefeq with (⟨y.S, y.B, y.fe, xj, σj, φj, y.e, y.lo, y.lim,
      ⟨fvarTy σj.store (y.a.fvs.getD j 0), fvarTy y.σ.store (y.a.gs.getD j 0), y.a.off + j⟩⟩ : KArgs T.V HHD)
    (frame := F1)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => rw [h14]; exact hS14
  case h15 => rw [h15]; exact hB15
  case hregs =>
    refine ⟨hdi, hsi.trans hgT, hdx, hTa, ?_⟩
    rw [← hgT]; exact hTb
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ htop
  case htop => exact Nat.le_trans hφ htop
  case hlo => exact hlo
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 48) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of T.V hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt]
    have hstep := @structDomsB_succ RState (Ie T y.e) y.a.mode y.fe y.a.off y.a.fvs
      (y.a.gs.map (fvarTy y.σ.store)) j σj σ1 (y.a.fvs.getD j 0) (fvarTy y.σ.store (y.a.gs.getD j 0))
      (fvarTy σj.store (y.a.fvs.getD j 0)) v1 (getElem?_getD hjf) (doms_getElem? hjg)
      (@fvarTypeD_live RState (Ie T y.e) σj _ hla) hm1
    have hG1 : KGeom T.V y.x x1 := hgeo.trans hgeo1
    have hX1 : y.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ y.φ := Nat.le_trans hφ1 hφ
    xrun hk
    ·
      have hz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
      have hv := resB_true hres1 hz
      subst hv
      xcut (.loop j σ1 x1 φ1)
      · exact ⟨⟨hsp, rfl, hkept, h14, h15, hbp, h12, hbx, hS14, hB15, hal, hneed, harea, hlo, htop, hnf, hng, hlf,
          hlg, hoff, hrep1, hG1, hX1, hΦ1, hX1_pk, hacc.of_geom hgeo1, hxF, hxG⟩, h13, by omega,
          hrun.trans (hstep.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)))⟩
      · unfold CutP
        rw [frame_rel hb, e40]
        simp only [FrameS]
        exact SepProp.Satisfies.mono (by xent) hm
      · omega
    ·
      have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
      have hv := resB_false hres1 hz
      subst hv
      xend
      refine sd_ret T false σ1 x1 φ1 hb hneed rfl rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        (hrun.trans (hstep.trans (ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true)))) rfl hrep1 hG1 hX1 hΦ1 hX1_pk ?_
      simp only [FrameS]
      exact SepProp.Satisfies.mono (by xent) hm

/-- **`ib_check_struct_doms` meets `structDomsGe`** (the model at the tower of the call), on every host that holds
its code, at every placement `k`, for every need `nd ≥ 48`, when `defeq` meets its knot contract. -/
theorem structDomsGe_meets_code {k : Nat} (hk : XInfixAt code k) {nd : Nat} (hnd : 48 ≤ nd)
    (hdefeq : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq")) :
    (structDomsGe T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms") := by
  intro y R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T y nd R ra t).runs_label (fun
      | .entry => r_entry T hk hnd y R ra t
      | .loop j σj xj φj => r_loop T hk y R ra t j σj xj φj
      | .a j σj xj φj => r_a T hk y R ra t j σj xj φj
      | .b j σj xj φj => r_b T hk hdefeq y R ra t j σj xj φj) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- At the plain tower `structDomsGe`'s outcomes are `structDomsG`'s. -/
theorem structDomsGe_outcome_false {nd : Nat} {y : KArgs T.V DomsA} (he : y.e = false) (R : SepProp) (ra : Int64)
    (t : MachineData) : (structDomsGe T nd).Outcome 0 y R ra t = (structDomsG T nd).Outcome 0 y R ra t := by
  have hp : (structDomsGe T nd).post y = (structDomsG T nd).post y := by
    funext t1 s1
    simp only [structDomsGe, structDomsG, xa, rmC]
    rw [he, structDomsGe_model_false]
  unfold Contract.Outcome
  rw [hp]
  rfl

theorem structDoms_meets_code {k : Nat} (hk : XInfixAt code k) {nd : Nat} (hnd : 48 ≤ nd)
    (hdefeq : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq")) :
    (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms") := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hargs, he⟩ := hargs
  rw [← structDomsGe_outcome_false T he R ra t]
  exact structDomsGe_meets_code T hk hnd hdefeq y R ra t hcall hargs hacc hstk

/-- **`ib_check_struct_doms` meets its contract `structDomsG T nd`**, on every host that holds the text, at every placement `k`,
for every need `nd ≥ 48`, when `defeq` meets its knot contract at `T.V`, rank `knotFuel`. The statement of
`Stated.ib_check_struct_doms_meets`. -/
theorem ib_check_struct_doms_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_struct_doms k)
    (nd : Nat) (hnd : 48 ≤ nd)
    (hdq : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq")) :
    (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms") :=
  structDoms_meets_code T (ConLecheX86.F2.Prove.F11.Leaf.StructDomsCode.code_eq_text ▸ hk) hnd hdq

end Proof

end ConLecheX86.F2.Prove.F11.Leaf.StructDoms
