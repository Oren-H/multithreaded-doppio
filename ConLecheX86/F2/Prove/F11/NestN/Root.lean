import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.NestN.RootFlat
import ConLecheX86.F2.Prove.F11.NestN.RootCode
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Lend
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestN.Root
open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.F11.NestN (RtA)

open_if_ns ConLecheX86.F2.Prove.F11.NestN
open ConLecheX86.Prove.F11.Nest (NctxFix NsCells NsAcc nsOut nsOutR ProgRO OutsCells NFrame FrameCells ncsSig NCsA)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open X86WP.Loop

/-! ## Read-only views may be held twice -/

theorem ro_words32 (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => exact ROPlain.emp
  | cons v vs ih => exact (ROPlain.pointsTo32RO _ _).sepConj (ih _)

theorem ro_hs [XHost] (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ro_words32 _ _)

theorem dup3 {P : SepProp} (h : ROPlain P) : P ⊢ P ∗ (P ∗ P) :=
  entails_trans (Lend.dup h) (sepConj_mono_right (Lend.dup h))

/-- The copies the root hands on: the NCTX words (one for `ProgRO`), the names, the parameters and the holes
(for the FRAME and its FVMAP). -/
theorem entry_dups [XHost] (X : BitVec 64) (cw : List (BitVec 64)) (L1 L4 L9 : BitVec 64)
    (ns ps hs : List Handle) :
    (X ↦₆₄ᵣ* cw) ∗ HsRO L1 ns ∗ HsRO L4 ps ∗ HsRO L9 hs ⊢
      ((X ↦₆₄ᵣ* cw) ∗ HsRO L1 ns ∗ HsRO L4 ps ∗ HsRO L9 hs) ∗
      ((X ↦₆₄ᵣ* cw) ∗ HsRO L1 ns ∗ HsRO L4 ps ∗ HsRO L4 ps ∗ HsRO L9 hs ∗ HsRO L9 hs) := by
  refine entails_trans (sepConj_mono (Lend.dup (ROPlain.pointsToWords64RO X cw))
    (sepConj_mono (Lend.dup (ro_hs L1 ns)) (sepConj_mono (dup3 (ro_hs L4 ps)) (dup3 (ro_hs L9 hs))))) ?_
  exact Entails.of_eq

/-- A sub-assertion replaced inside a memory fact. -/
theorem sat_rw {m : Mem 64} {P A B Rest : SepProp} (hm : m ⊨ P) (h1 : P ⊢ A ∗ Rest) (h2 : A ⊢ B) :
    m ⊨ B ∗ Rest :=
  Satisfies.mono (entails_trans h1 (sepConj_mono_left h2)) hm

/-- A sub-assertion replaced inside the memory of a `wpS` goal. -/
theorem wpS_rw [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P A B Rest : SepProp} (h1 : P ⊢ A ∗ Rest) (h2 : A ⊢ B) (h : wpS p Q E s (Satisfies (B ∗ Rest))) :
    wpS p Q E s (Satisfies P) :=
  wpS_conseq (fun _ hm => sat_rw hm h1 h2) h

/-! ## The NCTX opened -/

/-- `NctxFix`'s facts about the words `cw`. -/
def NcOK [XHost] (X : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : Prop :=
  cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
      ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
      (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
      cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK X 88

/-! ## The root's 136 bytes of stack, word by word -/

theorem reg_step {r : BitVec 64} (n m : Nat) (hm : m = n + 8) (hn : m ≤ r.toNat) :
    memRegion (r - BitVec.ofNat 64 m) m =
      memRegion (r - BitVec.ofNat 64 m) 8 ∗ memRegion (r - BitVec.ofNat 64 n) n := by
  have hr := r.isLt
  subst hm
  have h := memRegion_split (r - BitVec.ofNat 64 (n + 8)) 8 n (by omega)
  rw [Nat.add_comm 8 n] at h
  rw [h]
  have e : r - BitVec.ofNat 64 (n + 8) + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e]

/-- **The stack area at the root's frame** (`[r - 136, r)`: seventeen words, the FRAME's sixteen and one of
alignment), the area below left to the callee. -/
theorem frame17 {lo r : BitVec 64} (h : lo.toNat + 136 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 136#64) 8 ∗ memRegion (r - 128#64) 8 ∗ memRegion (r - 120#64) 8 ∗ memRegion (r - 112#64) 8 ∗
      memRegion (r - 104#64) 8 ∗ memRegion (r - 96#64) 8 ∗ memRegion (r - 88#64) 8 ∗ memRegion (r - 80#64) 8 ∗
      memRegion (r - 72#64) 8 ∗ memRegion (r - 64#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 8 ∗
      memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 136#64).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 136) h]
  rw [reg_step 128 136 rfl (by omega), reg_step 120 128 rfl (by omega), reg_step 112 120 rfl (by omega),
    reg_step 104 112 rfl (by omega), reg_step 96 104 rfl (by omega), reg_step 88 96 rfl (by omega),
    reg_step 80 88 rfl (by omega), reg_step 72 80 rfl (by omega), reg_step 64 72 rfl (by omega),
    reg_step 56 64 rfl (by omega), reg_step 48 56 rfl (by omega), reg_step 40 48 rfl (by omega),
    reg_step 32 40 rfl (by omega), reg_step 24 32 rfl (by omega), reg_step 16 24 rfl (by omega),
    reg_step 8 16 rfl (by omega)]
  have e : r.toNat - 136 - lo.toNat = (r - 136#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]
  simp only [sepConj_assoc]

/-! ## The records the root hands to `ib_nest_ctors` -/

/-- **The FRAME the root builds**: `nestRoot`'s arguments of `nestCtors`: `hi = ctx.hiAt 0`,
the block's levels, the parameters, the names, the holes, fuel 0, the root flag. -/
def rootFr (ctx : NestCtx) (holes : List Handle) : NFrame :=
  { hi := ctx.hiAt 0, us := ctx.lvls, ds := ctx.params, names := ctx.names, holes := holes, fuel := 0, root := true }

theorem zx32_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

/-- The FRAME's sixteen words as the text stores them (`ib_nest_root.s`: `FR_CTX` .. `FR_ROOT`, then the FVMAP's
`FM_KIND` .. `FM_A4`), with the lists they name, ARE `FrameCells` of `rootFr`. -/
theorem root_frame [XHost] (r X : BitVec 64) (cw : List (BitVec 64)) (ctx : NestCtx) (holes : List Handle)
    (hk0 : (lo32 cw 0).toNat = ctx.names.length) (hnp0 : (hi32 cw 0).toNat = ctx.nP)
    (hpl : ctx.params.length = ctx.nP) (hhl : holes.length = ctx.names.length) (hlv : (hi32 cw 7).toNat = ctx.lvls)
    (hrd : RdOK (r - 136#64) 128) :
    ((r - 16#64) ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))) ∗
    ((r - 24#64) ↦₆₄ cw.getD 9 0#64) ∗
    ((r - 32#64) ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))) ∗
    ((r - 40#64) ↦₆₄ cw.getD 4 0#64) ∗ ((r - 48#64) ↦₆₄ 1#64) ∗ ((r - 56#64) ↦₆₄ 1#64) ∗
    ((r - 64#64) ↦₆₄ 0#64) ∗ ((r - 72#64) ↦₆₄ cw.getD 9 0#64) ∗
    ((r - 80#64) ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))) ∗
    ((r - 88#64) ↦₆₄ cw.getD 1 0#64) ∗
    ((r - 96#64) ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))) ∗
    ((r - 104#64) ↦₆₄ cw.getD 4 0#64) ∗
    ((r - 112#64) ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 7 0#64 >>> 32))) ∗
    ((r - 120#64) ↦₆₄ (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)))) ∗
    ((r - 128#64) ↦₆₄ (X + 80#64)) ∗ ((r - 136#64) ↦₆₄ X) ∗
    HsRO (cw.getD 4 0#64) ctx.params ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ HsRO (cw.getD 9 0#64) holes ∗
    HsRO (cw.getD 4 0#64) ctx.params ∗ HsRO (cw.getD 9 0#64) holes ⊢
    FrameCells (r - 136#64) X (X + 80#64) (rootFr ctx holes) := by
  have hk : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat = ctx.names.length := by
    rw [zx32_toNat, BitVec.ushiftRight_zero]; exact hk0
  have hn : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = ctx.nP := by
    rw [zx32_toNat]; exact hnp0
  have hl : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 7 0#64 >>> 32))).toNat = ctx.lvls := by
    rw [zx32_toNat]; exact hlv
  have hhi : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat = ctx.hiAt 0 := by
    have h1 := (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).isLt
    have h2 := (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)).isLt
    rw [BitVec.toNat_add, hk, hn]
    rw [zx32_toNat] at hk hn
    simp only [NestCtx.hiAt]
    omega
  have hfm : RdOK (r - 136#64 + 88#64) 40 := hrd.sub 88 40 (by omega)
  unfold FrameCells Rfv.FvOwn
  refine Entails.sepExists_right [X, X + 80#64,
    BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)),
    BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 7 0#64 >>> 32)), cw.getD 4 0#64,
    BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)), cw.getD 1 0#64,
    BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)), cw.getD 9 0#64, 0#64, 1#64] ?_
  refine entails_trans ?_ (pure_intro ⟨rfl, rfl, rfl, hhi, hl, hn.trans hpl.symm, hk, hhl, rfl, rfl, hrd⟩)
  simp only [sepConj_sepExists]
  refine Entails.sepExists_right [1#64, cw.getD 4 0#64, BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)),
    cw.getD 9 0#64, BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))] ?_
  simp only [sepConj_pure_left_comm]
  refine entails_trans ?_ (pure_intro ⟨rfl, rfl, hn.trans hpl.symm, hk.trans hhl.symm, hfm⟩)
  simp only [pointsToWords64_cons, pointsToWords64_nil, List.getD_cons_succ, List.getD_cons_zero, rootFr]
  xnormt
  xent

theorem root_frame_regs (st : Store) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (hnp0 : (hi32 cw 0).toNat = ctx.nP) (hpl : ctx.params.length = ctx.nP) (hlv : (hi32 cw 7).toNat = ctx.lvls)
    (hpar : ∀ d ∈ ctx.params, LiveE st d) (hfv : ConLecheX86.Prove.F11.Replace.FvMapOK st (.holeImg ctx [] 0))
    (cs : List (CValH × Nat)) (hcl : ∀ c ∈ cs, LiveE st c.1.type) (hho : ∀ h ∈ holes, (st.decodeE h).isSome) :
    (rootFr ctx holes).us < 2 ^ 32 ∧ (rootFr ctx holes).ds.length < 2 ^ 32 ∧
      (∀ d ∈ (rootFr ctx holes).ds, LiveE st d) ∧
      ConLecheX86.Prove.F11.Replace.FvMapOK st (.holeImg ctx ([] : List NestHole) ([] : List NestHole).length) ∧
      (st.viewLs? (rootFr ctx holes).us).isSome ∧ (∀ c ∈ cs, LiveE st c.1.type) ∧
      ConLecheX86.Prove.F11.Replace.FvMapOK st (.keyMap (rootFr ctx holes).ds (rootFr ctx holes).holes) := by
  refine ⟨?_, ?_, hpar, hfv, ?_, hcl, ?_⟩
  rotate_left 2
  ·
    have hd := hfv.2.2.1
    show (st.viewLs? ctx.lvls).isSome
    unfold Store.decodeLs at hd
    cases hv : st.viewLs? ctx.lvls <;> simp_all
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hfv.2.2.2.1 y h
    · exact hho y h
  · show ctx.lvls < 2 ^ 32
    rw [← hlv]; exact (hi32 cw 7).isLt
  · show ctx.params.length < 2 ^ 32
    rw [hpl, ← hnp0]; exact (hi32 cw 0).isLt

/-- The NCTX closed again at its words. -/
theorem close_nctx [XHost] (X : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (hok : NcOK X ctx holes cw) :
    (X ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
      HsRO (cw.getD 4 0#64) ctx.params ∗ Nest.NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
      HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes ⊢ NctxFix X ctx holes :=
  Entails.sepExists_right cw (pure_intro hok)

/-- The empty PROG at `NC_PROG0` (word 10 of the NCTX, `0`), read-only; the other words given up. -/
theorem close_prog [XHost] (X : BitVec 64) (cw : List (BitVec 64)) (hl : cw.length = 11)
    (h10 : cw.getD 10 0#64 = 0#64) (hrd : RdOK X 88) : (X ↦₆₄ᵣ* cw) ⊢ ProgRO (X + 80#64) [] ∗ anyHeap := by
  rw [WordList.wordsRO_cell X cw 10 (by omega)]
  have e : X + BitVec.ofNat 64 (8 * 10) = X + 80#64 := rfl
  rw [e]
  refine sepConj_mono ?_ (entails_anyHeap _)
  unfold ProgRO
  refine Entails.sepExists_right (cw.getD 10 0#64) (entails_trans ?_ (pure_intro ⟨by rw [h10]; rfl, hrd.sub 80 8 (by omega)⟩))
  rw [Nest.HolesNRO, sepConj_emp]
  exact Entails.refl _

/-! ## The frame given back -/

/-- Words written are bytes owned. -/
theorem words_region (ws : List (BitVec 64)) :
    ∀ (a : BitVec 64), 8 * ws.length ≤ 2 ^ 64 → (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws with
  | nil =>
    intro a _
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact Entails.refl _
  | cons w ws ih =>
    intro a h
    simp only [List.length_cons] at h
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 (8 * ws.length) (by omega)]
    exact sepConj_mono (pointsTo64_memRegion a w) (ih _ (by omega))

/-- A part replaced, the rest given up. -/
theorem ent_split {P A B Rest : SepProp} (h1 : P ⊢ A ∗ Rest) (h2 : A ⊢ B) : P ⊢ B ∗ anyHeap :=
  entails_trans h1 (sepConj_mono h2 (entails_anyHeap _))

/-- **The FRAME given back**: its 128 bytes owned again, the lists it named given up. -/
theorem frame_back [XHost] (F C P : BitVec 64) (fr : NFrame) :
    FrameCells F C P fr ⊢ memRegion F 128 ∗ anyHeap := by
  unfold FrameCells Rfv.FvOwn
  refine sepExists_elim fun fw => pure_elim fun ⟨hl, _⟩ => ?_
  simp only [sepConj_sepExists]
  refine sepExists_elim fun mw => ?_
  simp only [sepConj_pure_left_comm]
  refine pure_elim fun ⟨hml, _⟩ => ?_
  have e : memRegion F 128 = memRegion F (8 * fw.length) ∗ memRegion (F + 88#64) (8 * mw.length) := by
    rw [hl, hml]; exact memRegion_split F 88 40 (by decide)
  rw [e]
  exact ent_split (by xent) (sepConj_mono (words_region fw F (by omega)) (words_region mw _ (by omega)))

/-- The stack area at the return: the FRAME's 128 bytes, the alignment word, the area below. -/
theorem frame_area {lo r : BitVec 64} (h : lo.toNat + 136 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 136#64) 128 ∗ memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 136#64).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 136) h]
  have h2 : memRegion (r - BitVec.ofNat 64 136) 136 =
      memRegion (r - BitVec.ofNat 64 136) 128 ∗ memRegion (r - BitVec.ofNat 64 136 + BitVec.ofNat 64 128) 8 :=
    memRegion_split (r - BitVec.ofNat 64 136) 128 8 (by omega)
  have e : r - BitVec.ofNat 64 136 + BitVec.ofNat 64 128 = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e2 : r.toNat - 136 - lo.toNat = (r - 136#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [h2, e, e2, sepConj_assoc]

section Proof

variable [XHost] (T : TierI)

inductive Cut | entry

theorem croot_meets {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} (nd : Nat) {e : Int64} (h : (ConLecheX86.F2.Prove.F11.Nest.ncsCroot T EL nd).Meets 0 e) :
    (ConLecheX86.F2.Prove.F11.ibKWC T (ncsSig nd) (fun x : NCsA => NsCells x.C x.ns ∗ memRegion x.O (16 * x.cs.length))
      (fun x fe => @nestCtorsF2 RState T.I x.mode fe x.ctx x.fr.root x.fr.fuel x.prog x.fr.hi x.fr.us x.fr.ds
        x.fr.names x.fr.holes x.cs x.ns [])
      (fun a => (ConLecheX86.F2.Prove.F11.Nest.nestW T (fun y : NCsA => y.ns) a ∧ ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL a.a.lk a.x) ∧
        a.a.fr.root = true)).Meets 0 e :=
  fun x R ra t hcall hargs hacc hstk => h x R ra t hcall ⟨⟨hargs.1, hargs.2.1⟩, hargs.2.2⟩ hacc hstk

/-- The entry of `ib_nest_root`, the NCTX opened at its words `cw`, the copies of `entry_dups` beside the frame. -/
def cuts (x : IArgs T RtA) (cw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_nest_root"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rootC T).args x s ∧ (rootC T).acc x s ∧
        NcOK x.a.X x.a.ctx x.a.holes cw
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (KCells T.V x.S x.B x.x ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 (false.toNat)) ∗ IbRoom x.S x.rb x.rt x.rl ∗
          (x.a.X ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) x.a.ctx.names ∗ LpsRO (cw.getD 2 0#64) x.a.ctx.lps ∗
          HsRO (cw.getD 4 0#64) x.a.ctx.params ∗ Nest.NsRO (cw.getD 5 0#64) x.a.ctx.nIdxs ∗
          HsRO (cw.getD 6 0#64) (x.a.ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) x.a.holes ∗
          CsRO x.a.C x.a.css.flatten x.a.b.LpsL ∗ x.a.b.cells ∗ NsCells x.a.X x.a.ns ∗ memRegion x.a.O (16 * x.a.css.flatten.length) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (((x.a.X ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) x.a.ctx.names ∗ HsRO (cw.getD 4 0#64) x.a.ctx.params ∗
          HsRO (cw.getD 4 0#64) x.a.ctx.params ∗ HsRO (cw.getD 9 0#64) x.a.holes ∗
          HsRO (cw.getD 9 0#64) x.a.holes) ∗ R))
  meas
    | .entry => fun _ => 0

/-- The memory at the call, the NCTX opened and the copies made. -/
theorem pre_open (x : IArgs T RtA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hmem : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((rootC T).pre x t.noMem ∗ R)) :
    ∃ cw, NcOK x.a.X x.a.ctx x.a.holes cw ∧ (cuts T x cw R ra t).mem .entry t t.dmem := by
  have e : (rootC T).pre x t.noMem = KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb x.rt x.rl ∗ ((NctxFix x.a.X x.a.ctx x.a.holes ∗ CsRO x.a.C x.a.css.flatten x.a.b.LpsL ∗ x.a.b.cells) ∗
        (NsCells x.a.X x.a.ns ∗ memRegion x.a.O (16 * x.a.css.flatten.length))) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) := rfl
  rw [e] at hmem
  obtain ⟨hh, hh1, hh2⟩ := hmem
  simp only [NctxFix, KnotWords, LimitCell, FuelCell, TowerCell, sepExists_sepConj_left,
    sepExists_sepConj_right] at hh1
  obtain ⟨cw, hh1⟩ := hh1
  simp only [sepConj_assoc, sepConj_pure_left_comm] at hh1
  rw [pure_sepConj] at hh1
  obtain ⟨hok, hh1⟩ := hh1
  refine ⟨cw, hok, ?_⟩
  have hm2 : t.dmem ⊨ _ := ⟨hh, hh1, hh2⟩
  have hm3 := sat_rw hm2 (by xent) (entry_dups x.a.X cw (cw.getD 1 0#64) (cw.getD 4 0#64) (cw.getD 9 0#64)
    x.a.ctx.names x.a.ctx.params x.a.holes)
  show t.dmem ⊨ _
  rw [memRegion_zero] at hm3
  xsep hm3

set_option maxHeartbeats 16000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.NestN.RootCode.code k) (nd : Nat) (hnd : nd + 144 ≤ cStackSlack)
    {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} (hcs : (ConLecheX86.F2.Prove.F11.Nest.ncsCroot T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors"))
    (x : IArgs T RtA) (cw : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x cw R ra t).Region ((rootC T).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal,
      ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hn32, hcl, hpar, hfv, hho, hsl⟩, hrep, hφt, hlim, hneed, hroom⟩, hnw⟩,
    ⟨hka, hra, ⟨hnsa, hwo, hba, hbt, hbw⟩, harea⟩, hok⟩ := hpre
  obtain ⟨hcwl, hk0, hnp0, hpl, hnil, hfl, hhl, hlpl, hsort, hlv, hbd, hp0, hrdX⟩ := hok
  rw [← h14, ← hdi]
  rw [← hdi] at hrdX
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hka.1.1
  xrun hk
  case ht =>
    xend
    rw [rootC]
    exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_absorb (any_frame hm)))
  case h.hf.h =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h144 : x.lo.toNat + 144 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    have hrl := s.regs.rsp.toBitVec.isLt
    have hsub : (s.regs.rsp.toBitVec - 136#64).toNat = s.regs.rsp.toBitVec.toNat - 136 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [frame17 (by omega)]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by omega)
    have hrd136 : RdOK (s.regs.rsp.toBitVec - 136#64) 128 := fun j hj => hsr j (by omega)
    xrun hk
    refine wpS_rw (by xent) (root_frame s.regs.rsp.toBitVec s.regs.rdi.toBitVec cw x.a.ctx x.a.holes hk0 hnp0 hpl
      hhl hlv hrd136) ?_
    refine wpS_rw (by xent) (close_nctx s.regs.rdi.toBitVec x.a.ctx x.a.holes cw
      ⟨hcwl, hk0, hnp0, hpl, hnil, hfl, hhl, hlpl, hsort, hlv, hbd, hp0, hrdX⟩) ?_
    refine wpS_rw (by xent) (close_prog s.regs.rdi.toBitVec cw hcwl hp0 hrdX) ?_
    refine ConLecheX86.F2.Prove.F11.wpS_callKWC T
      (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ anyHeap ∗ R)
      (by xtgt) (croot_meets T nd hcs)
      (⟨s.regs.r14.toBitVec, x.B, x.fe, x.x, x.σ, x.φ, x.lo, x.lim, x.rb, x.rt, x.rl,
        ⟨x.a.mode, s.regs.rsp.toBitVec - 136#64, rootFr x.a.ctx x.a.holes, s.regs.rdi.toBitVec, x.a.ctx, x.a.holes,
          s.regs.rdi.toBitVec + 80#64, [], x.a.C, x.a.css.flatten, x.a.O, x.a.ns, .blk x.a.b⟩⟩ : IArgs T NCsA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      delta IAt ncsSig
      dsimp only
      simp only [Nest.CsLk, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => rfl
    case h15 => exact h15
    case hregs =>
      have hnm : (rootFr x.a.ctx x.a.holes).names.length < 2 ^ 59 := by
        show x.a.ctx.names.length < 2 ^ 59
        have h := (lo32 cw 0).isLt
        rw [hk0] at h
        omega
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := root_frame_regs x.σ.store x.a.ctx x.a.holes cw hnp0 hpl hlv hpar hfv
        x.a.css.flatten (fun c hc => (hcl.1 c hc).1) hho
      have hsum : x.a.ctx.nP + x.a.ctx.names.length + ([] : List NestHole).length < 2 ^ 64 := by
        have h1 := (hi32 cw 0).isLt; have h2 := (lo32 cw 0).isLt
        rw [hnp0] at h1; rw [hk0] at h2; simp only [List.length_nil]; omega
      have hhi : (rootFr x.a.ctx x.a.holes).hi < 2 ^ 63 := by
        have h1 := (hi32 cw 0).isLt; have h2 := (lo32 cw 0).isLt
        rw [hnp0] at h1; rw [hk0] at h2
        show x.a.ctx.nP + x.a.ctx.names.length + 0 < 2 ^ 63
        omega
      have hcs64 : 24 * x.a.css.flatten.length + 8 < 2 ^ 64 := by omega
      exact ⟨rfl, hsi, hdx, hcx, hcs64, hnm, r1, r2, r3, r4, r5, r6, r7, hsum, hsl, hhi⟩
    case hrep => exact hrep
    case htop => exact hφt
    case hlo => exact hlim
    case hneed =>
      show x.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 136#64).toNat
      rw [hsub]; unfold cStackSlack at hlim hnd; omega
    case hroom => exact hroom
    case hw =>
      exact ⟨⟨hnw, trivial⟩, rfl⟩
    case hacc => show KAcc T.V s.regs.r14.toBitVec x.B x.x; rw [h14]; exact hka
    case hracc => show IbRoomAcc s.regs.r14.toBitVec x.rt x.rl; rw [h14]; exact hra
    case hxacc => exact ⟨by show NsAcc s.regs.rdi.toBitVec; rw [hdi]; exact hnsa, hwo, (⟨hba, hbt, hbw⟩ : x.a.b.acc ∧ x.a.b.top ≤ x.a.b.bw.length ∧
      x.a.b.bb.toNat + 8 * x.a.b.bw.length < 2 ^ 64)⟩
    case harea =>
      show StackArea x.lo (s.regs.rsp.toBitVec - 136#64 - 8#64)
      have e : s.regs.rsp.toBitVec - 136#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 144 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rw [e]
      exact harea.below (by omega)
    case hal =>
      show (s.regs.rsp.toBitVec - 136#64).toNat % 16 = 0
      rw [hsub]; omega
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [rootC]
      refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept (any_absorb (any_absorb (any_absorb hm')))
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    case hret =>
      intro s' v σ' x' φ' rt' hM hres' hrep' hgeo' hka' hext' hφ' hext'_pk hrt' hroom' henv'
      obtain ⟨o, ns'⟩ := v
      simp only [IAt, ncsSig, nsOutR, Nest.CsLk]
      xrun hk
      xend
      rw [rootC]
      obtain ⟨outs, hroot, hflat, -⟩ := @nestRoot_of_flat RState T.I x.a.mode x.fe x.a.ctx x.a.holes x.a.css x.a.ns
        ns' o x.σ σ' hM
      refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T (outs, ns') σ' x' φ' rt' ?_ rfl hsaved hkept
        ⟨hroot, fun p hp => hres' p (hflat ▸ hp), hrep', hgeo', ?_, hext', hφ', hext'_pk, hrt', hroom'⟩ henv' ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      · show KAcc T.V x.S x.B x'
        rw [← h14]; exact hka'
      · simp only [rootSig]
        rw [← h14, ← hdi, ← hsp, hflat, frame_area (lo := x.lo) (r := s.regs.rsp.toBitVec) (by omega)]
        have hm1 := sat_rw hm (by xent) (frame_back (s.regs.rsp.toBitVec - 136#64) s.regs.rdi.toBitVec
          (s.regs.rdi.toBitVec + 80#64) (rootFr x.a.ctx x.a.holes))
        have hm2 := sat_rw hm1 (by xent) (pointsTo64_memRegion s.regs.rsp.toBitVec ra.toBitVec)
        have hm3 := sat_rw hm2 (by xent)
          (entails_anyHeap (anyHeap ∗ ProgRO (s.regs.rdi.toBitVec + 80#64) [] ∗ anyHeap))
        have hm4 := SepProp.Satisfies.drop_left hm3
        xsep hm4

/-- **`ib_nest_root` meets `rootC`** on every host that holds the file's code, at every placement `k`, whenever the
code at `ib_nest_ctors` meets `ncsCroot T nd` (`ncsC T nd` at the root frame) and `nd` leaves the root's 136 bytes
and the call's return slot inside the guard's slack. -/
theorem root_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.NestN.RootCode.code k) (nd : Nat) (hnd : nd + 144 ≤ cStackSlack)
    {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} (hcs : (ConLecheX86.F2.Prove.F11.Nest.ncsCroot T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors")) :
    (rootC T).Meets 0 (Kraken.Labels.label! "ib_nest_root") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨cw, hok, hmem'⟩ := pre_open T x R ra t hmem
  exact (cuts T x cw R ra t).runs_label (fun | .entry => r_entry T hk nd hnd hcs x cw R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hok⟩ hmem'

/-- **`ib_nest_root` meets its contract (THE RESULT).** -/
theorem root_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_root k) (nd : Nat)
    (hnd : nd + 144 ≤ cStackSlack) {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} (hcs : (ConLecheX86.F2.Prove.F11.Nest.ncsCroot T EL nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctors")) :
    (rootC T).Meets 0 (Kraken.Labels.label! "ib_nest_root") :=
  root_meets_code T (ConLecheX86.F2.Prove.F11.NestN.RootCode.code_eq_text ▸ hk) nd hnd hcs

end Proof

end ConLecheX86.F2.Prove.F11.NestN.Root
