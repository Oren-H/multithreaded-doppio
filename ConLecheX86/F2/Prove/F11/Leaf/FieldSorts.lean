import ConLecheX86.F2.Prove.F11.Leaf.FieldSortsModel
import ConLecheX86.F2.Prove.F11.Leaf.FieldSortsCode
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KOut
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G4.P3Seeds
import ConLecheX86.F2.Prove.F11.G4.P1Binders
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Leaf.FieldSorts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf

namespace ConLecheX86.F2.Prove.F11.Leaf.FieldSorts
open_if_ns ConLecheX86.Prove.F11.Leaf.FieldSorts
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Leaf.FieldSortsCode (code)
open ConLecheX86.F2.Prove.F11.G4.P1 (kcells_eqB fvar_ty_word')

/-! ## Small lemmas -/

/-! ## The invariant -/

section Regions

/-- A live expression node lies inside the arena. A copy of store's `FamKey.live_factsF`, here so that this module does not import that routine. -/
theorem live_factsU {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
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

variable [XHost] (T : TierI) (c nd : Nat)

/-- The model's run of the fields `j - 1 .. 0`. -/
noncomputable abbrev runF (x : F7.KArgs T.V FieldA) (j : Nat) : RM Unit :=
  @checkStructFieldSortsIF2 RState T.I x.a.mode x.fe x.a.isProp x.a.large x.a.s x.a.nP x.a.fvs x.a.idx j

/-- The argument buffers. -/
abbrev XC (x : F7.KArgs T.V FieldA) : SepProp := IbList x.a.F (u32s x.a.fvs) ∗ IbList x.a.X (u32s x.a.idx)

/-- The frame below the return cell, `b` the `rsp` of the loop (the entry's `rsp` - 72): the return cell, the four
saved registers, the three local words at 32, 24, 16 (any), `X` at 8, the mode word at 0. -/
def FrameL (ra : Int64) (t : MachineData) (x : F7.KArgs T.V FieldA) (b : BitVec 64) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 32#64) 8 ∗
    memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗ ((b + 8#64) ↦₆₄ x.a.X) ∗
    (b ↦₆₄ BitVec.ofNat 64 x.a.modeWord)

/-- The frame at `ib_field_sorts__ty`: the word at 16 is the field's handle `w16`. -/
def FrameT (ra : Int64) (t : MachineData) (x : F7.KArgs T.V FieldA) (b w16 : BitVec 64) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 32#64) 8 ∗
    memRegion (b + 24#64) 8 ∗ ((b + 16#64) ↦₆₄ w16) ∗ ((b + 8#64) ↦₆₄ x.a.X) ∗
    (b ↦₆₄ BitVec.ofNat 64 x.a.modeWord)

/-- What holds at every cut after the entry, besides the state's registers: the entry's facts. -/
def Common (x : F7.KArgs T.V FieldA) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lo.toNat + (80 + c) ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
    x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ fuelTop ∧ F7.KAcc T.V x.S x.B x.x ∧
    RdOK x.a.F (4 * x.a.fvs.length) ∧ RdOK x.a.X (4 * x.a.idx.length) ∧ x.a.nF ≤ x.a.fvs.length ∧
    (∀ h ∈ x.a.fvs, LiveE x.σ.store h) ∧ LiveL x.σ.store x.a.s ∧ x.a.idx.length < 2 ^ 32 ∧
    (∀ h ∈ x.a.idx, h < 2 ^ 32) ∧ x.a.nP + x.a.nF < 2 ^ 62 ∧ x.e = false ∧ x.a.s < 2 ^ 32 ∧ x.σ.store.WF

/-- The registers of a cut after the entry. -/
def Regs (x : F7.KArgs T.V FieldA) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbx.toBitVec = x.a.F ∧
    s.regs.r13.toBitVec.toNat = x.a.nP ∧ s.regs.rbp.toBitVec.toNat = x.a.s

/-- The model state reached: its image, the store grew, the fuel did not rise. -/
def Reached (x : F7.KArgs T.V FieldA) (σj : RState) (xj : F7.KImg T.V) (φj : Nat) : Prop :=
  F7.KRep T.V x.fe xj σj ∧ F7.KGeom T.V x.x xj ∧ x.σ.store.Ext σj.store ∧ φj ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σj.store x.x.img xj.img

inductive Cut (V : F7.KView) where
  | entry
  /-- the loop head: the model state, the image, `S_FUEL` -/
  | loop (σj : RState) (xj : F7.KImg V) (φj : Nat)
  /-- `ib_field_sorts__ty`: the same, the field, the argument of `infer`, the word at `16(%rsp)` -/
  | ty (σj : RState) (xj : F7.KImg V) (φj : Nat) (fv a : Handle) (w16 : BitVec 64)

def cuts2 (x : F7.KArgs T.V FieldA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T.V) where
  lab | .entry => "ib_field_sorts" | .loop .. => "ib_field_sorts__loop" | .ty .. => "ib_field_sorts__ty"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fieldSortsG T nd).args x s ∧ (fieldSortsG T nd).acc x s
    | .loop σj xj φj => fun s => Regs T x t s ∧ Common T c x t ∧ s.regs.r12.toBitVec.toNat ≤ x.a.nF ∧
        runF T x x.a.nF x.σ = runF T x s.regs.r12.toBitVec.toNat σj ∧ Reached T x σj xj φj
    | .ty σj xj φj fv a w16 => fun s => Regs T x t s ∧ Common T c x t ∧ s.regs.r12.toBitVec.toNat < x.a.nF ∧
        runF T x x.a.nF x.σ = runF T x (s.regs.r12.toBitVec.toNat + 1) σj ∧ Reached T x σj xj φj ∧
        x.a.fvs[s.regs.r12.toBitVec.toNat]? = some fv ∧
        (@fvarTypeD RState T.I fv) σj = .ok (a, σj) ∧
        s.regs.rdi.toBitVec.toNat = a ∧ LiveE σj.store a ∧ w16.toNat = fv ∧ fv < 2 ^ 32
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((fieldSortsG T nd).pre x t.noMem ∗ R))
    | .loop _ xj φj => fun s => SepProp.Satisfies (FrameL T ra t x s.regs.rsp.toBitVec ∗
        ((F7.KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj x.e ∗ XC T x ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .ty _ xj φj _ _ w16 => fun s => SepProp.Satisfies (FrameT T ra t x s.regs.rsp.toBitVec w16 ∗
        ((F7.KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj x.e ∗ XC T x ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop .. => fun s => 2 * s.regs.r12.toBitVec.toNat + 1
    | .ty .. => fun s => 2 * s.regs.r12.toBitVec.toNat + 2

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hc : 80 + c ≤ nd) (x : F7.KArgs T.V FieldA) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts2 T c nd x R ra t).Region ((fieldSortsG T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hregs, hrep, hφn, hφt, hlim, hneed⟩, he⟩,
    ⟨hacc, hxacc, harea⟩⟩ := hpre
  obtain ⟨hdi, hsi, hdx, hcx, hr8, hr9, hnF, hfvs, hsl, hidx, hidx32, hnP⟩ := hregs
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have h72 : x.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ : StackAt 72 s.regs.rsp.toBitVec := harea.guard (by omega)
  refine ConLecheX86.Prove.F7.Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ ((F7.KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ XC T x ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [fieldSortsG, xa, F7.rmC]
    rw [show t.noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec from hrt, ConLecheX86.Prove.F11.Leaf.FieldSorts.area_split72 h72]
    xent
  have hs32 : x.a.s < 2 ^ 32 := by
    rw [← hcx]; exact BitVec.isLt _
  have hrsp : 72 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hrsp8 : s.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64 := harea.2.1
  have hsub : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  xrun hk
  xcut (.loop x.σ x.x x.φ)
  · refine ⟨?_, ?_, by omega, by rw [hsi], ?_⟩
    · unfold Regs
      refine ⟨?_, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, hdx, ?_⟩
      · show s.regs.rsp.toBitVec - 72#64 = t.regs.rsp.toBitVec - 72#64
        rw [hrt]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = x.a.s
        rw [BitVec.toNat_setWidth, hcx]
        exact Nat.mod_eq_of_lt (by omega)
    · unfold Common
      refine ⟨?_, ?_, by rw [hrt]; exact hal, by rw [hrt]; omega, by rw [hrt]; exact harea, hlim, hφt, hacc,
        hxacc.1, hxacc.2, hnF, hfvs, hsl, hidx, hidx32, hnP, he, hs32, hrep.1.wf⟩
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
    · exact ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
  · have e72 : s.regs.rsp.toBitVec - 72#64 + 72#64 = s.regs.rsp.toBitVec := by bv_omega
    have e64 : s.regs.rsp.toBitVec - 72#64 + 64#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have e56 : s.regs.rsp.toBitVec - 72#64 + 56#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have e48 : s.regs.rsp.toBitVec - 72#64 + 48#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
    have e40 : s.regs.rsp.toBitVec - 72#64 + 40#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
    have e16 : s.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec - 72#64 + 16#64 := by bv_omega
    have e8 : s.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec - 72#64 + 8#64 := by bv_omega
    have hr8' : s.regs.r8.toBitVec = BitVec.ofNat 64 x.a.modeWord := by
      rw [← hr8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e16, e8, ConLecheX86.Prove.F11.Leaf.FieldSorts.locals_split _ (by omega), hr8', hr9] at hm
    simp only [FrameL]
    rw [e72, e64, e56, e48, e40, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
    xsep hm
  · omega

/-! ## The loop head -/

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : F7.KArgs T.V FieldA) (R : SepProp) (ra : Int64)
    (t : MachineData) (σj : RState) (xj : F7.KImg T.V) (φj : Nat) :
    (cuts2 T c nd x R ra t).Region ((fieldSortsG T nd).Outcome 0 x R ra t) (.loop σj xj φj) := by
  xenter hk
  obtain ⟨hR, hC, hle, hrun, hre⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13, hbp⟩ := id hR
  obtain ⟨h14, h15, hal, hneed, harea, hlim, hφt, hacc, hrdF, hrdX, hnF, hfvs, hsl, hidx, hidx32, hnP, he, hs32,
    hwf⟩ := id hC
  obtain ⟨hrep, hgeo, hext, hφ, hext_pk⟩ := id hre
  have hlen : (u32s x.a.fvs).length = x.a.fvs.length := List.length_map _
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15s, h15]
  have hF : x.a.F = s.regs.rbx.toBitVec := hbx.symm
  have hsn : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 := by rw [hsp]; bv_omega
  have ht72 : 72 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have ht8 : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64 := harea.2.1
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by omega)
  have hsr' : RdOK s.regs.rsp.toBitVec 80 := by rw [hsp]; exact hsr
  have hsw' : WrOK s.regs.rsp.toBitVec 80 := by rw [hsp]; exact hsw
  have hrdF' : RdOK s.regs.rbx.toBitVec (4 * x.a.fvs.length) := by rw [← hF]; exact hrdF
  have haccj := hacc.of_geom hgeo
  have hBw : WrOK s.regs.r15.toBitVec (4 * xj.img.us.length) := by rw [← hB]; exact haccj.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * xj.img.us.length) := X86WP.RdOK.of_wr hBw
  simp only [FrameL, kcells_eqB]
  rw [show (X86WP.Heap.pointsToWords32 x.B xj.img.us) = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec xj.img.us) by rw [hB],
    show XC T x = (IbList s.regs.rbx.toBitVec (u32s x.a.fvs) ∗ IbList x.a.X (u32s x.a.idx)) by simp only [XC]; rw [hF]]
  xrun hk
  ·
    rename_i hz
    have hr0 : s.regs.r12.toBitVec.toNat ≠ 0 := by
      intro h0
      have : s.regs.r12.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simp [h0])
      rw [this] at hz; simp at hz
    obtain ⟨j, hj1⟩ : ∃ j, s.regs.r12.toBitVec.toNat = j + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hr0).symm⟩
    have hsub1 : (s.regs.r12.toBitVec - 1#64).toNat = j := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hjl : j < x.a.fvs.length := by omega
    obtain ⟨fv, hfj⟩ : ∃ fv, x.a.fvs[j]? = some fv := ⟨_, List.getElem?_eq_getElem hjl⟩
    have hfvm : fv ∈ x.a.fvs := List.mem_of_getElem? hfj
    have hlive : LiveE σj.store fv := (hfvs fv hfvm).ext hext
    obtain ⟨hf0, hf3, hwl, hfl, hf32⟩ := live_factsU hrep.1 hlive
    have hcell : (u32s x.a.fvs).getD j 0#32 = BitVec.ofNat 32 fv := by
      simp only [u32s, List.getD_eq_getElem?_getD, List.getElem?_map, hfj, Option.map_some, Option.getD_some]
    have hrdi : (BitVec.setWidth 64 ((u32s x.a.fvs).getD (s.regs.r12.toBitVec - 1#64).toNat 0#32)).toNat = fv := by
      rw [hsub1, hcell, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hrdi2 : ((u32s x.a.fvs).getD (s.regs.r12.toBitVec - 1#64).toNat 0#32).toNat = fv := by
      rw [hsub1, hcell, BitVec.toNat_ofNat]; omega
    have hidxj : (18446744073709551615 + s.regs.r12.toBitVec.toNat) % 18446744073709551616 = j := by omega
    have hrdi3 : (BitVec.setWidth 64 ((u32s x.a.fvs).getD
        ((18446744073709551615 + s.regs.r12.toBitVec.toNat) % 18446744073709551616) 0#32)).toNat = fv := by
      rw [hidxj, hcell, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
    have htag : (xj.img.us.getD fv 0#32).toNat % 256 = Store.tagOf (.e v) := ConLecheX86.F2.Prove.F11.viewE_tag hrep.1.arena hv
    have hv' : (@IndCtx.store RState T.I σj).viewE? fv = some v := by rw [T.store_eq]; exact hv
    xrun hk
    ·
      rename_i hne
      rw [hrdi] at hne
      have hnf : ∀ i ty, v ≠ .fvar i ty := by
        intro i ty hvi
        rw [hvi] at htag
        have h8 : BitVec.setWidth 8 (xj.img.us.getD fv 0#32) = 2#8 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; simpa [Store.tagOf] using htag
        rw [h8] at hne; exact absurd hne (by decide)
      have hfvD : (@fvarTypeD RState T.I fv) σj = .ok (fv, σj) := by
        letI := T.I; exact fvarTypeD_other hv' hnf
      xcut (.ty σj xj φj fv fv
        (BitVec.setWidth 64 ((u32s x.a.fvs).getD (BitVec.toNat (s.regs.r12.toBitVec - 1#64)) 0#32)))
      · refine ⟨?_, hC, ?_, ?_, hre, ?_, hfvD, hrdi, hlive, hrdi, hf32⟩
        · unfold Regs; exact ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13, hbp⟩
        · simp only [hsub1, hidxj]; omega
        · simp only [hsub1, hidxj]; rw [hrun, hj1]
        · simp only [hsub1, hidxj]; exact hfj
      · simp only [FrameT, kcells_eqB, XC]
        rw [← hB, ← hF] at hm
        xsep hm
      · simp only [hsub1, hidxj]; omega
    ·
      rename_i heq2
      rw [hrdi] at heq2
      have htag2 : Store.tagOf (.e v) = 2 := by
        have h1 := congrArg BitVec.toNat heq2
        rw [BitVec.toNat_setWidth] at h1
        have h2 : (2#8 : BitVec 8).toNat = 2 := rfl
        rw [h2] at h1
        omega
      obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by
        cases v <;> simp [Store.tagOf] at htag2 ⊢
      have hfld : xj.img.us.getD (fv + 3) 0#32 = BitVec.ofNat 32 ty := fvar_ty_word' hrep.1 hv
      obtain ⟨htyl, hty3⟩ := echildF hrep.1.wf hv
      have hi32 := ConLecheX86.Prove.F11.Leaf.FieldSorts.fvar_idx_lt hrep.1.wf hv
      have hty32 : ty < 2 ^ 32 :=
        Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hty3) hf32
      have hfvD : (@fvarTypeD RState T.I fv) σj = .ok (ty, σj) := by
        letI := T.I; exact fvarTypeD_fvar hv'
      have hsp4 : fv + 4 ≤ xj.img.us.length :=
        ConLecheX86.F2.Prove.F11.G4.P1.fvar_span hrep.1 hv (by simp [ConLecheX86.Prove.Store.tagOf])
      have hb3 : (BitVec.setWidth 64 ((u32s x.a.fvs).getD (BitVec.toNat (s.regs.r12.toBitVec - 1#64)) 0#32)).toNat + 3 <
          xj.img.us.length := by
        rw [hrdi]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hsp4
      xrun hk
      xcut (.ty σj xj φj fv ty
        (BitVec.setWidth 64 ((u32s x.a.fvs).getD (BitVec.toNat (s.regs.r12.toBitVec - 1#64)) 0#32)))
      · refine ⟨?_, hC, ?_, ?_, hre, ?_, hfvD, ?_, htyl, hrdi, hf32⟩
        · unfold Regs; exact ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13, hbp⟩
        · simp only [hsub1, hidxj]; omega
        · simp only [hsub1, hidxj]; rw [hrun, hj1]
        · simp only [hsub1, hidxj]; exact hfj
        · rw [hrdi, hfld, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hty32,
            Nat.mod_eq_of_lt (Nat.lt_trans hty32 (by decide))]
      · simp only [FrameT, kcells_eqB, XC]
        rw [← hB, ← hF] at hm
        xsep hm
      · simp only [hsub1, hidxj]; omega
  ·
    rename_i hz
    xend
    have hr0 : s.regs.r12.toBitVec.toNat = 0 := by rw [hz]; rfl
    refine ConLecheX86.Prove.F11.Leaf.FieldSorts.out_xa (ConLecheX86.F2.Prove.F7.rmC.out_ret T.V () σj xj φj ?_ hdf ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept
      ⟨?_, trivial, hrep, hgeo, hext, hφ, hext_pk⟩ ?_)
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsn]; bv_omega
    · show runF T x x.a.nF x.σ = .ok ((), σj)
      rw [hrun, hr0]; rfl
    · rw [← hB, ← hF] at hm
      rw [hsn, kcells_eqB]
      exact ConLecheX86.Prove.F11.Leaf.FieldSorts.ret_mem72 (b := s.regs.rsp.toBitVec) (lo := x.lo) (by omega) (by omega) hm

/-! ## The field's type: `infer`, `ensure_sort`, the level check -/

set_option maxHeartbeats 4000000 in
theorem r_ty {k : Nat} (hk : XInfixAt code k)
    (hinfer : (F7.inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hleq : (lvlLeqK T c).Meets 0 (Kraken.Labels.label! "lvl_leq"))
    (heqv : (lvlEquivK T c).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hz : (mkLZeroK T c).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hhas : (lpsHasK T c).Meets 0 (Kraken.Labels.label! "lps_has"))
    (x : F7.KArgs T.V FieldA) (R : SepProp) (ra : Int64) (t : MachineData) (σj : RState) (xj : F7.KImg T.V) (φj : Nat)
    (fv a : Handle) (w16 : BitVec 64) :
    (cuts2 T c nd x R ra t).Region ((fieldSortsG T nd).Outcome 0 x R ra t) (.ty σj xj φj fv a w16) := by
  xenter hk
  obtain ⟨hR, hC, hlt, hrun, hre, hfj, hfvD, hdi, hla, hw16, hf32⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h14s, h15s, hbx, h13, hbp⟩ := id hR
  obtain ⟨h14, h15, hal, hneed, harea, hlim, hφt, hacc, hrdF, hrdX, hnF, hfvs, hsl, hidx, hidx32, hnP, he, hs32,
    hwf⟩ := id hC
  obtain ⟨hrep, hgeo, hext, hφ, hext_pk⟩ := id hre
  have hsn : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 := by rw [hsp]; bv_omega
  have ht72 : 72 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have ht8 : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64 := harea.2.1
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by omega)
  have hsr' : RdOK s.regs.rsp.toBitVec 80 := by rw [hsp]; exact hsr
  have hsw' : WrOK s.regs.rsp.toBitVec 80 := by rw [hsp]; exact hsw
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have haccj := hacc.of_geom hgeo
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14s, h14]
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15s, h15]
  have hj : s.regs.r12.toBitVec.toNat < x.a.nF := hlt
  simp only [FrameT]
  xrun hk
  xcallK hinfer with (⟨x.S, x.B, x.fe, xj, σj, φj, x.e, x.lo, x.lim,
    (⟨a, false, x.a.nP + s.regs.r12.toBitVec.toNat⟩ : HFD)⟩ : F7.KArgs T.V HFD) (frame := F1)
  case hmem => simp only [F7.KAt]; xent
  case h14 => exact hS
  case h15 => exact hB'
  case hregs =>
    refine ⟨hdi, rfl, ?_, hla⟩
    show (s.regs.r13.toBitVec + s.regs.r12.toBitVec).toNat = x.a.nP + s.regs.r12.toBitVec.toNat
    rw [BitVec.toNat_add, h13]; omega
  case hrep => exact hrep
  case hn => show φj ≤ knotFuel; rw [← fuelTop_eq]; omega
  case htop => show φj ≤ fuelTop; omega
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact haccj
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.Prove.F11.Leaf.FieldSorts.out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14s h15s hkept (any_absorb (any_absorb hm')))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [F7.KAt]
    have hrep1' : F7.KRep T.V x.fe x1 σ1 := hrep1
    have hG1 : F7.KGeom T.V x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
    have hinf : T.I.infer x.fe (x.a.nP + s.regs.r12.toBitVec.toNat) a σj = .ok (v1, σ1) := by
      rw [T.infer_eq]; rw [he] at hm1; exact hm1
    obtain ⟨hv1r, hv1l⟩ := hres1
    xrun hk
    xcallK hes with (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim,
      (⟨v1, x.a.nP + s.regs.r12.toBitVec.toNat⟩ : HD)⟩ : F7.KArgs T.V HD) (frame := F2)
    case hmem => simp only [F7.KAt]; xent
    case h14 => exact hS
    case h15 => exact hB'
    case hregs =>
      refine ⟨hv1r, ?_, hv1l⟩
      show (s.regs.r13.toBitVec + s.regs.r12.toBitVec).toNat = x.a.nP + s.regs.r12.toBitVec.toNat
      rw [BitVec.toNat_add, h13]; omega
    case hrep => exact hrep1'
    case hn => show φ1 ≤ fuelTop; omega
    case htop => show φ1 ≤ fuelTop; omega
    case hlo => exact hlim
    case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc.of_geom hG1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.Prove.F11.Leaf.FieldSorts.out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14s h15s hkept (any_absorb (any_absorb hm')))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [F7.KAt]
      have hrep2' : F7.KRep T.V x.fe x2 σ2 := hrep2
      have hG2 : F7.KGeom T.V x.x x2 := hG1.trans hgeo2
      have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
      have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
      have hes2 : T.I.ensureSort x.fe (x.a.nP + s.regs.r12.toBitVec.toNat) v1 σ1 = .ok (v2, σ2) := by
        rw [he] at hm2; exact hm2
      have hu2 : (σ2.store.decodeL v2).isSome := by
        rw [T.ensureSort_eq] at hes2; exact ensureSortK_decodes hes2 hrep2'.1.wf
      have hu32 : v2 < 2 ^ 32 := decodeL_lt32 hrep2'.1.wf hu2
      have hv2r : s2.regs.rax.toBitVec.toNat = v2 := hres2
      have hsl2 : (σ2.store.decodeL x.a.s).isSome := decodeL_isSome_ext hX2 (LiveL.decodes hwf hsl)
      xrun hk
      ·
        rename_i hpz
        have hp : x.a.isProp = false := ConLecheX86.Prove.F11.Leaf.FieldSorts.prop_false hpz
        xcallK hleq with (⟨x.S, x.B, x.fe, x2, σ2, φ2, x.e, x.lo, x.lim, (⟨v2, x.a.s⟩ : LuArgs)⟩ :
          F7.KArgs T.V LuArgs) (frame := F3)
        case hmem => simp only [F7.KAt]; xent
        case h14 => exact hS
        case h15 => exact hB'
        case hregs => exact ⟨zx32 hv2r hu32, zx32 hbp hs32, hu2, hsl2⟩
        case hrep => exact hrep2'
        case hn => show φ2 ≤ fuelTop; omega
        case htop => show φ2 ≤ fuelTop; omega
        case hlo => exact hlim
        case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hacc => exact hacc.of_geom hG2
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.Prove.F11.Leaf.FieldSorts.out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14s h15s hkept (any_absorb (any_absorb hm')))))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [F7.KAt]
          have hrep3' : F7.KRep T.V x.fe x3 σ3 := hrep3
          have hG3 : F7.KGeom T.V x.x x3 := hG2.trans hgeo3
          have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
          have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
          have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
          have hres3' : (BitVec.setWidth 32 s3.regs.rax.toBitVec).toNat = ob3K v3 := hres3
          xrun hk
          ·
            rename_i h1
            have hob : v3 = some true := ConLecheX86.Prove.F11.Leaf.FieldSorts.ob_true hres3' h1
            subst hob
            have hrun3 : runF T x x.a.nF x.σ = runF T x s.regs.r12.toBitVec.toNat σ3 := by
              letI := T.I
              rw [hrun]; exact cfs_leq hfj hfvD hinf hes2 hp hm3
            xcut (.loop σ3 x3 φ3)
            · exact ⟨⟨hsp, rfl, hkept, h14s, h15s, hbx, h13, hbp⟩, hC, Nat.le_of_lt hj, hrun3,
                ⟨hrep3', hG3, hX3, hΦ3, hX3_pk⟩⟩
            · have hm' := ConLecheX86.Prove.F11.Leaf.FieldSorts.weaken_cell (a := s.regs.rsp.toBitVec + 16#64) (v := w16) hm (by xent)
              simp only [FrameL]
              xsep hm'
            · omega
          · xend
            exact ConLecheX86.Prove.F11.Leaf.FieldSorts.out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end T.V ConLecheX86.Prove.Exit.GiveUp.decline h14s h15s rfl hkept
              (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent)))
          · xend
            exact ConLecheX86.Prove.F11.Leaf.FieldSorts.out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end T.V ConLecheX86.Prove.Exit.GiveUp.reject h14s h15s rfl hkept
              (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent)))
      ·
        rename_i _ hpz _ hlz
        have hp : x.a.isProp = true := ConLecheX86.Prove.F11.Leaf.FieldSorts.prop_true hpz
        have hl : x.a.large = false := ConLecheX86.Prove.F11.Leaf.FieldSorts.large_false hlz
        have hrun2 : runF T x x.a.nF x.σ = runF T x s.regs.r12.toBitVec.toNat σ2 := by
          letI := T.I
          rw [hrun]; exact cfs_small hfj hfvD hinf hes2 hp hl
        xcut (.loop σ2 x2 φ2)
        · exact ⟨⟨hsp, rfl, hkept, h14s, h15s, hbx, h13, hbp⟩, hC, Nat.le_of_lt hj, hrun2,
            ⟨hrep2', hG2, hX2, hΦ2, hX2_pk⟩⟩
        · have hm' := ConLecheX86.Prove.F11.Leaf.FieldSorts.weaken_cell (a := s.regs.rsp.toBitVec + 16#64) (v := w16) hm (by xent)
          simp only [FrameL]
          xsep hm'
        · omega
      ·
        rename_i _ hpz _ hlz
        have hp : x.a.isProp = true := ConLecheX86.Prove.F11.Leaf.FieldSorts.prop_true hpz
        have hl : x.a.large = true := ConLecheX86.Prove.F11.Leaf.FieldSorts.large_true hlz
        xcallK hz with (⟨x.S, x.B, x.fe, x2, σ2, φ2, x.e, x.lo, x.lim, (⟨⟩ : U0)⟩ : F7.KArgs T.V U0) (frame := F4)
        case hmem => simp only [F7.KAt]; xent
        case h14 => exact hS
        case h15 => exact hB'
        case hregs => trivial
        case hrep => exact hrep2'
        case hn => show φ2 ≤ fuelTop; omega
        case htop => show φ2 ≤ fuelTop; omega
        case hlo => exact hlim
        case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hacc => exact hacc.of_geom hG2
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.Prove.F11.Leaf.FieldSorts.out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14s h15s hkept
            (any_absorb (any_absorb (any_absorb hm'))))))
        case hret =>
          intro s4 z σ3 x3 φ3 hm4 hres4 hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [F7.KAt]
          have hrep3' : F7.KRep T.V x.fe x3 σ3 := hrep3
          have hG3 : F7.KGeom T.V x.x x3 := hG2.trans hgeo3
          have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
          have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
          have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
          have hzr : s4.regs.rax.toBitVec.toNat = z := hres4.1
          have hzl : LiveL σ3.store z := hres4.2
          have hz32 : z < 2 ^ 32 := LiveL.lt32 hrep3'.1.wf hzl
          have hzd := LiveL.decodes hrep3'.1.wf hzl
          have hu3 : (σ3.store.decodeL v2).isSome := decodeL_isSome_ext hext3 hu2
          have hz0 : (@zeroLevelF2 RState T.I) σ2 = .ok (z, σ3) := hm4
          xrun hk
          xcallK heqv with (⟨x.S, x.B, x.fe, x3, σ3, φ3, x.e, x.lo, x.lim, (⟨v2, z⟩ : LuArgs)⟩ :
            F7.KArgs T.V LuArgs) (frame := F5)
          case hmem => simp only [F7.KAt]; xent
          case h14 => exact hS
          case h15 => exact hB'
          case hregs => exact ⟨zx32 hv2r hu32, zx32 hzr hz32, hu3, hzd⟩
          case hrep => exact hrep3'
          case hn => show φ3 ≤ fuelTop; omega
          case htop => show φ3 ≤ fuelTop; omega
          case hlo => exact hlim
          case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
          case hacc => exact hacc.of_geom hG3
          case hxacc => trivial
          case harea => exact harea8
          case hal => exact hal0
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.Prove.F11.Leaf.FieldSorts.out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14s h15s hkept
              (any_absorb (any_absorb (any_absorb hm'))))))
          case hret =>
            intro s5 ob σ4 x4 φ4 hm5 hres5 hrep4 hgeo4 hext4 hφ4 hext4_pk
            simp only [F7.KAt]
            have hrep4' : F7.KRep T.V x.fe x4 σ4 := hrep4
            have hG4 : F7.KGeom T.V x.x x4 := hG3.trans hgeo4
            have hX4 : x.σ.store.Ext σ4.store := hX3.trans hext4
            have hX4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4 hX3_pk hext4_pk)
            have hΦ4 : φ4 ≤ x.φ := Nat.le_trans hφ4 hΦ3
            have hres5' : (BitVec.setWidth 32 s5.regs.rax.toBitVec).toNat = ob3K ob := hres5
            have heq5 : (@lvlEq? RState T.I v2 z) σ3 = .ok (ob, σ4) := hm5
            xrun hk
            ·
              rename_i h1
              have hob : ob = some true := ConLecheX86.Prove.F11.Leaf.FieldSorts.ob_true hres5' h1
              subst hob
              have hrun4 : runF T x x.a.nF x.σ = runF T x s.regs.r12.toBitVec.toNat σ4 := by
                letI := T.I
                rw [hrun]; exact cfs_large hfj hfvD hinf hes2 hp hl hz0 heq5 (by simp)
              xcut (.loop σ4 x4 φ4)
              · exact ⟨⟨hsp, rfl, hkept, h14s, h15s, hbx, h13, hbp⟩, hC, Nat.le_of_lt hj, hrun4,
                  ⟨hrep4', hG4, hX4, hΦ4, hX4_pk⟩⟩
              · have hm' := ConLecheX86.Prove.F11.Leaf.FieldSorts.weaken_cell (a := s.regs.rsp.toBitVec + 16#64) (v := w16) hm (by xent)
                have hm'' := ConLecheX86.Prove.F11.Leaf.FieldSorts.weaken_cell (a := s.regs.rsp.toBitVec + 24#64) (v := s2.regs.rax.toBitVec) hm'
                  (by xent)
                simp only [FrameL]
                xsep hm''
              · omega
            ·
              xcallK hhas with (⟨x.S, x.B, x.fe, x4, σ4, φ4, x.e, x.lo, x.lim, (⟨x.a.X, x.a.idx, fv⟩ : XH)⟩ :
                F7.KArgs T.V XH) (frame := F6)
              case hmem => simp only [F7.KAt]; xent
              case h14 => exact hS
              case h15 => exact hB'
              case hregs =>
                refine ⟨rfl, ConLecheX86.Prove.F11.Leaf.FieldSorts.mode_hi x.a hidx, ?_, hidx, hidx32⟩
                show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 w16))).toNat = fv
                have h1 : fv % 2 ^ 32 = fv := Nat.mod_eq_of_lt hf32
                have h2 : fv % 2 ^ 64 = fv := Nat.mod_eq_of_lt (Nat.lt_trans hf32 (by decide))
                simp only [BitVec.toNat_setWidth, hw16, h1, h2]
              case hrep => exact hrep4'
              case hn => show φ4 ≤ fuelTop; omega
              case htop => show φ4 ≤ fuelTop; omega
              case hlo => exact hlim
              case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
              case hacc => exact hacc.of_geom hG4
              case hxacc => exact hrdX
              case harea => exact harea8
              case hal => exact hal0
              case hdf => first | rfl | exact hdf
              case hend =>
                intro ra' a' s' hg' hm'
                exact Runs.done (Or.inl (ConLecheX86.Prove.F11.Leaf.FieldSorts.out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14s h15s hkept
                  (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent)))))
              case hret =>
                intro s6 b σ5 x5 φ5 hm6 hres6 hrep5 hgeo5 hext5 hφ5 hext5_pk
                simp only [F7.KAt]
                have h6 : (Except.ok (x.a.idx.contains fv, σ4) : Except Stop (Bool × RState)) = .ok (b, σ5) := hm6
                simp only [Except.ok.injEq, Prod.mk.injEq] at h6
                obtain ⟨rfl, rfl⟩ := h6
                have hrep5' : F7.KRep T.V x.fe x5 σ4 := hrep5
                have hG5 : F7.KGeom T.V x.x x5 := hG4.trans hgeo5
                have hΦ5 : φ5 ≤ x.φ := Nat.le_trans hφ5 hΦ4
                have hres6' : s6.regs.rax.toBitVec.toNat = (x.a.idx.contains fv).toNat := hres6
                xrun hk
                ·
                  rename_i hb
                  have hcont : x.a.idx.contains fv = true := resB_true hres6' hb
                  have hrun5 : runF T x x.a.nF x.σ = runF T x s.regs.r12.toBitVec.toNat σ4 := by
                    letI := T.I
                    rw [hrun]; exact cfs_large hfj hfvD hinf hes2 hp hl hz0 heq5 (by rw [hcont]; simp)
                  xcut (.loop σ4 x5 φ5)
                  · exact ⟨⟨hsp, rfl, hkept, h14s, h15s, hbx, h13, hbp⟩, hC, Nat.le_of_lt hj, hrun5,
                      ⟨hrep5', hG5, hX4, hΦ5,
                        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX4 hext5 hX4_pk hext5_pk)⟩⟩
                  · have hm' := ConLecheX86.Prove.F11.Leaf.FieldSorts.weaken_cell (a := s.regs.rsp.toBitVec + 16#64) (v := w16) hm (by xent)
                    have hm'' := ConLecheX86.Prove.F11.Leaf.FieldSorts.weaken_cell (a := s.regs.rsp.toBitVec + 24#64) (v := s2.regs.rax.toBitVec) hm'
                      (by xent)
                    simp only [FrameL, XC]
                    xsep hm''
                  · omega
                · xend
                  exact ConLecheX86.Prove.F11.Leaf.FieldSorts.out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end T.V ConLecheX86.Prove.Exit.GiveUp.reject h14s h15s rfl hkept
                    (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent)))

end Regions

/-! ## The theorem -/

/-- **`ib_field_sorts` meets `fieldSortsG T nd`** (`fieldSortsG T nd` at the plain tower) on every host that holds
its code, at every placement `k`, when the code at its six callees meets their contracts (need `c`, `80 + c ≤ nd`). -/
theorem ib_field_sorts_meets [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_field_sorts k)
    (c nd : Nat) (hnd : 80 + c ≤ nd)
    (hin : (F7.inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hlq : (lvlLeqK T c).Meets 0 (Kraken.Labels.label! "lvl_leq"))
    (hlz : (mkLZeroK T c).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hle : (lvlEquivK T c).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hlh : (lpsHasK T c).Meets 0 (Kraken.Labels.label! "lps_has")) :
    (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts") := by
  rw [← ConLecheX86.F2.Prove.F11.Leaf.FieldSortsCode.code_eq_text] at hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts2 T c nd x R ra t).runs_label (fun
    | .entry => r_entry T c nd hk hnd x R ra t
    | .loop σj xj φj => r_loop T c nd hk x R ra t σj xj φj
    | .ty σj xj φj fv a w16 => r_ty T c nd hk hin hes hlq hle hlz hlh x R ra t σj xj φj fv a w16) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Leaf.FieldSorts
