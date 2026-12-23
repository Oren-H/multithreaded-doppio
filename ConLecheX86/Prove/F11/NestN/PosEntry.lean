import ConLecheX86.Prove.F11.NestN.Pos
import ConLecheX86.Prove.F11.NestN.PosCalls
import ConLecheX86.Prove.F11.NestN.UniformK
import ConLecheX86.Prove.F11.G2.AbsSorts
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.NestN.PosExt
import ConLecheX86.Prove.F11.NestN.PosAbsSides
import ConLecheX86.Prove.F11.NestN.PosRoom
import ConLecheX86.Prove.F11.Leaf.FieldSortsModel
import ConLecheX86.Prove.F11.Nest.ROForms

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc OutsCells nkCode)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive AlA allocIC shCtors ShapeHdr AbsA absC)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA paramLevelsG)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.NestN.PosCode (code)

/-! ## The call rule of `ibWC` as a tactic, and two small heap facts -/

syntax "xcallIW " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIW $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIW _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15
      ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- A part of the memory rewritten in place. -/
theorem wpS_rw' [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P A B Rest : SepProp} (h1 : P ⊢ A ∗ Rest) (h2 : A ⊢ B)
    (h : wpS p Q E s (Satisfies (B ∗ Rest))) : wpS p Q E s (Satisfies P) :=
  wpS_conseq (fun _ hm => Satisfies.mono (entails_trans h1 (sepConj_mono_left h2)) hm) h

/-- The pure part of a callee's out, taken into the context. -/
theorem sat_pure_in4' {φ : Prop} {A B C D E G F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E)) ∗ G ∗ F) : φ ∧ m ⊨ A ∗ B ∗ C ∗ (D ∗ E) ∗ G ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_pure_left_comm D, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C, sepConj_pure_left_comm B,
    sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem wpS_pure_in4' [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B C D E' G F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ E') ∗ G ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E')) ∗ G ∗ F)) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure_in4' hm; h hφ m hm'

/-- The same with the pure fact LAST in the call's slot (`absSig.out = ⌜rt' = rt⌝` has nothing after it). -/
theorem wpS_pure_in4r [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B C D G F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ D ∗ G ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F)) := by
  rw [show (A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F)
      = (A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ SepProp.emp)) ∗ G ∗ F) from by rw [SepProp.sepConj_emp]]
  refine wpS_pure_in4' (fun hφ => ?_)
  rw [SepProp.sepConj_emp]
  exact h hφ

/-- The pure facts of `NctxFix` about its words. -/
def NcOK' [XHost] (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : Prop :=
  cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
    ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
    ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
    (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
    cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK C 88

/-- Its cells at those words. -/
def NcCells [XHost] (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : SepProp :=
  (C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
    HsRO (cw.getD 4 0#64) ctx.params ∗ NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes

/-- **The NCTX closed again** from its words and their facts. -/
theorem nctx_close [XHost] (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (hok : NcOK' C ctx holes cw) : NcCells C ctx holes cw ⊢ Nest.NctxFix C ctx holes := by
  unfold Nest.NctxFix
  exact Entails.sepExists_right cw (Entails.pure_right hok (SepProp.entails_refl _))

theorem wpS_nctx [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {X : BitVec 64} {ctx : NestCtx} {holes : List Handle}
    (hP : P ⊢ Nest.NctxFix X ctx holes ∗ F)
    (h : ∀ cw : List (BitVec 64), NcOK' X ctx holes cw →
      wpS p Q E s (Satisfies (NcCells X ctx holes cw ∗ F))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  unfold Nest.NctxFix at h1
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, hP1, hk⟩ := h1
  obtain ⟨cw, hcw⟩ := holds_sepExists_iff.1 hP1
  rw [sepConj_assoc, pure_sepConj] at hcw
  exact h cw hcw.1 m ⟨hh, hcw.2, hk⟩

/-- A callee whose model is `pure ()` leaves the model state as it was. -/
theorem pure_ok158 {v : Unit} {σ σ' : RState} (h : (pure () : RM Unit) σ = .ok (v, σ')) : σ' = σ := by
  change Except.ok ((), σ) = Except.ok (v, σ') at h
  cases h; rfl

/-- The OUTS array's size is a multiple of 8, so `ib_alloc`'s `round8` is the size itself. -/
theorem round8_16 (n : Nat) : round8 (16 * n) = 16 * n := by
  unfold round8; omega

/-! ## The model's run from its five store steps -/

section Model

variable {σ : Type} [IndCtx σ]

end Model

/-- **An existential cell in a `wpS` goal**: the witness comes out, the rest of the assertion stays
(`wpS_nctx`'s shape, for `∃∗ w, (X + 120) ↦₆₄ w` and for the OUTS words). -/
theorem wpS_exists [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {α : Type} {A : α → SepProp}
    (hP : P ⊢ (∃∗ x, A x) ∗ F)
    (h : ∀ x, wpS p Q E s (Satisfies (A x ∗ F))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, hP1, hk⟩ := h1
  obtain ⟨x, hx⟩ := holds_sepExists_iff.1 hP1
  exact h x m ⟨hh, hx, hk⟩

/-- **The OUTS array opened into the words `ib_abs_ctor_sorts` reads**, with
the pure facts `OutsW` and the kinds arrays parked beside them. -/
theorem wpS_outs_words [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {O : BitVec 64} {L : List (List NestFieldKind × Handle)}
    (hP : P ⊢ OutsCells O L ∗ F)
    (h : ∀ ow : List (BitVec 64), OutsW ow L →
      wpS p Q E s (Satisfies (((O ↦₆₄* ow) ∗ OutsKA ow L) ∗ F))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono
    (SepProp.entails_trans hP (sepConj_mono_left (outsCells_to_words L O))) hm
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, hP1, hk⟩ := h1
  obtain ⟨ow, hx⟩ := holds_sepExists_iff.1 hP1
  rw [sepConj_assoc, pure_sepConj] at hx
  exact h ow hx.1 m ⟨hh, hx.2, hk⟩

/-- `setz`'s byte as a number. -/
theorem setz_toNat158 (b : Bool) :
    ((0#64).replaceLow (BitVec.ofNat 8 b.toNat)).toNat = if b = true then 1 else 0 := by
  cases b <;> rfl

/-- `cmpl $1`'s equality test read as a number. -/
theorem beq_one158 {x : BitVec 32} : ((x == 1#32) = true) ↔ x.toNat = 1 := by
  constructor
  · intro h; rw [beq_iff_eq] at h; rw [h]; rfl
  · intro h; rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)

/-- **The CS array's one read-only chunk opened**: the words `cw`, the pure facts the
`ib_abs_ctor_sorts` ghost needs, and the chunk as `ROCells [(C, cw)]`. -/
theorem wpS_csRO [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {C : BitVec 64} {cs : List (CValH × Nat)}
    {Loc : BitVec 64 → List Handle → Prop}
    (hP : P ⊢ CsRO C cs Loc ∗ F)
    (h : ∀ cw : List (BitVec 64),
      (CsRep cs cw ∧ CsLps Loc cs cw ∧ ROAcc [(C, cw)]) →
      wpS p Q E s (Satisfies (ROCells [(C, cw)] ∗ F))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono
    (SepProp.entails_trans hP (sepConj_mono_left (PosAbs.csRO_chunk C cs Loc))) hm
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, hP1, hk⟩ := h1
  obtain ⟨cw, hx⟩ := holds_sepExists_iff.1 hP1
  rw [sepConj_assoc, pure_sepConj] at hx
  exact h cw hx.1 m ⟨hh, hx.2, hk⟩

/-! ## The entry region -/

section Region

variable [XHost] (T : TierI)

end Region

end ConLecheX86.Prove.F11.NestN.Nctx
