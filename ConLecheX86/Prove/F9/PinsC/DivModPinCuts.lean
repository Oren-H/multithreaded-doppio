import ConLecheX86.Prove.F9.PinsC.PinsV
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.MkApp
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.Walk (MemoOK)
open ConLecheX86.Prove.F1.Decl (DeclCells)

namespace ConLecheX86.Prove.F9.PinsC.DivModPin

/-! ## The code -/

/-- **The core's store laws** (the concrete core: `rfl`; NatOpCertify's `CoreLaws` with the third law). -/
structure CoreLaws (C : CoreI) : Prop where
  ws : ∀ s : C.CS, C.withStore s (C.store s) = s
  sw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st
  ww : ∀ (s : C.CS) (st st' : Store), C.withStore (C.withStore s st) st' = C.withStore s st'

def GrowsExt [XHost] (A : ArmsI) : Prop :=
  ∀ (σ : DS A.C) (g : A.G) (σ' : DS A.C) (g' : A.G), A.Grows σ g σ' g' → (stO A σ).Ext (stO A σ')

/-! ## The model's data of a call and of a round -/

/-- The model's data fixed for the whole variant loop: the view, the literal flags, the operation's name and
its name handle, the stored value, the substituted statements, the inline handles. -/
structure MD where
  V : EnvV
  fl : Bool × Bool × Bool
  N : Name
  c : Handle
  val : Handle
  stS : List (List Handle × Handle)
  inl : Handle × Handle

/-- The variant loop from round `k` (M4a's `divModLoopH`). -/
abbrev loopM (C : CoreI) (d : MD) (k : Nat) (pst : Pins.PinSt) (pins : List NatOpPinSet) : WM C.CS Pins.PinSt :=
  NatPins.divModLoopH C d.V d.fl d.N d.c d.val d.stS d.inl k pst pins

variable [XHost] (A : ArmsI)

abbrev ciOf (cv : CValH) (v : Handle) (hh : ReducibilityHint) : CInfoH := .defnInfo cv v hh

/-! ## The frame -/

/-- The frame's base at every cut: `rsp` after the four pushes and `subq $104`. -/
abbrev fpOf (t : MachineData) : BitVec 64 := t.regs.rsp.toBitVec - 136#64

/-- The op block's offset in a record (R0 `PS_OP + PS_OPB f`). -/
abbrev offOf (f : Nat) : BitVec 64 := BitVec.ofNat 64 (128 + 128 * f)

/-! ## What every cut after the entry keeps -/

structure Keep (x : AArgs A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (N : Name) (f : Nat)
    (σ : DS A.C) (g : A.G) : Prop where
  hrec : x.a.r = .defnDecl cv v hh
  f8 : f < 8
  fN : natDivModNames[f]? = some N
  dN : (stO A x.σ).decodeN cv.name = some N
  vD : ∃ e, (stO A x.σ).decodeE v = some e
  wf0 : (stO A x.σ).WF
  env0 : ∃ env, EnvOKV (stO A x.σ) (fvx A x) env
  same : σ = { x.σ with core := σ.core, pst := σ.pst }
  grows : A.Grows x.σ x.g σ g
  lo : A.LoOK g x.lo
  fv : A.fv σ g = fvx A x

/-- The store at a cut extends the entry's (through `GrowsExt`). -/
theorem Keep.ext (hGE : GrowsExt A) {x : AArgs A RecK} {cv : CValH} {v : Handle} {hh : ReducibilityHint} {N : Name}
    {f : Nat} {σ : DS A.C} {g : A.G} (h : Keep A x cv v hh N f σ g) : (stO A x.σ).Ext (stO A σ) :=
  hGE _ _ _ _ h.grows

theorem Keep.decs (hGE : GrowsExt A) {x : AArgs A RecK} {cv : CValH} {v : Handle} {hh : ReducibilityHint}
    {N : Name} {f : Nat} {σ : DS A.C} {g : A.G} (h : Keep A x cv v hh N f σ g) :
    (stO A σ).decodeN cv.name = some N ∧ ∃ e, (stO A σ).decodeE v = some e :=
  ⟨ConLecheX86.Link.decodeN_ext (Keep.ext A hGE h) h.dN,
    let ⟨e, he⟩ := h.vD; ⟨e, ConLecheX86.Link.decodeE_ext (Keep.ext A hGE h) he⟩⟩

/-! ## The statements' and the proofs' handles are expression nodes -/

/-- **The handles of the substituted statements `stS` and of the substituted proofs `sps` are expression nodes of
the store `st`** (what `dm_cert_guard` and `dm_cert_check` ask in their `regs`). The handles are made after the
entry (`subst_const0` in the statement loop, `subst_const_all` in the subst loop); every later step extends the
store, which keeps them (`ExOK.ext`). -/
def ExOK (st : Store) (stS : List (List Handle × Handle)) (sps : List Handle) : Prop :=
  (∀ j, j < stS.length → (∀ h ∈ (stS.getD j ([], 0)).1, ExprNode st h) ∧ ExprNode st (stS.getD j ([], 0)).2) ∧
  (∀ j, j < sps.length → ExprNode st (sps.getD j 0))

theorem exprNode_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hn : ExprNode st h) : ExprNode st' h := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨ent, he, hent⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  refine ⟨v, ?_⟩
  simp only [Store.node?, hx.nodes h ent he, Option.map_some]
  exact hent ▸ rfl

theorem ExOK.ext {st st' : Store} (hx : st.Ext st') {stS : List (List Handle × Handle)} {sps : List Handle}
    (h : ExOK st stS sps) : ExOK st' stS sps :=
  ⟨fun j hj => ⟨fun e he => exprNode_ext hx ((h.1 j hj).1 e he), exprNode_ext hx (h.1 j hj).2⟩,
    fun j hj => exprNode_ext hx (h.2 j hj)⟩

theorem ExOK.of_eq {st st' : Store} (he : st = st') {stS : List (List Handle × Handle)} {sps : List Handle}
    (h : ExOK st stS sps) : ExOK st' stS sps := he ▸ h

theorem ExOK.nil (st : Store) : ExOK st [] [] :=
  ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- The statements' part alone (the proofs' list emptied: the head of a round). -/
theorem ExOK.stmts {st : Store} {stS : List (List Handle × Handle)} {sps : List Handle} (h : ExOK st stS sps) :
    ExOK st stS [] :=
  ⟨h.1, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- One more statement (its hypotheses and its equation expression nodes). -/
theorem ExOK.snoc_stmt {st : Store} {stS : List (List Handle × Handle)} {sps : List Handle} (h : ExOK st stS sps)
    {hs : List Handle} {e : Handle} (hh : ∀ x ∈ hs, ExprNode st x) (he : ExprNode st e) :
    ExOK st (stS ++ [(hs, e)]) sps := by
  refine ⟨fun j hj => ?_, h.2⟩
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j stS.length with hlt | hge
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact h.1 j hlt
  · have hj' : j = stS.length := by omega
    subst hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact ⟨hh, he⟩

/-- One more proof (an expression node). -/
theorem ExOK.snoc_sps {st : Store} {stS : List (List Handle × Handle)} {sps : List Handle} (h : ExOK st stS sps)
    {e : Handle} (he : ExprNode st e) : ExOK st stS (sps ++ [e]) := by
  refine ⟨h.1, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j sps.length with hlt | hge
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact h.2 j hlt
  · have hj' : j = sps.length := by omega
    subst hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact he

/-- The form `r_cg` and `r_cc` take. -/
theorem ExOK.hEx {st : Store} {stS : List (List Handle × Handle)} {sps : List Handle} (h : ExOK st stS sps) :
    ∀ j, j < min stS.length sps.length →
      ExprNode st (sps.getD j 0) ∧ (∀ h ∈ (stS.getD j ([], 0)).1, ExprNode st h) ∧
      ExprNode st (stS.getD j ([], 0)).2 := fun j hj =>
  ⟨h.2 j (Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)), (h.1 j (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))).1,
    (h.1 j (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))).2⟩

variable {A} in
/-- Kept across an arms' step (`GrowsExt`). -/
theorem ExOK.grows (hGE : GrowsExt A) {σ σ' : DS A.C} {g g' : A.G} (hg : A.Grows σ g σ' g')
    {stS : List (List Handle × Handle)} {sps : List Handle} (h : ExOK (stO A σ) stS sps) :
    ExOK (stO A σ') stS sps :=
  h.ext (hGE _ _ _ _ hg)

/-! ## The cut table -/

/-- The frame's ns and np words of a round's cut. -/
abbrev nsW (stS : List (List Handle × Handle)) : BitVec 32 := BitVec.ofNat 32 stS.length
abbrev npW (sps : List Handle) : BitVec 32 := BitVec.ofNat 32 sps.length

/-- The measure's base of round `k`. -/
abbrev rb (k : Nat) : Nat := 100 * (9 - k)

end ConLecheX86.Prove.F9.PinsC.DivModPin
