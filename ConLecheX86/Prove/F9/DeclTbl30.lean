import X86WP.Mech.Conseq
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.DeclStep
import ConLecheX86.Prove.F9.DeclKind

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.Prove.F9.Decl.Tbl30

open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells tblAddr natOpWords)

/-! ## Moving `Meets` along a ghost map -/

/-- **`Meets` along a ghost map `f` and a frame `F`**: `c1`'s pre with `F` covers `c2`'s, `c1`'s post with `F`
gives `c2`'s, and the other fields follow. One application of `Contract.Meets.refine`. -/
theorem meets_map [XHost] {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {e : Int64}
    (f : β → α) (F : β → MachineData → SepProp)
    (hpre : ∀ y t, c2.pre y t ⊢ c1.pre (f y) t ∗ F y t)
    (hargs : ∀ y t, c2.args y t → c1.args (f y) t)
    (hacc : ∀ y t, c2.acc y t → c1.acc (f y) t)
    (hpost : ∀ y t s, c1.post (f y) t s ∗ F y t ⊢ c2.post y t s)
    (hres : ∀ y t s, c1.res (f y) t s → c2.res y t s)
    (hends : ∀ y t a s, c1.ends (f y) t a s → c2.ends y t a s)
    (h : c1.Meets d e) : c2.Meets d e :=
  h.refine fun y t _ _ hy ha _ =>
    ⟨f y, F y t.noMem, hpre y t.noMem, hargs y _ hy, hacc y _ ha, hpost y t.noMem, hres y t.noMem,
      hends y t.noMem⟩

/-! ## The four shapes of pre and post, up to AC -/

theorem pre_out (C C' Q T : SepProp) (hC : C' = C ∗ T) : C' ∗ Q ⊢ ((C ∗ Q) ∗ T) ∗ emp := by
  rw [hC, sepConj_emp]; exact Entails.of_eq (by ac_rfl)

theorem pre_in (C C' Q T : SepProp) (hC : C' = C ∗ T) : (C ∗ Q) ∗ T ⊢ (C' ∗ Q) ∗ emp := by
  rw [hC, sepConj_emp]; exact Entails.of_eq (by ac_rfl)

theorem pre_frame (C C' Q T : SepProp) (hC : C' = C ∗ T) : C' ∗ Q ⊢ (C ∗ Q) ∗ T := by
  rw [hC]; exact Entails.of_eq (by ac_rfl)

theorem post_frame (C C' Q T : SepProp) (hC : C' = C ∗ T) : (C ∗ Q) ∗ T ⊢ C' ∗ Q := by
  rw [hC]; exact Entails.of_eq (by ac_rfl)

theorem post_out {A : Type} (φ : A → Prop) (C C' : A → SepProp) (Q T : SepProp) (hC : ∀ a, C' a = C a ∗ T) :
    ((∃∗ a, ⌜φ a⌝ ∗ (C a ∗ Q)) ∗ T) ∗ emp ⊢ ∃∗ a, ⌜φ a⌝ ∗ (C' a ∗ Q) := by
  rw [sepConj_emp, sepExists_sepConj]
  refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
  rw [hC]; exact Entails.of_eq (by ac_rfl)

theorem post_in {A : Type} (φ : A → Prop) (C C' : A → SepProp) (Q T : SepProp) (hC : ∀ a, C' a = C a ∗ T) :
    (∃∗ a, ⌜φ a⌝ ∗ (C' a ∗ Q)) ∗ emp ⊢ (∃∗ a, ⌜φ a⌝ ∗ (C a ∗ Q)) ∗ T := by
  rw [sepConj_emp, sepExists_sepConj]
  refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
  rw [hC]; exact Entails.of_eq (by ac_rfl)

/-! ## The interface with the table in its view -/

variable [XHost]

/-- The table's access fact. -/
abbrev TblRd : Prop := X86WP.RdOK tblAddr (4 * natOpWords.length)

/-- **`I` with `nat_op_tbl` in its view**: the table's cells added to `V` and `VR`, its access fact to `Acc`.
Every other field is `I`'s. -/
def tblI (I : Iface) : Iface where
  P := I.P
  G := I.G
  V S B σ g := I.V S B σ g ∗ NatOpTblCells
  top := I.top
  VR S B σ g := I.VR S B σ g ∗ NatOpTblCells
  v_top S B σ g := by
    show I.V S B σ g ∗ NatOpTblCells = ((S + 1256#64) ↦₆₄ I.top S B g) ∗ (I.VR S B σ g ∗ NatOpTblCells)
    rw [I.v_top, sepConj_assoc]
  DeclAt := I.DeclAt
  tagOf := I.tagOf
  tag_byte := I.tag_byte
  Acc S B := I.Acc S B ∧ TblRd
  Live := I.Live
  Grows := I.Grows
  live_kind := I.live_kind
  Own := I.Own
  own_grows := I.own_grows
  basis_stable := I.basis_stable
  cur := I.cur
  CurOK := I.CurOK
  cur_lt := I.cur_lt
  cur_grows := I.cur_grows
  cur_gate := I.cur_gate
  LoOK := I.LoOK
  lo_grows := I.lo_grows
  Inv := I.Inv
  inv_of S B σ g m F h := I.inv_of S B σ g m (NatOpTblCells ∗ F) (by
    rw [← sepConj_assoc]; exact h)

variable (I : Iface)

/-- The cells at `tblI I` are `I`'s and the table. -/
theorem cells_tbl (S B : BitVec 64) (d : DeclImg) (σ : I.P.St) (g : I.G) :
    Cells (tblI I) S B d σ g = Cells I S B d σ g ∗ NatOpTblCells := by
  show DeclCells S d ∗ (I.V S B σ g ∗ NatOpTblCells) = (DeclCells S d ∗ I.V S B σ g) ∗ NatOpTblCells
  rw [sepConj_assoc]

/-- The ghost of a record call at `tblI I`, read at `I`, and back. -/
def kOut (x : KArgs (tblI I)) : KArgs I := ⟨x.S, x.B, x.d, x.σ, x.g, x.k, x.r, x.lo⟩
def kIn (x : KArgs I) : KArgs (tblI I) := ⟨x.S, x.B, x.d, x.σ, x.g, x.k, x.r, x.lo⟩
def fOut (x : FArgs (tblI I)) : FArgs I := ⟨x.S, x.B, x.d, x.σ0, x.g0, x.σ, x.g, x.r, x.lo⟩
def dIn (x : DArgs I) : DArgs (tblI I) := ⟨x.S, x.B, x.d, x.σ0, x.g0, x.ob, x.os, x.rs, x.lo⟩

/-! ## The contracts at `tblI I` and the X forms at `I` -/

open ConLecheX86.Prove.F9.ArmX (gateXC kindXC stepXC foldXC withTbl_meets_of)

/-- `Gated` at `tblI I` is `Gated` at `I`: the two interfaces differ in the cells of the view only. -/
theorem gated_tbl {S B : BitVec 64} {r : I.P.Rec} {σ : I.P.St} {g : I.G}
    {p : (I.P.St × I.G) × (I.P.St × I.G)} (h : Gated I S B r σ g p) : Gated (tblI I) S B r σ g p :=
  ⟨h.before, h.kind, h.after, h.grow1, h.grow2, h.grow, h.top, h.inv⟩

theorem gateC_tbl {d : Nat} {e : Int64} (h : (gateXC I).Meets d e) : (gateC (tblI I)).Meets d e :=
  meets_map (c1 := gateXC I) (kOut I) (fun _ _ => emp)
    (fun y t => pre_out _ _ (StackCells y.lo t) NatOpTblCells (cells_tbl I y.S y.B y.d y.σ y.g))
    (fun _ _ h => h)
    (fun _ _ ⟨⟨⟨ha, htb⟩, hd⟩, hs⟩ => ⟨⟨⟨ha, hd⟩, hs⟩, htb⟩)
    (fun y t _ => entails_trans
      (post_out (fun p : (I.P.St × I.G) × (I.P.St × I.G) => Gated I y.S y.B y.r y.σ y.g p)
        (fun p => Cells I y.S y.B y.d p.2.1 p.2.2) (fun p => Cells (tblI I) y.S y.B y.d p.2.1 p.2.2)
        (StackCells y.lo t) NatOpTblCells (fun p => cells_tbl I y.S y.B y.d p.2.1 p.2.2))
      (sepExists_elim fun p => pure_elim fun h =>
        entails_trans (pure_intro (gated_tbl I h)) (sepExists_intro (P := fun p => ⌜Gated (tblI I) y.S y.B y.r y.σ y.g p⌝ ∗
          (Cells (tblI I) y.S y.B y.d p.2.1 p.2.2 ∗ StackCells y.lo t)) p)))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h

/-- An X step contract at `I` gives the step contract at `tblI I`. -/
theorem stepC_tbl {d : Nat} {e : Int64} (h : (stepXC I).Meets d e) : (stepC (tblI I)).Meets d e :=
  meets_map (c1 := stepXC I) (kOut I) (fun _ _ => emp)
    (fun y t => pre_out _ _ (StackCells y.lo t) NatOpTblCells (cells_tbl I y.S y.B y.d y.σ y.g))
    (fun _ _ h => h)
    (fun _ _ ⟨⟨⟨ha, htb⟩, hd⟩, hs⟩ => ⟨⟨⟨ha, hd⟩, hs⟩, htb⟩)
    (fun y t _ => post_out
      (fun p : I.P.St × I.G => ConLecheX86.Model.declStep I.P y.r y.σ = .ok ((), p.1) ∧ I.Grows y.σ y.g p.1 p.2)
      (fun p => Cells I y.S y.B y.d p.1 p.2) (fun p => Cells (tblI I) y.S y.B y.d p.1 p.2) (StackCells y.lo t)
      NatOpTblCells (fun p => cells_tbl I y.S y.B y.d p.1 p.2))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h

/-- The step contract at `tblI I` gives the X step contract at `I`. -/
theorem stepXC_of_tbl {d : Nat} {e : Int64} (h : (stepC (tblI I)).Meets d e) : (stepXC I).Meets d e :=
  meets_map (c1 := stepC (tblI I)) (kIn I) (fun _ _ => emp)
    (fun y t => pre_in _ _ (StackCells y.lo t) NatOpTblCells (cells_tbl I y.S y.B y.d y.σ y.g))
    (fun _ _ h => h)
    (fun _ _ ⟨⟨⟨ha, hd⟩, hs⟩, htb⟩ => ⟨⟨⟨ha, htb⟩, hd⟩, hs⟩)
    (fun y t _ => post_in
      (fun p : I.P.St × I.G => ConLecheX86.Model.declStep I.P y.r y.σ = .ok ((), p.1) ∧ I.Grows y.σ y.g p.1 p.2)
      (fun p => Cells I y.S y.B y.d p.1 p.2) (fun p => Cells (tblI I) y.S y.B y.d p.1 p.2) (StackCells y.lo t)
      NatOpTblCells (fun p => cells_tbl I y.S y.B y.d p.1 p.2))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h

/-- A callee that does not read the table: its plain contract at `I` gives its contract at `tblI I`, the table
riding in the frame. `basisC`, `factsC`. -/
theorem basisC_tbl {d : Nat} {e : Int64} (h : (basisC I).Meets d e) : (basisC (tblI I)).Meets d e :=
  meets_map (c1 := basisC I) (kOut I) (fun _ _ => NatOpTblCells)
    (fun y t => pre_frame _ _ (StackCells y.lo t) NatOpTblCells (cells_tbl I y.S y.B y.d y.σ y.g))
    (fun _ _ h => h)
    (fun _ _ ⟨⟨⟨ha, _⟩, hd⟩, hs⟩ => ⟨⟨ha, hd⟩, hs⟩)
    (fun y t _ => post_frame _ _ (StackCells y.lo t) NatOpTblCells (cells_tbl I y.S y.B y.d y.σ y.g))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h

theorem factsC_tbl {d : Nat} {e : Int64} (h : (factsC I).Meets d e) : (factsC (tblI I)).Meets d e :=
  meets_map (c1 := factsC I) (fOut I) (fun _ _ => NatOpTblCells)
    (fun y t => pre_frame _ _ (StackCells y.lo t) NatOpTblCells (cells_tbl I y.S y.B y.d y.σ y.g))
    (fun _ _ h => h)
    (fun _ _ ⟨⟨⟨ha, _⟩, hd⟩, hs⟩ => ⟨⟨ha, hd⟩, hs⟩)
    (fun y t _ => post_frame _ _ (StackCells y.lo t) NatOpTblCells (cells_tbl I y.S y.B y.d y.σ y.g))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h

/-! ## The three levels -/

/-- **`decl_step` meets `stepXC I`** (the table lent to it) on every host that holds its code, from
`Step.declStep_meets_code` at `tblI I`: `decl_gate` at its X contract, the other two callees at their plain ones. -/
theorem declStepX_meets_code {k : Nat} (hk : XInfixAt Step.code k)
    (hgate : (gateXC I).Meets 0 (Kraken.Labels.label! "decl_gate"))
    (hbasis : (basisC I).Meets 0 (Kraken.Labels.label! "basis_names_ok"))
    (hfacts : (factsC I).Meets 0 (Kraken.Labels.label! "env_facts_ok")) :
    (stepXC I).Meets 0 (Kraken.Labels.label! "decl_step") :=
  stepXC_of_tbl I (Step.declStep_meets_code (tblI I) hk
    ⟨gateC_tbl I hgate, basisC_tbl I hbasis, factsC_tbl I hfacts⟩)

end ConLecheX86.Prove.F9.Decl.Tbl30
