import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclAcc)
namespace ConLecheX86.F2.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC
variable [XHost] (A : ArmsIR)
/-- The arms' state with its store replaced (what a store step of a concrete callee does to the state). -/
def withStR (σ : DS A.C) (st : Store) : DS A.C := { σ with core := A.C.withStore σ.core st }
/-- R copy of `VHeld` with the marking resolve step. -/
def VHeldR (S B : BitVec 64) (σ : DS A.C) (g : A.G) : Prop := ∃ h : X86WP.Heap.Heap, (A.V S B σ g).holds h
/-- A memory that satisfies a pre holding the view: the view holds. -/
theorem vheld_ofR {S B : BitVec 64} {σ : DS A.C} {g : A.G} {m : Mem 64} {P Rest : SepProp} (hm : m ⊨ P)
    (hP : P ⊢ A.V S B σ g ∗ Rest) : VHeldR A S B σ g :=
  ConLecheX86.Prove.F9.PinsC.held_of_sat hm hP
/-- R copy of `PinsCI` with the marking resolve step. -/
structure PinsCIR (T : Tables2) : Prop where
  split : ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64), A.LoOK g lo → VHeldR A S B σ g →
    ∃ (x : QX T) (F : SepProp), (A.V S B σ g ⊢ QCells x ∗ F) ∧
      x.S = S ∧ x.B = B ∧ x.st = stOR A σ ∧ x.V = A.fv σ g ∧ x.lo = lo ∧ QRep x ∧
      (A.Acc S B → QAcc x) ∧
      (∀ x' : QX T, CheckStep x x' → QRep x' →
        ∃ g', (QCells x' ∗ F ⊢ A.V S B σ g') ∧ A.Grows σ g σ g' ∧ A.fv σ g' = A.fv σ g ∧ A.LoOK g' lo) ∧
      (∀ x' : QX T, MakeStep x x' → QRep x' →
        ∃ g', (QCells x' ∗ F ⊢ A.V S B (withStR A σ x'.st) g') ∧ A.Grows σ g (withStR A σ x'.st) g' ∧
          A.fv (withStR A σ x'.st) g' = A.fv σ g ∧ A.LoOK g' lo)
  /-- a live handle is a node of the store. -/
  live_mp : ∀ (σ : DS A.C) (h : Handle), A.LiveH σ h → ∃ ent, (stOR A σ).nodes[h]? = some ent
  /-- R copy of `PinsCI` with the marking resolve step. -/
  live_mpr : ∀ (σ : DS A.C) (h : Handle), (stOR A σ).WF2 → (∃ ent, (stOR A σ).nodes[h]? = some ent) → A.LiveH σ h
  /-- R copy of `PinsCI` with the marking resolve step. -/
  res : ∀ (S B : BitVec 64) (σ : DS A.C) (g : A.G), VHeldR A S B σ g → ∀ env : Env,
    EnvOKV (stOR A σ) (A.fv σ g) env → (A.fv σ g).ovl = [] → ConLecheX86.Link.ResOK env (stOR A σ)
/-- **`amC` with extra cells `X`** (kept unchanged; lent read only by the caller: `dm_cert_check`'s statement record,
`nat_op_tbl`). -/
def amXCR {α β : Type} (sig : ASigR A α β) (X : α → SepProp) (XAcc : α → Prop)
    (m : AArgsR A α → Except Exit (β × DS A.C)) : Contract (AArgsR A α) where
  pre x t := (ACellsR A x.S x.B x.d x.σ x.g ∗ X x.a) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ sig.regs x t ∧
    A.LoOK x.g x.lo ∧ x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ v : β, ∃∗ p : DS A.C × A.G, ⌜m x = .ok (v, p.1) ∧ sig.res v p.1 s ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
    ((ACellsR A x.S x.B x.d p.1 p.2 ∗ X x.a) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends _ t a s := GiveUpAt t a s
  acc x t := (A.Acc x.S x.B ∧ DeclAcc x.S x.d) ∧ XAcc x.a ∧ StackArea x.lo t.regs.rsp.toBitVec
/-- `amXC`'s pre with a frame is `amC`'s pre with the extra cells in the frame. -/
theorem amXC_preR {α β : Type} (sig : ASigR A α β) (X : α → SepProp) (XAcc : α → Prop)
    (m : AArgsR A α → Except Exit (β × DS A.C)) (x : AArgsR A α) (t : MachineData) (R : SepProp) :
    (amXCR A sig X XAcc m).pre x t ∗ R = (amCR A sig m).pre x t ∗ (X x.a ∗ R) := by
  show ((ACellsR A x.S x.B x.d x.σ x.g ∗ X x.a) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R =
    (ACellsR A x.S x.B x.d x.σ x.g ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ (X x.a ∗ R)
  ac_rfl
/-- **A run of `amC` whose frame holds the extra cells is a run of `amXC`**: the cells come back beside the view. -/
theorem amXC_outcomeR {α β : Type} {sig : ASigR A α β} {X : α → SepProp} {XAcc : α → Prop}
    {m : AArgsR A α → Except Exit (β × DS A.C)} {d : Nat} {x : AArgsR A α} {R : SepProp} {ra : Int64}
    {t : MachineData} {st : MachineState} (h : (amCR A sig m).Outcome d x (X x.a ∗ R) ra t st) :
    (amXCR A sig X XAcc m).Outcome d x R ra t st := by
  have hpo : ∀ t' s' : MachineData,
      (amCR A sig m).post x t' s' ∗ (X x.a ∗ R) ⊢ (amXCR A sig X XAcc m).post x t' s' ∗ R := by
    intro t' s'
    rw [← sepConj_assoc]
    refine sepConj_mono_left ?_
    show (∃∗ v : β, ∃∗ p : DS A.C × A.G, ⌜m x = .ok (v, p.1) ∧ sig.res v p.1 s' ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
        (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t'.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ X x.a ⊢
      ∃∗ v : β, ∃∗ p : DS A.C × A.G, ⌜m x = .ok (v, p.1) ∧ sig.res v p.1 s' ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
        ((ACellsR A x.S x.B x.d p.1 p.2 ∗ X x.a) ∗ memRegion x.lo (t'.regs.rsp.toBitVec.toNat - x.lo.toNat))
    simp only [sepExists_sepConj]
    refine sepExists_elim fun v => sepExists_elim fun p => ?_
    refine entails_trans ?_ (sepExists_intro v)
    refine entails_trans ?_ (sepExists_intro p)
    exact Entails.of_eq (by ac_rfl)
  rcases h with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · exact Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
      (fun _ h => h) (fun _ h => SepProp.Satisfies.mono (hpo _ _) h) h) hmem⟩, hk, hr⟩
  · refine Or.inr ⟨he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)
/-- R copy of `natOpSig` with the marking resolve step. -/
def natOpSigR : ASigR A RecK Unit :=
  { regs := fun x t => regsKR A x t ∧
      ∃ cvF2 v h, x.a.r = .defnDecl cvF2 v h ∧ natOpNamesH (fvxR A x).wk cvF2.name = true
    res := resU, need := calleeNeed }
/-- R copy of `natOpM` with the marking resolve step. -/
def natOpMR (x : AArgsR A RecK) : Except Exit (Unit × DS A.C) :=
  match defnCI x.a.r with
  | some ciF2 => ConLecheX86.Model.Arms.liftC A.C (A.K.natOpArmH (fvxR A x).wk (fvxR A x) ciF2) x.σ
  | none => .error .exhausted
/-- R copy of `natOpXC` with the marking resolve step. -/
def natOpXCR : Contract (AArgsR A RecK) := amXCR A (natOpSigR A) ConLecheX86.Prove.F9.PinsC.TblX ConLecheX86.Prove.F9.PinsC.TblAcc (natOpMR A)
/-- R copy of `divModSig` with the marking resolve step. -/
def divModSigR : ASigR A RecK Unit :=
  { regs := fun x t => regsKR A x t ∧
      ∃ cvF2 v h, x.a.r = .defnDecl cvF2 v h ∧ natDivModNamesH (fvxR A x).wk cvF2.name = true
    res := resU, need := calleeNeed }
/-- R copy of `divModM` with the marking resolve step. -/
def divModMR (x : AArgsR A RecK) : Except Exit (Unit × DS A.C) :=
  match defnCI x.a.r with
  | some ciF2 => ConLecheX86.Model.Arms.pinC A.C
      (A.K.divModPinH x.σ.pins x.σ.pst x.σ.inl (fvxR A x).wk (fvxR A x) ciF2) x.σ
  | none => .error .exhausted
/-- R copy of `divModXC` with the marking resolve step. -/
def divModXCR : Contract (AArgsR A RecK) := amXCR A (divModSigR A) ConLecheX86.Prove.F9.PinsC.TblX ConLecheX86.Prove.F9.PinsC.TblAcc (divModMR A)
/-- **The entries' `Meets` with the table lent**: an entry state of `amXC` is one of `amC` whose frame holds `X x.a`,
with `XAcc x.a` known; it suffices that its runs reach `amXC`'s outcomes (a give-up keeps the caller's frame `R`,
not the lent cells). -/
theorem amXC_meets_ofR {α β : Type} {sig : ASigR A α β} {X : α → SepProp} {XAcc : α → Prop}
    {m : AArgsR A α → Except Exit (β × DS A.C)} {d : Nat} {entry : Int64}
    (h : ∀ (x : AArgsR A α) (R : SepProp) (ra : Int64) (t : MachineData),
      Kraken.X64.SysV.Call d (SepProp.Satisfies ((amCR A sig m).pre x t.noMem ∗ (X x.a ∗ R))) ra t →
      (amCR A sig m).args x t.noMem → (amCR A sig m).acc x t.noMem → XAcc x.a → StackOK d t →
      Eventually (step1C Host.exe) ((amXCR A sig X XAcc m).Outcome d x R ra t) ⟨t, entry⟩) :
    (amXCR A sig X XAcc m).Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hcall' : Kraken.X64.SysV.Call d (SepProp.Satisfies ((amCR A sig m).pre x t.noMem ∗ (X x.a ∗ R))) ra t := by
    refine ⟨hal, hdf, ?_⟩
    rw [← amXC_preR A sig X XAcc m x t.noMem R]
    exact hm
  exact h x R ra t hcall' hargs ⟨hacc.1, hacc.2.2⟩ hacc.2.1 hstk
/-- R copy of `defeqDC` with the marking resolve step. -/
def defeqDCR : Contract (AArgsR A ConLecheX86.Prove.F9.PinsC.DArgs) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.a ∧ t.regs.rsi.toBitVec.toNat = x.a.b ∧
        t.regs.rdx.toBitVec.toNat = x.a.d ∧
        (A.LiveH x.σ x.a.a ∧ ((A.C.store x.σ.core).decodeE x.a.a).isSome) ∧
        (A.LiveH x.σ x.a.b ∧ ((A.C.store x.σ.core).decodeE x.a.b).isSome)
      res := resZ, need := 0 }
    (fun x => liftC A.C (A.C.defeq (fvxR A x) x.a.d x.a.a x.a.b) x.σ)
/-- R copy of `inferDC` with the marking resolve step. -/
def inferDCR : Contract (AArgsR A ConLecheX86.Prove.F9.PinsC.IArgs) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.e ∧ t.regs.rsi.toBitVec = 0#64 ∧
        t.regs.rdx.toBitVec.toNat = x.a.d ∧ (A.LiveH x.σ x.a.e ∧ ((A.C.store x.σ.core).decodeE x.a.e).isSome)
      res := fun v σ' s => s.regs.rax.toBitVec.toNat = v ∧ (A.LiveH σ' v ∧ ((A.C.store σ'.core).decodeE v).isSome),
      need := 0 }
    (fun x => liftC A.C (A.C.infer (fvxR A x) x.a.d x.a.e) x.σ)
end ConLecheX86.F2.Prove.F9.PinsC
