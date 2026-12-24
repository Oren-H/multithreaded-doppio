import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmCertCheckModel
import ConLecheX86.F2.Prove.F9.PinsC.InternHit
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.F2.Prove.View.WholeNoRO
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.PinsC16.F9.PinsC.DmCertCheck
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Heap.LendContract
import Kraken.X64.Parser
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.DmCertCheckModelR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F9.Pin (PinsOK)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck
export ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck (b0 b1 b2 b3 b4 b5 code stack_layout core_trans zext32
  wpS_swap pointsTo32_memRegion hcell69 storeWords32_noRO heapWords32_noRO envCells_noRO walkArea_noRO
  lends_words32 lends_dc Cut)
open ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck (CoreLaws)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC.C16
open ConLecheX86.Prove.F9.PinsC (DCArgs dcHyps DCCells IArgs DArgs LimitCell WalkArea wpS_held wpS_held_ent resB dec_BI_NAT hslot hslots)
open_if_ns ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

/-! ## The ends of an `amXC` contract -/

variable [XHost] (A : ArmsIR)

/-- **A return** of a function in `amXC` form. -/
theorem amXC_ret {α β : Type} {sig : ASigR A α β} {X : α → SepProp} {XAcc : α → Prop}
    {m : AArgsR A α → Except Exit (β × DS A.C)} {x : AArgsR A α}
    {R : SepProp} {ra : Int64} {t st : MachineData} {v : β} {σ' : DS A.C} {g' : A.G}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : m x = .ok (v, σ')) (hres : sig.res v σ' st.noMem) (hg : A.Grows x.σ x.g σ' g')
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((ACellsR A x.S x.B x.d σ' g' ∗ X x.a) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (amXCR A sig X XAcc m).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  refine sepConj_mono_left ?_
  simp only [amXCR]
  refine entails_trans ?_ (sepExists_intro v)
  refine entails_trans ?_ (sepExists_intro (σ', g'))
  exact pure_intro ⟨hm, hres, hg⟩

/-! ## Opening posts, and a swap of the view inside a WP judgement -/

omit [XHost] in
theorem sat_open1 {α : Type} {P P' F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ P ∗ P' ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ P ∗ P' ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

omit [XHost] in
theorem sat_open3 {α β γ : Type} {P P' F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ P ∗ P' ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ P ∗ P' ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (P ∗ P' ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (P ∗ P' ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
theorem storeCells_noRO (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) :=
  ConLecheX86.F2.Prove.View.storeCells_noRO B S img

omit [XHost] in
/-- The concrete cells are read-write only when the other tables' cells are. -/
theorem qcells_noRO {T : Tables2} (hT : ∀ S vi, SepProp.NoRO (T.cells S vi)) (x : QX T) :
    SepProp.NoRO (QCells x) := by
  unfold QCells
  refine (storeCells_noRO _ _ _).sepConj ((hT _ _).sepConj ((envCells_noRO _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((heapWords32_noRO _ _).sepConj ((walkArea_noRO _ _ _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    (by rw [ConLecheX86.F2.Prove.F9.PinsC.memoCells_eq]; exact (ConLecheX86.F2.Prove.Walk.Wn.numCells_noro _ _).sepConj (SepProp.NoRO.memRegion _ _)))))))))

/-- What the guard's caller hands over besides the lent record: the concrete cells and the stack area. -/
def qPass {T : Tables2} {α : Type} (c : QArgs T α) (t : MachineData) : SepProp :=
  QCells c.x ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)

/-- What the guard's caller keeps of its post: the cells after the check and the stack area. -/
def qKeep {T : Tables2} {α : Type} (c : QArgs T α) (t : MachineData) : SepProp :=
  ∃∗ x' : QX T, ⌜CheckStep c.x x' ∧ QRep x'⌝ ∗
    (QCells x' ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))

omit [XHost] in
theorem qKeep_noRO {T : Tables2} (hT : ∀ S vi, SepProp.NoRO (T.cells S vi)) {α : Type} (c : QArgs T α)
    (t : MachineData) : SepProp.NoRO (qKeep c t) :=
  SepProp.NoRO.sepExists fun x' =>
    (SepProp.NoRO.pure _).sepConj ((qcells_noRO hT x').sepConj (SepProp.NoRO.memRegion _ _))

/-- **A `qC` check called with the caller's owned cells `Own`, lent read only as its extra cells.** -/
abbrev qLC {T : Tables2} {α : Type} (sig : QSig T α) (m : QX T → α → Option Bool) (Own : QArgs T α → SepProp) :
    Contract (QArgs T α) :=
  lendC (qC sig m) (fun c _ => Own c) qPass (fun c t _ => qKeep c t)

/-- **Lending to a check** (`meets_lend`). -/
theorem qC_lend {T : Tables2} {α : Type} {sig : QSig T α} {m : QX T → α → Option Bool} {d : Nat} {l : Int64}
    (hc : (qC sig m).Meets d l) (hT : ∀ S vi, SepProp.NoRO (T.cells S vi))
    (Own : QArgs T α → SepProp) (hl : ∀ c, Lends (Own c) (sig.xcells c.a)) :
    (qLC sig m Own).Meets d l :=
  meets_lend hc (fun c _ => Own c) (fun c _ => sig.xcells c.a) qPass (fun c t _ => qKeep c t)
    (fun c _ => hl c)
    (fun c t => Entails.of_eq (by unfold qPass qC; ac_rfl))
    (fun c t s => by
      show (∃∗ x' : QX T, ⌜CheckStep c.x x' ∧ QRep x'⌝ ∗
          (QCells x' ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))) ⊢
        qKeep c t ∗ anyHeap
      unfold qKeep
      refine Lend.post_sepExists (fun x' => ?_)
      refine entails_trans (Entails.of_eq (by ac_rfl)) (Lend.post_keep_left _ (sig.xcells c.a)))
    (fun c t _ => qKeep_noRO hT c t)

omit [XHost] in
theorem sat_openK {α : Type} {P P' O F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ P ∗ P' ∗ ((O ∗ ∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ P ∗ P' ∗ ((O ∗ C a) ∗ F) := by
  have e : (O ∗ ∃∗ a, ⌜φ a⌝ ∗ C a) = ∃∗ a, ⌜φ a⌝ ∗ (O ∗ C a) := by
    rw [sepConj_sepExists]
    congr 1; funext a
    rw [sepConj_pure_left_comm]
  rw [e] at hm
  exact sat_open1 hm

theorem wpS_openK {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' O F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (P ∗ P' ∗ ((O ∗ C a) ∗ F)))) :
    wpS p Q E s (Satisfies (P ∗ P' ∗ ((O ∗ ∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_openK hm; h a hφ m hm'

/-! ## The view around a maker -/

section Views

variable {A} {T : Tables2}

theorem fvar_view (hP : PinsCIR A T) (hMF : MkFQ T) (S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64)
    (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) :
    ∃ (x1 : QX T) (gi : GenImg) (Fr : SepProp),
      (A.V S B σ g ⊢ ConLecheX86.Prove.F9.PinsB.HCells S x1.hs ∗ ((StoreCells2 B S x1.img ∗ GenCells S gi) ∗ Fr)) ∧
      x1.st = stOR A σ ∧ PinsOK x1.st x1.hs ∧ GenImgsOK2 x1.st x1.img gi ∧
      (A.Acc S B → RdOK (S + 8192#64) (4 * x1.hs.length) ∧ StoreAcc2 B S x1.img ∧ GenAcc gi) ∧
      ∀ (i ty h : Nat) (st' : Store) (img' : StoreImg2) (g' : GenImg),
        x1.st.mkFVar2 i ty = some (h, st') → StoreImgOK2 st' img' → GenOKx st' g' → PayloadOK2 st' img'.us →
        Grow2 x1.img img' → g'.base = gi.base → g'.lg = gi.lg → Fresh02 x1.img img' h 2 → Pad02 x1.img img' h →
        ∃ g'', (ConLecheX86.Prove.F9.PinsB.HCells S x1.hs ∗ ((StoreCells2 B S img' ∗ GenCells S g') ∗ Fr) ⊢
            A.V S B (withStR A σ st') g'') ∧
          A.Grows σ g (withStR A σ st') g'' ∧ A.fv (withStR A σ st') g'' = A.fv σ g ∧ A.LoOK g'' lo := by
  obtain ⟨x1, F, hV, hS, hB, hst, -, -, hrep, hacc, -, hmk⟩ := hP.split S B σ g lo hlo hH
  obtain ⟨gi, Rt, hcells, hgok, hpay, hgacc, hafter⟩ := hMF x1 hrep
  refine ⟨x1, gi, Rt ∗ EnvCells S x1.e ∗ FuelCell S x1.f ∗ LimitCell S x1.lim ∗ WalkArea S x1.gen x1.wb x1.ws ∗
    ConLecheX86.Prove.Store.LitCell S x1.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells S x1.num ∗ F,
    ?_, hst, hrep.pins, ⟨hrep.img, hgok, hpay⟩, ?_, ?_⟩
  · refine entails_trans hV ?_
    simp only [QCells]
    rw [hcells, hS, hB]
    xent
  · intro hA
    obtain ⟨hsa, hta, -, hha, -⟩ := hacc hA
    rw [hS, hB] at hsa
    rw [hS] at hha
    exact ⟨hha, hsa, hgacc hta⟩
  · intro i ty h st' img' g' hm hok hgok' hpay' hgr hbase hlg hfr hpd
    obtain ⟨tv', hcells', hrep', hms⟩ := hafter i ty h st' img' g' hm hok hgok' hpay' hgr hbase hlg hfr hpd
    obtain ⟨g'', hV', hg, hfv', hlo'⟩ := hmk _ hms hrep'
    refine ⟨g'', entails_trans ?_ hV', hg, hfv', hlo'⟩
    simp only [QCells]
    rw [hcells', hS, hB]
    xent

theorem app_view (hP : PinsCIR A T) (hTK : TablesKeep2 T) (hMQ : MkQ T) (S B : BitVec 64) (σ : DS A.C) (g : A.G)
    (lo : BitVec 64) (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) :
    ∃ (x1 : QX T) (Fr : SepProp),
      (A.V S B σ g ⊢ StoreCells2 B S x1.img ∗ Fr) ∧ x1.st = stOR A σ ∧ StoreImgOK2 x1.st x1.img ∧
      (A.Acc S B → StoreAcc2 B S x1.img) ∧
      ∀ (f a h : Handle) (st' : Store) (img' : StoreImg2), x1.st.mkApp2 f a = some (h, st') → StoreImgOK2 st' img' →
        Grow2 x1.img img' →
        ∃ g'', (StoreCells2 B S img' ∗ Fr ⊢ A.V S B (withStR A σ st') g'') ∧
          A.Grows σ g (withStR A σ st') g'' ∧ A.fv (withStR A σ st') g'' = A.fv σ g ∧ A.LoOK g'' lo := by
  obtain ⟨x1, F, hV, hS, hB, hst, -, -, hrep, hacc, -, hmk⟩ := hP.split S B σ g lo hlo hH
  refine ⟨x1, (T.cells S x1.tv ∗ EnvCells S x1.e ∗ FuelCell S x1.f ∗ LimitCell S x1.lim ∗
    ConLecheX86.Prove.F9.PinsB.HCells S x1.hs ∗ WalkArea S x1.gen x1.wb x1.ws ∗
    ConLecheX86.Prove.Store.LitCell S x1.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells S x1.num) ∗ F, ?_, hst, hrep.img, ?_, ?_⟩
  · refine entails_trans hV ?_
    simp only [QCells]
    rw [hS, hB]
    xent
  · intro hA
    have h := (hacc hA).1
    rw [hS, hB] at h
    exact h
  · intro f a h st' img' hm hok hgr
    obtain ⟨hrep', hms⟩ := hMQ x1 f a h st' img' hrep hm hok hgr (hTK.app hm hrep.img hok hgr hrep.tab)
    obtain ⟨g'', hV', hg, hfv', hlo'⟩ := hmk _ hms hrep'
    refine ⟨g'', entails_trans ?_ hV', hg, hfv', hlo'⟩
    simp only [QCells]
    rw [hS, hB]
    xent

end Views

theorem cert_pre (x : AArgsR A DCArgs) (t : MachineData) :
    (dmCertCheckCR A).pre x t = ((ACellsR A x.S x.B x.d x.σ x.g ∗ DCOwn x.a) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) := rfl

/-! ## The cut table -/

abbrev MidPre (x : AArgsR A DCArgs) (t : MachineData) (σ : DS A.C) (g : A.G) (base : Handle) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    s.regs.rbx.toBitVec = x.a.Q ∧ s.regs.r13.toBitVec.toNat = base ∧ BaseOKR A x σ base ∧ A.Grows x.σ x.g σ g ∧
    A.LoOK g x.lo ∧ A.fv σ g = fvxR A x ∧ ((stOR A σ).decodeE base).isSome ∧
    (∀ h ∈ dcHyps x.a, ((stOR A σ).decodeE h).isSome) ∧ (stOR A x.σ).WF2

def cuts (x : AArgsR A DCArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut (DS A.C) A.G) where
  lab
    | .entry => "dm_cert_check"
    | .one .. => "dm_cert_check__one"
    | .two .. => "dm_cert_check__two"
    | .applied .. => "dm_cert_check__applied"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi
    | .one σ g base => fun s => MidPre A x t σ g base s ∧ x.a.nh = 1
    | .two σ g base => fun s => MidPre A x t σ g base s ∧ x.a.nh = 2
    | .applied σ g ap => fun s => s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        s.regs.rbx.toBitVec = x.a.Q ∧ s.regs.r13.toBitVec.toNat = ap ∧ AppOKR A x σ ap ∧ A.Grows x.σ x.g σ g ∧
        A.LoOK g x.lo ∧ A.fv σ g = fvxR A x ∧ A.LiveH σ ap ∧ ((A.C.store σ.core).decodeE ap).isSome ∧ (stOR A x.σ).WF2
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((dmCertCheckCR A).pre x t.noMem ∗ R))
    | .one σ g _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 4 ∗ memRegion (s.regs.rsp.toBitVec + 4#64) 12 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        ((ACellsR A x.S x.B x.d σ g ∗ DCOwn x.a) ∗ R))
    | .two σ g _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 4 ∗ memRegion (s.regs.rsp.toBitVec + 4#64) 12 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        ((ACellsR A x.S x.B x.d σ g ∗ DCOwn x.a) ∗ R))
    | .applied σ g _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 4 ∗ memRegion (s.regs.rsp.toBitVec + 4#64) 12 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        ((ACellsR A x.S x.B x.d σ g ∗ DCOwn x.a) ∗ R))
  meas
    | .entry => fun _ => 2
    | .one .. => fun _ => 1
    | .two .. => fun _ => 1
    | .applied .. => fun _ => 0

/-! ## The regions -/

section Regions

variable {A} {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T) (hTno : ∀ S vi, SepProp.NoRO (T.cells S vi)) (hL : CoreLaws A.C) (hFL : FvLiftR A)
  (hTK : TablesKeep2 T) (hMQ : MkQ T) (hMF : MkFQ T) (hexpr : ConLecheX86.F2.Prove.F9.PinsC.ReducePin.ExprHitF2)
  (hDG : (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard"))
  (hFV : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
  (hM : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
  (hI : (inferDCR A).Meets 0 (Kraken.Labels.label! "infer"))
  (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
  (x : AArgsR A DCArgs) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (dmCertCheckCR A).args x t.noMem)
  (hacc : (dmCertCheckCR A).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hP hFL hI hD hargs hacc hal in
/-- From `dm_cert_check__applied`: `infer(ap, 0, 4)`, `defeq(tp, eq, 4)`, the epilogue and the return. -/
theorem r_applied (σ : DS A.C) (g : A.G) (ap : Handle) :
    (cuts A x R ra t).Region ((dmCertCheckCR A).Outcome 0 x R ra t) (.applied σ g ap) := by
  xenter hk
  obtain ⟨hsp, hbp, h14, h15, hdf, hkept, hbx, h13, happ, hgr, hlo, hfv, hlv, hdap, hwfx⟩ := hpre
  obtain ⟨h14t, h15t, ⟨hdi, hsi, hhy, hnh, hnsp, hnhy, hneq⟩, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hxacc, hsa⟩ := hacc
  simp only [dmNeed] at hneed
  change t.regs.r14.toBitVec = x.S at h14t
  change t.regs.r15.toBitVec = x.B at h15t
  change t.regs.rdi.toBitVec.toNat = x.a.sp at hdi
  change t.regs.rsi.toBitVec = x.a.Q at hsi
  change StackArea x.lo t.regs.rsp.toBitVec at hsa
  have hrt := t.regs.rsp.toBitVec.isLt
  have hsrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 := by rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hr8]; exact hsa.below (n := 48) (by lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by have := hsa8.1; lia)
  have hap32 := A.live_lt hlv
  have hsr : RdOK s.regs.rsp.toBitVec 48 := by
    have h := (hsa.guard (slack := 40) (by lia)).1
    rw [hsrsp]; exact h
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hQr : RdOK s.regs.rbx.toBitVec 16 := by rw [hbx]; exact hxacc
  simp only [DCOwn]
  rw [← hbx]
  xrun hk
  xcallHe hI with (⟨x.S, x.B, x.d, σ, g, x.lo, ⟨4, ap⟩⟩ : AArgsR A IArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [inferDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    xnormt; xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [inferDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨h14S, h15B, ⟨zext32 h13 hap32, by trivial, by trivial, ⟨hlv, hdap⟩⟩, hlo, by rw [Nat.add_zero]; exact hsa8.1⟩
  case hacc =>
    simp only [inferDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hA, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [inferDCR, amCR]
  refine wpS_open2 (fun v p hp => ?_)
  obtain ⟨hm1, ⟨hrax1, hlv1, hdv1⟩, hg1⟩ := hp
  have hv32 := A.live_lt hlv1
  have hlo1 := A.lo_grows _ _ _ _ _ hg1 hlo
  have hleq : A.LiveH p.1 x.a.eq.toNat :=
    A.live_grows hg1 (A.live_grows hgr (hP.live_mpr x.σ _ hwfx (by
      obtain ⟨v, hv⟩ := hneq
      obtain ⟨ent, he, -⟩ := node?_eq_some hv
      exact ⟨ent, he⟩)))
  have hdeq : ((A.C.store p.1.core).decodeE x.a.eq.toNat).isSome := by
    obtain ⟨w, hw⟩ := hneq
    exact A.dec_grows hg1 (A.dec_grows hgr
      (ConLecheX86.Link.decodeE_isSome_of_view hwfx.toWF (ConLecheX86.Link.viewE_of_node hw)))
  xrun hk
  xcallHe hD with (⟨x.S, x.B, x.d, p.1, p.2, x.lo, ⟨4, v, x.a.eq.toNat⟩⟩ : AArgsR A DArgs) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    xnormt; xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hrax1 ⊢
    refine ⟨h14S, h15B, ⟨zext32 hrax1 hv32, ?_, rfl, ⟨hlv1, hdv1⟩, ⟨hleq, hdeq⟩⟩, hlo1, by rw [Nat.add_zero]; exact hsa8.1⟩
    rw [BitVec.toNat_setWidth]; have := x.a.eq.isLt; lia
  case hacc =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hA, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 _
  simp only [defeqDCR, amCR]
  refine wpS_open2 (fun b p' hp => ?_)
  obtain ⟨hm2, hres2, hg2⟩ := hp
  xrun hk
  xend
  obtain ⟨hi1, hp1⟩ := liftC_ok hm1
  obtain ⟨hd2, hp2⟩ := liftC_ok hm2
  have hfv1 : A.fv p.1 p.2 = A.fv σ g := by
    have h := hFL σ g p.1.core p.2 (hp1 ▸ hg1)
    rw [← hp1] at h; exact h
  simp only [fvxR] at hi1 hd2
  rw [hfv] at hi1
  rw [hfv1, hfv] at hd2
  have hmodel := dmCertCheckM_trueR A happ hi1 hd2
  have hσ' : p'.1 = { x.σ with core := p'.1.core } := core_trans (core_trans happ.2.2 hp1) hp2
  rw [← hσ'] at hmodel
  unfold dmCertCheckCR
  refine amXC_ret A (v := b) (σ' := p'.1) (g' := p'.2) ?_ rfl ?_ ?_ hmodel hres2
    (A.grows_trans hgr (A.grows_trans hg1 hg2)) ?_
  · show s.regs.rsp.toBitVec + 48#64 = _
    rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact ⟨rfl, hbp, rfl, rfl, h14, h15⟩
  · exact hkept
  · have hroom : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
    rw [stack_layout x.lo t.regs.rsp.toBitVec hroom, ← hsp]
    simp only [DCOwn]
    rw [hbx] at hm
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
    xnormt
    xsep hm'

include hk hP hL hTK hMQ hMF hFV hM hargs hacc hal in
theorem r_one (σ : DS A.C) (g : A.G) (base : Handle) :
    (cuts A x R ra t).Region ((dmCertCheckCR A).Outcome 0 x R ra t) (.one σ g base) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h14, h15, hdf, hkept, hbx, h13, hbase, hgr, hlo, hfv, hbd, hhd, hwfx⟩, hnh1⟩ := hpre
  have hH : VHeldR A x.S x.B σ g := by
    have h := hmem
    simp only [ACellsR] at h
    exact vheld_ofR A h (by xent)
  obtain ⟨h14t, h15t, ⟨hdi, hsi, hhy, hnh, hnsp, hnhy, hneq⟩, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hxacc, hsa⟩ := hacc
  simp only [dmNeed] at hneed
  change t.regs.r14.toBitVec = x.S at h14t
  change t.regs.r15.toBitVec = x.B at h15t
  change StackArea x.lo t.regs.rsp.toBitVec at hsa
  have hrt := t.regs.rsp.toBitVec.isLt
  have hsrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 := by rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hr8]; exact hsa.below (n := 48) (by lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by have := hsa8.1; lia)
  have hsr : RdOK s.regs.rsp.toBitVec 48 := by
    have h := (hsa.guard (slack := 40) (by lia)).1
    rw [hsrsp]; exact h
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hQr : RdOK s.regs.rbx.toBitVec 16 := by rw [hbx]; exact hxacc
  obtain ⟨y0, y1, hy⟩ : ∃ y0 y1, x.a.hy = [y0, y1] := by
    match h : x.a.hy, hhy with
    | [y0, y1], _ => exact ⟨y0, y1, rfl⟩
  have hdh : dcHyps x.a = [y0.toNat] := by simp only [dcHyps, hy, hnh1]; rfl
  have hy0d : ((stOR A σ).decodeE y0.toNat).isSome := hhd _ (by rw [hdh]; exact List.mem_singleton_self _)
  obtain ⟨x1, gi, Fr, hV1, hst1, -, ⟨hok1, hgok1, hpay1⟩, hacc1, hafter1⟩ :=
    fvar_view hP hMF x.S x.B σ g x.lo hlo hH
  obtain ⟨-, hSA1, hGA1⟩ := hacc1 hA
  have hb32 := (kid_facts2 hok1 (by rw [hst1]; exact hbd)).2.2
  simp only [DCOwn, ACellsR]
  rw [← hbx, hy, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil]
  refine wpS_swap (V := A.V x.S x.B σ g) (Rest := ?rest) ?ent hV1 ?k
  case ent => xent
  case k =>
  xrun hk
  xcallHe hFV with (⟨x1.st, x1.img, gi, 2, y0.toNat⟩ : ConLecheX86.F2.Prove.Store.MkFVar.Args) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [h14S, h15B]
    xnormt; xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok1, hgok1, hpay1⟩, by rw [hst1]; exact hy0d, rfl, ?_⟩
    rw [BitVec.toNat_setWidth]; have := y0.isLt; lia
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14S, h15B]; exact ⟨hSA1, hGA1⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := _) hends.1 h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, GenMadePost2]
  refine wpS_open3 (fun st5 img5 g5 hφ => ?_)
  obtain ⟨hmk5, hok5, hgok5, hpay5, hgrow5, hbase5, hlg5, hfr5, hpd5⟩ := hφ
  simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero] at hmk5 hfr5 hpd5 ⊢
  rw [h14S, h15B]
  obtain ⟨g5', hV5, hg5, hfv5, hlo5⟩ :=
    hafter1 2 y0.toNat _ st5 img5 g5 hmk5 hok5 hgok5 hpay5 hgrow5 hbase5 hlg5 (hfr5 2 (List.mem_singleton_self _)) hpd5
  refine wpS_swap (V := ConLecheX86.Prove.F9.PinsB.HCells x.S x1.hs ∗ ((StoreCells2 x.B x.S img5 ∗ GenCells x.S g5) ∗ Fr))
    (Rest := ?rest2) ?ent2 hV5 ?k2
  case ent2 => xnormt; xent
  case k2 =>
  have hwf1 : x1.st.WF2 := hok1.wf2
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp (show (x1.st.decodeE y0.toNat).isSome by rw [hst1]; exact hy0d)
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp (show (x1.st.decodeE base).isSome by rw [hst1]; exact hbd)
  obtain ⟨hwf5, hx5, hd5⟩ := ConLecheX86.Link.internFVar2_spec_WF2 hwf1 he0 (ConLecheX86.Link.mkFVar2_ok hmk5).2
  have hv32 := (kid_facts2 hok5 (by rw [hd5]; rfl)).2.2
  refine wpS_held (V := A.V x.S x.B (withStR A σ st5) g5') (Rest := ?restHv) ?entHv (fun hHv => ?_)
  case entHv => xent
  obtain ⟨x2, Fr2, hV2, hst2, hok2, hacc2, hafter2⟩ := app_view hP hTK hMQ x.S x.B (withStR A σ st5) g5' x.lo hlo5 hHv
  have hst2' : x2.st = st5 := by rw [hst2]; exact hL.sw _ _
  have hSA2 := hacc2 hA
  refine wpS_swap (V := A.V x.S x.B (withStR A σ st5) g5') (Rest := ?rest3) ?ent3 hV2 ?k3
  case ent3 => xent
  case k3 =>
  xrun hk
  xcallHe hM with (⟨x2.st, x2.img, base, s1.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [h14S, h15B]
    xnormt; xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall]
    refine ⟨hok2, ?_, ?_, zext32 h13 hb32, zext32 rfl hv32⟩
    · rw [hst2', ConLecheX86.Link.decodeE_ext hx5 heb]; rfl
    · rw [hst2', hd5]; rfl
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14S, h15B]; exact hSA2
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨?_, hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1,
      ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2⟩, by xdrop hm'⟩))
    rw [hends.1]; exact Or.inr (Or.inr rfl)
  case hret =>
  intro s2 _
  simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2]
  refine wpS_open2 (fun st6 img6 hφ => ?_)
  obtain ⟨hmk6, hok6, hgrow6⟩ := hφ
  simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero] at hmk6 ⊢
  rw [h14S, h15B]
  obtain ⟨g6, hV6, hg6, hfv6, hlo6⟩ := hafter2 base _ _ st6 img6 hmk6 hok6 hgrow6
  refine wpS_swap (V := StoreCells2 x.B x.S img6 ∗ Fr2) (Rest := ?rest4) ?ent4 hV6 ?k4
  case ent4 => xnormt; xent
  case k4 =>
  rw [hst2'] at hmk6
  obtain ⟨hwf6, hx6, hd6⟩ := ConLecheX86.Link.mkApp2_spec_WF2 hwf5 (ConLecheX86.Link.decodeE_ext hx5 heb) hd5 hmk6
  have hap32 := (kid_facts2 hok6 (by rw [hd6]; rfl)).2.2
  have hp : hypsPart A.C base (dcHyps x.a) σ.core =
      .ok (s2.regs.rax.toBitVec.toNat, A.C.withStore (A.C.withStore σ.core st5) st6) := by
    rw [hdh]
    exact applied_one hL (by rw [hst1] at hmk5; exact hmk5) hmk6
  have hlive : A.LiveH (withStR A (withStR A σ st5) st6) s2.regs.rax.toBitVec.toNat := by
    obtain ⟨v, hv⟩ := live_of_decodeE (st := st6) (by rw [hd6]; rfl)
    obtain ⟨ent, he, -⟩ := node?_eq_some hv
    have e6 : stOR A (withStR A (withStR A σ st5) st6) = st6 := hL.sw _ _
    exact hP.live_mpr _ _ (by rw [e6]; exact hwf6) ⟨ent, by rw [e6]; exact he⟩
  have hdap : ((A.C.store (withStR A (withStR A σ st5) st6).core).decodeE s2.regs.rax.toBitVec.toNat).isSome := by
    show ((stOR A (withStR A (withStR A σ st5) st6)).decodeE _).isSome
    rw [show stOR A (withStR A (withStR A σ st5) st6) = st6 from hL.sw _ _, hd6]; rfl
  xrun hk
  xcut (.applied (withStR A (withStR A σ st5) st6) g6 s2.regs.rax.toBitVec.toNat)
  · exact ⟨hsp, hbp, h14, h15, rfl, hkept, hbx, zext32 rfl hap32, appOK_of_baseR A (σ := σ) hbase hp,
      A.grows_trans hgr (A.grows_trans hg5 hg6), hlo6, hfv6.trans (hfv5.trans hfv), hlive, hdap, hwfx⟩
  · simp only [ACellsR, DCOwn]
    rw [← hbx, hy, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil]
    xnorm_at hm
    xnormt
    xsep hm

include hk hP hL hTK hMQ hMF hFV hM hargs hacc hal in
theorem r_two (σ : DS A.C) (g : A.G) (base : Handle) :
    (cuts A x R ra t).Region ((dmCertCheckCR A).Outcome 0 x R ra t) (.two σ g base) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h14, h15, hdf, hkept, hbx, h13, hbase, hgr, hlo, hfv, hbd, hhd, hwfx⟩, hnh2⟩ := hpre
  have hH : VHeldR A x.S x.B σ g := by
    have h := hmem
    simp only [ACellsR] at h
    exact vheld_ofR A h (by xent)
  obtain ⟨h14t, h15t, ⟨hdi, hsi, hhy, hnh, hnsp, hnhy, hneq⟩, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hxacc, hsa⟩ := hacc
  simp only [dmNeed] at hneed
  change t.regs.r14.toBitVec = x.S at h14t
  change t.regs.r15.toBitVec = x.B at h15t
  change StackArea x.lo t.regs.rsp.toBitVec at hsa
  have hrt := t.regs.rsp.toBitVec.isLt
  have hsrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 := by rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hr8]; exact hsa.below (n := 48) (by lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by have := hsa8.1; lia)
  have hsr : RdOK s.regs.rsp.toBitVec 48 := by
    have h := (hsa.guard (slack := 40) (by lia)).1
    rw [hsrsp]; exact h
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hQr : RdOK s.regs.rbx.toBitVec 16 := by rw [hbx]; exact hxacc
  obtain ⟨y0, y1, hy⟩ : ∃ y0 y1, x.a.hy = [y0, y1] := by
    match h : x.a.hy, hhy with
    | [y0, y1], _ => exact ⟨y0, y1, rfl⟩
  have hdh : dcHyps x.a = [y0.toNat, y1.toNat] := by simp only [dcHyps, hy, hnh2]; rfl
  have hy0d : ((stOR A σ).decodeE y0.toNat).isSome := hhd _ (by rw [hdh]; simp)
  have hy1d : ((stOR A σ).decodeE y1.toNat).isSome := hhd _ (by rw [hdh]; simp)
  obtain ⟨x1, gi, Fr, hV1, hst1, -, ⟨hok1, hgok1, hpay1⟩, hacc1, hafter1⟩ :=
    fvar_view hP hMF x.S x.B σ g x.lo hlo hH
  obtain ⟨-, hSA1, hGA1⟩ := hacc1 hA
  have hb32 := (kid_facts2 hok1 (by rw [hst1]; exact hbd)).2.2
  simp only [DCOwn, ACellsR]
  rw [← hbx, hy, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil]
  refine wpS_swap (V := A.V x.S x.B σ g) (Rest := ?rest) ?ent hV1 ?k
  case ent => xent
  case k =>
  xrun hk
  xcallHe hFV with (⟨x1.st, x1.img, gi, 2, y0.toNat⟩ : ConLecheX86.F2.Prove.Store.MkFVar.Args) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [h14S, h15B]
    xnormt; xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok1, hgok1, hpay1⟩, by rw [hst1]; exact hy0d, rfl, ?_⟩
    rw [BitVec.toNat_setWidth]; have := y0.isLt; lia
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14S, h15B]; exact ⟨hSA1, hGA1⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := _) hends.1 h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, GenMadePost2]
  refine wpS_open3 (fun st5 img5 g5 hφ => ?_)
  obtain ⟨hmk5, hok5, hgok5, hpay5, hgrow5, hbase5, hlg5, hfr5, hpd5⟩ := hφ
  simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero] at hmk5 hfr5 hpd5 ⊢
  rw [h14S, h15B]
  obtain ⟨g5', hV5, hg5, hfv5, hlo5⟩ :=
    hafter1 2 y0.toNat _ st5 img5 g5 hmk5 hok5 hgok5 hpay5 hgrow5 hbase5 hlg5 (hfr5 2 (List.mem_singleton_self _)) hpd5
  refine wpS_swap (V := ConLecheX86.Prove.F9.PinsB.HCells x.S x1.hs ∗ ((StoreCells2 x.B x.S img5 ∗ GenCells x.S g5) ∗ Fr))
    (Rest := ?rest2) ?ent2 hV5 ?k2
  case ent2 => xnormt; xent
  case k2 =>
  have hwf1 : x1.st.WF2 := hok1.wf2
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp (show (x1.st.decodeE y0.toNat).isSome by rw [hst1]; exact hy0d)
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp (show (x1.st.decodeE base).isSome by rw [hst1]; exact hbd)
  obtain ⟨hwf5, hx5, hd5⟩ := ConLecheX86.Link.internFVar2_spec_WF2 hwf1 he0 (ConLecheX86.Link.mkFVar2_ok hmk5).2
  have hv32 := (kid_facts2 hok5 (by rw [hd5]; rfl)).2.2
  refine wpS_held (V := A.V x.S x.B (withStR A σ st5) g5') (Rest := ?restHv) ?entHv (fun hHv => ?_)
  case entHv => xent
  obtain ⟨x2, Fr2, hV2, hst2, hok2, hacc2, hafter2⟩ := app_view hP hTK hMQ x.S x.B (withStR A σ st5) g5' x.lo hlo5 hHv
  have hst2' : x2.st = st5 := by rw [hst2]; exact hL.sw _ _
  have hSA2 := hacc2 hA
  refine wpS_swap (V := A.V x.S x.B (withStR A σ st5) g5') (Rest := ?rest3) ?ent3 hV2 ?k3
  case ent3 => xent
  case k3 =>
  xrun hk
  xcallHe hM with (⟨x2.st, x2.img, base, s1.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [h14S, h15B]
    xnormt; xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall]
    refine ⟨hok2, ?_, ?_, zext32 h13 hb32, zext32 rfl hv32⟩
    · rw [hst2', ConLecheX86.Link.decodeE_ext hx5 heb]; rfl
    · rw [hst2', hd5]; rfl
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14S, h15B]; exact hSA2
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨?_, hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1,
      ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2⟩, by xdrop hm'⟩))
    rw [hends.1]; exact Or.inr (Or.inr rfl)
  case hret =>
  intro s2 _
  simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2]
  refine wpS_open2 (fun st6 img6 hφ => ?_)
  obtain ⟨hmk6, hok6, hgrow6⟩ := hφ
  simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero] at hmk6 ⊢
  rw [h14S, h15B]
  obtain ⟨g6, hV6, hg6, hfv6, hlo6⟩ := hafter2 base _ _ st6 img6 hmk6 hok6 hgrow6
  refine wpS_swap (V := StoreCells2 x.B x.S img6 ∗ Fr2) (Rest := ?rest4) ?ent4 hV6 ?k4
  case ent4 => xnormt; xent
  case k4 =>
  rw [hst2'] at hmk6
  obtain ⟨hwf6, hx6, hd6⟩ := ConLecheX86.Link.mkApp2_spec_WF2 hwf5 (ConLecheX86.Link.decodeE_ext hx5 heb) hd5 hmk6
  have ha1 := (kid_facts2 hok6 (by rw [hd6]; rfl)).2.2
  have hy1d6 : (st6.decodeE y1.toNat).isSome :=
    ConLecheX86.Link.isSome_decodeE_ext hx6 (ConLecheX86.Link.isSome_decodeE_ext hx5 (by rw [hst1]; exact hy1d))
  refine wpS_held (V := A.V x.S x.B (withStR A (withStR A σ st5) st6) g6) (Rest := ?restHv) ?entHv (fun hHv => ?_)
  case entHv => xent
  obtain ⟨x3, gi3, Fr3, hV7, hst3, -, ⟨hok3, hgok3, hpay3⟩, hacc3, hafter3⟩ :=
    fvar_view hP hMF x.S x.B (withStR A (withStR A σ st5) st6) g6 x.lo hlo6 hHv
  obtain ⟨-, hSA3, hGA3⟩ := hacc3 hA
  have hst3' : x3.st = st6 := by rw [hst3]; exact hL.sw _ _
  refine wpS_swap (V := A.V x.S x.B (withStR A (withStR A σ st5) st6) g6) (Rest := ?rest5) ?ent5 hV7 ?k5
  case ent5 => xent
  case k5 =>
  xrun hk
  xcallHe hFV with (⟨x3.st, x3.img, gi3, 3, y1.toNat⟩ : ConLecheX86.F2.Prove.Store.MkFVar.Args) (frame := F3)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [h14S, h15B]
    xnormt; xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok3, hgok3, hpay3⟩, by rw [hst3']; exact hy1d6, rfl, ?_⟩
    rw [BitVec.toNat_setWidth]; have := y1.isLt; lia
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14S, h15B]; exact ⟨hSA3, hGA3⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := _) hends.1 h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s3 _
  simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, GenMadePost2]
  refine wpS_open3 (fun st7 img7 g7 hφ => ?_)
  obtain ⟨hmk7, hok7, hgok7, hpay7, hgrow7, hbase7, hlg7, hfr7, hpd7⟩ := hφ
  simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, memRegion_zero] at hmk7 hfr7 hpd7 ⊢
  rw [h14S, h15B]
  obtain ⟨g7', hV8, hg7, hfv7, hlo7⟩ :=
    hafter3 3 y1.toNat _ st7 img7 g7 hmk7 hok7 hgok7 hpay7 hgrow7 hbase7 hlg7 (hfr7 2 (List.mem_singleton_self _)) hpd7
  refine wpS_swap (V := ConLecheX86.Prove.F9.PinsB.HCells x.S x3.hs ∗ ((StoreCells2 x.B x.S img7 ∗ GenCells x.S g7) ∗ Fr3))
    (Rest := ?rest6) ?ent6 hV8 ?k6
  case ent6 => xnormt; xent
  case k6 =>
  obtain ⟨e1, he1⟩ := Option.isSome_iff_exists.mp (show (x3.st.decodeE y1.toNat).isSome by rw [hst3']; exact hy1d6)
  obtain ⟨hwf7, hx7, hd7⟩ := ConLecheX86.Link.internFVar2_spec_WF2 hok3.wf2 he1 (ConLecheX86.Link.mkFVar2_ok hmk7).2
  have hv3 := (kid_facts2 hok7 (by rw [hd7]; rfl)).2.2
  have hd6' := hd6
  rw [← hst3'] at hd6'
  refine wpS_held (V := A.V x.S x.B (withStR A (withStR A (withStR A σ st5) st6) st7) g7') (Rest := ?restHv) ?entHv (fun hHv => ?_)
  case entHv => xent
  obtain ⟨x4, Fr4, hV9, hst4, hok4, hacc4, hafter4⟩ :=
    app_view hP hTK hMQ x.S x.B (withStR A (withStR A (withStR A σ st5) st6) st7) g7' x.lo hlo7 hHv
  have hst4' : x4.st = st7 := by rw [hst4]; exact hL.sw _ _
  have hSA4 := hacc4 hA
  refine wpS_swap (V := A.V x.S x.B (withStR A (withStR A (withStR A σ st5) st6) st7) g7') (Rest := ?rest7) ?ent7
    hV9 ?k7
  case ent7 => xent
  case k7 =>
  xrun hk
  xcallHe hM with (⟨x4.st, x4.img, s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
    (frame := F4)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [h14S, h15B]
    xnormt; xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok4, ?_, ?_, ?_, zext32 rfl hv3⟩
    · rw [hst4', ConLecheX86.Link.decodeE_ext hx7 hd6']; rfl
    · rw [hst4', hd7]; rfl
    · exact zext32 rfl ha1
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14S, h15B]; exact hSA4
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨?_, hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1,
      ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2⟩, by xdrop hm'⟩))
    rw [hends.1]; exact Or.inr (Or.inr rfl)
  case hret =>
  intro s4 _
  simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2]
  refine wpS_open2 (fun st8 img8 hφ => ?_)
  obtain ⟨hmk8, hok8, hgrow8⟩ := hφ
  simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero] at hmk8 ⊢
  rw [h14S, h15B]
  obtain ⟨g8, hV10, hg8, hfv8, hlo8⟩ := hafter4 _ _ _ st8 img8 hmk8 hok8 hgrow8
  refine wpS_swap (V := StoreCells2 x.B x.S img8 ∗ Fr4) (Rest := ?rest8) ?ent8 hV10 ?k8
  case ent8 => xnormt; xent
  case k8 =>
  rw [hst4'] at hmk8
  obtain ⟨hwf8, hx8, hd8⟩ := ConLecheX86.Link.mkApp2_spec_WF2 hwf7 (ConLecheX86.Link.decodeE_ext hx7 hd6') hd7 hmk8
  have hap32 := (kid_facts2 hok8 (by rw [hd8]; rfl)).2.2
  have hp : hypsPart A.C base (dcHyps x.a) σ.core =
      .ok (s4.regs.rax.toBitVec.toNat, A.C.withStore (A.C.withStore (A.C.withStore (A.C.withStore σ.core st5) st6)
        st7) st8) := by
    rw [hdh]
    exact applied_two hL (by rw [hst1] at hmk5; exact hmk5) hmk6 (by rw [hst3'] at hmk7; exact hmk7) hmk8
  have hlive : A.LiveH (withStR A (withStR A (withStR A (withStR A σ st5) st6) st7) st8) s4.regs.rax.toBitVec.toNat := by
    obtain ⟨v, hv⟩ := live_of_decodeE (st := st8) (by rw [hd8]; rfl)
    obtain ⟨ent, he, -⟩ := node?_eq_some hv
    have e8 : stOR A (withStR A (withStR A (withStR A (withStR A σ st5) st6) st7) st8) = st8 := hL.sw _ _
    exact hP.live_mpr _ _ (by rw [e8]; exact hwf8) ⟨ent, by rw [e8]; exact he⟩
  have hdap : ((A.C.store (withStR A (withStR A (withStR A (withStR A σ st5) st6) st7) st8).core).decodeE
      s4.regs.rax.toBitVec.toNat).isSome := by
    show ((stOR A (withStR A (withStR A (withStR A (withStR A σ st5) st6) st7) st8)).decodeE _).isSome
    rw [show stOR A (withStR A (withStR A (withStR A (withStR A σ st5) st6) st7) st8) = st8 from hL.sw _ _, hd8]; rfl
  xrun hk
  xcut (.applied (withStR A (withStR A (withStR A (withStR A σ st5) st6) st7) st8) g8 s4.regs.rax.toBitVec.toNat)
  · exact ⟨hsp, hbp, h14, h15, rfl, hkept, hbx, zext32 rfl hap32, appOK_of_baseR A (σ := σ) hbase hp,
      A.grows_trans hgr (A.grows_trans hg5 (A.grows_trans hg6 (A.grows_trans hg7 hg8))), hlo8,
      hfv8.trans (hfv7.trans (hfv6.trans (hfv5.trans hfv))), hlive, hdap, hwfx⟩
  · simp only [ACellsR, DCOwn]
    rw [← hbx, hy, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil]
    xnorm_at hm
    xnormt
    xsep hm

include hk hP hTno hL hTK hMQ hMF hexpr hDG hFV hM hargs hacc hal in
/-- From the entry: the prologue, `dm_cert_guard`, the four makes of `certAppliedH` up to `base`, the dispatch on the
number of hypotheses. -/
theorem r_entry : (cuts A x R ra t).Region ((dmCertCheckCR A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal8, hrdi, hrsi⟩ := hpre
  obtain ⟨h14t, h15t, ⟨hdi, hsi, hhy, hnh, hnsp, hnhy, hneq⟩, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hxacc, hsa⟩ := hacc
  simp only [dmNeed] at hneed
  change t.regs.r14.toBitVec = x.S at h14t
  change t.regs.r15.toBitVec = x.B at h15t
  change t.regs.rdi.toBitVec.toNat = x.a.sp at hdi
  change t.regs.rsi.toBitVec = x.a.Q at hsi
  change StackArea x.lo t.regs.rsp.toBitVec at hsa
  have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hrt := t.regs.rsp.toBitVec.isLt
  have hroom : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 48#64) := by
    rw [hsp']; exact hsa.below (n := 48) hroom
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 48#64) := hsa8.guard (by have := hsa8.1; lia)
  have hst48 : StackAt 48 s.regs.rsp.toBitVec := by rw [hsp']; exact hsa.guard (by lia)
  obtain ⟨hrd48, hwr48⟩ := hst48
  have hQr : RdOK s.regs.rsi.toBitVec 16 := by rw [hrsi, hsi]; exact hxacc
  have hsi' : s.regs.rsi.toBitVec = x.a.Q := by rw [hrsi]; exact hsi
  have e48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [cert_pre, MachineData.noMem, ACellsR]
  rw [stack_layout x.lo t.regs.rsp.toBitVec hroom, ← hsp]
  refine wpS_held (V := A.V x.S x.B x.σ x.g) (Rest := ?restH) ?entH (fun hH => ?_)
  case entH => xent
  obtain ⟨x0, F0, hV0, hS0, hB0, hst0, hfv0, hlox0, hrep0, hacc0, hchk0, -⟩ :=
    hP.split x.S x.B x.σ x.g x.lo hlo0 hH
  have hwfx : (stOR A x.σ).WF2 := by rw [← hst0]; exact hrep0.img.wf2
  refine wpS_swap (V := A.V x.S x.B x.σ x.g) (Rest := ?rest0) ?ent0 hV0 ?k0
  case ent0 => xent
  case k0 =>
  xrun hk
  have hDGL := qC_lend hDG hTno (fun c => DCOwn c.a) (fun c => lends_dc c.a)
  xcallHe hDGL with (⟨x0, x.a⟩ : QArgs T DCArgs) (frame := G1)
  case hd => decide
  case hmem =>
    simp only [qLC, lendC, qPass, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [hlox0]
    xnormt; xent
  case hal =>
    show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [dmCertGuardC, qC, sigDC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨by rw [hS0]; exact h14S, by rw [hB0]; exact h15B,
      ⟨by rw [hrdi]; exact hdi, hsi', hhy, hnh, by rw [hst0]; exact hnsp, fun h hh => by rw [hst0]; exact hnhy h hh,
        by rw [hst0]; exact hneq⟩, hrep0, ?_⟩
    rw [hlox0, e48, hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hacc =>
    simp only [dmCertGuardC, qC, sigDC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hacc0 hA, hxacc, ?_⟩
    rw [hlox0, e48]; exact hsa8
  case hstk =>
    simp only [Reg64s.get64]
    rw [e48]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 hres1
  simp only [qLC, lendC, qKeep]
  refine wpS_openK (fun x0' hφ => ?_)
  obtain ⟨hcs, hrep0'⟩ := hφ
  obtain ⟨b, hb, hrax⟩ := hres1
  simp only [resB, afterCall, MachineData.noMem] at hrax
  simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, memRegion_zero]
  rw [hlox0, e48]
  obtain ⟨g1, hV1, hg1, hfv1, hlo1⟩ := hchk0 x0' hcs hrep0'
  refine wpS_swap (V := QCells x0' ∗ F0) (Rest := ?rest1) ?ent1 hV1 ?k1
  case ent1 => xnormt; xent
  case k1 =>
  have hgd := guard_viewR A hP hst0 hfv0 hrep0 hH hb
  cases b with
  | false =>
    have hR : s1.regs.rax = ⟨0#64⟩ := by
      rcases h : s1.regs.rax with ⟨v⟩
      rw [h] at hrax; simp only at hrax; rw [hrax]; simp
    rw [hR]
    xrun hk
    xend
    unfold dmCertCheckCR
    refine amXC_ret A (v := false) (σ' := x.σ) (g' := g1) ?_ rfl hsaved hkept (dmCertCheckM_falseR A hgd) ?_ hg1 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · show (BitVec.setWidth 32 (0#64) ≠ 0#32) ↔ false = true
      decide
    · rw [stack_layout x.lo t.regs.rsp.toBitVec hroom, ← hsp]
      simp only [ACellsR, sigDC] at hm ⊢
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
      xnormt
      xsep hm'
  | true =>
    have hR : s1.regs.rax = ⟨1#64⟩ := by
      rcases h : s1.regs.rax with ⟨v⟩
      rw [h] at hrax; simp only at hrax; rw [hrax]; simp
    rw [hR]
    have hwf0 : (stOR A x.σ).WF2 := by rw [← hst0]; exact hrep0.img.wf2
    have hsp32 : x.a.sp < 2 ^ 32 := (kid_facts2 hrep0.img (by
      rw [hst0]; obtain ⟨v, hv⟩ := hnsp; exact ConLecheX86.Link.decodeE_isSome_of_view hwf0.toWF (ConLecheX86.Link.viewE_of_node hv))).2.2
    refine wpS_held (V := A.V x.S x.B x.σ g1) (Rest := ?restHv) ?entHv (fun hHv => ?_)
    case entHv => xent
    obtain ⟨x1, gi1, Fr1, hV2, hst1, hpins1, ⟨hok1, hgok1, hpay1⟩, hacc1, hafter1⟩ :=
      fvar_view hP hMF x.S x.B x.σ g1 x.lo hlo1 hHv
    obtain ⟨hHr1, hSA1, hGA1⟩ := hacc1 hA
    have hlen1 : x1.hs.length = 4096 := hpins1.1
    have hH1 : RdOK (s.regs.r14.toBitVec + 8468#64) 4 := by
      rw [h14S]; have h := hHr1.sub (4 * 69) 4 (by lia); rwa [BitVec.add_assoc] at h
    have hn1 := dec_BI_NAT hpins1
    refine wpS_swap (V := A.V x.S x.B x.σ g1) (Rest := ?rest2) ?ent2 hV2 ?k2
    case ent2 => xent
    case k2 =>
    rw [hcell69 x.S s.regs.r14.toBitVec h14S x1.hs hlen1]
    xrun hk
    xcallHe hFV with (⟨x1.st, x1.img, gi1, 0, hslot x1.hs 69⟩ : ConLecheX86.F2.Prove.Store.MkFVar.Args) (frame := G2)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [h14S, h15B]
      xnormt; xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok1, hgok1, hpay1⟩, by rw [hn1]; rfl, rfl, ?_⟩
      rw [BitVec.toNat_setWidth]; have := (x1.hs.getD 69 0#32).isLt; unfold hslot; lia
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14S, h15B]; exact ⟨hSA1, hGA1⟩
    case hstk => simp only [Reg64s.get64]; rw [e48]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := _) hends.1 h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s2 _
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, GenMadePost2]
    refine wpS_open3 (fun st1 img1 g1g hφ => ?_)
    obtain ⟨hmk1, hok1', hgok1', hpay1', hgrow1, hbase1, hlg1, hfr1, hpd1⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, memRegion_zero] at hmk1 hfr1 hpd1 ⊢
    rw [h14S, h15B]
    obtain ⟨g2, hV3, hg2, hfv2, hlo2⟩ :=
      hafter1 0 _ _ st1 img1 g1g hmk1 hok1' hgok1' hpay1' hgrow1 hbase1 hlg1 (hfr1 2 (List.mem_singleton_self _)) hpd1
    rw [hcell69 x.S x.S rfl x1.hs hlen1] at hV3
    refine wpS_swap (Rest := ?rest3) ?ent3 hV3 ?k3
    case ent3 => xnormt; xent
    case k3 =>
    rw [hst1] at hmk1 hn1
    obtain ⟨hwfs1, hxs1, hds1⟩ := ConLecheX86.Link.internFVar2_spec_WF2 hwf0 hn1 (ConLecheX86.Link.mkFVar2_ok hmk1).2
    have hfx32 := (kid_facts2 hok1' (by rw [hds1]; rfl)).2.2
    refine wpS_held (V := A.V x.S x.B (withStR A x.σ st1) g2) (Rest := ?restHv) ?entHv (fun hHv => ?_)
    case entHv => xent
    obtain ⟨x2, gi2, Fr2, hV4, hst2, hpins2, ⟨hok2, hgok2, hpay2⟩, hacc2, hafter2⟩ :=
      fvar_view hP hMF x.S x.B (withStR A x.σ st1) g2 x.lo hlo2 hHv
    obtain ⟨hHr2, hSA2, hGA2⟩ := hacc2 hA
    have hlen2 : x2.hs.length = 4096 := hpins2.1
    have hst2' : x2.st = st1 := by rw [hst2]; exact hL.sw _ _
    have hn2 := dec_BI_NAT hpins2
    rw [hst2'] at hn2
    have hna := ConLecheX86.Link.decodeE_ext hxs1 hn1
    have hnn : hslot x2.hs 69 = hslot x1.hs 69 := by
      have h := (hexpr hwfs1 hn2).symm.trans (hexpr hwfs1 hna)
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.1
    refine wpS_swap (V := A.V x.S x.B (withStR A x.σ st1) g2) (Rest := ?rest4) ?ent4 hV4 ?k4
    case ent4 => xent
    case k4 =>
    rw [hcell69 x.S s.regs.r14.toBitVec h14S x2.hs hlen2]
    xrun hk
    xcallHe hFV with (⟨x2.st, x2.img, gi2, 1, hslot x2.hs 69⟩ : ConLecheX86.F2.Prove.Store.MkFVar.Args) (frame := G3)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [h14S, h15B]
      xnormt; xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok2, hgok2, hpay2⟩, by rw [hst2', hn2]; rfl, rfl, ?_⟩
      rw [BitVec.toNat_setWidth]; have := (x2.hs.getD 69 0#32).isLt; unfold hslot; lia
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14S, h15B]; exact ⟨hSA2, hGA2⟩
    case hstk => simp only [Reg64s.get64]; rw [e48]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := _) hends.1 h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s3 _
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, GenMadePost2]
    refine wpS_open3 (fun st2 img2 g2g hφ => ?_)
    obtain ⟨hmk2, hok2', hgok2', hpay2', hgrow2, hbase2, hlg2, hfr2, hpd2⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, memRegion_zero] at hmk2 hfr2 hpd2 ⊢
    rw [h14S, h15B]
    obtain ⟨g3, hV5, hg3, hfv3, hlo3⟩ :=
      hafter2 1 _ _ st2 img2 g2g hmk2 hok2' hgok2' hpay2' hgrow2 hbase2 hlg2 (hfr2 2 (List.mem_singleton_self _)) hpd2
    rw [hcell69 x.S x.S rfl x2.hs hlen2] at hV5
    refine wpS_swap (Rest := ?rest5) ?ent5 hV5 ?k5
    case ent5 => xnormt; xent
    case k5 =>
    rw [hst2', hnn] at hmk2
    obtain ⟨hwfs2, hxs2, hds2⟩ := ConLecheX86.Link.internFVar2_spec_WF2 hwfs1 hna (ConLecheX86.Link.mkFVar2_ok hmk2).2
    have hfy32 := (kid_facts2 hok2' (by rw [hds2]; rfl)).2.2
    xrun hk
    refine wpS_held (V := A.V x.S x.B (withStR A (withStR A x.σ st1) st2) g3) (Rest := ?restHv) ?entHv (fun hHv => ?_)
    case entHv => xent
    obtain ⟨x3, Fr3, hV6, hst3, hok3, hacc3, hafter3⟩ :=
      app_view hP hTK hMQ x.S x.B (withStR A (withStR A x.σ st1) st2) g3 x.lo hlo3 hHv
    have hst3' : x3.st = st2 := by rw [hst3]; exact hL.sw _ _
    have hSA3 := hacc3 hA
    obtain ⟨esp, hesp⟩ := Option.isSome_iff_exists.mp (show ((stOR A x.σ).decodeE x.a.sp).isSome by
      obtain ⟨v, hv⟩ := hnsp
      exact ConLecheX86.Link.decodeE_isSome_of_view hwf0.toWF (ConLecheX86.Link.viewE_of_node hv))
    have hsp2 := ConLecheX86.Link.decodeE_ext hxs2 (ConLecheX86.Link.decodeE_ext hxs1 hesp)
    have hfx2 := ConLecheX86.Link.decodeE_ext hxs2 hds1
    refine wpS_swap (V := A.V x.S x.B (withStR A (withStR A x.σ st1) st2) g3) (Rest := ?rest6) ?ent6 hV6 ?k6
    case ent6 => xent
    case k6 =>
    xcallHe hM with (⟨x3.st, x3.img, x.a.sp, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := G4)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [h14S, h15B]
      xnormt; xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hok3, by rw [hst3', hsp2]; rfl, by rw [hst3', hfx2]; rfl, ?_, zext32 rfl hfx32⟩
      exact zext32 (by rw [hrdi]; exact hdi) hsp32
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14S, h15B]; exact hSA3
    case hstk => simp only [Reg64s.get64]; rw [e48]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (Or.inr ⟨⟨?_, hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1,
        ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2⟩, by xdrop hm'⟩))
      rw [hends.1]; exact Or.inr (Or.inr rfl)
    case hret =>
    intro s4 _
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2]
    refine wpS_open2 (fun st3 img3 hφ => ?_)
    obtain ⟨hmk3, hok3', hgrow3⟩ := hφ
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero] at hmk3 ⊢
    rw [h14S, h15B]
    obtain ⟨g4, hV7, hg4, hfv4, hlo4⟩ := hafter3 _ _ _ st3 img3 hmk3 hok3' hgrow3
    refine wpS_swap (V := StoreCells2 x.B x.S img3 ∗ Fr3) (Rest := ?rest7) ?ent7 hV7 ?k7
    case ent7 => xnormt; xent
    case k7 =>
    rw [hst3'] at hmk3
    obtain ⟨hwfs3, hxs3, hds3⟩ := ConLecheX86.Link.mkApp2_spec_WF2 hwfs2 hsp2 hfx2 hmk3
    have hb1_32 := (kid_facts2 hok3' (by rw [hds3]; rfl)).2.2
    have hfy3 := ConLecheX86.Link.decodeE_ext hxs3 hds2
    refine wpS_held (V := A.V x.S x.B (withStR A (withStR A (withStR A x.σ st1) st2) st3) g4) (Rest := ?restHv) ?entHv (fun hHv => ?_)
    case entHv => xent
    obtain ⟨x4, Fr4, hV8, hst4, hok4, hacc4, hafter4⟩ :=
      app_view hP hTK hMQ x.S x.B (withStR A (withStR A (withStR A x.σ st1) st2) st3) g4 x.lo hlo4 hHv
    have hst4' : x4.st = st3 := by rw [hst4]; exact hL.sw _ _
    have hSA4 := hacc4 hA
    refine wpS_swap (V := A.V x.S x.B (withStR A (withStR A (withStR A x.σ st1) st2) st3) g4) (Rest := ?rest8) ?ent8
      hV8 ?k8
    case ent8 => xent
    case k8 =>
    xrun hk
    xcallHe hM with (⟨x4.st, x4.img, s4.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
      (frame := G5)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [h14S, h15B]
      xnormt; xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hok4, by rw [hst4', hds3]; rfl, by rw [hst4', hfy3]; rfl, zext32 rfl hb1_32, zext32 rfl hfy32⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14S, h15B]; exact hSA4
    case hstk => simp only [Reg64s.get64]; rw [e48]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (Or.inr ⟨⟨?_, hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1,
        ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2⟩, by xdrop hm'⟩))
      rw [hends.1]; exact Or.inr (Or.inr rfl)
    case hret =>
    intro s5 _
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2]
    refine wpS_open2 (fun st4 img4 hφ => ?_)
    obtain ⟨hmk4, hok4', hgrow4⟩ := hφ
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero] at hmk4 ⊢
    rw [h14S, h15B]
    obtain ⟨g5, hV9, hg5, hfv5, hlo5⟩ := hafter4 _ _ _ st4 img4 hmk4 hok4' hgrow4
    refine wpS_swap (V := StoreCells2 x.B x.S img4 ∗ Fr4) (Rest := ?rest9) ?ent9 hV9 ?k9
    case ent9 => xnormt; xent
    case k9 =>
    rw [hst4'] at hmk4
    obtain ⟨hwfs4, hxs4, hds4⟩ := ConLecheX86.Link.mkApp2_spec_WF2 hwfs3 hds3 hfy3 hmk4
    have hbase32 := (kid_facts2 hok4' (by rw [hds4]; rfl)).2.2
    have hbaseOK : BaseOKR A x (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4)
        s5.regs.rax.toBitVec.toNat :=
      ⟨hgd, certApplied_run hexpr hL hwf0 hn1 hmk1 hmk2 hmk3 hmk4, rfl⟩
    have hgrA : A.Grows x.σ x.g (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4) g5 :=
      A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg3 (A.grows_trans hg4 hg5)))
    have hfvA : A.fv (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4) g5 = fvxR A x :=
      hfv5.trans (hfv4.trans (hfv3.trans (hfv2.trans hfv1)))
    have hstA : stOR A (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4) = st4 := hL.sw _ _
    have hbd : ((stOR A (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4)).decodeE
        s5.regs.rax.toBitVec.toNat).isSome := by rw [hstA, hds4]; rfl
    have hhd : ∀ h ∈ dcHyps x.a,
        ((stOR A (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4)).decodeE h).isSome := by
      intro h hh
      obtain ⟨v, hv⟩ := hnhy h hh
      rw [hstA]
      exact ConLecheX86.Link.isSome_decodeE_ext hxs4 (ConLecheX86.Link.isSome_decodeE_ext hxs3
        (ConLecheX86.Link.isSome_decodeE_ext hxs2 (ConLecheX86.Link.isSome_decodeE_ext hxs1
        (ConLecheX86.Link.decodeE_isSome_of_view hwf0.toWF (ConLecheX86.Link.viewE_of_node hv)))))
    have hrsp40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec := by rw [← hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    simp only [DCOwn]
    rw [← hsi']
    xrun hk
    ·
      rename_i h1
      have hn1' : x.a.nh = 1 := by
        have h := congrArg BitVec.toNat h1
        simp only [BitVec.toNat_ofNat] at h
        lia
      xcut (.one (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4) g5 s5.regs.rax.toBitVec.toNat)
      · exact ⟨⟨hrsp40, hsaved.2.1, h14, h15, rfl, hkept, hsi', zext32 rfl hbase32, hbaseOK, hgrA, hlo5, hfvA,
          hbd, hhd, hwfx⟩, hn1'⟩
      · rw [← hsaved.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        simp only [DCOwn, ACellsR]
        rw [← hsi']
        have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (pointsTo32_memRegion _ _)))) hm
        xsep hm'
    ·
      rename_i h1 h2
      have hn2' : x.a.nh = 2 := by
        have h := congrArg BitVec.toNat h2
        simp only [BitVec.toNat_ofNat] at h
        lia
      xcut (.two (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4) g5 s5.regs.rax.toBitVec.toNat)
      · exact ⟨⟨hrsp40, hsaved.2.1, h14, h15, rfl, hkept, hsi', zext32 rfl hbase32, hbaseOK, hgrA, hlo5, hfvA,
          hbd, hhd, hwfx⟩, hn2'⟩
      · rw [← hsaved.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        simp only [DCOwn, ACellsR]
        rw [← hsi']
        have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (pointsTo32_memRegion _ _)))) hm
        xsep hm'
    ·
      rename_i h1 h2
      have hn0 : x.a.nh = 0 := by
        have e1 : BitVec.ofNat 32 x.a.nh ≠ 1#32 := by intro he; rw [he] at h1; exact absurd h1 (by decide)
        have e2 : BitVec.ofNat 32 x.a.nh ≠ 2#32 := by intro he; rw [he] at h2; exact absurd h2 (by decide)
        have f1 : x.a.nh ≠ 1 := fun he => e1 (by rw [he])
        have f2 : x.a.nh ≠ 2 := fun he => e2 (by rw [he])
        lia
      have hdh : dcHyps x.a = [] := by simp only [dcHyps, hn0, List.take_zero, List.map_nil]
      have hp : hypsPart A.C s5.regs.rax.toBitVec.toNat (dcHyps x.a)
          (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4).core =
          .ok (s5.regs.rax.toBitVec.toNat, (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4).core) := by
        rw [hdh]; exact applied_nil
      have hlive : A.LiveH (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4)
          s5.regs.rax.toBitVec.toNat := by
        obtain ⟨v, hv⟩ := live_of_decodeE (st := st4) (by rw [hds4]; rfl)
        obtain ⟨ent, he, -⟩ := node?_eq_some hv
        exact hP.live_mpr _ _ (by rw [hstA]; exact hwfs4) ⟨ent, by rw [hstA]; exact he⟩
      have hap : AppOKR A x (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4)
          s5.regs.rax.toBitVec.toNat :=
        appOK_of_baseR (σ := withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4) A hbaseOK hp
      xcut (.applied (withStR A (withStR A (withStR A (withStR A x.σ st1) st2) st3) st4) g5 s5.regs.rax.toBitVec.toNat)
      · exact ⟨by have := hrsp40; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hsaved.2.1, h14, h15, rfl, hkept, hsi', zext32 rfl hbase32, hap, hgrA,
          hlo5, hfvA, hlive, hbd, hwfx⟩
      · rw [← hsaved.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        simp only [DCOwn, ACellsR]
        rw [← hsi']
        have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (pointsTo32_memRegion _ _)))) hm
        xsep hm'

end Regions

theorem exprHitF2 : ConLecheX86.F2.Prove.F9.PinsC.ReducePin.ExprHitF2 :=
  fun hwf _ _ hd => ConLecheX86.F2.Prove.F9.PinsC.internExprT_hitWF2 hwf hd

/-- **`dm_cert_check` meets `dmCertCheckC A`** on every host that holds its code, at every placement `k`, RELATIVE to
the contracts of its callees (`dm_cert_guard`, `st_mk_fvar`, `st_mk_app`, `infer`, `defeq`) and to the model laws
`CoreLaws`, `FvLift`, `TablesKeep2`, `MkQ`, `MkFQ`. -/
theorem dmCertCheck_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables2) (hP : PinsCIR A T)
    (hTno : ∀ S vi, SepProp.NoRO (T.cells S vi)) (hL : CoreLaws A.C) (hFL : FvLiftR A) (hTK : TablesKeep2 T)
    (hMQ : MkQ T) (hMF : MkFQ T)
    (hDG : (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard"))
    (hFV : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hM : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hI : (inferDCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (dmCertCheckCR A).Meets 0 (Kraken.Labels.label! "dm_cert_check") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts A x R ra t).runs_label
    (fun
      | .entry => r_entry (hk := hk) (hP := hP) (hTno := hTno) (hL := hL) (hTK := hTK) (hMQ := hMQ) (hMF := hMF)
          (hexpr := exprHitF2) (hDG := hDG) (hFV := hFV) (hM := hM) (x := x) (R := R) (ra := ra) (t := t) (hargs := hargs)
          (hacc := hacc) (hal := hal)
      | .one σ g b => r_one (hk := hk) (hP := hP) (hL := hL) (hTK := hTK) (hMQ := hMQ) (hMF := hMF) (hFV := hFV)
          (hM := hM) (x := x) (R := R) (ra := ra) (t := t) (hargs := hargs) (hacc := hacc) (hal := hal) σ g b
      | .two σ g b => r_two (hk := hk) (hP := hP) (hL := hL) (hTK := hTK) (hMQ := hMQ) (hMF := hMF) (hFV := hFV)
          (hM := hM) (x := x) (R := R) (ra := ra) (t := t) (hargs := hargs) (hacc := hacc) (hal := hal) σ g b
      | .applied σ g ap => r_applied (hk := hk) (hP := hP) (hFL := hFL) (hI := hI) (hD := hD) (x := x) (R := R)
          (ra := ra) (t := t) (hargs := hargs) (hacc := hacc) (hal := hal) σ g ap)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl⟩ hmem

end ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck
