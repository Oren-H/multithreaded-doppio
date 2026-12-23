import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part144.MtRConclB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC inferC defeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.F2.Prove.F11.G4.Part144.ConclB
open_if_ns ConLecheX86.Prove.F11.G4.Part144.ConclB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.Prove.F11.G4.P6 hiding mtC pbC
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.MinorTy (u32s)

/-! ## The u32 cells of a handle list (calls 6 and 8) -/

section U32

variable [XHost]

end U32

/-! ## The six scratch slots of the frame -/

section Frame

variable [XHost]

end Frame

/-! ## What the calls leave in the model (calls 6, 8 and 9) -/

section Model

variable {σ : Type} [IndCtx σ]

theorem cb_mkAppN_run_append : ∀ (as bs : List Handle) (f g r : Handle) (s0 s1 s2 : σ),
    (mkAppNF2 f as : AM σ Handle).run s0 = .ok (g, s1) →
    (mkAppNF2 g bs : AM σ Handle).run s1 = .ok (r, s2) →
    (mkAppNF2 f (as ++ bs) : AM σ Handle).run s0 = .ok (r, s2) := by
  intro as
  induction as with
  | nil =>
    intro bs f g r s0 s1 s2 h1 h2
    have h0 : (mkAppNF2 f ([] : List Handle) : AM σ Handle).run s0 = .ok (f, s0) := rfl
    rw [h0] at h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨hg, hs⟩ := h1
    subst hg; subst hs
    exact h2
  | cons a as ih =>
    intro bs f g r s0 s1 s2 h1 h2
    have h1' : ((internEF2 (.app f a) : AM σ Handle) >>= fun h => mkAppNF2 h as).run s0 = .ok (g, s1) := h1
    obtain ⟨h, s', hi, hrest⟩ := ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_run_bind_split h1'
    show ((internEF2 (.app f a) : AM σ Handle) >>= fun h => mkAppNF2 h (as ++ bs)).run s0 = .ok (r, s2)
    rw [StateT.run_bind, hi]
    exact ih bs h g r s' s1 s2 hrest h2

/-- **The last argument alone is `st_mk_app`'s step**: `mkAppN f (cs ++ [b])` is `mkAppN f cs` and then one
interned application. Calls 8 and 9 (`cs = ra.drop ci.nPc`, `b = capp`). -/
theorem cb_mkAppN_run_snoc {cs : List Handle} {f g r b : Handle} {s0 s1 s2 : σ}
    (h1 : (mkAppNF2 f cs : AM σ Handle).run s0 = .ok (g, s1))
    (h2 : (internEF2 (.app g b) : AM σ Handle).run s1 = .ok (r, s2)) :
    (mkAppNF2 f (cs ++ [b]) : AM σ Handle).run s0 = .ok (r, s2) := by
  refine cb_mkAppN_run_append cs [b] f g r s0 s1 s2 h1 ?_
  have e : (mkAppNF2 g ([b] : List Handle) : AM σ Handle) = internEF2 (.app g b) := by
    show ((internEF2 (.app g b) : AM σ Handle) >>= fun h => mkAppNF2 h ([] : List Handle)) = _
    rw [show ((fun h => mkAppNF2 h ([] : List Handle)) : Handle → AM σ Handle) = Pure.pure from rfl,
      bind_pure]
  rw [e]
  exact h2

end Model

/-! ## The tier: `st_mk_app`'s model is the tier's `internE` (call 9) -/

section Tier

variable (T : TierI)

/-- **`st_mk_app`'s model IS an interned application of the tier**, as a run. -/
theorem cb_mkAppH_run {f b r : Handle} {s1 s2 : RState}
    (h : (ConLecheX86.Model.M3c.mkAppHF2 f b : RM Handle).run s1 = .ok (r, s2)) :
    (@internEF2 RState T.I (.app f b)).run s1 = .ok (r, s2) := by
  have e : (ConLecheX86.Model.M3c.mkAppHF2 f b : RM Handle) = @internEF2 RState T.I (.app f b) :=
    (tier_internE T (.app f b)).symm
  rw [← e]
  exact h

/-- **Calls 8 and 9 together are the model's step 5 of `minorTy_eq`**: `mkAppN mc (ra.drop ci.nPc ++ [capp])`,
the one `hconcl` of `cdone_of`. -/
theorem cb_concl_run {cs : List Handle} {mc g concl capp : Handle} {sd se sf : RState}
    (h8 : (@mkAppNF2 RState T.I mc cs).run sd = .ok (g, se))
    (h9 : (ConLecheX86.Model.M3c.mkAppHF2 g capp : RM Handle).run se = .ok (concl, sf)) :
    (@mkAppNF2 RState T.I mc (cs ++ [capp])).run sd = .ok (concl, sf) :=
  @cb_mkAppN_run_snoc RState T.I cs mc g concl capp sd se sf h8 (cb_mkAppH_run T h9)

end Tier

/-! ## Reading a number back out of a frame slot (call 7), and a handle through `%eax` -/

/-! ## The `all` array (call 10) -/

section Alloc

variable [XHost]

end Alloc

section Lend

variable (T : TierI) [XHost]

/-- What the caller keeps of an `rmC` post: all of it but the argument cells. -/
def cb_kKeep {α β : Type} (sig : KSig α β) (m : α → EnvV → Bool → RM β) (a : KArgs T.V α)
    (t s : MachineData) : SepProp :=
  ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat,
    ⌜m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep T.V a.fe x' σ' ∧ KGeom T.V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img⌝ ∗
    (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- What the caller passes beside the lent cells (the pure fact pins the ghost). -/
def cb_kPass {α : Type} (y : KArgs T.V α) (X : SepProp) (a : KArgs T.V α) (t : MachineData) : SepProp :=
  ⌜a = y⌝ ∗ (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ X ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

omit [XHost] in
theorem cb_kKeep_noRO {α β : Type} (sig : KSig α β) (m : α → EnvV → Bool → RM β) (a : KArgs T.V α)
    (t s : MachineData) : SepProp.NoRO (cb_kKeep T sig m a t s) := by
  unfold cb_kKeep
  refine SepProp.NoRO.sepExists fun v => SepProp.NoRO.sepExists fun σ' =>
    SepProp.NoRO.sepExists fun x' => SepProp.NoRO.sepExists fun φ' => ?_
  exact (SepProp.NoRO.pure _).sepConj ((T.cells_noRO _ _ _).sepConj
    ((KnotWords_noRO _ _ _ _).sepConj (SepProp.NoRO.memRegion _ _)))

theorem cb_post_kKeep {α β : Type} (sig : KSig α β) (m : α → EnvV → Bool → RM β) (n : Nat)
    (a : KArgs T.V α) (t s : MachineData) :
    (rmC T.V sig m n).post a t s ⊢ cb_kKeep T sig m a t s ∗ anyHeap := by
  simp only [rmC, cb_kKeep]
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
    sepExists_elim fun φ' => pure_elim fun hφ => ?_
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro v))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro σ'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro x'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro φ'))
  refine entails_trans ?_ (sepConj_mono_left (pure_intro hφ))
  refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap (sig.xcells a.a)))
  xent

/-- **An `rmC` callee met with lending**: the caller lends `Own` (read-only as `Lent`) and passes `X` beside
it, `Lent ∗ X` being the callee's argument cells at the ghost `y`. -/
theorem cb_rmC_lend {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat} {f : Int64}
    (hc : (rmC T.V sig m n).Meets 0 f) (y : KArgs T.V α) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ X ⊢ sig.xcells y.a) :
    (lendC (rmC T.V sig m n) (fun _ _ => Own) (cb_kPass T y X) (cb_kKeep T sig m)).Meets 0 f := by
  refine meets_lend hc (fun _ _ => Own) (fun _ _ => Lent) (cb_kPass T y X) (cb_kKeep T sig m)
    (fun _ _ => hl) ?_ (cb_post_kKeep T sig m n) (cb_kKeep_noRO T sig m)
  intro a t
  simp only [cb_kPass, rmC]
  rw [sepConj_pure_left_comm]
  refine pure_elim fun ha => ?_
  subst ha
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hx)))
  xent

/-- **THE CALL RULE OF THE KNOT FORM WITH LENDING.** As `wpS_callK`, the argument cells given as `Own ∗ X`:
`Own` lent read-only as `Lent`, `X` read-only already and duplicated (`hdup`), `Lent ∗ X` the callee's cells;
at the return the caller has `Own ∗ X` again. -/
theorem cb_wpS_callK_lend {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmC T.V sig m n).Meets 0 f) (y : KArgs T.V α) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ X ⊢ sig.xcells y.a) (hdup : X ⊢ X ∗ X)
    (hmem : P ⊢ KAt T.V y y.x y.φ (Own ∗ X) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc T.V y.S y.B y.x) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : β) (σ' : RState) (x' : KImg T.V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep T.V y.fe x' σ' →
      KGeom T.V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt T.V y x' φ' (Own ∗ X) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt (cb_rmC_lend T hc y Own Lent X hl hx) (x := y) (F := X ∗ F) (D := 8)
    (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((Own ∗ (⌜y = y⌝ ∗ (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ X ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)))) ∗ (X ∗ F))
    rw [pure_sepConj_of_true rfl]
    simp only [KAt]
    rw [hsplit]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono_right hdup)))) ?_
    xent
  ·
    refine ⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [lendC, cb_kKeep] at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_pure_left_comm, sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hext_pk⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hext_pk mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (ConLecheX86.Prove.F7.any_absorb hm')
  ·
    refine ⟨hacc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end Lend

section Calls89

variable [XHost] (T : TierI)

theorem cb_call9_mk_app {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {nd : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hap : (mkAppK T.V nd).Meets 0 f) (y : KArgs T.V ConLecheX86.Prove.F7.HH)
    {mc capp u : Handle} {cs : List Handle} {σ8 : RState}
    (hy : y.a = ⟨u, capp⟩)
    (hmem : P ⊢ F2.Prove.F7.KAt T.V y y.x y.φ emp s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hdi : s.regs.rdi.toBitVec.toNat = u) (hsi : s.regs.rsi.toBitVec.toNat = capp)
    (hlu : LiveE y.σ.store u) (hlc : LiveE y.σ.store capp)
    (hrep : F2.Prove.F7.KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc T.V y.S y.B y.x) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hprev : (@mkAppNF2 RState T.I mc cs).run σ8 = .ok (u, y.σ))
    (hret : ∀ (s' : MachineData) (concl : Handle) (σ9 : RState) (x9 : KImg T.V) (φ9 : Nat),
      (@mkAppNF2 RState T.I mc (cs ++ [capp])).run σ8 = .ok (concl, σ9) →
      (afterCall s s').regs.rax.toBitVec.toNat = concl → LiveE σ9.store concl →
      F2.Prove.F7.KRep T.V y.fe x9 σ9 → KGeom T.V y.x x9 → y.σ.store.Ext σ9.store → φ9 ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ9.store y.x.img x9.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (F2.Prove.F7.KAt T.V y x9 φ9 emp s.regs.rsp.toBitVec F)))
    (hend : ∀ (r a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s r).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine F2.Prove.F7.wpS_callK T.V htgt hap y hmem h14 h15 ?_ hrep htop htop hlo hneed hacc
    trivial harea hal hdf ?_ hend
  ·
    rw [hy]
    refine ⟨?_, ?_, hlu, hlc⟩
    · rw [ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_callEntry_rdi]; exact hdi
    · rw [ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_callEntry_rsi]; exact hsi
  ·
    intro s' body σ9 x9 φ9 hm hres hrep9 hgeo9 hext9 hφ9 hext9_pk
    obtain ⟨hrax, hlive⟩ := hres
    refine hret s' body σ9 x9 φ9 ?_ hrax hlive hrep9 hgeo9 hext9 hφ9 hext9_pk
    rw [hy] at hm
    exact cb_concl_run T hprev hm

theorem cb_call8_mk_app {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {nd : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (han : (mkAppNK T nd).Meets 0 f) (y : KArgs T.V AnA)
    {mc : Handle} {buf : BitVec 64} {ra : List Handle} {nPc n : Nat}
    (hy : y.a = ⟨mc, buf, nPc, ra.drop nPc⟩)
    (h32 : ∀ h ∈ ra.drop nPc, h < 2 ^ 32)
    (hrd : RdOK (buf + BitVec.ofNat 64 (4 * nPc)) (4 * (ra.drop nPc).length))
    (hmem : P ⊢ F2.Prove.F7.KAt T.V y y.x y.φ
      (IbList (buf + BitVec.ofNat 64 (4 * nPc)) (u32s (ra.drop nPc)) ∗ SepProp.emp)
      s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hdi : s.regs.rdi.toBitVec.toNat = mc)
    (hsi : s.regs.rsi.toBitVec = buf)
    (hdx : s.regs.rdx.toBitVec.toNat = nPc) (hcx : s.regs.rcx.toBitVec.toNat = n)
    (hn : n = ra.length)
    (hlmc : LiveE y.σ.store mc) (hlra : ∀ c ∈ ra, LiveE y.σ.store c)
    (hrep : F2.Prove.F7.KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc T.V y.S y.B y.x) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat),
      (@mkAppNF2 RState T.I mc (ra.drop nPc)).run y.σ = .ok (v, σ') →
      (afterCall s s').regs.rax.toBitVec.toNat = v → LiveE σ'.store v →
      F2.Prove.F7.KRep T.V y.fe x' σ' → KGeom T.V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (F2.Prove.F7.KAt T.V y x' φ'
          (IbList (buf + BitVec.ofNat 64 (4 * nPc)) (u32s (ra.drop nPc)) ∗ SepProp.emp)
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (r a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s r).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine cb_wpS_callK_lend T htgt han y
    (IbList (buf + BitVec.ofNat 64 (4 * nPc)) (u32s (ra.drop nPc)))
    (pointsToWords32RO (buf + BitVec.ofNat 64 (4 * nPc)) (u32s (ra.drop nPc))) SepProp.emp
    (ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_lends_u32s _ _) ?_ (Entails.of_eq (sepConj_emp SepProp.emp).symm)
    hmem h14 h15 ?_ hrep htop htop hlo hneed hacc trivial harea hal hdf ?_ hend
  ·
    rw [hy]
    exact ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_hsRO_of_lent h32 hrd
  ·
    rw [hy]
    exact ConLecheX86.Prove.F11.G4.Part144.ConclB.cb_calls89_regs hdi hsi hdx hcx hn hlmc hlra
  ·
    intro s' v σ' x' φ' hm hres hrep' hgeo' hext' hφ' hext'_pk
    obtain ⟨hrax, hlive⟩ := hres
    rw [hy] at hm
    exact hret s' v σ' x' φ' hm hrax hlive hrep' hgeo' hext' hφ' hext'_pk

end Calls89

end ConLecheX86.F2.Prove.F11.G4.Part144.ConclB
