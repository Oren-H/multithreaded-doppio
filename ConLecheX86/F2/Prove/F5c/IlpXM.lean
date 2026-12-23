import ConLecheX86.F2.Prove.F5c.LiftIlpX
import ConLecheX86.F2.Prove.F5c.IlpM
import ConLecheX86.F2.Prove.F5c.LiftIlp
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F5c.LiftNV
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.F2.Compose.Bridge (wTg)
open ConLecheX86.F2.Prove.F5c.Lift.IlpX

namespace ConLecheX86.F2.Prove.F5c.Lift.IlpXM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift

variable [XHost]

section Ghost

variable {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : WholeLaws L2) (P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop)

/-- The native ghost of a knot call with the lists `Lx`, at the view `NV.tv (P a.x.tv)` of the entry's T image. -/
def gh (a : KArgs (IlpM.VW M Lw) FA) (Lx : LPLists) : LPArgs (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P a.x.tv)) :=
  ⟨a.σ.store, a.x.img, a.x.tv, Lx, min a.a.ks.length a.a.vs.length, a.x.kept.walk, a.x.kept.wb, a.x.kept.gen,
    a.lim, a.lo⟩

omit [XHost] in
/-- Two lists of no cells of their own (both in the arena). -/
def L0 (x : FA) : LPLists := ⟨0#64, [], .arena 0, .arena 0, x.ks, x.vs⟩

omit [XHost] in
/-- The call's native lists: the names at `uk`, the levels at `ULoc.arena (us + 4)`. -/
def nl (uk : ULoc) (x : FA) : LPLists := ⟨0#64, [], uk, .arena (x.us + 4), x.ks, x.vs⟩

omit [XHost] in
/-- KWalk's ghost with the same lists of no cells (for `LiftIlp`'s lemmas). -/
def ila0 (x : FA) : F7.ILA := ⟨.arena 0, .arena 0, x.ks, x.vs, x.e⟩

omit [XHost] in
theorem l0_cells (x : FA) : (L0 x).cells = emp := by
  show ((0#64 ↦₆₄ᵣ* []) ∗ emp ∗ emp) = emp
  rw [pointsToWords64RO_nil, emp_sepConj, emp_sepConj]

omit [XHost] in
theorem nl_cells (uk : ULoc) (x : FA) : (nl uk x).cells = uk.cells := by
  show ((0#64 ↦₆₄ᵣ* []) ∗ uk.cells ∗ emp) = uk.cells
  rw [pointsToWords64RO_nil, emp_sepConj, sepConj_emp]

theorem lpmem_gh (a : KArgs (IlpM.VW M Lw) FA) (L1 L2 : LPLists) (B S r : BitVec 64) (img : StoreImg2)
    (vi : StoreTImg) (gen : BitVec 32) (ws : List (BitVec 64)) :
    (L2.cells ∗ LPMem (gh M Lw P a L1) B S r img vi gen ws) = (L1.cells ∗ LPMem (gh M Lw P a L2) B S r img vi gen ws) := by
  simp only [LPMem, gh]
  ac_rfl

/-- **The knot's rest is the native memory** (at the lists of no cells) and `LiftIlp`'s frame. -/
theorem memE (a : KArgs (IlpM.VW M Lw) FA) (S B r : BitVec 64) (x : KImg (IlpM.VW M Lw)) (φ : Nat) (e : Bool)
    (hwb : a.x.kept.wb = x.kept.wb) :
    (IlpM.ilRest M Lw S B x ∗ KnotWords S a.lim φ e ∗ memRegion a.lo (r.toNat - a.lo.toNat)) =
      (LPMem (gh M Lw P a (L0 a.a)) B S r x.img x.tv x.kept.gen x.kept.walk ∗ IlpM.ilFrame M Lw S x φ e) := by
  have h := IlpM.mem_eq M Lw (P a.x.tv) S B r a.lim a.lo x φ e (ila0 a.a) (gh M Lw P a (L0 a.a)) rfl rfl hwb rfl trivial
    trivial
  rw [show Ilp.lentOf x.env (ila0 a.a) = (emp ∗ emp) from rfl, emp_sepConj, emp_sepConj] at h
  exact h

/-- The post's memory: the native memory after the call and the frame give the knot's rest at the image after. -/
theorem memX' (a : KArgs (IlpM.VW M Lw) FA) (r : BitVec 64) (uk : ULoc) (G : SepProp) (img' : StoreImg2)
    (vi' : StoreTImg) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    LPMem (gh M Lw P a (nl uk a.a)) a.B a.S r img' vi' gen' ws' ∗ (IlpM.ilFrame M Lw a.S a.x a.φ a.e ∗ G) ⊢
      (IlpM.ilRest M Lw a.S a.B (IlpM.ximg M Lw a.x img' vi' gen' ws') ∗ KnotWords a.S a.lim a.φ a.e ∗
        memRegion a.lo (r.toNat - a.lo.toNat)) ∗ anyHeap := by
  have hm := memE M Lw P a a.S a.B r (IlpM.ximg M Lw a.x img' vi' gen' ws') a.φ a.e rfl
  change _ = (LPMem (gh M Lw P a (L0 a.a)) a.B a.S r img' vi' gen' ws' ∗ IlpM.ilFrame M Lw a.S a.x a.φ a.e) at hm
  have hs := lpmem_gh M Lw P a (L0 a.a) (nl uk a.a) a.B a.S r img' vi' gen' ws'
  rw [l0_cells, nl_cells, emp_sepConj] at hs
  rw [← hs]
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = ((LPMem (gh M Lw P a (L0 a.a)) a.B a.S r img' vi' gen' ws' ∗
    IlpM.ilFrame M Lw a.S a.x a.φ a.e) ∗ (uk.cells ∗ G)))) ?_
  rw [← hm]
  exact sepConj_mono_right (entails_anyHeap _)

end Ghost

/-! ## The contracts -/

section Main

variable {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = F2.Prove.F11.indCtxK K I.checkConstantVal false)
  (hc : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) S B x))
  (L : F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw))
variable (P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop)

/-- The tier at the whole view with the knot family `K` and the context `I`. -/
abbrev TW : F2.Prove.F11.TierI := ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw, K, I, hI, hc⟩

abbrev tgt (nd : Nat) : Contract (KArgs (TW M Lw K I hI hc).V FA) :=
  withLpsFit (F2.Prove.F11.Leaf.instLPXK (TW M Lw K I hI hc) L nd)

/-- What the caller keeps at the call: the knot's cells besides the environment's, its words, the stack area, its
read-only list. -/
def xQ (nd : Nat) (a : KArgs (IlpM.VW M Lw) FA) (t : MachineData) : SepProp :=
  IlpM.ilRest M Lw a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
    (F2.Prove.F11.Leaf.ilpSig nd).xcells a.a

/-- The knot post's pure part. -/
def xPost (a : KArgs (IlpM.VW M Lw) FA) (s : MachineData) (v : Handle) (σ' : RState) (x' : KImg (IlpM.VW M Lw))
    (φ' : Nat) : Prop :=
  (@runStoreW RState I _ (instLPWTF2 (fun _ _ => true) · a.a.ks a.a.vs a.a.e)) a.σ = .ok (v, σ') ∧ resH v σ' s ∧
    KRep (IlpM.VW M Lw) a.fe x' σ' ∧ KGeom (IlpM.VW M Lw) a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img

/-- What the caller keeps at the return. -/
def xQ' (a : KArgs (IlpM.VW M Lw) FA) (t s : MachineData) : SepProp :=
  ∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg (IlpM.VW M Lw), ∃∗ φ' : Nat,
    ⌜xPost M Lw I a s v σ' x' φ'⌝ ∗
      (IlpM.ilRest M Lw a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- **The native contract at the knot's ghost**: both environment areas read-only and the caller's keep in the pre;
the caller's keep at the return and any heap in the post. -/
def xC (nd : Nat) : Contract (KArgs (IlpM.VW M Lw) FA) where
  pre a t := envRO (L.img a.x.env) ∗ xQ M Lw nd a t
  args a t := (tgt M Lw K I hI hc L nd).args a t
  post a t s := xQ' M Lw I a t s ∗ anyHeap
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := (tgt M Lw K I hI hc L nd).acc a t

/-- The pre's memory: the lent areas, the caller's list and the keep are the native memory and the frame. -/
theorem memX (nd : Nat) (a : KArgs (IlpM.VW M Lw) FA) (t : MachineData) (uk : ULoc) (G : SepProp)
    (hG : envRO (L.img a.x.env) ∗ xcX a.a.loc a.a.ks ⊢ uk.cells ∗ G) :
    envRO (L.img a.x.env) ∗ xQ M Lw nd a t ⊢
      LPMem (gh M Lw P a (nl uk a.a)) a.B a.S t.regs.rsp.toBitVec a.x.img a.x.tv a.x.kept.gen a.x.kept.walk ∗
        (IlpM.ilFrame M Lw a.S a.x a.φ a.e ∗ G) := by
  have hm := memE M Lw P a a.S a.B t.regs.rsp.toBitVec a.x a.φ a.e rfl
  have hs := lpmem_gh M Lw P a (L0 a.a) (nl uk a.a) a.B a.S t.regs.rsp.toBitVec a.x.img a.x.tv a.x.kept.gen
    a.x.kept.walk
  rw [l0_cells, nl_cells, emp_sepConj] at hs
  unfold xQ
  rw [xc_eq]
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (envRO (L.img a.x.env) ∗ xcX a.a.loc a.a.ks) ∗
    (IlpM.ilRest M Lw a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)))) ?_
  refine Entails.trans (sepConj_mono_left hG) ?_
  rw [hm, ← hs]
  exact Entails.of_eq (by ac_rfl)

/-- **Step 1: the native contract (at `NV.tv (P i0)` of the entry's T image `i0`, any family `P` that fits) at
the knot's ghost.** -/
theorem lift_x {nd : Nat} (hnd : 32 ≤ nd) (hF : ConLecheX86.F2.Prove.F5c.Lift.NV.Fit P) {f : Int64} (hn : ∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))).Meets 0 f) :
    (xC M Lw K I hI hc L nd).Meets 0 f := by
  refine Contract.Meets.refine (IlpM.sigC_meets (c := fun i0 => ConLecheX86.F2.Prove.F5c.ilpC (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))) hn) ?_
  intro a t m R hargs hacc hsat
  obtain ⟨⟨⟨hr14, hr15, ⟨hrdi, hrsi, hvls, hrdx, hrcx, hlive⟩, hrep, -, -, hlim, hneed⟩, hxa⟩, hfit⟩ := hargs
  obtain ⟨⟨hsA, htA, heA, -, hkA⟩, -, hsa⟩ := hacc
  have hrep0 := hrep
  obtain ⟨hok, htok, henv, -, hk⟩ := hrep0
  replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe a.x.img a.x.kept a.σ := hk
  have hk' : ConLecheX86.F2.Prove.View.KeptOKW L2 a.fe a.x.img a.x.kept a.σ := hk.1
  have hwrap : a.x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64 := hk.2.wfit
  have hneed' : a.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hrE : EnvRep a.σ.store a.fe a.x.img (L.img a.x.env) := L.ok a.fe a.σ.store a.x.img a.x.env henv
  have heE : EnvAcc (L.img a.x.env) := L.acc a.S a.B a.x.env heA
  have hdecE := decode_of_live hok.wf hlive
  obtain ⟨hvH, hvD⟩ := vs_place hok hvls (Nat.min_le_right a.a.ks.length a.a.vs.length)
  have hmem : LpsFacts a.a.loc a.a.ks := by
    refine lps_facts (P := envRO (L.img a.x.env) ∗ (IlpM.ilRest M Lw a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗
      memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat))) (R := R) (m := m) ?_
    refine SepProp.Satisfies.mono (Entails.of_eq ?_) hsat
    show (envRO (L.img a.x.env) ∗ xQ M Lw nd a t.noMem) ∗ R = _
    unfold xQ
    rw [xc_eq]
    ac_rfl
  obtain ⟨uk, G, hG, hkH, hkd, hkacc⟩ := ks_place hrE heE a.a.loc a.a.ks t.noMem.regs.r15.toBitVec
    (Nat.min_le_left a.a.ks.length a.a.vs.length) hrdi
    (fun A hA => by simp only [F2.Prove.F11.Leaf.ilpXA, hA] at hxa; exact hxa)
    (fun A hA => by simp only [LpsFit, hA] at hfit; exact hfit) hmem
  refine ⟨⟨a.x.tv, gh M Lw P a (nl uk a.a)⟩, IlpM.ilFrame M Lw a.S a.x a.φ a.e ∗ G, ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ h => h⟩
  ·
    show _ ⊢ LPMem (gh M Lw P a (nl uk a.a)) t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec
      t.noMem.regs.rsp.toBitVec a.x.img a.x.tv a.x.kept.gen a.x.kept.walk ∗ _
    rw [hr14, hr15]
    exact memX M Lw L P nd a t.noMem uk G hG
  ·
    refine ⟨⟨hok, hF.enter htok (show ConLecheX86.F2.Prove.F7.EnvOKW a.fe a.σ.store a.x.img a.x.env from henv).decls, ⟨rfl, hkH, hvH, hvD, by simp [gh, nl]⟩, hk'.walkLen, hwrap, hk'.stamps⟩,
      ⟨hkd, ?_, hrdx⟩, ?_, ?_, hlim,
      (by show a.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat; omega)⟩
    · have h8 : ∀ u : Nat, 4 * u + 16 = 4 * (u + 4) := fun u => by omega
      rw [hrsi, h8 a.a.us] <;> rfl
    · show t.noMem.regs.rcx.toBitVec.toNat < 2 ^ 32
      rw [hrcx]; exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 hlive
    · show ∃ E, a.σ.store.decodeE t.noMem.regs.rcx.toBitVec.toNat = some E
      rw [hrcx]; exact Option.isSome_iff_exists.mp hdecE
  ·
    have hwr : WrOK a.x.kept.wb (8 * a.x.kept.walk.length) := by
      first
        | exact hkA.2.2.2.2.2
        | exact hkA.2.2.2.2.2.1
        | exact hkA.2.2.2.2.2.2.1
        | exact hkA.2.2.2.2.2.2.2
        | exact hkA.2.2.2.2.2.2.2.1
        | exact hkA.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ⟨fun j hj => absurd hj (by simp [gh, nl]), hkacc, trivial⟩, ?_, hsa⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec a.x.img
      rw [hr14, hr15]; exact hsA
    · show wT.acc t.noMem.regs.r14.toBitVec a.x.tv
      rw [hr14]; exact htA
    · show WrOK a.x.kept.wb (8 * aWords)
      rw [← hk'.walkLen]; exact hwr
  ·
    intro s
    simp only [IlpM.sigC, ConLecheX86.F2.Prove.F5c.ilpC, xC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hP => ?_)
    rw [hrcx] at hP
    obtain ⟨hrun, hok', hv', -, hss, hwl, hst⟩ := hP
    obtain ⟨htok', hGe⟩ := hF.leave hv'
    obtain ⟨-, hlive', hrep', hgeom, hext⟩ :=
      IlpM.lift_core M Lw ⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.e, a.lo, a.lim, ila0 a.a⟩ hrep hvD hdecE hrun hok' htok'
        hss hwl hst hGe
    rw [hr14, hr15]
    refine Entails.trans (memX' M Lw P a t.noMem.regs.rsp.toBitVec uk G img' vi' gen' ws') (sepConj_mono_left ?_)
    unfold xQ'
    exact Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { a.σ with store := st' }
      (Entails.sepExists_right (IlpM.ximg M Lw a.x img' vi' gen' ws') (Entails.sepExists_right a.φ
        (Entails.pure_right ⟨model_ok I (F2.Prove.F11.TierI.store_eq (TW M Lw K I hI hc))
          (F2.Prove.F11.TierI.setStore_eq (TW M Lw K I hI hc)) hrun, ⟨rfl, hlive'⟩, hrep', hgeom, hext,
          Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hok.top hss.1.old⟩ (Entails.refl _)))))

omit [XHost] in
/-- The environment's cells lend both of its list areas read-only. -/
theorem lends_envRO (S : BitVec 64) (e : EnvImg) : Lends (EnvCells S e) (envRO e) :=
  Lends.mono (Ilp.lends_env S e 1 1) (Entails.of_eq (by
    show ((e.eb ↦₆₄ᵣ* e.ews) ∗ emp) ∗ ((e.rb ↦₆₄ᵣ* e.rws) ∗ emp) = envRO e
    rw [sepConj_emp, sepConj_emp] <;> rfl))

theorem noro_Q' (a : KArgs (IlpM.VW M Lw) FA) (t s : MachineData) : SepProp.NoRO (xQ' M Lw I a t s) := by
  unfold xQ'
  refine SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj ((IlpM.noro_rest M Lw _ _ _).sepConj ?_)
  unfold KnotWords LimitCell ConLecheX86.Prove.F7.FuelCell TowerCell
  exact (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.pointsTo64 _ _))).sepConj (SepProp.NoRO.memRegion _ _)

/-- **Step 2: the caller lends both environment areas read-only** (`X86WP.Heap.meets_lend`). -/
theorem lift_lend {nd : Nat} {f : Int64} (h : (xC M Lw K I hI hc L nd).Meets 0 f) :
    (lendC (xC M Lw K I hI hc L nd) (fun a _ => EnvCells a.S (L.img a.x.env)) (xQ M Lw nd) (xQ' M Lw I)).Meets 0 f :=
  meets_lend h (fun a _ => EnvCells a.S (L.img a.x.env)) (fun a _ => envRO (L.img a.x.env)) (xQ M Lw nd) (xQ' M Lw I)
    (fun a _ => lends_envRO a.S _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun a t s => noro_Q' M Lw I a t s)

/-- **Step 3: the lending contract is the knot form** (the same ghost; `KCells` = `EnvCells` ∗ the rest, the
environment's cells `T.V`'s by `L.cells`; the caller's read-only list held twice). -/
theorem lift_tgt {nd : Nat} (hnd : 32 ≤ nd) (hF : ConLecheX86.F2.Prove.F5c.Lift.NV.Fit P) {f : Int64}
    (hn : ∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))).Meets 0 f) : (tgt M Lw K I hI hc L nd).Meets 0 f := by
  refine Contract.Meets.refine (lift_lend M Lw K I hI hc L (lift_x M Lw K I hI hc L P hnd hF hn)) ?_
  intro a t m R hargs hacc _
  refine ⟨a, xcX a.a.loc a.a.ks, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · show (KCells (IlpM.VW M Lw) a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗
        (F2.Prove.F11.Leaf.ilpSig nd).xcells a.a ∗
        memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)) ⊢
      (EnvCells a.S (L.img a.x.env) ∗ xQ M Lw nd a t.noMem) ∗ xcX a.a.loc a.a.ks
    have hcE : EnvCells a.S a.x.env = EnvCells a.S (L.img a.x.env) := L.cells a.S a.B a.x.env
    have hk : KCells (IlpM.VW M Lw) a.S a.B a.x = (EnvCells a.S (L.img a.x.env) ∗ IlpM.ilRest M Lw a.S a.B a.x) := by
      rw [← hcE]; exact IlpM.kcells_eq M Lw a.S a.B a.x
    unfold xQ
    rw [hk, xc_eq]
    refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (Lend.dup (ro_xc a.a.loc a.a.ks))))) ?_
    exact Entails.of_eq (by ac_rfl)
  · intro s
    show (EnvCells a.S (L.img a.x.env) ∗ xQ' M Lw I a t.noMem s) ∗ xcX a.a.loc a.a.ks ⊢
      (∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg (IlpM.VW M Lw), ∃∗ φ' : Nat, ⌜xPost M Lw I a s v σ' x' φ'⌝ ∗
        (KCells (IlpM.VW M Lw) a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗
          (F2.Prove.F11.Leaf.ilpSig nd).xcells a.a ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)))
    refine Entails.trans (Entails.of_eq (by ac_rfl : _ = xQ' M Lw I a t.noMem s ∗
      (EnvCells a.S (L.img a.x.env) ∗ xcX a.a.loc a.a.ks))) ?_
    simp only [xQ', sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' =>
      Entails.sepExists_elim fun φ' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hP => ?_)
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' (Entails.pure_right hP ?_))))
    have he : x'.env = a.x.env := hP.2.2.2.1.2.2.1
    have hcE : EnvCells a.S a.x.env = EnvCells a.S (L.img a.x.env) := L.cells a.S a.B a.x.env
    rw [IlpM.kcells_eq M Lw, he, hcE, xc_eq]
    exact Entails.of_eq (by ac_rfl)

end Main

theorem instLPXK_of_native_dw {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : WholeLaws L2) (T : F2.Prove.F11.TierI) (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw)
    (L : F2.Prove.F11.Leaf.EnvLink T.V) {nd : Nat} (hnd : 32 ≤ nd)
    (hn : ∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC (F2.Compose.Bridge.dwT (wTg i0))).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (withLpsFit (F2.Prove.F11.Leaf.instLPXK T L nd)).Meets 0 (Kraken.Labels.label! "inst_lparams") := by
  obtain ⟨V, K, I, hI, hc⟩ := T
  dsimp only at hTV
  subst hTV
  exact lift_tgt M Lw K I hI hc L ConLecheX86.F2.Prove.F5c.Lift.NV.pd hnd ConLecheX86.F2.Prove.F5c.Lift.NV.fit_d hn

end ConLecheX86.F2.Prove.F5c.Lift.IlpXM
