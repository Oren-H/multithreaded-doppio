import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G2.ConsCtors
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P3Seeds

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof
open_if_ns ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3

open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds
open ConLecheX86.Prove.F11.G4.P3.ClassSeeds (NctxRO Args TmajSeedRO msSeedRO cells regs KeyMade SeedsMade seedsEnd SeedsGaps out sig)
open ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof (wpS_exP wpS_callA am_bind_ok allLive_ext ro_HsRO addr_succ)

/-! ## The model, one class and one parameter at a time -/

/-- The parameter step of `nestSeedOf`: `replaceApps` then `replaceFVars` with the key map. -/
noncomputable def fSeed (I : IndCtx RState) (ctx : NestCtx) (holes : List Handle) (x : Handle) : AM RState Handle := do
  let y ← @replaceAppsF2 RState I ctx.names ctx.lvls 0 ctx.nP x
  @replaceFVarsF2 RState I (.keyMap ctx.params holes) y

theorem nso_eq (I : IndCtx RState) (ctx : NestCtx) (holes : List Handle) (c us : Handle) (ds : List Handle)
    (nPc : Nat) :
    @nestSeedOfF2 RState I ctx holes c us ds nPc = (do
      let ds2 ← ds.mapM (fSeed I ctx holes)
      pure ((⟨c, us, ds2⟩ : NestKey), nPc)) := rfl

theorem cs_some (I : IndCtx RState) (ctx : NestCtx) (holes : List Handle) (M : TargetMajor) (ms : List TargetMajor)
    {j : Nat} (h : M.member = some j) :
    @classSeedsF2 RState I ctx holes (M :: ms) = @classSeedsF2 RState I ctx holes ms := by
  simp only [classSeedsF2, h]

theorem cs_none (I : IndCtx RState) (ctx : NestCtx) (holes : List Handle) (M : TargetMajor) (ms : List TargetMajor)
    (h : M.member = none) :
    @classSeedsF2 RState I ctx holes (M :: ms) = (do
      let sd ← @nestSeedOfF2 RState I ctx holes M.ind M.lvls M.ds M.nPc
      let rest ← @classSeedsF2 RState I ctx holes ms
      pure (sd :: rest)) := by
  simp only [classSeedsF2, h]

/-- After `i` classes: a run of the rest from `σi` is a run of the whole from `σ0`, the seeds `vs` before. -/
def Done (I : IndCtx RState) (ctx : NestCtx) (holes : List Handle) (ms : List TargetMajor) (σ0 : RState) (i : Nat)
    (σi : RState) (vs : List (NestKey × Nat)) : Prop :=
  ∀ v σ', @classSeedsF2 RState I ctx holes (ms.drop i) σi = .ok (v, σ') →
    @classSeedsF2 RState I ctx holes ms σ0 = .ok (vs ++ v, σ')

theorem ConLecheX86.F2.Prove.F11.G2.IdxSorts.Done.zero (I : IndCtx RState) (ctx : NestCtx) (holes : List Handle) (ms : List TargetMajor) (σ0 : RState) :
    Done I ctx holes ms σ0 0 σ0 [] := by
  intro v σ' h; simpa using h

theorem Done.skip {I : IndCtx RState} {ctx : NestCtx} {holes : List Handle} {ms : List TargetMajor}
    {σ0 σi : RState} {i j : Nat} {vs : List (NestKey × Nat)} (hi : i < ms.length) (hm : (ms[i]).member = some j)
    (hd : Done I ctx holes ms σ0 i σi vs) : Done I ctx holes ms σ0 (i + 1) σi vs := by
  intro v σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, cs_some I ctx holes _ _ hm]
  exact h

theorem ConLecheX86.F2.Prove.F11.G2.IdxSorts.Done.step {I : IndCtx RState} {ctx : NestCtx} {holes : List Handle} {ms : List TargetMajor}
    {σ0 σi σj : RState} {i : Nat} {vs : List (NestKey × Nat)} {sd : NestKey × Nat} (hi : i < ms.length)
    (hm : (ms[i]).member = none) (hd : Done I ctx holes ms σ0 i σi vs)
    (hc : @nestSeedOfF2 RState I ctx holes (ms[i]).ind (ms[i]).lvls (ms[i]).ds (ms[i]).nPc σi = .ok (sd, σj)) :
    Done I ctx holes ms σ0 (i + 1) σj (vs ++ [sd]) := by
  intro v σ' h
  have h2 : @classSeedsF2 RState I ctx holes (ms.drop i) σi = .ok (sd :: v, σ') := by
    rw [List.drop_eq_getElem_cons hi, cs_none I ctx holes _ _ hm]
    show (do let q ← @nestSeedOfF2 RState I ctx holes (ms[i]).ind (ms[i]).lvls (ms[i]).ds (ms[i]).nPc σi; _) = _
    rw [hc]
    show (do let q ← @classSeedsF2 RState I ctx holes (ms.drop (i + 1)) σj; _) = _
    rw [h]; rfl
  rw [hd _ _ h2, List.append_assoc]; rfl

theorem ConLecheX86.F2.Prove.F11.G2.IdxSorts.Done.last {I : IndCtx RState} {ctx : NestCtx} {holes : List Handle} {ms : List TargetMajor}
    {σ0 σn : RState} {vs : List (NestKey × Nat)} (hd : Done I ctx holes ms σ0 ms.length σn vs) :
    @classSeedsF2 RState I ctx holes ms σ0 = .ok (vs, σn) := by
  have := hd [] σn (by rw [List.drop_length]; rfl)
  simpa using this

/-- After `j` parameters of a class: a run of the rest from `σj` is a run of the whole map from `σ0`. -/
def DoneD (I : IndCtx RState) (ctx : NestCtx) (holes : List Handle) (ds : List Handle) (σ0 : RState) (j : Nat)
    (σj : RState) (ws : List Handle) : Prop :=
  ∀ w σ', (ds.drop j).mapM (fSeed I ctx holes) σj = .ok (w, σ') →
    ds.mapM (fSeed I ctx holes) σ0 = .ok (ws ++ w, σ')

theorem DoneD.zero (I : IndCtx RState) (ctx : NestCtx) (holes : List Handle) (ds : List Handle) (σ0 : RState) :
    DoneD I ctx holes ds σ0 0 σ0 [] := by
  intro w σ' h; simpa using h

theorem DoneD.step {I : IndCtx RState} {ctx : NestCtx} {holes : List Handle} {ds : List Handle}
    {σ0 σj σa σb : RState} {j : Nat} {ws : List Handle} {y z : Handle} (hj : j < ds.length)
    (hd : DoneD I ctx holes ds σ0 j σj ws)
    (h1 : @replaceAppsF2 RState I ctx.names ctx.lvls 0 ctx.nP (ds[j]) σj = .ok (y, σa))
    (h2 : @replaceFVarsF2 RState I (.keyMap ctx.params holes) y σa = .ok (z, σb)) :
    DoneD I ctx holes ds σ0 (j + 1) σb (ws ++ [z]) := by
  intro w σ' h
  have h3 : (ds.drop j).mapM (fSeed I ctx holes) σj = .ok (z :: w, σ') := by
    rw [List.drop_eq_getElem_cons hj, List.mapM_cons]
    show (do let q ← fSeed I ctx holes (ds[j]) σj; _) = _
    have hf : fSeed I ctx holes (ds[j]) σj = .ok (z, σb) := by
      show (do let q ← @replaceAppsF2 RState I ctx.names ctx.lvls 0 ctx.nP (ds[j]) σj; _) = _
      rw [h1]; exact h2
    rw [hf]
    show (do let q ← (ds.drop (j + 1)).mapM (fSeed I ctx holes) σb; _) = _
    rw [h]; rfl
  rw [hd _ _ h3, List.append_assoc]; rfl

theorem DoneD.last {I : IndCtx RState} {ctx : NestCtx} {holes : List Handle} {ds : List Handle}
    {σ0 σn : RState} {ws : List Handle} (hd : DoneD I ctx holes ds σ0 ds.length σn ws) :
    ds.mapM (fSeed I ctx holes) σ0 = .ok (ws, σn) := by
  have := hd [] σn (by rw [List.drop_length]; rfl)
  simpa using this

/-- The seed of a class whose map ran. -/
theorem nso_of {I : IndCtx RState} {ctx : NestCtx} {holes : List Handle} {c us : Handle} {ds : List Handle}
    {nPc : Nat} {σ0 σn : RState} {ws : List Handle} (h : ds.mapM (fSeed I ctx holes) σ0 = .ok (ws, σn)) :
    @nestSeedOfF2 RState I ctx holes c us ds nPc σ0 = .ok (((⟨c, us, ws⟩ : NestKey), nPc), σn) := by
  rw [nso_eq]
  show (do let q ← ds.mapM (fSeed I ctx holes) σ0; _) = _
  rw [h]; rfl

/-! ## Memory helpers -/

variable [XHost]

/-! ## `ib_replace_fvars` with the FVMAP lent read-only -/

variable (T : TierI)

/-- The FVMAP words, held read-write by the caller. -/
def fvOwn (y : IArgs T RfA) (_ : MachineData) : SepProp := y.a.mA ↦₆₄* y.a.mws

/-- The rest of `ib_replace_fvars`'s pre. -/
def fvQ (y : IArgs T RfA) (t : MachineData) : SepProp :=
  ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.fvRest y.a.mA y.a.mws y.a.f ∗ KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
    memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)

/-- What the caller keeps of `ib_replace_fvars`'s post: all but the lent cells and the lists. -/
def fvQ' (y : IArgs T RfA) (t s : MachineData) : SepProp :=
  ∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
    ⌜(@replaceFVarsF2 RState T.I y.a.f y.a.e y.σ = .ok (v, σ') ∧ resH v σ' s ∧ KRep T.V y.fe x' σ' ∧
      IGeom T y.x x' ∧ KAcc T.V y.S y.B x' ∧ y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img ∧ y.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK y.rb rt' y.rl) ∧ x'.env = y.x.env⌝ ∗
    (KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' false ∗ IbRoom y.S y.rb rt' y.rl ∗
      memRegion y.rt (rt'.toNat - y.rt.toNat) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat))

/-- **`ib_replace_fvars` lent the FVMAP** (`meets_lend`). -/
theorem fv_lend {nd : Nat} {f : Int64} (hno : ∀ S B x, SepProp.NoRO (KCells T.V S B x))
    (hc : (replaceFVarsEC T nd).Meets 0 f) :
    (lendC (replaceFVarsEC T nd) (fvOwn T) (fvQ T) (fvQ' T)).Meets 0 f := by
  refine meets_lend hc (fvOwn T) (fun y _ => y.a.mA ↦₆₄ᵣ* y.a.mws) (fvQ T) (fvQ' T)
    (fun _ _ => ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.lends_words _ _) ?_ ?_ ?_
  · intro y t
    obtain ⟨S, B, fe, x, σ, φ, lo, lim, rb, rt, rl, ⟨mA, mws, fm, e⟩⟩ := y
    delta replaceFVarsEC ibEC ibC
    dsimp only
    unfold fvQ
    cases fm with
    | keyMap ds holes =>
      dsimp only [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.fvRest, FvmRO]
      rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm]
      refine Entails.pure_left (fun hφ => ?_)
      refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (SepProp.pure_intro hφ)))))
      exact Entails.of_eq (by ac_rfl)
    | _ =>
      dsimp only [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.fvRest]
      rw [sepConj_pure_left_comm]
      exact Entails.pure_left (fun h => h.elim)
  · intro y t s
    delta replaceFVarsEC ibEC ibC
    dsimp only
    unfold fvQ'
    exact Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
      Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.post6
  · intro y t s
    unfold fvQ'
    exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
        SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (hno _ _ _)
          (SepProp.NoRO.sepConj (ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.noro_KnotWords _ _ _ _) (SepProp.NoRO.sepConj (ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.noro_IbRoom _ _ _ _)
            (SepProp.NoRO.sepConj (SepProp.NoRO.memRegion _ _) (SepProp.NoRO.memRegion _ _)))))

/-- **The call rule of `ib_replace_fvars` with the FVMAP lent** (`wpS_callI`'s proof on `fv_lend`): the FVMAP words
`y.a.mA ↦₆₄* y.a.mws` stay the caller's, the facts and lists `fvRest` are handed in and not given back. -/
theorem wpS_callF {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {nd : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hno : ∀ S B x, SepProp.NoRO (KCells T.V S B x))
    (hc : (replaceFVarsEC T nd).Meets 0 f) (y : IArgs T RfA)
    (hmem : P ⊢ (y.a.mA ↦₆₄* y.a.mws) ∗
      IAt T y y.x y.φ y.rt (ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.fvRest y.a.mA y.a.mws y.a.f) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : RfA.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      @replaceFVarsF2 RState T.I y.a.f y.a.e y.σ = .ok (v, σ') → resH v σ' (afterCall s s').noMem →
      KRep T.V y.fe x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl → x'.env = y.x.env →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies ((y.a.mA ↦₆₄* y.a.mws) ∗
          IAt T y x' φ' rt' (memRegion y.rt (rt'.toNat - y.rt.toNat)) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  refine wpS_callR' htgt (fv_lend T hno hc) (x := y) (F := F) (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_
    ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((fvOwn T y (callEntry s 0).noMem ∗ fvQ T y (callEntry s 0).noMem) ∗ F)
    simp only [IAt, fvOwn, fvQ]
    have e : (callEntry s 0).noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e, hsplit]
    xent
  · refine ⟨⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩, trivial⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · show y.lo.toNat + nd ≤ _
      rw [hsp, hsub]; lia
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    change (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((fvOwn T y (callEntry s 0).noMem ∗ fvQ' T y (callEntry s 0).noMem (afterCall s s').noMem) ∗ F)).holds hh
      at hh1
    unfold fvOwn fvQ' at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_pure_left_comm, sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hext_pk, hrt, hroom'⟩, henv⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hext_pk hrt hroom' henv mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hacc, hracc, trivial, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

/-! ## The frame and the cuts -/

/-- The FVMAP the entry writes at `32(%rsp)`: kind 1 (`keyMap`), the parameters (NCTX word 4) and their count, the
holes and their count. -/
def fvWords (a : IArgs T Args) : List (BitVec 64) :=
  [1#64, a.a.cw.getD 4 0#64, BitVec.ofNat 64 a.a.ctx.nP, a.a.hA, BitVec.ofNat 64 a.a.holes.length]

/-- The frame below the return address `r + 104`: the saved registers, the FVMAP, SEEDS, the three argument words. -/
def Frame (a : IArgs T Args) (t : MachineData) (ra : Int64) (r : BitVec 64) : SepProp :=
  ((r + 104#64) ↦₆₄ ra.toBitVec) ∗ ((r + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r + 32#64) ↦₆₄* fvWords T a) ∗ ((r + 24#64) ↦₆₄ a.rt) ∗
    ((r + 16#64) ↦₆₄ BitVec.ofNat 64 a.a.holes.length) ∗ ((r + 8#64) ↦₆₄ a.a.hA) ∗ (r ↦₆₄ a.a.cA)

/-- The ghost of the class loop head after `i` classes: the model state, the image, the fuel word, the room's top,
the seeds made and their lists' addresses. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  vs : List (NestKey × Nat)
  dAs : List (BitVec 64)

/-- The ghost of the parameter loop head of class `g.i` (the class `M`, its words `tm`, its new list at `dA`) after
`j` parameters: the model state, the image, the fuel word, the room's top, the handles written. -/
structure H where
  g : G T
  M : TargetMajor
  tm : List (BitVec 64)
  dA : BitVec 64
  j : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  ws : List (BitVec 32)

inductive Cut (T : TierI) | entry | major (g : G T) | ds (h : H T)

/-- The facts every loop head keeps: the frame's place, the kept registers, the entry's arguments. -/
def Base (nd : Nat) (a : IArgs T Args) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (seedsEqC T nd).args a s0 ∧ (seedsEqC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The facts of the class loop head after `g.i` classes. -/
def MajRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) : Prop :=
  Base T nd a t s ∧
    s.regs.rbx.toBitVec = a.a.msA + BitVec.ofNat 64 (64 * g.i) ∧
    s.regs.rbp.toBitVec.toNat = a.a.ms.length - g.i ∧ g.i ≤ a.a.ms.length ∧
    s.regs.r12.toBitVec = a.rt + 8#64 + BitVec.ofNat 64 (24 * g.vs.length) ∧
    Done T.I a.a.ctx a.a.holes a.a.ms a.σ g.i g.σ g.vs ∧ g.vs.length ≤ g.i ∧ g.dAs.length = g.vs.length ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat + 24 * a.a.ms.length + 8 ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧ ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.NcOK a.a.cA a.a.cw a.a.ctx ∧
    ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.VsLive g.σ g.vs ∧ ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.DasOK a.rt g.rt g.vs g.dAs ∧ g.x.env = a.x.env

/-- The memory of the class loop head (`r` its stack pointer). -/
def MajMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) (rbx r12 : BitVec 64)
    (g : G T) : SepProp :=
  Frame T a t ra r ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    (a.a.cA ↦₆₄ᵣ* a.a.cw) ∗ HsRO (a.a.cw.getD 1 0#64) a.a.ctx.names ∗ HsRO (a.a.cw.getD 4 0#64) a.a.ctx.params ∗
    HsRO a.a.hA a.a.holes ∗ msSeedRO a.a.msA (a.a.ms.take g.i) ∗ msSeedRO rbx (a.a.ms.drop g.i) ∗
    (a.rt ↦₆₄ BitVec.ofNat 64 g.vs.length) ∗ SeedsMade (a.rt + 8#64) g.vs g.dAs ∗
    memRegion r12 (24 * (a.a.ms.length - g.vs.length)) ∗ SeedsGaps (seedsEnd a.rt a.a.ms.length) g.vs g.dAs g.rt ∗
    memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

/-- The end of the class's new list (the junk of the room starts there). -/
def jA (h : H T) : BitVec 64 := h.dA + BitVec.ofNat 64 (4 * h.M.nPc)

/-- The facts of the parameter loop head of class `h.g.i` after `h.j` parameters. -/
def DsRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (h : H T) : Prop :=
  Base T nd a t s ∧
    s.regs.rbx.toBitVec = a.a.msA + BitVec.ofNat 64 (64 * h.g.i) ∧
    s.regs.rbp.toBitVec.toNat = a.a.ms.length - h.g.i ∧ a.a.ms[h.g.i]? = some h.M ∧ h.M.member = none ∧
    TmOK h.M h.tm ∧ RdOK s.regs.rbx.toBitVec 64 ∧
    s.regs.r12.toBitVec = a.rt + 8#64 + BitVec.ofNat 64 (24 * h.g.vs.length) ∧
    s.regs.r13.toBitVec.toNat = h.j ∧ h.j ≤ h.M.nPc ∧ h.ws.length = h.j ∧
    Done T.I a.a.ctx a.a.holes a.a.ms a.σ h.g.i h.g.σ h.g.vs ∧ h.g.vs.length ≤ h.g.i ∧
    h.g.dAs.length = h.g.vs.length ∧
    DoneD T.I a.a.ctx a.a.holes h.M.ds h.g.σ h.j h.σ (h.ws.map BitVec.toNat) ∧
    KRep T.V a.fe h.x h.σ ∧ IGeom T a.x h.x ∧ KAcc T.V a.S a.B h.x ∧ a.σ.store.Ext h.σ.store ∧ h.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store h.σ.store a.x.img h.x.img ∧
    a.rt.toNat + 24 * a.a.ms.length + 8 ≤ h.dA.toNat ∧ h.dA.toNat + 4 * h.M.nPc ≤ h.rt.toNat ∧
    IbRoomOK a.rb h.rt a.rl ∧ ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.NcOK a.a.cA a.a.cw a.a.ctx ∧ ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.VsLive h.σ h.g.vs ∧ ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.WsLive h.σ h.ws ∧
    ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.DasOK a.rt h.rt h.g.vs h.g.dAs ∧ h.x.env = a.x.env

/-- The memory of the parameter loop head (`r` its stack pointer). -/
def DsMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (r rbx r12 : BitVec 64) (h : H T) :
    SepProp :=
  Frame T a t ra r ∗
    KCells T.V a.S a.B h.x ∗ KnotWords a.S a.lim h.φ false ∗ IbRoom a.S a.rb h.rt a.rl ∗
    (a.a.cA ↦₆₄ᵣ* a.a.cw) ∗ HsRO (a.a.cw.getD 1 0#64) a.a.ctx.names ∗ HsRO (a.a.cw.getD 4 0#64) a.a.ctx.params ∗
    HsRO a.a.hA a.a.holes ∗ msSeedRO a.a.msA (a.a.ms.take h.g.i) ∗ (rbx ↦₆₄ᵣ* h.tm) ∗
    HsRO (tmDs h.tm) h.M.ds ∗ msSeedRO (rbx + 64#64) (a.a.ms.drop (h.g.i + 1)) ∗
    (a.rt ↦₆₄ BitVec.ofNat 64 h.g.vs.length) ∗ SeedsMade (a.rt + 8#64) h.g.vs h.g.dAs ∗
    ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.KeyPart r12 h.M h.dA ∗ IbList h.dA h.ws ∗
    memRegion (h.dA + BitVec.ofNat 64 (4 * h.j)) (4 * (h.M.nPc - h.j)) ∗
    memRegion (jA T h) (h.rt.toNat - (jA T h).toNat) ∗
    memRegion (r12 + 24#64) (24 * (a.a.ms.length - h.g.vs.length - 1)) ∗
    SeedsGaps (seedsEnd a.rt a.a.ms.length) h.g.vs h.g.dAs h.dA ∗
    memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

def cuts2 (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_class_seeds" | .major _ => "ib_class_seeds__major" | .ds _ => "ib_class_seeds__ds"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (seedsEqC T nd).args a s ∧ (seedsEqC T nd).acc a s
    | .major g => fun s => MajRegs T nd a t s g
    | .ds h => fun s => DsRegs T nd a t s h
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((seedsEqC T nd).pre a t.noMem ∗ R))
    | .major g => fun s => SepProp.Satisfies
        (MajMem T a R ra t s.regs.rsp.toBitVec s.regs.rbx.toBitVec s.regs.r12.toBitVec g)
    | .ds h => fun s => SepProp.Satisfies
        (DsMem T a R ra t s.regs.rsp.toBitVec s.regs.rbx.toBitVec s.regs.r12.toBitVec h)
  meas
    | .entry => fun _ => 2 ^ 64
    | .major g => fun _ => (2 ^ 32 + 1) * (a.a.ms.length - g.i)
    | .ds h => fun _ => (2 ^ 32 + 1) * (a.a.ms.length - h.g.i - 1) + (h.M.nPc - h.j) + 1

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.code k) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T nd a R ra t).Region ((seedsEqC T nd).Outcome 0 a R ra t) .entry := by
  obtain ⟨S, B, fe, x, σ, φ, lo, lim, rb, rt, rl, ⟨cA, cw, ctx, hA, holes, msA, ms⟩⟩ := a
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, hnms, hlv, hlive, hindl⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs.1
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  dsimp only at h14 h15 hdi hsi hdx hcx h8 hnms hlv hlive hrep hφ hlim hneed hroom hka hra harea
  have hneed' : lo.toNat + (nd + 112) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h104 : lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) h104
  simp only [seedsEqC, ibEC, sig]
  delta ibC MachineData.noMem
  dsimp only
  unfold ClassSeeds.cells NctxRO
  rw [← hsp, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.frame13 h104]
  refine ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.wpS_pureP (G := (cA ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ HsRO (cw.getD 4 0#64) ctx.params)
    (F := ?F0) (by xent) (fun hcf => ?_)
  have hnc0 : ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.NcOK cA cw ctx := hcf
  obtain ⟨hcl, hk0, hnp, hlv7, hpl, hrdc⟩ := hcf
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.cw8 hcl
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  have hr32 : RdOK (cA + 32#64) 8 := hrdc.sub 32 8 (by lia)
  have hr4 : RdOK (cA + 4#64) 4 := hrdc.sub 4 4 (by lia)
  subst hdi
  xrun hk
  have hr := s.regs.rsp.toBitVec.isLt
  have e104 : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e112 : (s.regs.rsp.toBitVec - 104#64 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 112 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion lo ((s.regs.rsp.toBitVec - 104#64).toNat - lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 104#64 - 8#64) 8 ∗
        memRegion lo ((s.regs.rsp.toBitVec - 104#64 - 8#64).toNat - lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), e104, e112,
      show s.regs.rsp.toBitVec.toNat - 104 - 8 - lo.toNat = s.regs.rsp.toBitVec.toNat - 112 - lo.toNat by lia]
  rw [hsplit]
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hdi' := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.rdi24 _ _ h8 hnms
  refine wpS_callA (F := ?F) (by xtgt) hal0 ⟨rb, rt, rl⟩ S ?hmem ?h14 hroom hra ?hal ?hdf ?hstk ?hret ?hend
  case hmem => xent
  case h14 => exact h14
  case hal => show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0; rw [e104]; lia
  case hdf => exact hdf
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 104#64 - 8#64)
    have h1 := harea.below (n := 112) (by lia)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 104#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
    exact StackArea.guard (slack := 0) h1 (by rw [e112]; lia)
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · exact ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.end_R (by xent) hm'
  case hret =>
    intro s1 hax hle
    have hle' : 24 * ms.length + 8 ≤ rl.toNat - rt.toNat := by rw [← hdi']; exact hle
    have hrl := rl.isLt
    have hle2 := hroom.le2
    rw [show (s.regs.r8.toBitVec * 24#64 + 8#64).toNat = 24 * ms.length + 8 from hdi', ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.round8_24,
      show 24 * ms.length + 8 = 8 + 24 * ms.length by lia, memRegion_split rt 8 _ (by lia)]
    subst hax
    have hw0 : WrOK s1.regs.rax.toBitVec 8 := by
      have := hra.2.2.2.sub 0 8 (by lia)
      simpa using this
    xrun hk
    have hrt8 : (s1.regs.rax.toBitVec + BitVec.ofNat 64 (8 + 24 * ms.length)).toNat =
        s1.regs.rax.toBitVec.toNat + 8 + 24 * ms.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + 24 * ms.length < 2 ^ 64 by lia),
        Nat.mod_eq_of_lt (by lia)]; lia
    xcut (.major ⟨0, σ, x, φ, s1.regs.rax.toBitVec + BitVec.ofNat 64 (8 + 24 * ms.length), [], []⟩)
    · unfold MajRegs Base
      dsimp only
      refine ⟨⟨?_, h14', h15', ?_, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩, ?_, ?_,
        Nat.zero_le _, ?_, ConLecheX86.F2.Prove.F11.G2.IdxSorts.Done.zero _ _ _ _ _, Nat.le_refl _, rfl, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, ?_, ?_, hnc0, (by intro _ h; cases h), (by intro _ h; simp at h), rfl⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 104#64 + 104#64
        rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · first | rfl | exact hdf
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
      · show s.regs.rcx.toBitVec = msA + BitVec.ofNat 64 (64 * 0); rw [hcx]; simp
      · show s.regs.r8.toBitVec.toNat = ms.length - 0; lia
      · show s1.regs.rax.toBitVec + 8#64 = s1.regs.rax.toBitVec + 8#64 + BitVec.ofNat 64 (24 * ([] : List (NestKey × Nat)).length)
        simp
      · show s1.regs.rax.toBitVec.toNat + 24 * ms.length + 8 ≤ _
        rw [hrt8]; lia
      · exact ⟨by rw [hrt8]; have := hroom.le1; lia, by rw [hrt8]; lia,
          by rw [hrt8]; have := hroom.al_top; lia, hroom.al_lim⟩
    · have hjoin : memRegion (s.regs.rsp.toBitVec - 112#64) 8 ∗
          memRegion lo ((s.regs.rsp.toBitVec - 112#64).toNat - lo.toNat) =
          memRegion lo ((s.regs.rsp.toBitVec - 104#64).toNat - lo.toNat) := by
        rw [hsplit, show s.regs.rsp.toBitVec - 104#64 - 8#64 = s.regs.rsp.toBitVec - 112#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      have hdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 holes.length := by
        apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      have hr9 : BitVec.setWidth 64 (BitVec.setWidth 32 (c0 >>> 32)) = BitVec.ofNat 64 ctx.nP := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (BitVec.setWidth 32 (c0 >>> 32)).toNat = ctx.nP := hnp
        rw [BitVec.toNat_setWidth, h1, BitVec.toNat_ofNat]
      rw [hdx', hr9, hsi, hbx, hbp, h12, h13] at hm
      have f0 : s.regs.rsp.toBitVec - 104#64 + 104#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f1 : s.regs.rsp.toBitVec - 104#64 + 96#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f2 : s.regs.rsp.toBitVec - 104#64 + 88#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f3 : s.regs.rsp.toBitVec - 104#64 + 80#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f4 : s.regs.rsp.toBitVec - 104#64 + 72#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f5 : s.regs.rsp.toBitVec - 104#64 + 64#64 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f6 : s.regs.rsp.toBitVec - 104#64 + 56#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f7 : s.regs.rsp.toBitVec - 104#64 + 48#64 = s.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f8 : s.regs.rsp.toBitVec - 104#64 + 40#64 = s.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f9 : s.regs.rsp.toBitVec - 104#64 + 32#64 = s.regs.rsp.toBitVec - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f10 : s.regs.rsp.toBitVec - 104#64 + 24#64 = s.regs.rsp.toBitVec - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f11 : s.regs.rsp.toBitVec - 104#64 + 16#64 = s.regs.rsp.toBitVec - 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f12 : s.regs.rsp.toBitVec - 104#64 + 8#64 = s.regs.rsp.toBitVec - 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hm' := Satisfies.mono (SepProp.entails_trans (Entails.of_eq (sepConj_emp _).symm)
        (sepConj_mono_right (ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.seedsGaps_self (seedsEnd s1.regs.rax.toBitVec ms.length) _ (ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.seedsEnd_eq _ _)))) hm
      show m ⊨ _
      simp only [MajMem, Frame, fvWords, pointsToWords64_cons, pointsToWords64_nil, pointsToWords64RO_cons,
        pointsToWords64RO_nil, sepConj_emp, emp_sepConj, List.take_zero, List.drop_zero, msSeedRO, SeedsMade,
        List.length_nil, Nat.sub_zero, BitVec.add_assoc, BitVec.reduceAdd, List.getD_cons_succ, List.getD_cons_zero,
        hcx]
      simp only [List.getD_cons_succ, List.getD_cons_zero] at hm'
      rw [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, ← hjoin]
      xsep hm'
    · lia

end ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof
