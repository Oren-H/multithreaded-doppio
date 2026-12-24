import ConLecheX86.F2.Compose.Knot.PlugIR
import ConLecheX86.F2.Compose.Supply.KnotC3Maps
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Views
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.Kept.RuleBodyAt
import ConLecheX86.F2.Prove.Kept.RulePut
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.Prove.Kept.RuleBodyAtLiveRB
import ConLecheX86.F2.Compose.LinkF8.KeptSide
import ConLecheX86.F2.Prove.Kept.SecondWords
import ConLecheX86.F2.Compose.LinkF8.Rule
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11ChunkH2
import ConLecheX86.F2.Compose.Bridge.RuleBodyAtLift
import ConLecheX86.F2.Compose.Supply.KnotC3Lvl
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.MkLParamRKM
import ConLecheX86.F2.Prove.F5c.ILPResT
import ConLecheX86.F2.Prove.F5c.IlpM
import ConLecheX86.Hand.Lx.CtAtX
import ConLecheX86.Hand.Lx.EnvFindP
import ConLecheX86.Hand.Lx.Sim
import ConLecheX86.Hand.Lx.LiftCtyMX
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CtyAt
import ConLecheX86.F2.Prove.F5c.LiftCtyM
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.PinsC16.DumpLemmas
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M3k.Caches
import ConLecheX86.M3a.IotaRecLink
import ConLecheX86.Tactic.XentU2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F7.InstSpine
import ConLecheX86.F2.Prove.F7.PiResidual
import ConLecheX86.Hand.Prove.F5c.ILPXMeets2
import ConLecheX86.Compose.Supply.PartFields
import ConLecheX86.Prove.F11.G0.Alloc
import ConLecheX86.Check.Final
import ConLecheX86.F2.Prove.F11.Nest.FrameMatesK
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Compose.Bridge.RfvCtorNf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Prove.F11.NestState.DsClosedKeep
import ConLecheX86.F2.Prove.F11.NestState.WalkStackKeep
import ConLecheX86.F2.Prove.F11.NestState.AcceptKeep
import ConLecheX86.Prove.F7.M2c.CtorView
import ConLecheX86.Prove.F11.G4T.FormerTy
import ConLecheX86.Prove.F11.Iota.PartsAtNlp
import ConLecheX86.Prove.F11.Iota.PartsAtEntry
import ConLecheX86.Prove.F11.Iota.PartsAtPlp243
import ConLecheX86.Prove.F11.Iota.PartsOfEntry
import ConLecheX86.Prove.F11.Iota.PartsOfFdOut
import ConLecheX86.Prove.F11.Iota.PartsOfIdx
import ConLecheX86.Compose.Bridge.B20
import ConLecheX86.Compose.Bridge.InstListW
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Prove.F11.StreamClosedK
import ConLecheX86.F2.Compose.Bridge.OpenPisI
import ConLecheX86.F2.Prove.F11.CrestKeepCanonEntry
import ConLecheX86.F2.Prove.F11.CrestKeepCanonLoop
import ConLecheX86.F2.Prove.F11.CrestKeepCanonInst
import ConLecheX86.F2.Prove.F11.CrestKeepCanonFin
import ConLecheX86.F2.Prove.F11.CrestKeepNest
import ConLecheX86.F2.Compose.Bridge.PartCrest
import ConLecheX86.F2.Prove.F11.RfvTop
import ConLecheX86.F2.Prove.F11.RfvGo
import ConLecheX86.F2.Prove.F11.FvAtM
import ConLecheX86.F2.Prove.F11.HoleM
import ConLecheX86.F2.Compose.Bridge.RfvKCallees
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.F11.NestOccGo
import ConLecheX86.F2.Prove.F11.NestOccTop
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Prove.Lvl.ZwwMeets
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.Hand.Prove.Lvl.LlqLift
import ConLecheX86.F2.Prove.View.Laws.KeptStepL
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.Nest.ContNewEntry
import ConLecheX86.F2.Prove.F11.Nest.InstTypeK
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.Prove.F5c.ILPXTop2

open Kraken.X64

section L57xSec
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Prove.Kept.RBA (RbaArgs RbaPost rbaC RbaMem RbaPre RbaCallees ruleNewT)
open ConLecheX86.F2.Compose.Bridge

namespace ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57x

/-- The levels of a level-list node decode, so the walk's `LvOK` holds for any names. -/
theorem lvOK_of_view {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat} {usL : List Handle}
    (hv : st.viewLs? us = some usL) (ks : List Handle) : ConLecheX86.Prove.F5c.LvOK ks usL st = true := by
  have hall := (ConLecheX86.F2.Prove.Kept.RBA.Proof.ls_facts hok hv).2.2.2.2.2
  unfold ConLecheX86.Prove.F5c.LvOK
  rw [List.all_eq_true]
  intro v hv'
  exact hall v (List.mem_of_mem_take hv')

theorem compute_run {fe : EnvV} {σ : RState} {c j us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} {rl : RecRuleH} {b0 : Handle} {usL : List Handle} {r : Handle} {st' : Store}
    (h1 : fe.findV σ.store c = some (.recInfo cv mI rP isK rules))
    (h2 : rules.find? (fun r' => r'.ctor == j) = some rl)
    (h3 : Red.lamBodyS σ.store (rP + rl.nfields) rl.rhs = some b0) (h4 : σ.store.viewLs? us = some usL)
    (h5 : instLPWTF2 memoAlways σ.store cv.lps usL b0 = some (r, st')) :
    ruleBodyComputeF2 fe (c, j, us) σ = .ok (r, { σ with store := st' }) := by
  simp only [ruleBodyComputeF2, Red.findC, Red.readS, Red.lsView, Red.instLPHF2, Red.runW, bind, StateT.bind, get,
    getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind, set, StateT.set,
    MonadStateOf.set, h1, h2, h3, h4, h5]

/-- `putRuleBody`'s step keeps the store. -/
theorem rulePutS_store (fe : EnvV) (σ : RState) (k : Handle × Handle × Handle) (v : Handle) :
    (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS fe σ k v).store = σ.store := by
  unfold ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS
  split
  · show (σ.putRule k v).store = σ.store
    rw [ConLecheX86.Link.RState.putRule_eq]
  · rfl

theorem ruleNewT_base (t : DImg) (aus : List (BitVec 32)) (c cj us b : Nat) :
    (ruleNewT t aus c cj us b).base = t.base := by
  unfold ruleNewT
  split <;> rfl

theorem ruleNewT_len (t : DImg) (aus : List (BitVec 32)) (c cj us b : Nat) :
    (ruleNewT t aus c cj us b).ws.length = t.ws.length := by
  unfold ruleNewT
  split
  · rfl
  · simp [ConLecheX86.F2.Prove.Kept.putSlot, DImg.setSpare, DImg.put]

end ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57x

end L57xSec

section L57MSec
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.Kept.RBA (RbaArgs RbaPost rbaC RbaMem RbaPre RbaCallees ruleNewT)
open ConLecheX86.F2.Compose.Bridge
open ConLecheX86.F2.Compose.Bridge.L57 (RhsDec pos_of_live ilp_grows memos_putRule xGet_putRule keptNew)
open ConLecheX86.F2.Prove.Kept.SecondX (X2Img X2Is X2More X1Cells X2HeldIs held_words xCells_two x2Top)
open ConLecheX86.F2.Compose.LinkF8.KeptSide (Sleeps xRule xSleep wordsNew_sleeps wordsNew_awake)
open ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57x (lvOK_of_view compute_run rulePutS_store ruleNewT_base ruleNewT_len)

namespace ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57M

/-- **`putRuleBody`'s step keeps the kept part's other invariants over the map** (`WholeM.KeptMore M`), given
T10's liveness after it (`L57.keptMore_rulePutS`, the same proof; the kept memo tables' image is the same, `hmm`). -/
theorem keptMore_rulePutS {M : LMap} {fv : EnvV} {k k' : KeptW} {σ : RState} (h : WholeM.KeptMore M fv k σ) (hwb : k'.wb = k.wb)
    (hlimb : k'.lsp = k.lsp ∧ k'.bt = k.bt ∧ k'.bf = k.bf) (hlr : k'.lr = k.lr) (hmm : k'.mem = k.mem) {fe : EnvV}
    {key : Handle × Handle × Handle} {v : Handle}
    (hrb : ∀ key' w, (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS fe σ key v).RuleHas key' w →
      ConLecheX86.Prove.F7.LiveE (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS fe σ key v).store w) :
    WholeM.KeptMore M fv k' (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS fe σ key v) := by
  unfold ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS at hrb ⊢
  split
  · rename_i hd
    rw [if_pos hd] at hrb
    have hms := fun e sl key' w => @memos_putRule σ key v e sl key' w
    have hxg := fun key' w p => @xGet_putRule σ key v key' w p
    rw [ConLecheX86.Link.RState.putRule_eq] at hrb hms hxg ⊢
    exact { live := ⟨fun e sl key' w hw => h.live.1 e sl key' w (hms e sl key' w hw), h.live.2.mono (fun _ _ h => hxg _ _ _ h) (Store.Ext.refl _)⟩,
            wfit := by rw [hwb]; exact h.wfit, lsBack := h.lsBack, liveT89 := h.liveT89, liveRB := hrb,
            maxNat := h.maxNat, limbLen := by rw [hlimb.1]; exact h.limbLen,
            bools := by rw [hlimb.2.1, hlimb.2.2]; exact h.bools,
            lit := by rw [hlr]; exact h.lit, res := h.res, lrHi := by rw [hlr]; exact h.lrHi,
            llive := h.llive, mem := by
              rw [hmm]
              exact ⟨h.mem.1, ConLecheX86.F2.Prove.Kept.MemoTable.FrOK.lsUp h.mem.2 (fun _ _ hu => hu) rfl ⟨rfl, rfl, rfl⟩⟩ }
  · rename_i hd
    rw [if_neg hd] at hrb
    exact { live := h.live, wfit := by rw [hwb]; exact h.wfit, lsBack := h.lsBack, liveT89 := h.liveT89,
            liveRB := hrb, maxNat := h.maxNat, limbLen := by rw [hlimb.1]; exact h.limbLen,
            bools := by rw [hlimb.2.1, hlimb.2.2]; exact h.bools,
            lit := by rw [hlr]; exact h.lit, res := h.res, lrHi := by rw [hlr]; exact h.lrHi,
            llive := h.llive, mem := by rw [hmm]; exact h.mem }

/-! ## The view, the ghost, the images after the call -/

variable [XHost]

/-- The knot's view of `ruleBodyAtK` at the whole view over the map. -/
abbrev KW (M : LMap) {L2 : Lim2} (L : WholeLaws L2) : KView := KView.withEnv (WholeM.wholeKView M L)

/-- The knot image after the call. -/
def imgNew (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (x : KImg (KW M L)) (img' : StoreImg2) (vi' : StoreTImg)
    (gen' : BitVec 32) (ws' : List (BitVec 64)) (rt' : DImg) (x' : ConLecheX86.Prove.Kept.XImg) : KImg (KW M L) :=
  ⟨img', vi', x.env, { ConLecheX86.F2.Compose.Bridge.L57.keptNew x.kept gen' ws' rt' with x := x' }, x.hs⟩

/-- **The ghost-record map** `KArgs (KW M L) RBK → RbaArgs`. -/
def ghost (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg)
    (i : X2Img) (a : KArgs (KW M L) RBK) : RbaArgs (freshT (dwT (wTg vi0)) st0) :=
  ⟨a.σ.store, a.x.img, (a.x.tv : ConLecheX86.Prove.Store.StoreTImg), a.fe, a.x.env, a.φ, KeptW.walk a.x.kept,
    KeptW.wb a.x.kept, KeptW.gen a.x.kept, a.lim, a.lo, KeptW.rule a.x.kept, i.words, a.a.c, a.a.cj, a.a.us⟩

/-- `KRep` at the whole view over the map from its five parts. -/
theorem krep_of (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {fe : EnvV} {σ : RState} {st : Store}
    {img : StoreImg2} {vi : StoreTImg} {e : ConLecheX86.Prove.Env.EnvImg} {k : KeptW} {hs : List (BitVec 32)}
    (hst : σ.store = st) (hso : StoreImgOK2 st img) (hwt : storeT2.ok st img vi) (henv : EnvOKW fe st img e)
    (hh : (KW M L).hOK fe st hs) (hk : WholeM.keptOKW M L2 fe img k σ) :
    KRep (KW M L) fe ⟨img, vi, e, k, hs⟩ σ := by
  subst hst
  exact ⟨hso, hwt, henv, hh, hk⟩

/-! ## The model link (pure) -/

set_option maxHeartbeats 4000000 in
/-- **The model link over the map**: what the native post says, at the ghost of a knot call, is a run of the knot's model to a
state the new images stand for, the answer live, the geometry kept, the store grown. -/
theorem core (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {st0 : Store} {vi0 : ConLecheX86.Prove.Store.StoreTImg}
    {a : KArgs (KW M L) RBK} {S : BitVec 64} {rax : Nat}
    {st' : Store} {img' : StoreImg2} {vi' : ConLecheX86.Prove.Store.StoreTImg} {ws' : List (BitVec 64)}
    {gen' : BitVec 32} {f' : Nat}
    {rt' : DImg} {xw' : BitVec 32 × BitVec 32} {i : X2Img} (hvi0 : a.x.tv = vi0) (hrep : KRep (KW M L) a.fe a.x a.σ)
    (hnc : ∃ v, a.σ.store.node? a.a.c = some (.n v)) (hncj : ∃ v, a.σ.store.node? a.a.cj = some (.n v))
    (hus : (a.σ.store.viewLs? a.a.us).isSome) (hR : RhsDec a.σ.store a.fe)
    (hp : RbaPost (V := freshT (dwT (wTg vi0)) st0) (ghost M L st0 vi0 i a) S rax st' img' vi' ws' gen' f' rt' xw') :
    ∃ (σ' : RState) (x' : ConLecheX86.Prove.Kept.XImg), (x' = a.x.kept.x ∧ xw' = i.words ∨ x' = xSleep a.x.kept.x ∧ xw' = ConLecheX86.F2.Prove.Kept.asleepW) ∧ ruleBodyAtH a.fe (ruleBodyComputeF2 a.fe) (a.a.c, a.a.cj, a.a.us) a.σ = .ok (rax, σ') ∧
      ConLecheX86.Prove.F7.LiveE σ'.store rax ∧ KRep (KW M L) a.fe (imgNew M L a.x img' vi' gen' ws' rt' x') σ' ∧
      KGeom (KW M L) a.x (imgNew M L a.x img' vi' gen' ws' rt' x') ∧ a.σ.store.Ext σ'.store ∧ f' ≤ a.φ ∧
      ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img (imgNew M L a.x img' vi' gen' ws' rt' x').img := by
  have hso : StoreImgOK2 a.σ.store a.x.img := hrep.1
  have hwt : ConLecheX86.Prove.Store.storeT2.ok a.σ.store a.x.img a.x.tv := hrep.2.1
  have henv : EnvOKW a.fe a.σ.store a.x.img a.x.env := hrep.2.2.1
  have hh : (KW M L).hOK a.fe a.σ.store a.x.hs := hrep.2.2.2.1
  have hkept : WholeM.keptOKW M L2 a.fe a.x.img a.x.kept a.σ := hrep.2.2.2.2
  have hk : KeptOKW L2 a.fe a.x.img a.x.kept a.σ := hkept.1
  have hmore : WholeM.KeptMore M a.fe a.x.kept a.σ := hkept.2
  obtain ⟨vc, hvc⟩ := hnc
  obtain ⟨vcj, hvcj⟩ := hncj
  obtain ⟨lus, hlus⟩ := ConLecheX86.F2.Prove.Kept.RBA.Proof.ls_node hus
  have hbc := ConLecheX86.Prove.Store.handle_bounds hso.wf hvc
  have hbcj := ConLecheX86.Prove.Store.handle_bounds hso.wf hvcj
  have hbus := ConLecheX86.Prove.Store.handle_bounds hso.wf hlus
  have hrs := ConLecheX86.F2.Compose.LinkF8.Rule.rule_read_side hk.side hbc.1 hbc.2 hbcj.2 hbus.2
  dsimp only [RbaPost, ghost] at hp
  obtain ⟨hf', hlen', hsl', hif⟩ := hp
  split at hif
  ·
    rename_i hr0
    obtain ⟨hrax, hst, himg, hvi, hrt, hxw⟩ := hif
    subst hst himg hvi hrt
    have hget : a.σ.ruleBody.get? (a.a.c, a.a.cj, a.a.us) = some rax := by
      cases hg : a.σ.ruleBody.get? (a.a.c, a.a.cj, a.a.us) with
      | none =>
        simp only [hg] at hrs
        exact absurd hrs hr0
      | some v =>
        simp only [hg] at hrs
        rw [hrax, hrs]
    refine ⟨a.σ, a.x.kept.x, Or.inl ⟨rfl, hxw⟩, ?_, hmore.liveRB _ _ (ConLecheX86.Link.RState.ruleHas_of_get hget), ?_, ?_, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, hf',
      ConLecheX86.F2.Prove.F7.KPadsKept.of_eq _ _ _⟩
    · simp only [ConLecheX86.Link.ruleBodyAtH_run, hget]
    · have hkn : WholeM.keptOKW M L2 a.fe a.x.img { keptNew a.x.kept gen' ws' (KeptW.rule a.x.kept) with x := a.x.kept.x } a.σ :=
        ⟨⟨hk.krel, hk.t89, hk.t11, hk.side, hk.leqvVals, hk.inst, hlen', hsl', hk.lrel, hk.lbound, hk.hbound, hk.lbvLen,
          hk.lbvFit, hk.lbvOK, hk.geom⟩, { hmore with }⟩
      exact krep_of M L rfl hso hwt henv hh hkn
    · exact ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
  ·
    rename_i hr0
    obtain ⟨cv, mI, rP, isK, rules, rl, b0, usL, h1, h2, h3, h4, h5, -, hlt, hso', hvok', -, hstep, hrt, hxw⟩ := hif
    subst hrt
    obtain ⟨⟨⟨hwt', hgeo⟩, -⟩, -⟩ := hvok'
    have hget0 : a.σ.ruleBody.get? (a.a.c, a.a.cj, a.a.us) = none := by
      cases hg : a.σ.ruleBody.get? (a.a.c, a.a.cj, a.a.us) with
      | none => rfl
      | some v =>
        simp only [hg] at hrs
        have h1v := pos_of_live hso.wf (hmore.liveRB _ _ (ConLecheX86.Link.RState.ruleHas_of_get hg))
        exact absurd (show ruleRead (KeptW.rule a.x.kept) a.a.c a.a.cj a.a.us ≠ 0 by lia) hr0
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (hR _ cv mI rP isK rules h1 rl (List.mem_of_find?_eq_some h2))
    have hb0 := ConLecheX86.Link.IotaRec.lamBodyS_decode _ hE h3
    obtain ⟨-, hext, hdec'⟩ :=
      ilp_grows hso.wf2 (lvOK_of_view hso h4 cv.lps) (by simp [hb0]) h5
    have hcomp := compute_run h1 h2 h3 h4 h5
    have hlive' : ConLecheX86.Prove.F7.LiveE st' rax := ConLecheX86.Prove.F7.liveE_of_decodeE hdec'
    have henv1 : EnvOKW a.fe st' img' a.x.env := EnvOKW.of_step henv hso hext hstep
    have hkk : WholeM.keptOKW M L2 a.fe img' a.x.kept { a.σ with store := st' } := WholeM.kept_stepM M L hkept hso hext hstep
    obtain ⟨nv, hnv⟩ := ConLecheX86.Prove.F7.IsNameN.ext hext ⟨vc, hvc⟩
    have hput := ConLecheX86.F2.Compose.LinkF8.KeptSide.keptOKW_rule_put (σ := { a.σ with store := st' })
      (x := ⟨KeptW.rule a.x.kept, img'.us, a.a.c, a.a.cj, a.a.us, rax, i.words⟩) hkk.1 henv1.rep rfl rfl hnv hbc.1 hbc.2
      hbcj.2 hbus.2 hlt
    have hrb := ConLecheX86.Prove.Kept.RBA.Live.liveRB_putRuleBody (fe := a.fe) (k := (a.a.c, a.a.cj, a.a.us))
      (s := a.σ) (s1 := { a.σ with store := st' }) hmore.liveRB rfl rfl
      (fun _ hl => ConLecheX86.Prove.F7.LiveE.ext hext hl) hlive'
    have hxs : ∀ {pa : ConLecheX86.F2.Prove.Kept.PArgs} {kx : ConLecheX86.Prove.Kept.XImg}, xRule pa kx = kx ∧ ConLecheX86.F2.Prove.Kept.wordsNew pa = pa.xw ∨
        xRule pa kx = xSleep kx ∧ ConLecheX86.F2.Prove.Kept.wordsNew pa = ConLecheX86.F2.Prove.Kept.asleepW := by
      intro pa kx
      by_cases hs : Sleeps pa
      · exact Or.inr ⟨ite_eq_left hs, wordsNew_sleeps hs⟩
      · exact Or.inl ⟨ite_eq_right hs, wordsNew_awake hs⟩
    have hx' := @hxs ⟨KeptW.rule a.x.kept, img'.us, a.a.c, a.a.cj, a.a.us, rax, i.words⟩ a.x.kept.x
    revert hput hx'
    generalize xRule ⟨KeptW.rule a.x.kept, img'.us, a.a.c, a.a.cj, a.a.us, rax, i.words⟩ a.x.kept.x = x'
    intro hput hx'
    have hxg : x'.mbase = a.x.kept.x.mbase ∧ x'.slots.length = a.x.kept.x.slots.length ∧ (x'.rbase, x'.base2) = (a.x.kept.x.rbase, a.x.kept.x.base2) ∧
        x'.recs.length = a.x.kept.x.recs.length := by
      rcases hx' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS a.fe { a.σ with store := st' } (a.a.c, a.a.cj, a.a.us) rax, x', hx'.imp (fun h => ⟨h.1, hxw.trans h.2⟩) (fun h => ⟨h.1, hxw.trans h.2⟩),
      ?_, ?_, ?_, ?_, ?_, hf', ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hstep.1.old⟩
    · simp only [ConLecheX86.Link.ruleBodyAtH_run, hget0, hcomp] <;> rfl
    · rw [rulePutS_store]; exact hlive'
    · have hko : KeptOKW L2 a.fe img' { keptNew a.x.kept gen' ws' (ruleNewT (KeptW.rule a.x.kept) img'.us a.a.c
          a.a.cj a.a.us rax) with x := x' } (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS a.fe { a.σ with store := st' }
          (a.a.c, a.a.cj, a.a.us) rax) :=
        ⟨hput.krel, hput.t89, hput.t11, hput.side, hput.leqvVals, hput.inst, hlen', hsl', hput.lrel, hput.lbound, hput.hbound,
          hput.lbvLen, hput.lbvFit, hput.lbvOK, hput.geom⟩
      have hkm : WholeM.KeptMore M a.fe { keptNew a.x.kept gen' ws' (ruleNewT (KeptW.rule a.x.kept) img'.us a.a.c a.a.cj
          a.a.us rax) with x := x' } (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS a.fe { a.σ with store := st' }
          (a.a.c, a.a.cj, a.a.us) rax) := keptMore_rulePutS hkk.2 (by rfl) (by exact ⟨rfl, rfl, rfl⟩) (by rfl) (by rfl) hrb
      have hh1 : (KW M L).hOK a.fe st' a.x.hs := L.h_step hh hext
      exact krep_of M L (rulePutS_store a.fe { a.σ with store := st' } (a.a.c, a.a.cj, a.a.us) rax) hso' hwt' henv1
        hh1 ⟨hko, hkm⟩
    · refine ⟨⟨hstep.1.len, hstep.1.top, hstep.1.tabs, hstep.1.keep⟩, ?_, rfl, rfl,
        ⟨hxg.1, hxg.2.1, hxg.2.2.1, hxg.2.2.2, rfl, rfl, ruleNewT_base _ _ _ _ _ _, ruleNewT_len _ _ _ _ _ _, rfl, rfl, rfl,
          hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
      show wTGeom a.x.tv vi'
      rw [hvi0]
      exact hgeo
    · rw [rulePutS_store]; exact hext

/-! ## The bridge at one entry store and tables image -/

theorem meets_open {β ι : Type} {c : Contract β} {d : Nat} {entry : Int64} (P : ι → β → MachineData → SepProp) (φ : ι → β → Prop)
    (hpre : ∀ (y : β) (t : MachineData), c.args y t.noMem → c.pre y t.noMem ⊢ ∃∗ i, ⌜φ i y⌝ ∗ P i y t.noMem)
    (h : ∀ i, ({ c with pre := P i, args := fun y t => c.args y t ∧ φ i y } : Contract β).Meets d entry) : c.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hm2 := Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono (sepConj_mono_left (hpre y t hargs)) h) h) hm
  obtain ⟨a, b, hu, hd, ha, a2, b2, hu2, hd2, ha2, hb⟩ := hm2
  rw [sepExists_sepConj] at hb
  obtain ⟨hh, ⟨i, hp⟩, hk⟩ := hb
  replace hp : (⌜φ i y⌝ ∗ (P i y t.noMem ∗ R)).holds hh := by rw [← sepConj_assoc]; exact hp
  have hφ : φ i y := by
    obtain ⟨_, _, _, _, ⟨_, hφ⟩, _⟩ := hp
    exact hφ
  have hp' := pure_elim (fun _ => entails_refl _) hh hp
  exact h i y R ra t ⟨hal, hdf, a, b, hu, hd, ha, a2, b2, hu2, hd2, ha2, hh, hp', hk⟩ ⟨hargs, hφ⟩ hacc hstk

theorem pure_emp {φ : Prop} (h : φ) : (⌜φ⌝ : SepProp) = emp :=
  SepProp.Entails.antisymm (fun _ hp => hp.1) (fun _ hp => ⟨hp, h⟩)

/-- The knot form over the map with the entry's store `st0` and tables image `vi0` fixed. -/
def fixR (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (nd : Nat) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) :
    Contract (KArgs (KW M L) RBK) :=
  { ruleBodyAtK (WholeM.wholeKView M L) nd with
    args := fun a t => (ruleBodyAtK (WholeM.wholeKView M L) nd).args a t ∧ a.σ.store = st0 ∧ a.x.tv = vi0 }

def frameR (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (i : X2Img) (y : KArgs (KW M L) RBK) : SepProp :=
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ (X1Cells y.S (KeptW.x y.x.kept) ∗ X2More y.S i) ∗
      PairCells y.S (KeptW.p y.x.kept) ∗ ConLecheX86.Prove.Kept.LGCells y.S (KeptW.l y.x.kept) ∗
      LitCell y.S (KeptW.lr y.x.kept) ∗
      DCells y.S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS
        (KeptW.leqv y.x.kept) ∗
      ((y.S + 448#64) ↦₆₄ KeptW.irTop y.x.kept) ∗ ((y.S + 456#64) ↦₆₄ KeptW.irK y.x.kept) ∗
      ((y.S + 464#64) ↦₃₂ KeptW.irOne y.x.kept) ∗ ((y.S + 472#64) ↦₆₄ KeptW.ilTop y.x.kept) ∗
      ((y.S + 480#64) ↦₆₄ KeptW.ilK y.x.kept) ∗
      ConLecheX86.Prove.Nat.Node.LimbCells y.S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap y.S) y.x.kept.lsp ∗
      ConLecheX86.Prove.Nat.Node.BoolCells y.S y.x.kept.bt y.x.kept.bf ∗
      (KeptW.lbvI y.x.kept).cells y.S ∗ T1MCells y.S (KeptW.t1m y.x.kept) ∗ T2MCells y.S (KeptW.t2m y.x.kept) ∗
      ConLecheX86.F2.Prove.View.irTailW y.S y.x.kept ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e

set_option maxHeartbeats 4000000 in
/-- **The bridge over the map at one entry store and tables image** (one `Contract.Meets.refine`; the frame's
limb cells at `WholeM.limbW M S`). -/
theorem fixR_of (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {nd : Nat} {entry : Int64} (st0 : Store)
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) (hnd : 64 ≤ nd)
    (hD : ∀ fe (x : KImg (KW M L)) σ, KRep (KW M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (hR : ∀ fe (x : KImg (KW M L)) σ, KRep (KW M L) fe x σ → ∀ (c : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
      (rules : List RecRuleH), fe.findV σ.store c = some (.recInfo cv mI rP isK rules) →
      ∀ rl ∈ rules, (σ.store.decodeE rl.rhs).isSome = true)
    (h : (rbaC (freshT (dwT (wTg vi0)) st0)).Meets 0 entry) :
    (fixR M L nd st0 vi0).Meets 0 entry := by
  refine meets_open (fun i y t => (rbaC (freshT (dwT (wTg vi0)) st0)).pre (ghost M L st0 vi0 i y) t ∗ frameR M L i y)
    (fun i y => X2Is y.x.kept.x.off2 i y.x.kept.x.m2 ∧ i.base = y.x.kept.x.base2) ?_ fun i => Contract.Meets.refine h ?_
  ·
    intro y t hargs
    obtain ⟨⟨h14, h15, -⟩, -⟩ := hargs
    have h14' : t.regs.r14.toBitVec = y.S := h14
    have h15' : t.regs.r15.toBitVec = y.B := h15
    simp only [frameR, fixR, ruleBodyAtK, rmC, rbaC, RbaMem, ghost, KCells, ConLecheX86.Prove.F7.KnotWords,
      ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell, ConLecheX86.Prove.F5c.WalkCells,
      ConLecheX86.Prove.F5c.StackCells, KW, KView.withEnv, WholeM.wholeKView, WholeM.keptCellsW, KeptW.lbvI, wT,
      freshT, dwT, wTg,
      ConLecheX86.Prove.View.oRuleB, ConLecheX86.Prove.View.oRuleM, ConLecheX86.Prove.View.oRuleS,
      ConLecheX86.Prove.View.oLeqvB, ConLecheX86.Prove.View.oLeqvM, ConLecheX86.Prove.View.oLeqvS, emp_sepConj]
    simp only [h14', h15', xCells_two, held_words, sepExists_sepConj_left, sepExists_sepConj_right]
    exact Entails.sepExists_elim fun i => Entails.sepExists_right i (by xentU)
  intro y t _m _R hargs hacc _hm
  obtain ⟨hargs, hi, hib⟩ := hargs
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hnc, hncj, hus⟩, hrep, -, hφ, hslack, hneed⟩, hst0, hvi0⟩ := hargs
  have hD' := hD _ _ _ hrep
  have hso : StoreImgOK2 y.σ.store y.x.img := hrep.1
  have hwt : ConLecheX86.Prove.Store.storeT2.ok y.σ.store y.x.img y.x.tv := hrep.2.1
  have henv : EnvOKW y.fe y.σ.store y.x.img y.x.env := hrep.2.2.1
  have hkept : WholeM.keptOKW M L2 y.fe y.x.img y.x.kept y.σ := hrep.2.2.2.2
  have hk : KeptOKW L2 y.fe y.x.img y.x.kept y.σ := hkept.1
  have hmore : WholeM.KeptMore M y.fe y.x.kept y.σ := hkept.2
  have hRd : RhsDec y.σ.store y.fe := hR _ _ _ hrep
  obtain ⟨⟨hsa, hta, hea, -, hka⟩, -, harea⟩ := hacc
  have hka' : WholeM.keptAccW M y.S y.B y.x.kept := hka
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  refine ⟨ghost M L st0 vi0 i y, frameR M L i y, entails_refl _, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  ·
    refine ⟨⟨hso, ⟨⟨⟨hwt, ?_⟩, hD'⟩, ?_⟩, henv.rep, hnc, hncj, hus, ?_, ?_, hk.walkLen, hmore.wfit, hk.stamps,
      hk.side.rshape, hk.side.spare.1⟩, hdi, hsi, hdx, ⟨hslack, ?_⟩⟩
    · show wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact FreshFrom.refl _ _
    · show y.φ < 2 ^ 64
      have : y.φ ≤ ConLecheX86.Prove.F7.fuelTop := hφ
      unfold ConLecheX86.Prove.F7.fuelTop at this
      lia
    · rintro ci hf rl ⟨cv, mI, rP, isK, rules, rfl, hrl⟩
      exact hRd _ cv mI rP isK rules hf rl hrl
    · show y.lo.toNat + 64 ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
  ·
    refine ⟨?_, ?_, hea, ?_, ?_, harea, ?_⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · show ConLecheX86.Prove.Store.storeT2.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hta
    · have hw := hka'.2.2.2.2.2.1
      rw [hk.walkLen] at hw
      exact hw
    · show WrOK (KeptW.rule y.x.kept).base (16 * (KeptW.rule y.x.kept).cap)
      have hw := hka'.2.2.2.1.1
      rw [hk.side.rshape.len] at hw
      have e : 16 * (KeptW.rule y.x.kept).cap = 8 * (2 * 2 ^ (KeptW.rule y.x.kept).lg) := by
        unfold DImg.cap; lia
      rw [e]; exact hw
    · show WrOK (t.noMem.regs.r14.toBitVec + 56098816#64) 524288
      rw [h14]; exact hka'.2.2.2.1.2
  ·
    intro s
    simp only [rbaC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun f' =>
      Entails.sepExists_elim fun rt' => Entails.sepExists_elim fun xw' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun hp => ?_
    obtain ⟨σ', x', hx', hm, hlive, hrep', hgeo', hext, hf', hpk⟩ :=
      core M L (a := y) hvi0 hrep hnc hncj hus hRd hp
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right σ'
      (Entails.sepExists_right (imgNew M L y.x img' vi' gen' ws' rt' x') (Entails.sepExists_right f' ?_)))
    refine entails_trans ?_ (pure_intro ⟨hm, ⟨rfl, hlive⟩, hrep', hgeo', hext, hf', hpk⟩)
    obtain ⟨j, hj, hjb, hjw, hjm, hj1⟩ : ∃ j : X2Img, X2Is x'.off2 j x'.m2 ∧ j.base = x'.base2 ∧ j.words = xw' ∧ X2More y.S j = X2More y.S i ∧ X1Cells y.S x' = X1Cells y.S (KeptW.x y.x.kept) := by
      rcases hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, hi, hib, rfl, rfl, rfl⟩
      · obtain ⟨m', hc⟩ := ConLecheX86.F2.Prove.Kept.SecondX.X2Is.places hi
        exact ⟨{ i with top := x2Top, on := 0#32 }, ConLecheX86.F2.Prove.Kept.SecondX.isAsleep hc, hib, rfl, rfl, rfl⟩
    simp only [frameR, RbaMem, ghost, imgNew, keptNew, KCells, ConLecheX86.Prove.F7.KnotWords,
      ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell, ConLecheX86.Prove.F5c.WalkCells,
      ConLecheX86.Prove.F5c.StackCells, KW, KView.withEnv, WholeM.wholeKView, WholeM.keptCellsW, KeptW.lbvI, wT,
      freshT, dwT, wTg,
      ConLecheX86.Prove.View.oRuleB, ConLecheX86.Prove.View.oRuleM, ConLecheX86.Prove.View.oRuleS,
      ConLecheX86.Prove.View.oLeqvB, ConLecheX86.Prove.View.oLeqvM, ConLecheX86.Prove.View.oLeqvS,
      ConLecheX86.F2.Prove.View.irTailW, emp_sepConj]
    simp only [h14', h15', xCells_two, held_words, sepExists_sepConj_left, sepExists_sepConj_right, hj1]
    refine Entails.sepExists_right j ?_
    rw [pure_emp (show X2Is x'.off2 j x'.m2 ∧ j.base = x'.base2 from ⟨hj, hjb⟩), hjw, hjm]
    simp only [emp_sepConj]
    xentU

/-! ## The bridge -/

theorem ruleBodyAtK_of_nativeM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {nd : Nat} (hnd : 64 ≤ nd)
    (hD : ∀ fe (x : KImg (KW M L)) σ, KRep (KW M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (hR : ∀ fe (x : KImg (KW M L)) σ, KRep (KW M L) fe x σ → ∀ (c : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
      (rules : List RecRuleH), fe.findV σ.store c = some (.recInfo cv mI rP isK rules) →
      ∀ rl ∈ rules, (σ.store.decodeE rl.rhs).isSome = true)
    (hn : ∀ st0 vi0, (rbaC (freshT (dwT (wTg vi0)) st0)).Meets 0 (Kraken.Labels.label! "rule_body_at")) :
    (ruleBodyAtK (WholeM.wholeKView M L) nd).Meets 0 (Kraken.Labels.label! "rule_body_at") := by
  intro a R ra t hcall hargs hacc hstk
  exact fixR_of M L a.σ.store a.x.tv hnd hD hR (hn a.σ.store a.x.tv) a R ra t hcall ⟨hargs, rfl, rfl⟩ hacc hstk

/-- **`hR` from the view over the map**: `KRep`'s environment part carries `FoundDecs` and its `rules` clause. -/
theorem hR_of_krepM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) :
    ∀ fe (x : KImg (KW M L)) σ, KRep (KW M L) fe x σ → ∀ (c : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
      (rules : List RecRuleH), fe.findV σ.store c = some (.recInfo cv mI rP isK rules) →
      ∀ rl ∈ rules, (σ.store.decodeE rl.rhs).isSome = true :=
  fun _ _ _ h _ _ _ _ _ _ hf => h.2.2.1.decs.rules hf rfl

/-- **`hD` from the view over the map**: `KRep`'s environment part carries the names' declaration words. -/
theorem hD_of_krepM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) :
    ∀ fe (x : KImg (KW M L)) σ, KRep (KW M L) fe x σ → DeclWordOK2 σ.store x.img.us :=
  fun _ _ _ h => h.2.2.1.decls

end ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57M

end L57MSec

/-! ## Part 3 (this file): the seven callees at the map -/

section Tail

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.Bridge (freshT dwT wTg genPartG wTg_keep dwT_keep mkVC_dw mkVC_fresh dw_internE)
open ConLecheX86.F2.Prove.F7 (cacheWords2)

namespace ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat

variable [XHost]

open ConLecheX86.Compose (HostOf)

end ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat

end Tail
