import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.Hand.Prove.Store.GenVarLsProof
import ConLecheX86.F2.Compose.Knot.PlugIR
import ConLecheX86.F2.Compose.Supply.KnotC3Maps
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Compose.Views
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.InstRevPolicyClose
import ConLecheX86.F2.Prove.Kept.RuleBodyAt
import ConLecheX86.F2.Prove.Kept.RuleBodyAtMeets
import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePut
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtClosed
import ConLecheX86.Prove.Kept.RuleBodyAtLiveRB
import ConLecheX86.F2.Compose.LinkF8.KeptSide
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
import ConLecheX86.Hand.Compose.ILPXNativeC3
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.ILPGoMeets
import ConLecheX86.F2.Prove.F5c.CtyAt
import ConLecheX86.F2.Prove.F5c.LiftCtyM
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.PinsC16.DumpLemmas
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.MkLListMeets2
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M3k.Caches
import ConLecheX86.M3a.IotaRecLink
import ConLecheX86.Tactic.XentU2
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Store.GenFix0Proof2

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
  split <;> rfl

theorem ruleNewT_base (t : DImg) (aus : List (BitVec 32)) (c cj us b : Nat) :
    (ruleNewT t aus c cj us b).base = t.base := by
  unfold ruleNewT
  split <;> rfl

theorem ruleNewT_len (t : DImg) (aus : List (BitVec 32)) (c cj us b : Nat) :
    (ruleNewT t aus c cj us b).ws.length = t.ws.length := by
  unfold ruleNewT
  split
  · rfl
  · simp [DImg.put]

end ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57x

end L57xSec

section L57MSec
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.Kept.RBA (RbaArgs RbaPost rbaC RbaMem RbaPre RbaCallees ruleNewT)
open ConLecheX86.F2.Compose.Bridge
open ConLecheX86.F2.Compose.Bridge.L57 (RhsDec pos_of_live ilp_grows memos_putRule keptNew)
open ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57x (lvOK_of_view compute_run rulePutS_store ruleNewT_base ruleNewT_len)

namespace ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57M

/-- **`putRuleBody`'s step keeps the kept part's other invariants over the map** (`WholeM.KeptMore M`), given
T10's liveness after it (`L57.keptMore_rulePutS`, the same proof; the kept memo tables' image is the same, `hmm`). -/
theorem keptMore_rulePutS {M : LMap} {fv : EnvV} {k k' : KeptW} {σ : RState} (h : WholeM.KeptMore M fv k σ) (hwb : k'.wb = k.wb)
    (hlimb : k'.lsp = k.lsp ∧ k'.bt = k.bt ∧ k'.bf = k.bf) (hlr : k'.lr = k.lr) (hmm : k'.mem = k.mem) {fe : EnvV}
    {key : Handle × Handle × Handle} {v : Handle}
    (hrb : ∀ key' w, (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS fe σ key v).ruleBody.get? key' = some w →
      ConLecheX86.Prove.F7.LiveE (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS fe σ key v).store w) :
    WholeM.KeptMore M fv k' (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS fe σ key v) := by
  unfold ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS at hrb ⊢
  split
  · rename_i hd
    rw [if_pos hd] at hrb
    exact { live := fun e sl key' w hw => h.live e sl key' w (by rw [memos_putRule] at hw; exact hw),
            wfit := by rw [hwb]; exact h.wfit, lsBack := h.lsBack, liveT89 := h.liveT89, liveRB := hrb,
            maxNat := h.maxNat, limbLen := by rw [hlimb.1]; exact h.limbLen,
            bools := by rw [hlimb.2.1, hlimb.2.2]; exact h.bools,
            lit := by rw [hlr]; exact h.lit, res := h.res, lrHi := by rw [hlr]; exact h.lrHi,
            llive := h.llive, mem := by
              rw [hmm]
              exact ⟨h.mem.1, ConLecheX86.F2.Prove.Kept.MemoTable.FrOK.lsUp h.mem.2 (fun _ _ hu => hu) rfl⟩ }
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
    (gen' : BitVec 32) (ws' : List (BitVec 64)) (rt' : DImg) : KImg (KW M L) :=
  ⟨img', vi', x.env, ConLecheX86.F2.Compose.Bridge.L57.keptNew x.kept gen' ws' rt', x.hs⟩

/-- **The ghost-record map** `KArgs (KW M L) RBK → RbaArgs`. -/
def ghost (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg)
    (a : KArgs (KW M L) RBK) : RbaArgs (freshT (dwT (wTg vi0)) st0) :=
  ⟨a.σ.store, a.x.img, (a.x.tv : ConLecheX86.Prove.Store.StoreTImg), a.fe, a.x.env, a.φ, KeptW.walk a.x.kept,
    KeptW.wb a.x.kept, KeptW.gen a.x.kept, a.lim, a.lo, KeptW.rule a.x.kept, a.a.c, a.a.cj, a.a.us⟩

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
    {rt' : DImg} (hvi0 : a.x.tv = vi0) (hrep : KRep (KW M L) a.fe a.x a.σ)
    (hnc : ∃ v, a.σ.store.node? a.a.c = some (.n v)) (hncj : ∃ v, a.σ.store.node? a.a.cj = some (.n v))
    (hus : (a.σ.store.viewLs? a.a.us).isSome) (hR : RhsDec a.σ.store a.fe)
    (hp : RbaPost (V := freshT (dwT (wTg vi0)) st0) (ghost M L st0 vi0 a) S rax st' img' vi' ws' gen' f' rt') :
    ∃ σ' : RState, ruleBodyAtH a.fe (ruleBodyComputeF2 a.fe) (a.a.c, a.a.cj, a.a.us) a.σ = .ok (rax, σ') ∧
      ConLecheX86.Prove.F7.LiveE σ'.store rax ∧ KRep (KW M L) a.fe (imgNew M L a.x img' vi' gen' ws' rt') σ' ∧
      KGeom (KW M L) a.x (imgNew M L a.x img' vi' gen' ws' rt') ∧ a.σ.store.Ext σ'.store ∧ f' ≤ a.φ ∧
      ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img (imgNew M L a.x img' vi' gen' ws' rt').img := by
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
    obtain ⟨hrax, hst, himg, hvi, hrt⟩ := hif
    subst hst himg hvi hrt
    have hget : a.σ.ruleBody.get? (a.a.c, a.a.cj, a.a.us) = some rax := by
      cases hg : a.σ.ruleBody.get? (a.a.c, a.a.cj, a.a.us) with
      | none =>
        simp only [hg] at hrs
        exact absurd hrs hr0
      | some v =>
        simp only [hg] at hrs
        rw [hrax, hrs]
    refine ⟨a.σ, ?_, hmore.liveRB _ _ hget, ?_, ?_, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, hf',
      ConLecheX86.F2.Prove.F7.KPadsKept.of_eq _ _ _⟩
    · simp only [ConLecheX86.Link.ruleBodyAtH_run, hget]
    · have hkn : WholeM.keptOKW M L2 a.fe a.x.img (keptNew a.x.kept gen' ws' (KeptW.rule a.x.kept)) a.σ :=
        ⟨⟨hk.krel, hk.t89, hk.t11, hk.side, hk.leqvVals, hk.inst, hlen', hsl', hk.lrel, hk.lbound, hk.lbvLen,
          hk.lbvFit, hk.lbvOK, hk.geom⟩, { hmore with }⟩
      exact krep_of M L rfl hso hwt henv hh hkn
    · exact ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
  ·
    rename_i hr0
    obtain ⟨cv, mI, rP, isK, rules, rl, b0, usL, h1, h2, h3, h4, h5, -, hlt, hso', hvok', -, hstep, hrt⟩ := hif
    subst hrt
    obtain ⟨⟨⟨hwt', hgeo⟩, -⟩, -⟩ := hvok'
    have hget0 : a.σ.ruleBody.get? (a.a.c, a.a.cj, a.a.us) = none := by
      cases hg : a.σ.ruleBody.get? (a.a.c, a.a.cj, a.a.us) with
      | none => rfl
      | some v =>
        simp only [hg] at hrs
        have h1v := pos_of_live hso.wf (hmore.liveRB _ _ hg)
        exact absurd (show ruleRead (KeptW.rule a.x.kept) a.a.c a.a.cj a.a.us ≠ 0 by omega) hr0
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
      (x := ⟨KeptW.rule a.x.kept, img'.us, a.a.c, a.a.cj, a.a.us, rax⟩) hkk.1 henv1.rep rfl rfl hnv hbc.1 hbc.2
      hbcj.2 hbus.2 hlt
    have hrb := ConLecheX86.Prove.Kept.RBA.Live.liveRB_putRuleBody (fe := a.fe) (k := (a.a.c, a.a.cj, a.a.us))
      (s := a.σ) (s1 := { a.σ with store := st' }) hmore.liveRB rfl rfl
      (fun _ hl => ConLecheX86.Prove.F7.LiveE.ext hext hl) hlive'
    refine ⟨ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS a.fe { a.σ with store := st' } (a.a.c, a.a.cj, a.a.us) rax,
      ?_, ?_, ?_, ?_, ?_, hf', ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hstep.1.old⟩
    · simp only [ConLecheX86.Link.ruleBodyAtH_run, hget0, hcomp] <;> rfl
    · rw [rulePutS_store]; exact hlive'
    · have hko : KeptOKW L2 a.fe img' (keptNew a.x.kept gen' ws' (ruleNewT (KeptW.rule a.x.kept) img'.us a.a.c
          a.a.cj a.a.us rax)) (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS a.fe { a.σ with store := st' }
          (a.a.c, a.a.cj, a.a.us) rax) :=
        ⟨hput.krel, hput.t89, hput.t11, hput.side, hput.leqvVals, hput.inst, hlen', hsl', hput.lrel, hput.lbound,
          hput.lbvLen, hput.lbvFit, hput.lbvOK, hput.geom⟩
      have hkm : WholeM.KeptMore M a.fe (keptNew a.x.kept gen' ws' (ruleNewT (KeptW.rule a.x.kept) img'.us a.a.c a.a.cj
          a.a.us rax)) (ConLecheX86.F2.Compose.LinkF8.Rule.rulePutS a.fe { a.σ with store := st' }
          (a.a.c, a.a.cj, a.a.us) rax) := keptMore_rulePutS hkk.2 (by rfl) (by exact ⟨rfl, rfl, rfl⟩) (by rfl) (by rfl) hrb
      have hh1 : (KW M L).hOK a.fe st' a.x.hs := L.h_step hh hext
      exact krep_of M L (rulePutS_store a.fe { a.σ with store := st' } (a.a.c, a.a.cj, a.a.us) rax) hso' hwt' henv1
        hh1 ⟨hko, hkm⟩
    · refine ⟨⟨hstep.1.len, hstep.1.top, hstep.1.tabs⟩, ?_, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, ruleNewT_base _ _ _ _ _ _, ruleNewT_len _ _ _ _ _ _, rfl, rfl, rfl,
          hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
      show wTGeom a.x.tv vi'
      rw [hvi0]
      exact hgeo
    · rw [rulePutS_store]; exact hext

/-! ## The bridge at one entry store and tables image -/

/-- The knot form over the map with the entry's store `st0` and tables image `vi0` fixed. -/
def fixR (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (nd : Nat) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) :
    Contract (KArgs (KW M L) RBK) :=
  { ruleBodyAtK (WholeM.wholeKView M L) nd with
    args := fun a t => (ruleBodyAtK (WholeM.wholeKView M L) nd).args a t ∧ a.σ.store = st0 ∧ a.x.tv = vi0 }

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
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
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
  refine ⟨ghost M L st0 vi0 y,
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ XCells y.S (KeptW.x y.x.kept) ∗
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
      ConLecheX86.F2.Prove.View.irTailW y.S y.x.kept ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  ·
    simp only [fixR, ruleBodyAtK, rmC, rbaC, RbaMem, ghost, KCells, ConLecheX86.Prove.F7.KnotWords,
      ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell, ConLecheX86.Prove.F5c.WalkCells,
      ConLecheX86.Prove.F5c.StackCells, KW, KView.withEnv, WholeM.wholeKView, WholeM.keptCellsW, KeptW.lbvI, wT,
      freshT, dwT, wTg,
      ConLecheX86.Prove.View.oRuleB, ConLecheX86.Prove.View.oRuleM, ConLecheX86.Prove.View.oRuleS,
      ConLecheX86.Prove.View.oLeqvB, ConLecheX86.Prove.View.oLeqvM, ConLecheX86.Prove.View.oLeqvS, emp_sepConj]
    simp only [h14', h15']
    xentU
  ·
    refine ⟨⟨hso, ⟨⟨⟨hwt, ?_⟩, hD'⟩, ?_⟩, henv.rep, hnc, hncj, hus, ?_, ?_, hk.walkLen, hmore.wfit, hk.stamps,
      hk.side.rshape⟩, hdi, hsi, hdx, ⟨hslack, ?_⟩⟩
    · show wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact FreshFrom.refl _ _
    · show y.φ < 2 ^ 64
      have : y.φ ≤ ConLecheX86.Prove.F7.fuelTop := hφ
      unfold ConLecheX86.Prove.F7.fuelTop at this
      omega
    · rintro ci hf rl ⟨cv, mI, rP, isK, rules, rfl, hrl⟩
      exact hRd _ cv mI rP isK rules hf rl hrl
    · show y.lo.toNat + 64 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨?_, ?_, hea, ?_, ?_, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · show ConLecheX86.Prove.Store.storeT2.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hta
    · have hw := hka'.2.2.2.2.2.1
      rw [hk.walkLen] at hw
      exact hw
    · show WrOK (KeptW.rule y.x.kept).base (16 * (KeptW.rule y.x.kept).cap)
      have hw := hka'.2.2.2.1
      rw [hk.side.rshape.len] at hw
      have e : 16 * (KeptW.rule y.x.kept).cap = 8 * (2 * 2 ^ (KeptW.rule y.x.kept).lg) := by
        unfold DImg.cap; omega
      rw [e]; exact hw
  ·
    intro s
    simp only [rbaC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun f' =>
      Entails.sepExists_elim fun rt' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun hp => ?_
    obtain ⟨σ', hm, hlive, hrep', hgeo', hext, hf', hpk⟩ :=
      core M L (a := y) hvi0 hrep hnc hncj hus hRd hp
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right σ'
      (Entails.sepExists_right (imgNew M L y.x img' vi' gen' ws' rt') (Entails.sepExists_right f' ?_)))
    refine entails_trans ?_ (pure_intro ⟨hm, ⟨rfl, hlive⟩, hrep', hgeo', hext, hf', hpk⟩)
    simp only [RbaMem, ghost, imgNew, keptNew, KCells, ConLecheX86.Prove.F7.KnotWords,
      ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell, ConLecheX86.Prove.F5c.WalkCells,
      ConLecheX86.Prove.F5c.StackCells, KW, KView.withEnv, WholeM.wholeKView, WholeM.keptCellsW, KeptW.lbvI, wT,
      freshT, dwT, wTg,
      ConLecheX86.Prove.View.oRuleB, ConLecheX86.Prove.View.oRuleM, ConLecheX86.Prove.View.oRuleS,
      ConLecheX86.Prove.View.oLeqvB, ConLecheX86.Prove.View.oLeqvM, ConLecheX86.Prove.View.oLeqvS,
      ConLecheX86.F2.Prove.View.irTailW, emp_sepConj]
    simp only [h14', h15']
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

theorem ruleBodyAtK_meetsM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {nd : Nat} (hnd : 64 ≤ nd) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.rule_body_at k)
    (cal : ∀ st0 vi0, RbaCallees (freshT (dwT (wTg vi0)) st0))
    (hD : ∀ fe (x : KImg (KW M L)) σ, KRep (KW M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (hR : ∀ fe (x : KImg (KW M L)) σ, KRep (KW M L) fe x σ → ∀ (c : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
      (rules : List RecRuleH), fe.findV σ.store c = some (.recInfo cv mI rP isK rules) →
      ∀ rl ∈ rules, (σ.store.decodeE rl.rhs).isSome = true) :
    (ruleBodyAtK (WholeM.wholeKView M L) nd).Meets 0 (Kraken.Labels.label! "rule_body_at") :=
  ruleBodyAtK_of_nativeM M L hnd hD hR fun st0 vi0 =>
    ConLecheX86.F2.Prove.Kept.RBA.rule_body_at_meets_f2 hk (cal st0 vi0)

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

theorem ruleBodyAtK_meets_viewM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {nd : Nat} (hnd : 64 ≤ nd) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.rule_body_at k)
    (cal : ∀ st0 vi0, RbaCallees (freshT (dwT (wTg vi0)) st0)) :
    (ruleBodyAtK (WholeM.wholeKView M L) nd).Meets 0 (Kraken.Labels.label! "rule_body_at") :=
  ruleBodyAtK_meetsM M L hnd hk cal (hD_of_krepM M L) (hR_of_krepM M L)

end ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57M

end L57MSec

/-! ## Part 3 (this file): the seven callees at the map -/

section Tail

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.Bridge (freshT dwT wTg genPartG wTg_keep dwT_keep mkVC_dw mkVC_fresh dw_internE)
open ConLecheX86.F2.Prove.F7 (cacheWords2)
open ConLecheX86.F2.Compose.Supply.KnotC3Lvl (lvlSubstC_fdw ilpC_dw_c3 lvlSubstK_whole
  instLPK_whole)

namespace ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat

variable [XHost]

open ConLecheX86.Compose (HostOf)

abbrev RO : Program := ConLecheX86.Text.Version14.rodata

/-- **`iota_rec`'s seven rank-free callees at every map and views, at the need 65536**, with no hypothesis. -/
theorem iotaFlat_c3 [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views) :
    ∃ nd, nd ≤ 65536 ∧
      ConLecheX86.F2.Compose.Knot.PlugIR.IotaFlat (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd := by
  obtain ⟨_, p_ct⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_const_ty_at
  obtain ⟨_, p_ef⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, p_cg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctty_get
  obtain ⟨_, p_vg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctval_get
  obtain ⟨_, p_cp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctty_put
  obtain ⟨_, p_vp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctval_put
  obtain ⟨_, p_kf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, p_rw⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  obtain ⟨_, p_ilp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_lparams
  obtain ⟨_, p_ap⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_la⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_so⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, p_co⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  obtain ⟨_, p_fv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, p_le⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_pr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ll⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  obtain ⟨_, p_wr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, p_gv⟩ := HostOf.placed (ro := RO) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  obtain ⟨_, p_su⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst
  obtain ⟨_, p_ls⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, p_lm⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, p_li⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  obtain ⟨_, p_im⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, p_bv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, p_is⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_spine
  obtain ⟨_, p_rba⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_rule_body_at
  obtain ⟨_, p_rg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_rule_get
  obtain ⟨_, p_rp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_rule_put
  obtain ⟨_, p_lp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_gf
  have m_app := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_ap
  have m_swk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 p_ap
  have m_new := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 p_ap
  have m_lam := ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets p_la
  have m_pi := ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets p_pi
  have m_sort := ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 p_so hgf0
  have m_const := ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 p_co hgf0
  have m_fvar := ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 p_fv hgf0
  have m_let := ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 p_le
  have m_proj := ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 p_pr
  have m_llist := ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_f2 p_ll
    (ConLecheX86.Hand.Prove.Store.GenVarLs.st_gen_var_ls_meets p_gv)
  have m_wrap := ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn p_wr
  have m_ls := ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets p_ls hgf0
  have m_lm := ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets p_lm hgf0
  have m_li := ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets p_li hgf0
  have hrbc : ∀ st0 vi0, ConLecheX86.F2.Prove.Kept.RBA.RbaCallees (freshT (dwT (wTg vi0)) st0) := fun st0 vi0 =>
    { get := ConLecheX86.F2.Prove.Kept.RuleGet.rule_get_meets_f2 p_rg
      put := ConLecheX86.F2.Prove.Kept.rule_put_meets_f2 p_rp
      find := ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets p_ef
      ilp := ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_meets (dm := 0) p_ilp
        (ConLecheX86.F2.Compose.Supply.KnotC3Lvl.Rba.f5cCallees_fdw_of (genPartG vi0) (wTg_keep vi0) st0 m_app m_swk m_new m_lam m_pi m_sort m_const m_fvar m_let
          m_proj m_llist m_wrap (lvlSubstC_fdw (genPartG vi0) st0 p_su m_ls m_lm m_li)
          (fun {_} G {_} h {_} hs => ConLecheX86.F2.Compose.Bridge.B11.mkLListVC_of_native G h hs)
          (by unfold ConLecheX86.Prove.F7.cStackSlack; omega)) }
  have hrange : (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      65536).Meets 0 (Kraken.Labels.label! "inst_rev_range_m") :=
    ConLecheX86.F2.Compose.Supply.KnotC3Wc.RangeMap.instRevRangeK_of_rangeCM M V.WL
      (fun st0 i0 g dd => ConLecheX86.F2.Compose.Supply.StepWalk.rangeM_wk p_im p_ap p_la p_pi p_bv p_le p_pr p_wr
        i0 st0 g dd)
      65536 (by decide) ConLecheX86.F2.Compose.Supply.StepWalk.dm0_slack
  have hi1 : (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 32).Meets 0
      (Kraken.Labels.label! "inst1_m") :=
    ConLecheX86.F2.Compose.Supply.KnotC3Wc.Inst1Map.inst1K_of_native_plainM hM V.WL
      (ConLecheX86.F2.Compose.Supply.KnotC3Wc.Inst1Map.declWords_wholeM M V.WL) (nd := 32) (by decide)
      ConLecheX86.F2.Compose.Supply.StepWalk.dm0_slack
      (fun st0 vi0 g dd => ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk p_im p_ap p_la p_pi p_bv p_le p_pr p_wr
        vi0 st0 g dd)
  refine ⟨65536, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact ConLecheX86.F2.Prove.F5c.Lift.CtyM.LX.ctyKX_plain_dwM M V.WL (fun i0 =>
      ConLecheX86.F2.Prove.F5c.CtAt.const_ty_at_meets p_ct
        ⟨ConLecheX86.F2.Prove.Kept.kr_ctty_get_meets_f2 p_cg, ConLecheX86.F2.Prove.Kept.kr_ctval_get_meets_f2 p_vg,
          ConLecheX86.Hand.Lx.EnvFindP.env_find_meets_p p_ef,
          ConLecheX86.F2.Compose.Supply.ILPXNativeC3.ilpx_native_c3 i0,
          ConLecheX86.F2.Prove.Kept.CtPut.kr_ctty_put_meets_f2 p_cp p_kf p_rw,
          ConLecheX86.F2.Prove.Kept.CtPut.kr_ctval_put_meets_f2 p_vp p_kf p_rw⟩
        (fun R hwf h => ConLecheX86.Hand.Lx.LxOK.res R hwf h))
  ·
    exact instLPK_whole M V.WL (by decide)
  ·
    exact hrange
  ·
    exact ConLecheX86.F2.Prove.F7.IotaB.ISpine.inst_spine_meets_closed
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) p_is (ndr := 65536) (nd1 := 32) (by decide)
      (by decide) hrange hi1
  ·
    exact lvlSubstK_whole M V.WL (by decide)
  ·
    exact L57M.ruleBodyAtK_meets_viewM M V.WL (by decide) p_rba hrbc
  ·
    exact ConLecheX86.F2.Compose.Bridge.L56M.mkLParamRKM_of_mkLParamC M V.WL
      (ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets_full p_lp p_gf) 65536

/-- The theorem's type at every map (the task's statement, checked by the elaborator). -/
theorem iotaFlat_c3_all [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∃ nd, nd ≤ 65536 ∧
        ConLecheX86.F2.Compose.Knot.PlugIR.IotaFlat (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd :=
  fun M _ hM V => iotaFlat_c3 M hM V

end ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat

end Tail
