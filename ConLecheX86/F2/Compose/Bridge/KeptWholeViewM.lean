import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Compose.LinkF8.Ct
import ConLecheX86.Compose.LinkF8.CtCross
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Prove.Kept.ModelT12
import ConLecheX86.Compose.Bridge.KeptLbv
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.LitView
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.View.WholeM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.View
open ConLecheX86.Compose.LinkF8 (SideRel.congr)
open_if_ns ConLecheX86.Compose.Bridge.Kept
open_if_ns ConLecheX86.F2.Compose.Bridge.Kept

namespace ConLecheX86.F2.Compose.Bridge.KeptM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.KeptM

variable [XHost]

def keptTailWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    SepProp :=
  LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗ DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ k.lbvI.cells S ∗ ConLecheX86.F2.Prove.View.irTailW S k

omit [XHost] in
theorem keptCellsW_krelM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64)
    (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k =
      (XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗
        keptTailWM M S k) := by
  unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW keptTailWM
  ac_rfl

omit [XHost] in
/-- **A put keeps `KeptMore M`** (`keptMore_putStep`, body for body; `limbLen` carries unchanged). -/
theorem keptMore_putStepM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {fe : EnvV} {img img' : StoreImg2}
    {k : ConLecheX86.F2.Prove.View.KeptW} {σ σ' : RState} {t : XImg} {p : PairImg} {l : LImg} {m1 m2 : SideImg}
    (hk : ConLecheX86.F2.Prove.View.WholeM.KeptMore M fe k σ)
    (hs : ConLecheX86.F2.Compose.Bridge.Kept.PutStep σ σ' img img') (hl : MemoLive σ') (hll : LocLive σ')
    (hR : RBase σ'.store fe) (hwf : σ.store.WF) :
    ConLecheX86.F2.Prove.View.WholeM.KeptMore M fe { k with x := t, p := p, l := l, t1m := m1, t2m := m2 } σ' := by
  obtain ⟨⟨hst, -, -⟩, hσ⟩ := hs
  have hext : σ.store.Ext σ'.store := by rw [hst]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩
  have eLs : σ'.lsimp = σ.lsimp := by rw [hσ]
  have eTy : σ'.constTy = σ.constTy := by rw [hσ]
  have eVal : σ'.constVal = σ.constVal := by rw [hσ]
  have eRB : σ'.ruleBody = σ.ruleBody := by rw [hσ]; rfl
  have eMax : σ'.maxNatSize = σ.maxNatSize := by rw [hσ]
  exact
    { live := hl
      llive := hll
      wfit := hk.wfit
      lsBack := fun u v h => by
        rw [eLs] at h
        obtain ⟨lu, h1, h2⟩ := hk.lsBack u v h
        exact ⟨lu, ConLecheX86.Link.decodeL_ext hext h1, ConLecheX86.Link.decodeL_ext hext h2⟩
      liveT89 := fun h v hv => by
        rw [eTy, eVal] at hv
        exact ConLecheX86.Prove.F7.LiveE.ext hext (hk.liveT89 h v hv)
      liveRB := fun key v hv => by
        rw [eRB] at hv
        exact ConLecheX86.Prove.F7.LiveE.ext hext (hk.liveRB key v hv)
      maxNat := by rw [eMax]; exact hk.maxNat
      limbLen := hk.limbLen
      bools := by
        obtain ⟨nil, h0, h1, h2⟩ := hk.bools
        exact ⟨nil, hext.node? h0, hext.node? h1, hext.node? h2⟩
      lit := ⟨ConLecheX86.Prove.View.LitBasisWk.of_decl (by rw [hst]) hk.lit.1,
        ConLecheX86.Prove.View.LitResOK.of_flags (by rw [hst]) (by rw [hst]) hk.lit.2⟩
      res := hR
      lrHi := hk.lrHi
      mem := by
        have hm := hk.mem.ext hwf hext (congrArg (·.decl) hst)
        exact ⟨hm.1, ConLecheX86.F2.Prove.Kept.MemoTable.FrOK.lsUp hm.2 (fun u v hu => by rw [eLs]; exact hu)
          (by rw [hσ])⟩ }

/-- **A generation bump keeps `keptOKW M`** (`keptOKW_bump`'s first part as is; `KeptMore M` by `of_view`). -/
theorem keptOKW_bumpM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe fe' : EnvV} {img : StoreImg2}
    {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState}
    (hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (hb : fe'.base = fe.base) (hw : fe'.wk = fe.wk)
    (hlb : k.l.gen + 1 + fe'.ovl.length ≤ LM_GEN_LIMIT + C_OVL) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe' img { k with l := { k.l with gen := k.l.gen + 1 } }
      { σ with lgen := σ.lgen + 1 } := by
  obtain ⟨h1, h2⟩ := hk
  have hlt : σ.lgen + 1 < 2 ^ LM_GEN_BITS := by
    have h := hlb
    have hg : k.l.gen = σ.lgen := h1.lrel.gen
    simp only [LM_GEN_LIMIT, C_OVL] at h
    simp only [LM_GEN_BITS]
    omega
  have hm := h2.of_view hb hw
  exact
    ⟨{ krel := ConLecheX86.F2.Prove.Kept.KRel.grow h1.krel rfl rfl rfl rfl rfl rfl rfl rfl (Store.Ext.refl _)
          (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ h h' => absurd h h')
       t89 := ⟨h1.t89.ty, h1.t89.val, h1.t89.tydom, h1.t89.valdom⟩
       t11 := ⟨h1.t11.simp, h1.t11.dom, h1.t11.lnz⟩
       side := SideRel.congr h1.side rfl rfl rfl
       leqvVals := h1.leqvVals
       inst := fun key => h1.inst key
       walkLen := h1.walkLen
       stamps := h1.stamps
       lrel := LocRel.bumpImg h1.lrel rfl rfl rfl hlt
       lbound := hlb
       lbvLen := h1.lbvLen
       lbvFit := h1.lbvFit
       lbvOK := h1.lbvOK
       geom := ConLecheX86.F2.Prove.View.KeptGeomOK.of_parts h1.geom ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
         ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ },
     { live := hm.live, llive := LocLive.of_loc hm.llive rfl (Store.Ext.refl _), wfit := hm.wfit,
       lsBack := hm.lsBack, liveT89 := hm.liveT89, liveRB := hm.liveRB,
       maxNat := hm.maxNat, limbLen := hm.limbLen, bools := hm.bools, lit := hm.lit, res := hm.res,
       lrHi := hm.lrHi, mem := hm.mem.bumpLgen }⟩

/-- **The bump at an overlay push**, over the map (`keptOKW_pushBump`). -/
theorem keptOKW_pushBumpM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV} {img : StoreImg2}
    {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState} (c : CInfoH)
    (hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (hg : k.l.gen < LM_GEN_LIMIT)
    (hn : fe.ovl.length < C_OVL) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 (fe.pushOvl c) img { k with l := { k.l with gen := k.l.gen + 1 } }
      { σ with lgen := σ.lgen + 1 } :=
  keptOKW_bumpM hk rfl rfl (by
    show k.l.gen + 1 + (c :: fe.ovl).length ≤ LM_GEN_LIMIT + C_OVL
    simp only [List.length_cons]
    omega)

/-- **The bump at an `ovl_pop_to` that pops**, over the map (`keptOKW_popBump`). -/
theorem keptOKW_popBumpM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV} {img : StoreImg2}
    {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState} (v : Nat)
    (hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (hv : v < fe.ovl.length) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 (fe.popOvlTo v) img { k with l := { k.l with gen := k.l.gen + 1 } }
      { σ with lgen := σ.lgen + 1 } :=
  keptOKW_bumpM hk rfl rfl (by
    have hb := hk.1.lbound
    show k.l.gen + 1 + (fe.ovl.drop (fe.ovl.length - v)).length ≤ LM_GEN_LIMIT + C_OVL
    simp only [List.length_drop]
    omega)

/-- **The kept-table view of the whole view over the map** (`wholeKeptKRel` at `WholeM.wholeKView M L`). -/
def wholeKeptKRelM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) where
  xi k := k.x
  pi k := k.p
  li k := k.l
  t1m k := k.t1m
  t2m k := k.t2m
  rest S _ k := keptTailWM M S k
  cells S B k := keptCellsW_krelM M S B k
  krel hk := hk.1.krel
  lrel hk := hk.1.lrel
  lbound hk := hk.1.lbound
  live hk := hk.2.live
  llive hk := hk.2.llive
  acc ha := ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  rbase hk := hk.2.res
  back hk hok hs hr hL hl hll hR g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 :=
    ⟨_, ⟨ConLecheX86.F2.Compose.Bridge.Kept.keptOKW_putStep hk.1 hok hs hr hL g1 g3 g5 g7 g9 g10 g11 g12,
        keptMore_putStepM hk.2 hs hl hll hR hok.wf⟩,
      ConLecheX86.F2.Compose.Bridge.Kept.keptGeomW_put g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12,
      rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  bump c hk hg hn :=
    ⟨_, keptOKW_pushBumpM c hk hg hn, (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _,
      rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  bumpPop v hk hv :=
    ⟨_, keptOKW_popBumpM v hk hv, (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _,
      rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

end ConLecheX86.F2.Compose.Bridge.KeptM
