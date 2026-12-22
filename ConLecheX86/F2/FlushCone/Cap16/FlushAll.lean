import ConLecheX86Text.Version9
import ConLecheX86Text.F2
import ConLecheX86.F2.FlushCone.Cap16.FlushCompose
import ConLecheX86.F2.FlushCone.Prove.Cap16.RehashClaimCM
import ConLecheX86.F2.Compose.ValueFamilyFlushM
import ConLecheX86.F2.FlushCone.Cap16.PromoteWalkCM
import ConLecheX86.F2.FlushCone.Cap16.PromoLawsCM
import ConLecheX86.F2.FlushCone.Cap16.ZeroRecordJ
import ConLecheX86.F2.FlushCone.Cap16.GateFlush
import ConLecheX86.F2.FlushCone.Cap16.ZavMeet
import ConLecheX86.F2.FlushCone.Cap16.ZavMeetAt
import ConLecheX86.F2.FlushCone.Cap16.EnvLegB
import ConLecheX86.F2.FlushCone.Cap16.PartBoolsLow
import ConLecheX86.F2.FlushCone.Cap16.PartZavDecl
import ConLecheX86.F2.FlushCone.Cap16.ZeroInl
import ConLecheX86.F2.FlushCone.Cap16.ZeroCapPure
import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterTRelPost
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Prove.F9.FlushIfaceR

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.Flush (partC CellsT)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM promoteCM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.RehashLawsCM (rvCM rvCM_ok)
open ConLecheX86.F2.Prove.Cap16.ViewCM (vtCM v_tab_CM)
open ConLecheX86.F2.Prove.Cap16.PartCompose (partsCM capFlush_meets_cm)
open ConLecheX86.F2.Prove.Cap16.LawsT (scanT)

namespace ConLecheX86.F2.Prove.Cap16.FlushAll

/-- The call's map. -/
noncomputable abbrev Ma (a : CallArgs) : LMap := (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M

/-- The call's side-table limits. -/
noncomputable abbrev L2a (a : CallArgs) : Lim2 := (Ma a).lim2 a.b.size

/-- The call's F11 part: the map travels in it. -/
noncomputable abbrev F11a [XHost] (a : CallArgs) : Outer (L2a a) :=
  ConLecheX86.F2.Compose.OuterF11M.outer (Ma a)

/-- The front part, the same at every call. -/
noncomputable abbrev Fronta [XHost] (a : CallArgs) : Outer (L2a a) := ConLecheX86.F2.Compose.OuterFront.outer

/-- The call's window. -/
noncomputable abbrev Lwa (a : CallArgs) : Nat := (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw

/-- The call's whole-view laws. -/
noncomputable abbrev La [XHost] (a : CallArgs) :=
  (ConLecheX86.F2.Compose.ValueM.viewsAt (Ma a) (Lwa a) (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is a.b.size).LR

abbrev PadsAt [XHost] (DF : ∀ a : CallArgs, DeclFacts2 (L2a a)) (a : CallArgs) : Prop :=
  ∀ (s : St (L2a a)) (g : DG (theOuterCM (F11a a) (Fronta a) (Ma a) (Lwa a))),
    (theFlushCM (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a)).Tiled s g →
      (ICM (Ma a) (F11a a) (Fronta a) (Lwa a) (La a)).Inv s g →
        ConLecheX86.Model.Store.EdgeZAt s.core.store g.w.img.us g.o.2.promoTop.toNat

noncomputable abbrev RVa [XHost] (DF : ∀ a : CallArgs, DeclFacts2 (L2a a)) (hpads : ∀ [XHost] a, PadsAt DF a)
    (a : CallArgs) :=
  rvCM_ok (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a) (vtCM (Ma a) (F11a a) (Fronta a) (Lwa a))
    (v_tab_CM (Ma a) (F11a a) (Fronta a) (Lwa a) (La a))
    (ConLecheX86.F2.Prove.Cap16.hpt_CM (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a)) (hpads a)

section
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure ZeroStepCM ZeroLaws)
open ConLecheX86.F2.Prove.Cap16.PartLaws (rvC PadsCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf AfterFacts)
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat)
  {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB) (DF : DeclFacts2 L2)
  (hpads : PadsCM M F11 Front Lw L DF)

/-- `M3Pure` at this instance. -/
abbrev M3PCM (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) : Prop :=
  M3Pure (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads)
    (dataCM M F11 Front Lw L (scanT M F11 Front Lw)) (promoteCM M F11 Front Lw) S B s' g' w

/-- `theZeroLawsJ`'s `hTRel` at this instance. -/
def TRelCM : Prop :=
  ∀ (S B : BitVec 64) (d : ConLecheX86.Prove.F1.Decl.DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
    M3PCM M F11 Front Lw L DF hpads S B s' g' w →
    ConLecheX86.F2.Prove.Kept.T12Rel L2 (szOf M F11 Front Lw L S B d s' g' w).rs
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t1m
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t2m ∧
      ConLecheX86.F2.Prove.View.T89Rel (szOf M F11 Front Lw L S B d s' g' w).rs
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us ∧
      ConLecheX86.F2.Prove.View.T11Rel (szOf M F11 Front Lw L S B d s' g' w).rs
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us

/-- `theZeroLawsJ`'s `hdecl` at this instance. -/
def DeclCM : Prop :=
  ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw)) (w : M3W (ICM M F11 Front Lw L)),
    M3PCM M F11 Front Lw L DF hpads S B s' g' w →
    ∀ n : Handle, n < w.g.o.2.promoTop.toNat → w.st2.declOf n = w.s.core.store.declOf n

/-- `theZeroLawsJ`'s `hlow` at this instance. -/
def LowCM : Prop :=
  ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw)) (w : M3W (ICM M F11 Front Lw L)),
    M3PCM M F11 Front Lw L DF hpads S B s' g' w →
    w.g.w.kept.bt.toNat < w.g.o.2.promoTop.toNat ∧ w.g.w.kept.bf.toNat < w.g.o.2.promoTop.toNat ∧
      ∀ nil : Handle, w.s.core.store.node? nil = some (.ls []) → nil < w.g.o.2.promoTop.toNat

/-- `theZeroLawsJ`'s `hv` at this instance. -/
abbrev AfterCM : Prop :=
  AfterFacts M F11 Front Lw L (bvarViewCM M F11 Front Lw L) DF (RV := rvC M F11 Front Lw L DF hpads)
    (promote := promoteCM M F11 Front Lw) (scanT M F11 Front Lw)

/-- **The zero side's laws at this instance**: `theZeroLawsJ` with `hRV`, `hWst` by `rfl`, `hcapEnd` from
`TiledW.cap_end` (`M3Pure`'s third conjunct), `hStImg` from `PostPure`'s 25th conjunct (`StoreImgOK2`), as in the
record, and the map's arena of at least three units (`h3`). -/
noncomputable def zeroLawsCM (hM : M.OK Lw) (h3 : 3 ≤ M.arenaWords) (hTRel : TRelCM M F11 Front Lw L DF hpads)
    (hdecl : DeclCM M F11 Front Lw L DF hpads) (hlow : LowCM M F11 Front Lw L DF hpads)
    (hv : AfterCM M F11 Front Lw L DF hpads) :
    ZeroLaws (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads)
      (dataCM M F11 Front Lw L (scanT M F11 Front Lw)) (promoteCM M F11 Front Lw)
      (ZeroStepCM (M := M) (F11 := F11) (Front := Front) (Lw := Lw)) :=
  ConLecheX86.F2.Prove.Cap16.PartZeroCM.theZeroLawsJ M F11 Front Lw L (bvarViewCM M F11 Front Lw L) DF
    (promote := promoteCM M F11 Front Lw) (scanT M F11 Front Lw) (rvC M F11 Front Lw L DF hpads) hM h3
    (fun _ _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ _ h => h.2.2.1.cap_end)
    (fun _ _ _ _ _ h => (h.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : ConLecheX86.Prove.Store.StoreImgOK2 _ _))
    hTRel hdecl hlow hv

/-- `afterFacts_zav_at`'s `hB` at this instance: ENV at the promoted state. -/
abbrev EnvBCM : Prop :=
  ConLecheX86.F2.Prove.Cap16.PartZavEnv.EnvAtPromoted M F11 Front Lw L (bvarViewCM M F11 Front Lw L) DF
    (RV := rvC M F11 Front Lw L DF hpads) (promote := promoteCM M F11 Front Lw) (scanT M F11 Front Lw)

theorem trel_CM : TRelCM M F11 Front Lw L DF hpads :=
  ConLecheX86.F2.Prove.Cap16.ZeroAfterTRelPost.hTRel_of_post (W := bvarViewCM M F11 Front Lw L) (DF := DF)
    (RV := rvC M F11 Front Lw L DF hpads) (promote := promoteCM M F11 Front Lw) (scan := scanT M F11 Front Lw)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)

theorem decl_CM : DeclCM M F11 Front Lw L DF hpads :=
  ConLecheX86.F2.Prove.Cap16.PartZavDecl.hdecl_cm M F11 Front Lw L DF hpads (scanT M F11 Front Lw)
    (promote := promoteCM M F11 Front Lw)

theorem low_CM : LowCM M F11 Front Lw L DF hpads :=
  ConLecheX86.F2.Prove.Cap16.ZeroAfter.zavLow M F11 Front Lw L (bvarViewCM M F11 Front Lw L) DF
    (RV := rvC M F11 Front Lw L DF hpads) (promote := promoteCM M F11 Front Lw) (scanT M F11 Front Lw)

theorem after_CM
    (hF : ∀ (S B : BitVec 64) (s s' : St L2) (o : F11.O), F11.cells S B s o ⊢ F11.cells S B s' o)
    (hFront : ∀ (S B : BitVec 64) (s s' : St L2) (o : Front.O), Front.cells S B s o ⊢ Front.cells S B s' o)
    (hB : EnvBCM M F11 Front Lw L DF hpads) : AfterCM M F11 Front Lw L DF hpads :=
  ConLecheX86.F2.Prove.Cap16.ZeroAfter.afterFacts_zav_final M F11 Front Lw L (bvarViewCM M F11 Front Lw L) DF
    (RV := rvC M F11 Front Lw L DF hpads) (promote := promoteCM M F11 Front Lw) (scanT M F11 Front Lw)
    (fun _ _ _ _ => rfl) hF hFront (fun _ _ _ _ => rfl) hB

end

/-! ## The theorem -/

theorem flushC_meets_capFlush_all
    (DF : ∀ a : CallArgs, DeclFacts2 (L2a a))
    (hpads : ∀ [XHost] a, PadsAt DF a)
    (hcp : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata],
      ConLecheX86.F2.Flush.Promote.CapPromoteMeetsW ConLecheX86.F2.Prove.Cap16.Part119.PV) :
    ∀ (a : CallArgs) [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata],
      (flushCR (ConLecheX86.F2.Compose.ValueM.IMc a) (ConLecheX86.F2.Compose.ValueM.LMc DF a)).Meets 0
        (Kraken.Labels.label! "cap_flush") := by
  intro a _ _
  exact capFlush_meets_cm (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a)
    (ro := ConLecheX86.Text.Version9.rodata) (RVa DF hpads a) (scanT (Ma a) (F11a a) (Fronta a) (Lwa a))
    (ConLecheX86.F2.Prove.Cap16.LawsT.promoLaws_cmT (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a) (hpads a)
      (ConLecheX86.F2.Prove.Cap16.GateFlush.hgate_cm_closed (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a)
        (RVa DF hpads a)))
    (ConLecheX86.F2.Prove.Cap16.PartWalk.walkPartCM (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a) (hpads a)
      (scanT (Ma a) (F11a a) (Fronta a) (Lwa a)) (fun _ _ _ _ _ _ => rfl)) hcp
    (zeroLawsCM (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a) (hpads a)
      (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is.ok
      (ConLecheX86.F2.Prove.Cap16.PartZeroCM.is_words_ge3 (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is)
      (trel_CM (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a) (hpads a))
      (decl_CM (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a) (hpads a))
      (low_CM (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a) (hpads a))
      (after_CM (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a) (hpads a)
        (fun _ _ _ _ _ => Entails.refl _) (fun _ _ _ _ _ => Entails.refl _) (ConLecheX86.F2.Prove.Cap16.EnvLegB.envAtPromoted_at (Ma a) (F11a a) (Fronta a) (Lwa a) (La a) (DF a)
          (hpads a) (scanT (Ma a) (F11a a) (Fronta a) (Lwa a)))))

end ConLecheX86.F2.Prove.Cap16.FlushAll
