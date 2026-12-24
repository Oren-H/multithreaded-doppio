import ConLecheX86.Prove.F11.Blk.CrecMakeKeep
import ConLecheX86.Prove.F11.Blk.CrecMakeAny
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeWrap
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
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
import ConLecheX86.F2.Store.Store2
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open Std Std.ExtHashMap
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvGeom CRecOK AgreeBelow)
open ConLecheX86.Prove.F11.Nest (EnvPfxKeep)

open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

section Keep

variable [XHost]

def cm0K (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (Dsc : Blk → RO → WR → List (BitVec 64) → CInfoH → Prop)
    (nd : Nat) : Contract (IArgs (envTier W K I hI hN) CmA) :=
  { ibXC (envTier W K I hI hN) (ConLecheX86.Prove.F11.Blk.cmSig Dsc nd) (fun _ _ => pure ())
      (fun a _ s x' => ConLecheX86.Prove.F11.Blk.CR0 x'.env s.regs.rax.toBitVec a.a.c ∧ EnvPfxKeep a.x.env x'.env) with
    args := fun a t => (ibXC (envTier W K I hI hN) (ConLecheX86.Prove.F11.Blk.cmSig Dsc nd) (fun _ _ => pure ())
      (fun a _ s x' => ConLecheX86.Prove.F11.Blk.CR0 x'.env s.regs.rax.toBitVec a.a.c ∧
        EnvPfxKeep a.x.env x'.env)).args a t ∧
        ConLecheX86.Prove.F11.Blk.Area0Facts a.x.env a.a.b }

theorem cm0K_of_AC (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (Dsc : Blk → RO → WR → List (BitVec 64) → CInfoH → Prop)
    (nd : Nat)
    (hD : ∀ (st : Store) (b : Blk) (R : RO) (W' : WR) (dw : List (BitVec 64)) (c : CInfoH), st.WF2 →
      CInfoLive st c → Dsc b R W' dw c → DescAtG b R W' dw c)
    {d : Nat} {entry : Int64} (h : (crecMakeAC false).Meets d entry) :
    (cm0K W K I hI hN Dsc nd).Meets d entry := by
  refine meets_refine_res h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdsc, hlive⟩, hrep, hφ, hlo, hneed, hroom⟩, hlen, htop⟩ := hargs
  obtain ⟨hkacc, hracc, ⟨hrd, hbacc, hro, hwr⟩, hstk⟩ := hacc
  have hok : StoreImgOK2 y.σ.store y.x.img := hrep.1
  have henv : EnvOKW y.fe y.σ.store y.x.img y.x.env := hrep.2.2.1
  refine ⟨⟨y.S, y.x.env, y.a.D, y.a.dw, y.a.c, none, y.a.b, y.a.R, y.a.W,
    fireOf y.a.b y.a.R y.a.W y.a.dw y.a.c⟩,
    (StoreCells2 y.B y.S y.x.img ∗ (envTier W K I hI hN).V.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (envTier W K I hI hN).V.keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ false ∗
      IbRoom y.S y.rb y.rt y.rl ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat),
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (StoreCells2 y.B y.S y.x.img ∗ (envTier W K I hI hN).V.T.cells y.S y.x.tv ∗ EnvCells y.S y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ (envTier W K I hI hN).V.keptCells y.S y.B y.x.kept) ∗
        KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        ((y.a.D ↦₆₄* y.a.dw) ∗ y.a.b.cells ∗ ROCells y.a.R ∗ WRCells y.a.W) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (EnvCells y.S y.x.env ∗ ((y.a.D ↦₆₄* y.a.dw) ∗ y.a.b.cells ∗ ROCells y.a.R ∗ WRCells y.a.W)) ∗
        ((StoreCells2 y.B y.S y.x.img ∗ (envTier W K I hI hN).V.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          (envTier W K I hI hN).V.keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ false ∗
          IbRoom y.S y.rb y.rt y.rl ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))
    exact Entails.of_eq (by ac_rfl)
  ·
    exact ⟨h14, hdi, hsi, ⟨⟨hD _ _ _ _ _ _ hok.wf2 hlive hdsc, rfl⟩, fireE_of_descG (hD _ _ _ _ _ _ hok.wf2 hlive hdsc)⟩,
      ⟨henv.rep.rt_le, hlen, henv.rep.rb_geom.2⟩, htop⟩
  ·
    exact ⟨hkacc.1.1, hkacc.2.2.1, hrd, hbacc, hro, hwr⟩
  ·
    intro s hres
    show (∃∗ ws' : List (BitVec 64), ∃∗ sz : Nat,
        ⌜CrecMadeWL y.x.env.rws ws' y.x.env.rt sz y.a.c none (fireOf y.a.b y.a.R y.a.W y.a.dw y.a.c)⌝ ∗
        (EnvCells y.S { y.x.env with rws := ws', rt := y.x.env.rt + sz } ∗
          ((y.a.D ↦₆₄* y.a.dw) ∗ y.a.b.cells ∗ ROCells y.a.R ∗ WRCells y.a.W))) ∗ _ ⊢ _
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun ws' => ?_
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun sz => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun hmade => ?_
    obtain ⟨hl, hsz, hag, -, -, hcrec, -⟩ := hmade
    have hrep' : KRep (envTier W K I hI hN).V y.fe { y.x with env := { y.x.env with rws := ws', rt := y.x.env.rt + sz } }
        y.σ :=
      ⟨hrep.1, hrep.2.1, { henv with rep := envRep_recGrow henv.rep hl hsz hag }, hrep.2.2.2.1, hrep.2.2.2.2⟩
    have hgeom : IGeom (envTier W K I hI hN) y.x { y.x with env := { y.x.env with rws := ws', rt := y.x.env.rt + sz } } :=
      ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, (envTier W K I hI hN).V.tGeom_refl _, rfl,
        (envTier W K I hI hN).V.keptGeom_refl _,
        ConLecheX86.Prove.Env.EnvGrow.of_keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by first | exact hl | exact hl.symm⟩
          rfl rfl rfl⟩
    have hacc' : KAcc (envTier W K I hI hN).V y.S y.B
        { y.x with env := { y.x.env with rws := ws', rt := y.x.env.rt + sz } } :=
      ⟨hkacc.1, hkacc.2.1, envAcc_recGrow hkacc.2.2.1 hl, hkacc.2.2.2.1, hkacc.2.2.2.2⟩
    have hcr : ConLecheX86.Prove.F11.Blk.CR0 { y.x.env with rws := ws', rt := y.x.env.rt + sz }
        s.regs.rax.toBitVec y.a.c :=
      ⟨y.x.env.rt, hres.1, hcrec⟩
    have hkeep : EnvPfxKeep y.x.env { y.x.env with rws := ws', rt := y.x.env.rt + sz } :=
      ConLecheX86.Prove.F11.Blk.envPfxKeep_recGrow hag
    refine Entails.sepExists_right () (Entails.sepExists_right y.σ (Entails.sepExists_right
      { y.x with env := { y.x.env with rws := ws', rt := y.x.env.rt + sz } } (Entails.sepExists_right y.φ
        (Entails.sepExists_right y.rt ?_))))
    refine Entails.pure_right ⟨⟨rfl, trivial, hrep', hgeom, hacc', Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _,
      hroom⟩, hcr, hkeep⟩ ?_
    show _ ⊢ (StoreCells2 y.B y.S y.x.img ∗ (envTier W K I hI hN).V.T.cells y.S y.x.tv ∗
        EnvCells y.S { y.x.env with rws := ws', rt := y.x.env.rt + sz } ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ (envTier W K I hI hN).V.keptCells y.S y.B y.x.kept) ∗
        KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        ((y.a.D ↦₆₄* y.a.dw) ∗ y.a.b.cells ∗ ROCells y.a.R ∗ WRCells y.a.W) ∗
        ⌜y.rt = y.rt⌝ ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)
    rw [pure_sepConj_of_true rfl]
    exact Entails.of_eq (by ac_rfl)

theorem crecMakeECK_of_cm0K (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (envTier W K I hI hN).V) (hL : ∀ e : EnvImg, L.img e = e)
    (CR : EnvImg → BitVec 64 → CInfoH → Prop) (hCR : ∀ e r c, ConLecheX86.Prove.F11.Blk.CR0 e r c → CR e r c)
    (nd : Nat)
    {d : Nat} {entry : Int64} (h : (cm0K W K I hI hN DescAt nd).Meets d entry) :
    (ConLecheX86.F2.Prove.F11.G2.crecMakeECK (envTier W K I hI hN) L CR nd).Meets d entry := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hrdi, hrsi, hdesc, hlive, htop⟩, hrest⟩, -⟩ := hargs
  have henv : EnvOKW y.fe y.σ.store y.x.img y.x.env := hrest.1.2.2.1
  refine ⟨y, emp, ?_, ⟨⟨h14, h15, ⟨hrdi, hrsi, hdesc, hlive⟩, hrest⟩, henv.rep.rws_len, htop⟩, hacc, ?_,
    fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact Entails.refl _
  · intro s
    rw [sepConj_emp]
    refine Entails.sepExists_elim fun v => Entails.sepExists_right v ?_
    refine Entails.sepExists_elim fun σ' => Entails.sepExists_right σ' ?_
    refine Entails.sepExists_elim fun x' => Entails.sepExists_right x' ?_
    refine Entails.sepExists_elim fun φ' => Entails.sepExists_right φ' ?_
    refine Entails.sepExists_elim fun rt' => Entails.sepExists_right rt' ?_
    refine Entails.pure_left fun hp => Entails.pure_right ⟨hp.1, hCR _ _ _ hp.2.1, ?_⟩ (Entails.refl _)
    have h1 : L.img y.x.env = y.x.env := hL _
    have h2 : L.img x'.env = x'.env := hL _
    rw [h1, h2]; exact hp.2.2

theorem ib_crec_make_meetsK (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (envTier W K I hI hN).V) (hL : ∀ e : EnvImg, L.img e = e)
    (CR : EnvImg → BitVec 64 → CInfoH → Prop) (hCR : ∀ e r c, ConLecheX86.Prove.F11.Blk.CR0 e r c → CR e r c)
    (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k) :
    (ConLecheX86.F2.Prove.F11.G2.crecMakeECK (envTier W K I hI hN) L CR nd).Meets 0
      (Kraken.Labels.label! "ib_crec_make") :=
  crecMakeECK_of_cm0K W K I hI hN L hL CR hCR nd
    (cm0K_of_AC W K I hI hN DescAt nd (fun _ _ _ _ _ _ hwf hl hd => DescAt.toG hwf hl hd)
      (CrecAny.ib_crec_make_meetsA hk false))

end Keep

end ConLecheX86.F2.Prove.F11.Blk
