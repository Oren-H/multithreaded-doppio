import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.Compose.Bridge.OvlKeep
import ConLecheX86.F2.Prove.F11.G2.OvlPushKeep
import ConLecheX86.Prove.F11.Nest.EnvKeep
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf

namespace ConLecheX86.F2.Compose.Bridge

section Bridges

variable [XHost]

theorem ovlPushICK_of_ovlPushC (L2 : Lim2) (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (hW : OvlLaws L2 W) (CR : ConLecheX86.Prove.Env.EnvImg → BitVec 64 → CInfoH → Prop)
    (hCR : ∀ e r c, CR e r c →
      ∃ o, r = e.rb + BitVec.ofNat 64 (8 * o) ∧ ConLecheX86.Prove.Env.CRecOK e.rws e.rt o c)
    (KP : ConLecheX86.Prove.Env.EnvImg → ConLecheX86.Prove.Env.EnvImg → Prop)
    (hKP : ∀ e e' : ConLecheX86.Prove.Env.EnvImg, ConLecheX86.Prove.Env.EnvGeom e e' → e'.ews = e.ews →
      e'.et = e.et → e'.rws = e.rws → e'.rt = e.rt → KP e e') (nd : Nat)
    (h : F2.Prove.Env.ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (ConLecheX86.F2.Prove.F11.G2.ovlPushICK ⟨ConLecheX86.F2.Prove.F7.KView.withEnv W, K, I, hI, hN⟩ CR KP nd).Meets 0 (Kraken.Labels.label! "ovl_push") := by
  obtain ⟨KK⟩ := hW.kept
  have hbg : ∀ s : RState, I.bumpGen s = { s with lgen := s.lgen + 1 } := fun _ => by rw [hI]; rfl
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hrdi, hname, hpush⟩, hrep, hφ, hslack, hneed, hroom⟩, hcr⟩ := hargs
  obtain ⟨o, hro, hcrec⟩ := hCR _ _ _ hcr
  obtain ⟨hka, hra, -, hsa⟩ := hacc
  obtain ⟨hsok, htok, ⟨henv, hnames, htypes, htctors, hlives, htbodies, hdecs, hflags, hwkN, hdec, hdw, hfx,
      hov⟩,
    hhok, hkok⟩ := hrep
  obtain ⟨hsacc, htacc, heacc, hhacc, hkacc⟩ := hka
  refine ⟨⟨y.σ.store, y.fe, y.x.img, y.x.env, y.a.c, o, y.φ, (KK.li y.x.kept).gen, (KK.hi y.x.kept).room, (KK.hi y.x.kept).num, KK.lenW y.x.kept⟩,
    W.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.Prove.Kept.XCells y.S (KK.xi y.x.kept) ∗ ConLecheX86.Prove.Kept.PairCells y.S (KK.pi y.x.kept) ∗ homeRest y.S (KK.hi y.x.kept) ∗
        ConLecheX86.Prove.Kept.LCells y.S (KK.li y.x.kept) ∗ ConLecheX86.Prove.Store.T1MCells y.S (KK.t1m y.x.kept) ∗
        ConLecheX86.Prove.Store.T2MCells y.S (KK.t2m y.x.kept) ∗ KK.lenRest y.S y.B y.x.kept) ∗ LimitCell y.S y.lim ∗
      TowerCell y.S false ∗ IbRoom y.S y.rb y.rt y.rl ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he⟩
  ·
    dsimp only [F2.Prove.Env.ovlPushC, ConLecheX86.F2.Prove.F11.G2.ovlPushICK, ConLecheX86.F2.Prove.F11.ibEC, ConLecheX86.F2.Prove.F11.ibC]
    show ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        emp ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img ∗
        ConLecheX86.Prove.Env.EnvCells t.noMem.regs.r14.toBitVec y.x.env ∗
        ConLecheX86.Prove.Env.FuelCell t.noMem.regs.r14.toBitVec y.φ ∗
        ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (KK.li y.x.kept).gen) ∗
        ((t.noMem.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 (KK.hi y.x.kept).room) ∗
        ((t.noMem.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 (KK.hi y.x.kept).num) ∗
        ((t.noMem.regs.r14.toBitVec + 3888#64) ↦₃₂ KK.lenW y.x.kept)) ∗ _
    rw [h14, h15]
    simp only [ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.F2.Prove.F7.KView.withEnv, ConLecheX86.Prove.Env.FuelCell, FuelCell, KK.cells, KK.lenCells,
      ConLecheX86.Prove.Kept.LGCells, homeCells_eq, emp_sepConj, SepProp.sepConj_assoc]
    xentU2
  ·
    refine ⟨hsok, henv, hcrec, hname, ?_, ?_⟩
    · show t.noMem.regs.rdi.toBitVec = y.x.env.rb + BitVec.ofNat 64 (8 * o)
      rw [hrdi, hro]
    · show y.φ < 2 ^ 64
      have : y.φ ≤ fuelTop := hφ
      unfold fuelTop at this; lia
  ·
    refine ⟨?_, heacc⟩
    show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
    rw [h14, h15]; exact hsacc
  ·
    intro s
    dsimp only [F2.Prove.Env.ovlPushC, ConLecheX86.F2.Prove.F11.G2.ovlPushICK, ConLecheX86.F2.Prove.F11.ibEC, ConLecheX86.F2.Prove.F11.ibC]
    rw [sepExists_sepConj]
    refine sepExists_elim fun e' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun f' => ?_
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun ⟨henv', hgeo, hf', hews, het, hoff, hrws, hrt, hgen, hnum⟩ => ?_
    have hfresh : y.fe.base.findH y.σ.store y.a.c.cv.name = none :=
      ovl_findH_none_of_mem henv' (List.mem_cons.mpr (Or.inl rfl))
    have hL := ovl_lookupOK_push ⟨hnames, htypes, htctors, hlives, htbodies, hdecs⟩ henv hfresh hpush
    have hg28 := ConLecheX86.Prove.Kept.LocRel.gen_lt_limit_of_mod (KK.lrel hkok) hgen
    have hcnt : y.fe.ovl.length < 1048576 := by
      have h1 : e'.n ≤ 1048576 := henv'.n_le
      have h2 : (y.a.c :: y.fe.ovl).length = e'.n := henv'.ovl_len
      rw [List.length_cons] at h2
      lia
    have hn31 : (KK.hi y.x.kept).num < ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT := by
      have h1 := (KK.hbound hkok).1
      have h2 := (KK.hbound hkok).2
      simp only [ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT, ConLecheX86.Prove.Kept.C_OVL] at h1 h2 ⊢
      have h3 : (KK.hi y.x.kept).num % 2 ^ 32 < 2 ^ 31 := hnum
      lia
    obtain ⟨k', hkok', hkg, hxi, hpi, hhi, hli, ht1m, ht2m, hrest⟩ := KK.bump y.a.c hkok hg28 hn31 hcnt
    have hlen : KK.lenW k' = BitVec.ofNat 32 e'.n := (KK.lenOK hkok').trans (congrArg _ henv'.ovl_len)
    refine Entails.sepExists_right () (Entails.sepExists_right { y.σ with lgen := y.σ.lgen + 1 }
      (Entails.sepExists_right { y.x with env := e', kept := k' } (Entails.sepExists_right f'
        (Entails.sepExists_right y.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro ⟨⟨by rw [← hbg]; rfl, trivial,
      ⟨hsok, htok, ⟨henv', hL.names, hL.types, hL.tctors, hL.lives, hL.tbodies, hL.decs, hflags, hwkN,
        hdec, hdw, hfx.of_wk rfl,
        hov.push (ConLecheX86.Prove.F11.Blk.IPfx.decCI_isSome hsok.wf hpush.2.2.2 hpush.2.1 hpush.1
          hpush.2.2.1 hpush.2.2.2.2.2.2)⟩,
        hW.hOK (fe := y.fe) (fe' := y.fe.pushOvl y.a.c) rfl rfl hhok,
        hkok'⟩,
      ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, W.tGeom_refl _, rfl, hkg,
        ConLecheX86.Prove.Env.EnvGrow.of_keep hgeo het hews hoff⟩,
      ⟨hsacc, htacc, ConLecheX86.Prove.Env.EnvAcc.of_geom heacc hgeo, hhacc,
        W.keptGeom_acc hkg hkacc⟩, Store.Ext.refl _, hf',
      fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, hKP _ _ hgeo hews het hrws hrt⟩)
    rw [pure_sepConj_of_true rfl, h14, h15]
    simp only [ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.F2.Prove.F7.KView.withEnv, ConLecheX86.Prove.Env.FuelCell, FuelCell, KK.cells, KK.lenCells,
      ConLecheX86.Prove.Kept.LGCells, hxi, hpi, hhi, homeCells_rise, hli, ht1m, ht2m, hrest, hlen, ConLecheX86.Compose.Bridge.lcells_gen,
      emp_sepConj, SepProp.sepConj_assoc]
    xentU2

theorem ovlPushICK_keepL_of_ovlPushC (L2 : Lim2) (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (hW : OvlLaws L2 W) (CR : ConLecheX86.Prove.Env.EnvImg → BitVec 64 → CInfoH → Prop)
    (hCR : ∀ e r c, CR e r c →
      ∃ o, r = e.rb + BitVec.ofNat 64 (8 * o) ∧ ConLecheX86.Prove.Env.CRecOK e.rws e.rt o c)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hL : ∀ e : ConLecheX86.Prove.Env.EnvImg, L.img e = e) (nd : Nat)
    (h : F2.Prove.Env.ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (ConLecheX86.F2.Prove.F11.G2.ovlPushICK ⟨ConLecheX86.F2.Prove.F7.KView.withEnv W, K, I, hI, hN⟩ CR
      (fun e e' => Nest.EnvPfxKeep (L.img e) (L.img e')) nd).Meets 0 (Kraken.Labels.label! "ovl_push") :=
  ovlPushICK_of_ovlPushC L2 W K I hI hN hW CR hCR (fun e e' => Nest.EnvPfxKeep (L.img e) (L.img e'))
    (fun e e' hg hews het hrws hrt => by
      rw [hL e, hL e']; exact ConLecheX86.Compose.Bridge.envPfxKeep_of_geom_eq hg hews het hrws hrt) nd h

end Bridges

end ConLecheX86.F2.Compose.Bridge
