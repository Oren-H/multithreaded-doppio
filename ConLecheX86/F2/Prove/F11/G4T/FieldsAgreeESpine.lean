import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeERun
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1SlotVar
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtE
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeLoop
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeNodesE
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeRun
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgreeERun

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree

variable (T : TierI) [XHost]

set_option maxHeartbeats 4000000 in
theorem spine_regionE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.faCode k) (nd nn : Nat) (hnn : 64 + nn ≤ nd)
    (hna : (nodesAgreeEC T nn).Meets 0 (Kraken.Labels.label! "ib_class_nodes_agree")) :
    SpineRegionE T nd := by
  intro a R ra t vs g f cur
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, h14, h15, hdf, hkept⟩, hrbp, hr13, hrcx, hsok, hfix, henv⟩ := hpre
  have hsok' := hsok
  obtain ⟨hdone, -, -, -, hext, -, hext_pk, hrt, -, -⟩ := id hsok.fok
  obtain ⟨hok, hi, hkind, hfv, hfty, hstrip, hms, hrep1, hgeo1, hacc1, hφ1, hφ1_pk, hrt1, hrt1e, hroom1, htyl, htysl,
    hleafl, hleaf32, htmok, hrdtm, hfn, hcurl, hcurle⟩ := hsok'
  have hneed := hfix.need
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 56) (by omega)
  rw [hts] at hsr hsw
  have hwf : g.σ.store.WF := hrep1.1.wf2.toWF
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hcurl
  obtain ⟨htag, hfl, hc1, hc2, hc32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep1.1 hv
  have hcx' : s.regs.rcx.toBitVec.toNat < f.x1.img.us.length := by omega
  have hcx2 : s.regs.rcx.toBitVec.toNat + 2 < f.x1.img.us.length := by omega
  have hrdB : RdOK s.regs.r15.toBitVec (4 * f.x1.img.us.length) := by
    rw [h15, hfix.B]; exact RdOK.of_wr hacc1.1.2.1
  have hrdm : RdOK s.regs.rbp.toBitVec 4 := by
    have := hrdtm.sub 0 4 (by omega)
    rwa [show cxMS a.a.cw + BitVec.ofNat 64 (64 * f.t) + BitVec.ofNat 64 0 = s.regs.rbp.toBitVec by
      rw [hrbp]; simp] at this
  clear hrdtm
  simp only [Frame, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hfix.B, ← h15, ← hrbp]
  xrun hk
  case h.hf.h =>
    rename_i hb
    rw [hrcx] at hb
    have h5 : Store.tagOf (.e v) = 5 := by
      rw [← htag]
      have := congrArg BitVec.toNat hb
      rw [ConLecheX86.F2.Prove.F5.Spine.tag_byte] at this
      exact this
    obtain ⟨f', a', rfl⟩ := (ConLecheX86.Prove.F5.Spine.tag_app_iff v).mp h5
    have hw1 : f.x1.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f' := hfl.1
    obtain ⟨hf, ha, hlf, -⟩ := ConLecheX86.Prove.F5.Spine.app_kids hwf hv
    have hsok2 : SOk T a g f f' :=
      { hsok with
        fn := hfn.trans (ConLecheX86.Prove.F5.Spine.appFnS_app hv hf)
        curl := hlf
        cur_le := Nat.le_of_lt (Nat.lt_of_lt_of_le hf hcurle) }
    xcut (.spine vs g f f')
    · refine ⟨⟨htsp, hrbx, hr12, h14, h15, hdf, hkept⟩, hrbp, hr13, ?_, hsok2, hfix, henv⟩
      show (BitVec.setWidth 64 (f.x1.img.us.getD (s.regs.rcx.toBitVec.toNat + 1) 0#32)).toNat = f'
      rw [hrcx, hw1]
      exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    · simp only [Frame, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← hfix.B, ← h15, ← hrbp]
      exact hm
    · show (a.a.fvs.length - g.i - 1) * 2 ^ 34 + 2 ^ 32 + f' <
        (a.a.fvs.length - g.i - 1) * 2 ^ 34 + 2 ^ 32 + cur
      omega
  case ht =>
    xend
    exact faE_out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
      (sat_end_any hm (by xent))
  rename_i hb5 hb4
  rw [hrcx] at hb4
  have h4 : Store.tagOf (.e v) = 4 := by
    rw [← htag]
    have := congrArg BitVec.toNat hb4
    rw [ConLecheX86.F2.Prove.F5.Spine.tag_byte] at this
    exact this
  obtain ⟨nm, us, rfl⟩ := (tag_const_iff v).mp h4
  have hw1 : u64At f.x1.img.us (cur + 2) = pack nm us := hfl
  have html : f.tm.length = 8 := htmok.len
  generalize htmq : f.tm = tm at htmok html ⊢
  xrun hk
  ·
    xend
    exact faE_out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
      (sat_end_any hm (by xent))
  rename_i heq
  have hnm : nm < cur := (hwf.kids_lt (ConLecheX86.Prove.F5.Spine.node_of_viewE hv) nm (by simp [Node.kids]))
  have hname : nm = f.M.ind := by
    have hus : us < cur := (hwf.kids_lt (ConLecheX86.Prove.F5.Spine.node_of_viewE hv) us (by simp [Node.kids]))
    have hnm32 : nm < 2 ^ 32 := by simp only [Handle] at *; omega
    have hus32 : us < 2 ^ 32 := by simp only [Handle] at *; omega
    have h1 := congrArg BitVec.toNat heq
    rw [hrcx, lo_unitU hw1 hnm32 hus32] at h1
    have h2 := htmok.ind
    simp only [TmInd, lo32, BitVec.toNat_setWidth, BitVec.ushiftRight_zero] at h1 h2
    simp only [Handle] at *
    omega
  have hna5 : ∀ f a, NodeE.const nm us ≠ .app f a := fun _ _ h => by cases h
  have hhd : Red.appFnS g.σ.store f.leaf = some cur :=
    hfn.trans (ConLecheX86.Prove.F5.Spine.appFnS_other hv hna5)
  have hleaf : @classLeafAt RState T.I f.M f.leaf g.σ = .ok (true, g.σ) :=
    classLeafAt_true T hwf hleaf32 hhd hv hname
  have hik : g.i < a.a.kinds.length := by rw [hfix.ok.nkinds]; exact hi
  have hkind' : a.a.kinds[g.i] = .recursive f.t f.n := by
    rw [List.getElem?_eq_getElem hik] at hkind; exact Option.some.inj hkind
  have hkok := hfix.ok.kinds _ (List.mem_of_getElem? hkind)
  have hn32 : f.n < 2 ^ 32 := by simpa using hkok.2
  have hlive' : CxLive g.σ.store a.a := CxLive.ext hext hfix.live
  have hTm : TmLive g.σ.store f.M := hlive'.2.2.2.2 f.M (List.mem_of_getElem? hms)
  have htysl32 : ∀ h ∈ f.tys, h < 2 ^ 32 := fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 (htysl h hh)
  have hmap : (G0.cells32 f.tys).map BitVec.toNat = f.tys := by
    simp only [G0.cells32, List.map_map]
    conv => rhs; rw [← List.map_id f.tys]
    apply List.map_congr_left
    intro h hh
    simp only [Function.comp, BitVec.toNat_ofNat, id]
    exact Nat.mod_eq_of_lt (htysl32 h hh)
  have hcl : (G0.cells32 f.tys).length = f.tys.length := by simp [G0.cells32]
  have hrt1' : f.rt1.toNat ≤ a.rl.toNat := hroom1.le2
  have hr8le : 4 * f.tys.length ≤ round8 (4 * f.tys.length) := by unfold round8; omega
  have hrt1g : a.rt.toNat ≤ f.rt1.toNat := Nat.le_trans hrt (by rw [hrt1]; exact Nat.le_add_right _ _)
  have hrdL : RdOK g.rt (4 * (G0.cells32 f.tys).length) := by
    rw [hcl]
    refine RdOK.within_wr hfix.racc.2.2.2 ?_
    have h3 := a.rt.isLt
    have h4 := g.rt.isLt
    have h5 := hrt
    rw [BitVec.toNat_sub]
    omega
  have hHs : pointsToWords32RO g.rt (G0.cells32 f.tys) ⊢ HsRO g.rt f.tys :=
    Entails.sepExists_right (G0.cells32 f.tys) (SepProp.pure_intro ⟨hmap, hrdL⟩)
  have hout : ∀ (x : Na) (v : Unit) (s : MachineData) (rt rt' : BitVec 64),
      SepProp.NoRO ((naSig nn).out x v s rt rt') := fun _ _ _ _ _ => SepProp.NoRO.memRegion _ _
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hfix.area.below (n := 64) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  faE_lend hout hna with (⟨a.S, a.B, a.fe, f.x1, g.σ, f.φ1, a.lo, a.lim, a.rb, f.rt1, a.rl,
      ⟨a.a, s.regs.rbp.toBitVec, f.M, tm, g.rt, f.tys, f.leaf, g.i⟩⟩ : IArgs T Na)
    (IbList g.rt (G0.cells32 f.tys)) (pointsToWords32RO g.rt (G0.cells32 f.tys))
    (a.a.cells ∗ TmajROw s.regs.rbp.toBitVec f.M tm) (frame := F1)
  case htgt => xtgt
  case hl => exact lends_words32 _ _
  case hx =>
    show _ ⊢ a.a.cells ∗ TmajROw s.regs.rbp.toBitVec f.M tm ∗ HsRO g.rt f.tys
    refine entails_trans (sepConj_mono_left hHs) ?_
    xent
  case hdup => exact Lend.dup ((ro_cells a.a).sepConj (ro_TmajROw _ _ _ _))
  case hmem =>
    delta IAt
    dsimp only
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [← hfix.B, ← h15]
    xent
  case h14 => rw [h14]; exact hfix.S
  case h15 => rw [h15]; exact hfix.B
  case hregs =>
    refine ⟨hrbx, rfl, rfl, hr13.trans htyl.symm, ?_, hr12, hfix.ok, hlive', hi, by rw [htyl]; exact hn32,
      hleaf32, hleafl, htysl, hTm⟩
    show (BitVec.ofNat 64 f.leaf).toNat = f.leaf
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hleaf32 (by decide))
  case hrep => exact hrep1
  case htop => exact Nat.le_trans hφ1 hfix.top
  case hlo => exact hfix.slack
  case hneed => show a.lo.toNat + nn + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom1
  case hacc => exact hacc1
  case hracc => exact hfix.racc.mono hrt1g hroom1.le2
  case hxacc => trivial
  case hxargs => trivial
  case harea => exact harea8
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; have := hfix.al; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (sat_end_any hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s2 v σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hx2
    delta IAt
    dsimp only at hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hx2 ⊢
    xrun hk
    xcut (.loop vs ⟨g.i + 1, σ2, x2, φ2, rt2⟩)
    · refine ⟨⟨htsp, hrbx, ?_, h14, h15, by first | rfl | exact hdf, hkept⟩,
        ⟨ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.FDone.rec hik hkind' hdone hfv hfty hstrip hms hleaf hM2, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2, hka2,
          ConLecheX86.Model.Store.Ext.trans hext hext2, Nat.le_trans hφ2 hφ1,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hφ1_pk hext2_pk,
          Nat.le_trans hrt1g hrt2, hroom2,
          (show g.i + 1 ≤ a.a.fvs.length by omega)⟩, hfix, hx2.trans henv⟩
      show (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1
      rw [BitVec.toNat_add, hr12, BitVec.toNat_ofNat]
      have := hfix.ok.nf
      have := (cxNF a.a.cw).isLt
      omega
    · simp only [naSig] at hm
      have hm1 := sat_drop ((s.regs.rbp.toBitVec ↦₆₄ᵣ* tm) ∗ TmajROw s.regs.rbp.toBitVec f.M tm) hm (by xent)
      have hw := words32_region g.rt (G0.cells32 f.tys) (by rw [hcl]; omega)
      rw [hcl] at hw
      have hm2 := sat_repl hm1 (by xent) hw
      have hm3 := sat_repl hm2 (by xent) (pointsTo64_memRegion (s.regs.rsp.toBitVec + 8#64) g.rt)
      have hm4 := sat_repl hm3 (by xent) (pointsTo64_memRegion s.regs.rsp.toBitVec (BitVec.ofNat 64 f.leaf))
      show m ⊨ _
      simp only [Frame]
      rw [← junk_join hrt1g hrt2, ← room_join hrt hrt1 hr8le]
      xsep hm4
    · show (a.a.fvs.length - (g.i + 1)) * 2 ^ 34 < (a.a.fvs.length - g.i - 1) * 2 ^ 34 + 2 ^ 32 + cur
      omega

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
