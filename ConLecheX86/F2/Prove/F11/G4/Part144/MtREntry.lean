import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.G4.Part190.Mt190Exits
import ConLecheX86.F2.Prove.F11.G4.Part190.Mt190Pre
import ConLecheX86.F2.Prove.M4b.TargetPiDomsLength
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.Pilot.WordArrays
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
import ConLecheX86.F2.Prove.F7.WhnfModel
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part144.MtREntry
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.F2.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-- The load of the upper half of a read-only word, stated before the step that makes it. -/
theorem wpS_hiRO {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {a ea v : BitVec 64} (h : P ⊢ (a ↦₆₄ᵣ v) ∗ F) (he : ea = a + 4#64) (hacc : RdOK ea 4)
    (k : MemRd (Satisfies P) ea .W32 (BitVec.setWidth 32 (v >>> 32)) → RdOK ea 4 → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  refine k ?_ hacc
  subst he
  have h1 := MemRd.of_pts64RO_at (w := .W32) (off := 4) h (by decide)
  rwa [wordOfBytes_bytesW64 _ _ _ (by decide)] at h1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The entry region**: the first four steps (`ib_tmaj_at`, `ib_open_pis`, `ib_target_pi_doms_with`,
`ib_alloc`) and the fall into the field loop at `i = 0`, or the `none` paths to `ret`. -/
theorem r_entry {k : Nat} (hk : XInfixAt mtCodeF2 k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nd).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (spineFillIC T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T nd a R ra t).Region ((mtC T (nd + 64)).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal16, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hdlt, hgl, hcl⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (144 + (nd + 64)) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h136 : a.lo.toNat + 8 * 17 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by lia)
  refine ConLecheX86.Prove.F11.G4.Part144.MinorTy.wpS_sat_ex_mtE (by
    conv =>
      lhs
      simp only [mtC, mtSig]
      delta ibC MachineData.noMem
      dsimp only
      simp only [CctRO, sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun cw => ?_)
  refine ConLecheX86.Prove.F11.G4.Part144.MinorTy.wpS_sat_pure_mtE (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hcw => ?_)
  refine ConLecheX86.Prove.F11.G4.Part144.MinorTy.wpS_sat_pure_mtE (by
    conv => lhs; simp only [GRO, GROw, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hgw => ?_)
  obtain ⟨hgok, hgrd, hgsl, hgfits⟩ := id hgw
  obtain ⟨hcok, hcrd, hkrd⟩ := id hcw
  have hgl8 : a.a.q.gw.length = 8 := hgok.len
  have hgd1 : (a.a.q.gw.drop 1).length = 7 := by rw [List.length_drop, hgl8]
  have hcl3 : cw.length = 3 := hcok.len
  have hcd1 : (cw.drop 1).length = 2 := by rw [List.length_drop, hcl3]
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hsub136 : (s.regs.rsp.toBitVec - 136#64).toNat = s.regs.rsp.toBitVec.toNat - 136 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hgrd' : RdOK s.regs.rdi.toBitVec 64 := by rw [hdi]; exact hgrd
  have hcrd' : RdOK s.regs.rdx.toBitVec 24 := by rw [hdx]; exact hcrd
  rw [← hsp, frameN 17 h136 (by lia),
    ConLecheX86.WordArrays.wordsRO_split a.a.G a.a.q.gw 0 (by lia),
    ConLecheX86.WordArrays.wordsRO_split _ (a.a.q.gw.drop 1) 1 (by lia),
    ConLecheX86.WordArrays.wordsRO_split a.a.X cw 0 (by lia),
    ConLecheX86.WordArrays.wordsRO_split _ (cw.drop 1) 0 (by lia), ← hdi, ← hdx]
  simp only [cellsDown, sepConj_emp, sepConj_assoc, getD_drop']
  xnormt
  xstep 11
  refine wpS_hiRO (a := s.regs.rdi.toBitVec) (ea := s.regs.rdi.toBitVec + 4#64) (v := a.a.q.gw.getD 0 0#64) (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (RdOK.within hgrd' (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hrd hac => ?_)
  xstep 2
  clear hrd hac
  xcallI htm with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨gMS a.a.q.gw, a.a.g.cls, a.a.c⟩⟩ : IArgs T P1.TmA) (frame := F1)
  case hmem =>
    delta IAt P1.tmajAtSig
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨rfl, ?_, hsi, fun M hM => (hgl.cls M hM).1⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 32))).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hgok.ncls
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed =>
    show a.lo.toNat + (nd + 48) + 8 ≤ (s.regs.rsp.toBitVec - 136#64).toNat
    rw [hsub136]; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea =>
    have h144 := harea.below (n := 144) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 136#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
  case hal =>
    show (s.regs.rsp.toBitVec - 136#64).toNat % 16 = 0
    rw [hsub136]; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtE hm' (by xent)
  case hret =>
    intro s1 M σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    delta IAt P1.tmajAtSig
    dsimp only
    refine ConLecheX86.Prove.F11.G4.Part144.MinorTy.wpS_pure_of_mtE
      (φ := if a.a.c < a.a.g.cls.length then
          ((afterCall s s1).regs.rax.toBitVec = gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c) ∧ rt1 = a.rt)
        else ((afterCall s s1).regs.rax.toBitVec = a.rt ∧ rt1.toNat = a.rt.toNat + 64 ∧
          TmOK M (P1.tmDefaultWords M.ind M.lvls)))
      (fun m hmm => ?_) (fun htm => ?_)
    · by_cases hc : a.a.c < a.a.g.cls.length
      · simp only [if_pos hc]
        exact (ConLecheX86.Prove.F11.G4.Part144.MinorTy.sat_pure_mtE (by
          conv => lhs; simp only [if_pos hc, sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) hmm).1
      · simp only [if_neg hc]
        exact (ConLecheX86.Prove.F11.G4.Part144.MinorTy.sat_pure_mtE (by
          conv => lhs; simp only [if_neg hc, sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) hmm).1
    xstep 1
    refine wpS_hiRO (a := s.regs.rdx.toBitVec) (ea := s.regs.rdx.toBitVec + 4#64) (v := cw.getD 0 0#64) (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (RdOK.within hcrd' (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hrd hac => ?_)
    xstep 3
    clear hrd hac
    xcallI hop with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
        ⟨a.a.x.nF, a.a.x.tyD, a.a.d⟩⟩ : IArgs T OpA) (frame := F2)
    case hmem =>
      delta IAt
      dsimp only
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨?_, ?_, hcx, hcl.tyD.ext hext1⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hcok.nf
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 1 0#64))).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hcok.tyD
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hφ
    case hlo => exact hlim
    case hneed =>
      show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 136#64).toNat
      rw [hsub136]; lia
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra.mono hrt1 hroom1.le2
    case hxacc => trivial
    case harea =>
      have h144 := harea.below (n := 144) (by lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 136#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h144
    case hal =>
      show (s.regs.rsp.toBitVec - 136#64).toNat % 16 = 0
      rw [hsub136]; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtE hm' (by xent)
    case hret =>
      intro s2 vo σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      delta IAt
      dsimp only
      cases vo with
      | none =>
        have hz : (afterCall s s2).regs.rax.toBitVec.toNat = 0 := hres2
        simp only [afterCall] at hz
        xstep 2
        rotate_right 1
        all_goals try (show X86WP.ExitS _ _ _ _; xrun hk)
        ·
          rename_i hne
          refine absurd (show BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 from
            BitVec.eq_of_toNat_eq ?_) (beq_eq_false_iff_ne.mp hne)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hz]
        ·
          rename_i hzero _af
          have hmodel : (@ClassGen.minorTyF2 RState T.I a.a.g a.a.c a.a.x a.a.d).run a.σ
              = .ok (none, σ2) := @Mt.minorTy_none_open RState T.I _ _ _ _ _ _ _ _ hM1 hM2
          xcut (Cut.ret ⟨⟨M, 0#64, [], 0#64, 0, [], 0#64, 0#64⟩, 0, 0, [], σ2, σ2, x2, φ2, rt2⟩ none)
          · exact ⟨by rw [← hsp], hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, by first | rfl | exact hdf,
              hkept, ⟨s, hsp, hargs, hacc⟩, rfl, hmodel, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2, hka2,
              hext1.trans hext2, Nat.le_trans hφ2 hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), Nat.le_trans hrt1 hrt2, hroom2⟩
          ·
            exact Part190.MtExits.exit_mem_open_none T hsaved hdi hdx hgok hgrd hgsl hgfits hcok hcrd
              hkrd hgl8 hcl3 hrt1 hrt2 hm
          · lia
      | some fr =>
        obtain ⟨fvs, res⟩ := fr
        obtain ⟨hraxr, hlres, hfvl⟩ := id hres2
        simp only [afterCall] at hraxr
        have hres0 : res ≠ 0 ∧ res < 2 ^ 32 := by
          have h := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hrep2.1 hlres
          exact ⟨h.1, h.2.2.2.2⟩
        have hfvlive : ∀ f ∈ fvs, LiveE σ2.store f := by
          intro f hf
          obtain ⟨i, ty, hv, -⟩ := hfvl f hf
          exact Option.isSome_iff_exists.2 ⟨_, hv⟩
        have hfv32 : ∀ f ∈ fvs, f < 2 ^ 32 := fun f hf =>
          (ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hrep2.1 (hfvlive f hf)).2.2.2.2
        have hmapid : ∀ l : List Handle, (∀ f ∈ l, f < 2 ^ 32) →
            List.map BitVec.toNat (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s l) = l := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons f fs ih =>
            intro hl
            have h1 : (BitVec.ofNat 32 f).toNat = f := by
              rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (hl f (List.mem_cons_self ..))
            simp only [ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s, List.map_cons, h1, ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))]
        refine ConLecheX86.Prove.F11.G4.Part144.MinorTy.wpS_sat_pure_mtE (by
          conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) (fun hfvn => ?_)
        refine ConLecheX86.Prove.F11.G4.Part144.MinorTy.wpS_sat_pure_mtE (by
          conv => lhs; simp only [RoomWith, sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) (fun hrw => ?_)
        have hfvl32 : fvs.length < 2 ^ 32 := by
          rw [hfvn, ← hcok.nf]
          exact (hi32 cw 0).isLt
        simp only [afterCall] at hrw
        have hrt1' : a.rt.toNat ≤ rt1.toNat := hrt1
        have hrt2' : rt1.toNat ≤ rt2.toNat := hrt2
        have hrwlo : rt1.toNat ≤ s2.regs.rdx.toBitVec.toNat := hrw.1
        have hrwhi : s2.regs.rdx.toBitVec.toNat + 4 * fvs.length ≤ rt2.toNat := hrw.2
        have hrl2 : rt2.toNat ≤ a.rl.toNat := hroom2.le2
        have hrdarr : RdOK s2.regs.rdx.toBitVec (4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs).length) := by
          have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
          refine RdOK.within_wr hwr ?_
          have h1 := a.rt.isLt
          have h2 := s2.regs.rdx.toBitVec.isLt
          have hd : (s2.regs.rdx.toBitVec - a.rt).toNat =
              s2.regs.rdx.toBitVec.toNat - a.rt.toNat := by
            simp only [BitVec.toNat_sub]
            lia
          rw [hd, List.length_map]
          lia
        xstep 5
        rotate_right 1
        all_goals try (show X86WP.ExitS _ _ _ _; xrun hk)
        ·
          refine wpS_hiRO (a := s.regs.rdx.toBitVec) (ea := s.regs.rdx.toBitVec + 4#64) (v := cw.getD 0 0#64) (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (RdOK.within hcrd' (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hrd hac => ?_)
          refine wpS_hiRO (a := s.regs.rdx.toBitVec + 8#64) (ea := s.regs.rdx.toBitVec + 12#64) (v := cw.getD 1 0#64) (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (RdOK.within hcrd' (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hrd1 hac1 => ?_)
          xstep 2
          clear hrd hac hrd1 hac1
          xcallIL (fun x v s rt rt' => by
              cases v with
              | none => exact SepProp.NoRO.pure _
              | some ds =>
                exact SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
                  (SepProp.NoRO.sepConj (words32_noRO _ _) (SepProp.NoRO.memRegion _ _)))
            hpd with
            (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
              ⟨s2.regs.rdx.toBitVec, fvs, a.a.x.tyN⟩⟩ : IArgs T G4T.ACallees.PdArgs)
            (IbList s2.regs.rdx.toBitVec (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs))
            (s2.regs.rdx.toBitVec ↦₃₂ᵣ* ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs)
            SepProp.emp (frame := F3)
          case hl => exact lends_words32 _ _
          case hx =>
            rw [sepConj_emp]
            show _ ⊢ HsRO s2.regs.rdx.toBitVec fvs
            delta HsRO
            refine SepProp.entails_trans
              (SepProp.pure_intro (φ := List.map BitVec.toNat (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs) = fvs ∧
                RdOK s2.regs.rdx.toBitVec (4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs).length))
                ⟨hmapid fvs hfv32, hrdarr⟩) ?_
            intro h hp
            exact SepProp.holds_sepExists_iff.2 ⟨ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs, hp⟩
          case hdup =>
            rw [sepConj_emp]
            exact entails_refl _
          case hmem =>
            rw [sepConj_emp]
            delta IAt ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC
            dsimp only
            xent
          case h14 => first | exact h14 | (simp only [afterCall]; exact h14)
          case h15 => first | exact h15 | (simp only [afterCall]; exact h15)
          case hregs =>
            refine ⟨rfl, ?_, ?_, ?_, hfvlive, ?_⟩
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = fvs.length
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hfvn]
              exact hcok.nf
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 1 0#64 >>> 32))).toNat = a.a.x.tyN
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
              exact hcok.tyN
            · first
              | exact hcl.tyN.ext (hext1.trans hext2)
              | exact (hcl.tyN.ext hext1).ext hext2
              | exact LiveE.ext (hext1.trans hext2) hcl.tyN
              | exact LiveE.ext hext2 (LiveE.ext hext1 hcl.tyN)
            · show 4 * fvs.length < 2 ^ 62
              lia
          case hrep => exact hrep2
          case htop =>
            dsimp only
            exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)
          case hlo => exact hlim
          case hneed =>
            show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 136#64).toNat
            rw [hsub136]; lia
          case hroom => exact hroom2
          case hacc => exact hka2
          case hracc =>
            dsimp only
            first
              | exact hra.mono (Nat.le_trans hrt1 hrt2) hroom2.le2
              | exact hra.mono hrt2 hroom2.le2
              | exact hra.mono (Nat.le_trans hrt1 hrt2) hroom2.le2.le
          case hxacc => trivial
          case harea =>
            have h144 := harea.below (n := 144) (by lia)
            rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 136#64 - 8#64 by
              ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
          case hal =>
            show (s.regs.rsp.toBitVec - 136#64).toNat % 16 = 0
            rw [hsub136]; lia
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
            · first | exact hsaved.2.2.2.2.1 | (simp only [afterCall]; exact hsaved.2.2.2.2.1)
            · first | exact hsaved.2.2.2.2.2 | (simp only [afterCall]; exact hsaved.2.2.2.2.2)
            · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtE hm' (by xent)
          case hret =>
            intro s3 vd σ3 x3 φ3 rt3 hM3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
            delta IAt
            dsimp only
            cases vd with
            | none =>
              have hz : (afterCall s s3).regs.rax.toBitVec = 0#64 := hres3.1
              simp only [afterCall] at hz
              xstep 2
              rotate_right 1
              all_goals try (show X86WP.ExitS _ _ _ _; xrun hk)
              ·
                have h0 : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by
                  rw [hz]; first | rfl | decide | simp
                first
                  | exact absurd h0 (beq_eq_false_iff_ne.mp (by assumption))
                  | exact absurd h0 (by assumption)
              ·
                have hmodel : (@ClassGen.minorTyF2 RState T.I a.a.g a.a.c a.a.x a.a.d).run a.σ
                    = .ok (none, σ3) :=
                  @Mt.minorTy_none_doms RState T.I _ _ _ _ _ _ _ _ _ _ _ hM1 hM2 hM3
                xcut (Cut.ret ⟨⟨M, 0#64, [], 0#64, 0, [], 0#64, 0#64⟩, 0, 0, [], σ3, σ3, x3, φ3, rt3⟩ none)
                · exact ⟨by rw [← hsp], hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, by first | rfl | exact hdf,
                    hkept, ⟨s, hsp, hargs, hacc⟩, rfl, hmodel, hrep3,
                    ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2) hgeo3, hka3,
                    (hext1.trans hext2).trans hext3, Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1), (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext1.trans hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk),
                    Nat.le_trans hrt1 (Nat.le_trans hrt2 hrt3), hroom3⟩
                ·
                  refine Part190.MtExits.exit_mem_pidoms_none (M := M) (s1 := s1) T hsaved hdi hdx hgok
                    hgrd hgsl hgfits hcok hcrd hkrd hgl8 hcl3 hrt1 hrwlo hrwhi ?_
                  simp only [G4T.ACallees.pdOut] at hm
                  simpa only [sepConj_emp] using hm
                · lia
            | some ws =>
              have hrax3 : (afterCall s s3).regs.rax.toBitVec = 1#64 := hres3.1
              refine ConLecheX86.Prove.F11.G4.Part144.MinorTy.wpS_sat_pure_mtE (by
                conv =>
                  lhs
                  simp only [G4T.ACallees.pdOut, sepConj_emp, sepConj_assoc, sepConj_pure_left_comm]
                exact entails_refl _) (fun hpd3 => ?_)
              obtain ⟨hwsA, hrt3', hws32⟩ := hpd3
              simp only [afterCall] at hrax3 hwsA
              have hlo' : s.regs.rsp.toBitVec - 136#64 -
                  BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 136#64).toNat - a.lo.toNat) = a.lo := by
                apply BitVec.eq_of_toNat_eq
                have := a.lo.isLt
                rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hsub136]
                lia
              have hnF32 : a.a.x.nF < 2 ^ 32 := by rw [← hcok.nf]; exact (hi32 cw 0).isLt
              xstep 3
              rotate_right 1
              all_goals try (show X86WP.ExitS _ _ _ _; xrun hk)
              ·
                refine wpS_hiRO (a := s.regs.rdx.toBitVec) (ea := s.regs.rdx.toBitVec + 4#64) (v := cw.getD 0 0#64) (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (RdOK.within hcrd' (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hrd hac => ?_)
                xstep 2
                clear hrd hac
                xcallRe hal with (⟨a.rb, rt3, a.rl⟩ : AllocArgs)
                case room => exact (s.regs.rsp.toBitVec - 136#64).toNat - a.lo.toNat
                case hroom => rw [hsub136]; lia
                case hD => lia
                case hmem =>
                  simp only [Reg64s.get64, ibAllocC, G4.P2.callEntry_r14']
                  rw [hlo', h14]
                  xent
                case hal =>
                  show (s.regs.rsp.toBitVec - 136#64).toNat % 16 = 0
                  rw [hsub136]; lia
                case hdf => first | rfl | exact hdf
                case hargs => exact hroom3
                case hacc =>
                  show IbRoomAcc _ _ _
                  rw [G4.P2.callEntry_r14', h14]
                  exact hra.mono (Nat.le_trans hrt1 (Nat.le_trans hrt2 hrt3)) hroom3.le2
                case hstk =>
                  have h144 := (harea.below (n := 144) (by lia)).guard (slack := 0) (by
                    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
                  simp only [Reg64s.get64]
                  rwa [show s.regs.rsp.toBitVec - 136#64 - 8 =
                    s.regs.rsp.toBitVec - BitVec.ofNat 64 144 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
                case hend =>
                  intro ra' a' s' hg hm'
                  refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                  · first | exact hsaved.2.2.2.2.1 | (simp only [afterCall]; exact hsaved.2.2.2.2.1)
                  · first | exact hsaved.2.2.2.2.2 | (simp only [afterCall]; exact hsaved.2.2.2.2.2)
                  · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtE hm' (by xent)
                case hret =>
                  intro s4 hres4
                  obtain ⟨hrax4, -⟩ := hres4
                  have hrax4' : s4.regs.rax.toBitVec = rt3 := hrax4
                  refine ConLecheX86.Prove.F11.G4.Part144.MinorTy.wpS_sat_pure_mtE (by
                    conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
                    exact entails_refl _) (fun hal1 => ?_)
                  xrun hk
                  have hwsn : ws.length = a.a.x.nF := by
                    rw [← hfvn]
                    first
                      | exact ConLecheX86.F2.Link.Ind.targetPiDomsWith_length fvs a.a.x.tyN σ2 σ3 ws hM3
                      | exact @ConLecheX86.F2.Link.Ind.targetPiDomsWith_length RState T.I fvs a.a.x.tyN
                          σ2 σ3 ws hM3
                  have hdi4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat
                      = a.a.x.nF := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
                    exact hcok.nf
                  have hshl : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) <<< 2).toNat
                      = 4 * a.a.x.nF := by
                    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hdi4]
                    lia
                  have hr8 : round8 (4 * a.a.x.nF) % 8 = 0 := by unfold round8; lia
                  have hr8ge : 4 * a.a.x.nF ≤ round8 (4 * a.a.x.nF) := by unfold round8; lia
                  have hfit : round8 (4 * a.a.x.nF) ≤ a.rl.toNat - rt3.toNat := by
                    have h := hal1.1
                    simp only [Reg64s.get64, G4.P2.callEntry_rdi', G4.P2.callEntry_rdi] at h
                    rw [hshl] at h
                    have h1 : rt3.toNat % 8 = 0 := hroom3.al_top
                    have h2 : a.rl.toNat % 8 = 0 := hroom3.al_lim
                    have h3 : rt3.toNat ≤ a.rl.toNat := hroom3.le2
                    unfold round8
                    lia
                  obtain ⟨hroomA, htopA⟩ := G4.P2.roomOK_alloc hroom3 hfit hr8
                  have hat : TmAt T a (⟨M, s1.regs.rax.toBitVec, fvs, s2.regs.rdx.toBitVec, res, ws,
                        s3.regs.rdx.toBitVec, s4.regs.rax.toBitVec⟩ : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4) ∧
                      (tmTop T a).toNat ≤ s2.regs.rdx.toBitVec.toNat := by
                    have hrl := rt1.isLt
                    by_cases hc : a.a.c < a.a.g.cls.length
                    · simp only [if_pos hc] at htm
                      refine ⟨?_, ?_⟩
                      · simp only [TmAt, if_pos hc]
                        exact htm.1
                      · simp only [tmTop, if_pos hc]
                        rw [← htm.2]
                        exact hrwlo
                    · simp only [if_neg hc] at htm
                      have h64 : (a.rt + 64#64).toNat = a.rt.toNat + 64 := by
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                        lia
                      refine ⟨?_, ?_⟩
                      · simp only [TmAt, if_neg hc]
                        exact ⟨htm.1, by lia, htm.2.2⟩
                      · simp only [tmTop, if_neg hc]
                        lia
                  xcut (.loop ⟨⟨M, s1.regs.rax.toBitVec, fvs, s2.regs.rdx.toBitVec, res, ws,
                      s3.regs.rdx.toBitVec, s4.regs.rax.toBitVec⟩, 0, 0, [], σ3, σ3, x3, φ3,
                      rt3 + BitVec.ofNat 64 (round8 (4 * a.a.x.nF))⟩)
                  ·
                    unfold LoopRegs
                    refine ⟨?_, hdi, hdx, ?_, ?_, Nat.zero_le _, ?_, rfl, hfvn, ?_, ?_, ?_, ?_, ?_, ?_,
                      hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, ?_, ?_, ?_, hrep3, ?_, hka3, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
                    · first | rfl | simp | lia
                    · first | rfl | simp | lia
                    · first | rfl | (rw [recsUpto_zero]) | simp [recsUpto_zero]
                    · exact hwsn
                    · exact hat.1
                    · refine ⟨?_, ?_, hres3.2, by simp, ?_, ?_⟩
                      · exact F7.LiveE.ext hext3 hlres
                      · exact fun f hf => F7.LiveE.ext hext3 (hfvlive f hf)
                      ·
                        exact ⟨G4.P2.isSome_decodeN_ext hext3 (G4.P2.isSome_decodeN_ext hext2 hres1.1),
                          G4.P2.isSome_decodeLs_ext hext3 (G4.P2.isSome_decodeLs_ext hext2 hres1.2)⟩
                      ·
                        exact Part190.Mt190Pre.dsLive_tmajAt T hM1 hgl.cls (hext1.trans (hext2.trans hext3))
                    · first | exact hsaved.2.2.2.2.1 | exact hsaved.2.2.2.2.1.symm | rfl
                    · first | exact hsaved.2.2.2.2.2 | exact hsaved.2.2.2.2.2.symm | rfl
                    · first | rfl | exact hdf
                    · first | rw [← hsaved.2.2.2.2.1]; exact h14 | exact h14
                    · first | rw [← hsaved.2.2.2.2.2]; exact h15 | exact h15
                    · rw [← hsp]; exact hal16
                    · exact ⟨σ1, σ2, hM1, hM2, hM3⟩
                    · exact @IDone.zero RState T.I _ _ _ _ _ _
                    · exact ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2) hgeo3
                    · exact hext1.trans (hext2.trans hext3)
                    · exact Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)
                    · exact ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext1.trans hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk
                    ·
                      have h3 : rt2.toNat ≤ rt3.toNat := hrt3
                      rw [htopA]
                      lia
                    · exact hroomA
                    ·
                      refine ⟨hat.2, ?_, ?_, ?_⟩
                      · rw [hwsA]; exact hrwhi
                      ·
                        rw [hwsA, hrax4']
                        have hrt3n : rt3.toNat = rt2.toNat + round8 (4 * fvs.length) := hrt3'
                        have hge : 4 * fvs.length ≤ round8 (4 * fvs.length) := by unfold round8; lia
                        rw [hwsn, ← hfvn, hrt3n]
                        exact Nat.add_le_add_left hge _
                      ·
                        rw [hrax4', htopA]
                        exact Nat.add_le_add_left hr8ge _
                  ·
                    obtain ⟨hbx, hbp, h12s, h13s, -, -⟩ := id hsaved
                    have hsiv : s.regs.rsi.toBitVec = BitVec.ofNat 64 a.a.c := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_ofNat, ← hsi, Nat.mod_eq_of_lt s.regs.rsi.toBitVec.isLt]
                    have hcxv : s.regs.rcx.toBitVec = BitVec.ofNat 64 a.a.d := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_ofNat, ← hcx, Nat.mod_eq_of_lt s.regs.rcx.toBitVec.isLt]
                    have hresv : s2.regs.rax.toBitVec = BitVec.ofNat 64 res := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_ofNat, ← hraxr, Nat.mod_eq_of_lt s2.regs.rax.toBitVec.isLt]
                    have esplit : memRegion rt3 (round8 (4 * a.a.x.nF))
                        = memRegion rt3 (4 * a.a.x.nF) ∗
                          memRegion (rt3 + BitVec.ofNat 64 (4 * a.a.x.nF))
                            (round8 (4 * a.a.x.nF) - 4 * a.a.x.nF) := by
                      have hrl := a.rl.isLt
                      have hsplit := memRegion_split rt3 (4 * a.a.x.nF)
                        (round8 (4 * a.a.x.nF) - 4 * a.a.x.nF) (by lia)
                      rw [show 4 * a.a.x.nF + (round8 (4 * a.a.x.nF) - 4 * a.a.x.nF)
                        = round8 (4 * a.a.x.nF) from by lia] at hsplit
                      exact hsplit
                    rw [h14, hshl, hsiv, hcxv, hresv, hlo', hdi, hdx, hbx, hbp, h12s, h13s,
                      esplit] at hm
                    rw [hwsA, hrax4'] at hm ⊢
                    have ejunk : rt3.toNat - (rt2.toNat + 4 * ws.length)
                        = round8 (4 * fvs.length) - 4 * ws.length := by lia
                    have etop : (rt3 + BitVec.ofNat 64 (round8 (4 * a.a.x.nF))).toNat
                        - (rt3.toNat + 4 * a.a.x.nF) = round8 (4 * a.a.x.nF) - 4 * a.a.x.nF := by lia
                    by_cases hc : a.a.c < a.a.g.cls.length
                    ·
                      simp only [if_pos hc] at htm
                      simp only [if_pos hc, sepConj_assoc, sepConj_pure_left_comm] at hm
                      replace hm := Satisfies.mono (pure_elim (fun _ => entails_refl _)) hm
                      replace hm := Satisfies.mono (pure_intro hgw) hm
                      replace hm := Satisfies.mono (pure_intro hcw) hm
                      have htt : tmTop T a = rt1 := by
                        simp only [tmTop, if_pos hc]; exact htm.2.symm
                      simp only [ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots, LoopSlots, RoomRecs, TmHeld, if_pos hc, cellsDown, GRO,
                        GROw, ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s, G4T.MinorSlot.u32s, List.map_nil, X86WP.Heap.pointsToWords32, Nat.mul_zero,
                        Nat.sub_zero, BitVec.add_zero, sepConj_emp, emp_sepConj, sepConj_assoc]
                      rw [htt, ejunk, etop]
                      simp only [CctRO, sepExists_sepConj, sepConj_sepExists]
                      refine Satisfies.mono (sepExists_intro cw) ?_
                      rw [ConLecheX86.WordArrays.wordsRO_split a.a.G a.a.q.gw 0 (by lia),
                        ConLecheX86.WordArrays.wordsRO_split _ (a.a.q.gw.drop 1) 1 (by lia),
                        ConLecheX86.WordArrays.wordsRO_split a.a.X cw 0 (by lia),
                        ConLecheX86.WordArrays.wordsRO_split _ (cw.drop 1) 0 (by lia)]
                      simp only [CctROw, sepConj_emp, sepConj_assoc, getD_drop']
                      xnormt
                      xsep hm
                    ·
                      simp only [if_neg hc] at htm
                      simp only [if_neg hc, sepConj_assoc, sepConj_pure_left_comm] at hm
                      replace hm := Satisfies.mono (pure_elim (fun _ => entails_refl _)) hm
                      replace hm := Satisfies.mono (pure_intro hgw) hm
                      replace hm := Satisfies.mono (pure_intro hcw) hm
                      simp only [afterCall] at htm
                      rw [← htm.1] at hm
                      have htt : tmTop T a = rt1 := by
                        simp only [tmTop, if_neg hc]
                        apply BitVec.eq_of_toNat_eq
                        have hlt := rt1.isLt
                        have h64 : rt1.toNat = a.rt.toNat + 64 := htm.2.1
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                        lia
                      simp only [ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots, LoopSlots, RoomRecs, TmHeld, if_neg hc, cellsDown, GRO,
                        GROw, ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s, G4T.MinorSlot.u32s, List.map_nil, X86WP.Heap.pointsToWords32, Nat.mul_zero,
                        Nat.sub_zero, BitVec.add_zero, sepConj_emp, emp_sepConj, sepConj_assoc]
                      rw [htt, ejunk, etop]
                      simp only [CctRO, sepExists_sepConj, sepConj_sepExists]
                      refine Satisfies.mono (sepExists_intro cw) ?_
                      rw [ConLecheX86.WordArrays.wordsRO_split a.a.G a.a.q.gw 0 (by lia),
                        ConLecheX86.WordArrays.wordsRO_split _ (a.a.q.gw.drop 1) 1 (by lia),
                        ConLecheX86.WordArrays.wordsRO_split a.a.X cw 0 (by lia),
                        ConLecheX86.WordArrays.wordsRO_split _ (cw.drop 1) 0 (by lia)]
                      simp only [CctROw, sepConj_emp, sepConj_assoc, getD_drop']
                      xnormt
                      xsep hm
                  ·
                    show 2 * (a.a.x.nF - 0) + a.a.x.nF + 0 + 4 < 3 * a.a.x.nF + 5
                    lia
              ·
                exfalso
                have hz0 : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by
                  have h := ‹BitVec.setWidth 32 (afterCall s s3).regs.rax.toBitVec = 0#32›
                  simpa only [afterCall] using h
                rw [hrax3] at hz0
                exact absurd hz0 (by decide)
        ·
          exfalso
          have hz0 := ‹BitVec.setWidth 32 (afterCall s s2).regs.rax.toBitVec = 0#32›
          apply hres0.1
          have h32 : res < 2 ^ 32 := hres0.2
          have hb : (afterCall s s2).regs.rax.toBitVec.toNat = res := hraxr
          have hmod : res % 2 ^ 32 = 0 := by
            rw [← hb, ← BitVec.toNat_setWidth, hz0]; rfl
          rw [← Nat.mod_eq_of_lt h32, hmod]

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
