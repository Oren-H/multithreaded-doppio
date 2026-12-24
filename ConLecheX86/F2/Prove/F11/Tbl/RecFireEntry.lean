import ConLecheX86.F2.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl ConLecheX86.Prove.F11.Tbl.RecFire

open ConLecheX86.F2.Prove.F11.Tbl.RecFireCode (code)

variable [XHost] (T : TierI)

/-- The mask `-2` clears bit 0. -/
theorem and_m2_toNat (y : BitVec 64) : (y &&& 18446744073709551614#64).toNat = 2 * (y.toNat / 2) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551614#64).toNat = (2 ^ 63 - 1) <<< 1 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  lia

theorem fb_rdi (nlev np : Nat) (h1 : nlev < 2 ^ 32) (h2 : np < 2 ^ 32) :
    (((BitVec.ofNat 64 nlev + 1#64 &&& 18446744073709551614#64) +
      (BitVec.ofNat 64 np + 2#64 &&& 18446744073709551614#64)) * 4#64 + 8#64).toNat = fbOf nlev np := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, and_m2_toNat, BitVec.toNat_ofNat, fbOf]
  lia

theorem ix4c (x : BitVec 64) (c : Nat) (h : x.toNat < 2 ^ 32) (hc : c < 2 ^ 32) :
    (x * 4#64 + BitVec.ofNat 64 c).toNat = 4 * x.toNat + c := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

theorem rec_split (r : BitVec 64) (n : Nat) (h8 : 8 ≤ n) (hn : n ≤ 2 ^ 64) :
    memRegion r n = memRegion r 8 ∗ memRegion (r + 8#64) (n - 8) := by
  have := memRegion_split r 8 (n - 8) (by lia)
  rwa [show 8 + (n - 8) = n by lia, show r + BitVec.ofNat 64 8 = r + 8#64 from rfl] at this

/-- The two children of an `app` node: the argument an expression node, the function below. -/
theorem app_kids' {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) :
    (st.viewE? a).isSome ∧ f < h := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  have hfa : (st.decodeE f).isSome ∧ (st.decodeE a).isSome := by
    cases h1 : st.decodeE f <;> cases h2 : st.decodeE a <;> simp_all [opt2]
  exact ⟨viewE_of_decodeE' hfa.2, hwf.kids_lt (node_of_viewE' hv) f (by simp [Node.kids])⟩

/-- `getAppArgs` answers live expression nodes, at most `h` of them. -/
theorem getAppArgs_live (I : IndCtx RState) : ∀ (fuel : Nat) {s s' : RState} {h : Handle} {r : List Handle},
    (I.store s).WF → @getAppArgs RState I fuel h s = .ok (r, s') →
    (∀ x ∈ r, LiveE (I.store s) x) ∧ r.length ≤ h
  | 0, s, s', h, r, _, hr => absurd hr (fun hc => fail_ok' hc)
  | fuel + 1, s, s', h, r, hwf, hr => by
    simp only [getAppArgs] at hr
    obtain ⟨t, s1, h1, h2⟩ := bind_ok' hr
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_inv I h1
    by_cases ht : tagV v = .app
    · obtain ⟨f, a, rfl⟩ := tagV_app ht
      rw [ht, ite_eq_left_of_eq_true _ _ (by simp)] at h2
      obtain ⟨o, s2, h3, h4⟩ := bind_ok' h2
      rw [viewApp_apply, hv] at h3
      cases h3
      obtain ⟨as, s3, h5, h6⟩ := bind_ok' h4
      obtain ⟨rfl, -⟩ := pure_ok' h6
      obtain ⟨hl, hlen⟩ := getAppArgs_live I fuel hwf h5
      obtain ⟨ha, hf⟩ := app_kids' hwf hv
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact hl x hx
        · rw [List.mem_singleton.1 hx]; exact ha
      · rw [List.length_append, List.length_singleton]; simp only [Handle] at *; lia
    · rw [ite_eq_right_of_eq_false _ _ (by simpa using ht)] at h2
      obtain ⟨rfl, -⟩ := pure_ok' h2
      exact ⟨fun x hx => by simp at hx, Nat.zero_le _⟩

/-- A pure fact in the records a callee made. -/
theorem sat_pure_in4' {φ : Prop} {A B C D E G F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E)) ∗ G ∗ F) : φ ∧ m ⊨ A ∗ B ∗ C ∗ (D ∗ E) ∗ G ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_pure_left_comm D, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C, sepConj_pure_left_comm B,
    sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem wpS_pure_in4' {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C D E' G F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ E') ∗ G ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E')) ∗ G ∗ F)) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure_in4' hm; h hφ m hm'

/-- The access of the 8 bytes at unit `idx + c / 4` of the arena, `c(%a,%idx,4)`, stays in the arena. -/
theorem units_acc {a idx : BitVec 64} {n c : Nat} (h : RdOK a (4 * n)) (hi : idx.toNat < 2 ^ 32)
    (hb : idx.toNat + c / 4 + 1 < n) (hc : c % 4 = 0) (hc' : c < 2 ^ 32) :
    RdOK (a + idx * 4#64 + BitVec.ofNat 64 c) 8 := by
  refine h.within ?_
  rw [show a + idx * 4#64 + BitVec.ofNat 64 c - a = idx * 4#64 + BitVec.ofNat 64 c by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hstrip : (stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T RfA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((recFireC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, hshape, hslive⟩, hsi, hrsf, hlivety⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hRacc, harea⟩ := id hacc
  obtain ⟨hdr, hinH, hH⟩ := hshape
  obtain ⟨e, hinE, hel, hty, hmi, hrp, htg⟩ := hrsf
  have hneed' : a.lo.toNat + (80 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  have hrdH := ro_acc hRacc hinH
  have hrdE := ro_acc hRacc hinE
  refine wpS_conseq (fun m hm => take2_sat hinE hinH hm) ?_
  rw [frame9 h72, ← hdi, ← hsi]
  rw [← hdi] at hrdH
  rw [← hsi] at hrdE
  have hel6 : 2 < e.length := by rw [hel]; decide
  have hhl : 0 < hdr.length := by rw [hH.1]; decide
  have hs72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := s.regs.rsp.toBitVec.isLt; lia
  have harea80 : StackArea a.lo (s.regs.rsp.toBitVec - 72#64 - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := id hsaved
  have hK : (lo32 hdr 0).toNat = a.a.p.k := hH.2.1
  xrun hk
  case ht.h.h =>
    rename_i hult _
    have hlt : a.a.rc.tgt < a.a.p.k := by
      rw [← htg, ← hK]
      simp only [BitVec.ushiftRight_zero, BitVec.ult, decide_eq_true_eq] at hult
      exact hult
    xend
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T RecRuleFireH.plain a.σ a.x a.φ a.rt ?_ hdf hsaved hkept
      ⟨recFire_plain0 T.I hlt, ⟨fun _ => rfl, fun _ _ h => nomatch h⟩, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka,
        Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [hsi, hdi] at hm
      have hm2 := give2_sat hinE hinH hm
      rw [← frame9 h72] at hm2
      rw [← hsp]
      show m ⊨ memRegion s.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ memRegion a.rt (a.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
      rw [Nat.sub_self, memRegion_zero, emp_sepConj]
      refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
      xsep hm2
  have hk' : ¬ a.a.rc.tgt < a.a.p.k := by
    rename_i hult
    rw [← htg, ← hK]
    simp only [BitVec.ushiftRight_zero, BitVec.ult, decide_eq_false_iff_not] at hult
    exact hult
  xcallI hstrip with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨a.a.rc.mI, a.a.rc.cvR.type⟩⟩ : IArgs T NE) (frame := F1)
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, ?_, hlivety⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 0))).toNat = a.a.rc.mI
      rw [BitVec.ushiftRight_zero, u32_toNat]; exact hmi
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32))).toNat = a.a.rc.cvR.type
      rw [u32_toNat]; exact hty
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea80
  case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · repeat (first | (with_reducible exact hm') | apply any_absorb)
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    dsimp only at hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    delta IAt
    dsimp only
    obtain ⟨r1, hs1, rfl⟩ := strip_inv T.I hM1
    rw [kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15])]
    rcases r1 with _ | ⟨ds, h⟩
    · have hrax : s1.regs.rax.toBitVec.toNat = 0 := hres1
      xstep 2
      case ht =>
        xcut (.plain ⟨σ1, x1, φ1, rt1⟩)
        · refine ⟨⟨?_, h14', h15', rfl, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩,
            ⟨hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1⟩, recFire_plain_none T.I hk' hs1⟩
          · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
          · rw [← h14']; exact h14
          · rw [← h15']; exact h15
        · refine give2_sat hinE hinH ?_
          rw [← hsi, ← hdi]
          rw [hbx, hbp, h12, h13] at hm
          delta Saved Rest
          rw [kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15])]
          xnormt
          xsep hm
      case h.hf =>
        rename_i hne
        exfalso
        have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hrax
        rw [h0] at hne
        exact absurd hne (by decide)
    · obtain ⟨hrax, hlh⟩ := hres1
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlh
      have hwf1 := hrep1.1.wf2
      have har1 := hrep1.1.arena
      obtain ⟨htag, hfld, hb3, hlt32⟩ := enode hwf1 har1 hv
      have hsp1 := viewE_span' hwf1 har1 hv
      have hrax' : s1.regs.rax.toBitVec.toNat = h := hrax
      dsimp only [Handle] at hb3 hlt32 hsp1 hrax'
      have hb : s1.regs.rax.toBitVec.toNat + 3 ≤ x1.img.us.length := by rw [hrax']; exact hb3
      have hrdB : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
        rw [h15]; exact hka1.1.2.1
      xrun hk
      case ht =>
        rename_i hz
        exfalso
        rw [hz] at hrax'
        simp at hrax'
        lia
      case ht =>
        rename_i hb7
        rw [hrax'] at hb7
        have hnp : ∀ ty b, v ≠ .forallE ty b := by
          intro ty b he
          exact tag_neU htag hb7 (by decide) (by rw [he]; rfl)
        xcut (.plain ⟨σ1, x1, φ1, rt1⟩)
        · refine ⟨⟨?_, h14', h15', rfl, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩,
            ⟨hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1⟩,
            recFire_plain_notpi T.I hk' hs1 (by rw [T.store_eq]; exact hv) hnp⟩
          · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
          · rw [← h14']; exact h14
          · rw [← h15']; exact h15
        · refine give2_sat hinE hinH ?_
          rw [← hsi, ← hdi]
          rw [hbx, hbp, h12, h13] at hm
          delta Saved Rest
          rw [kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15])]
          xnormt
          xsep hm
      rename_i hb7
      rw [hrax'] at hb7
      have h7 := tag_eqU htag hb7 (by decide)
      obtain ⟨dom, bd, rfl⟩ := (tag_pi_iff v).mp h7
      obtain ⟨hdom, hldom⟩ := pi_dom hwf1 har1 hv
      have hdom' : (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0)).toNat = dom := by
        rw [BitVec.toNat_setWidth, hrax', hdom]
        have : dom < 2 ^ 32 := by rw [← hdom]; exact BitVec.isLt _
        lia
      have hφ1t : φ1 ≤ fuelTop := Nat.le_trans hφ1 hφ
      xcallK hsl with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨dom⟩⟩ : KArgs T.V E1) (frame := F2)
      case hmem =>
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        rw [kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15])]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨hdom', hldom⟩
      case hrep => exact hrep1
      case hn => exact hφ1t
      case htop => exact hφ1t
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; lia
      case hacc => exact hka1
      case hxacc => trivial
      case harea => exact harea80
      case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; lia
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
        · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
        · repeat (first | (with_reducible exact hm') | apply any_absorb)
      case hret =>
        intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        dsimp only at hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        obtain ⟨hσ2, args, hfn, hargs1, hlen⟩ := spine_inv T.I hM2
        subst σ2
        obtain ⟨hrax2, hrdx2, hlhd⟩ := hres2
        have hrax2' : s2.regs.rax.toBitVec.toNat = v2.1 := hrax2
        have hrdx2' : s2.regs.rdx.toBitVec.toNat = v2.2 := hrdx2
        obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlhd
        have hwf2 := hrep2.1.wf2
        have har2 := hrep2.1.arena
        obtain ⟨htag2, hfld2, hb32, hlt322⟩ := enode hwf2 har2 hvh
        have hsp2 := viewE_span' hwf2 har2 hvh
        dsimp only [Handle] at hb32 hlt322 hrdx2' hrax2' hsp2
        have hb2 : s2.regs.rdx.toBitVec.toNat + 3 ≤ x2.img.us.length := by rw [hrdx2']; exact hb32
        have hka2 := hka1.of_geom hgeo2
        have hrdB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
          rw [h15]; exact hka2.1.2.1
        rw [kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15])]
        xstep 2
        case ht =>
          rename_i hb4
          rw [hrdx2'] at hb4
          have hnc : ∀ n us, vh ≠ .const n us := by
            intro n us he
            exact tag_neU htag2 hb4 (by decide) (by rw [he]; rfl)
          xcut (.plain ⟨σ1, x2, φ2, rt1⟩)
          · refine ⟨⟨?_, h14', h15', rfl, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩,
              ⟨hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2), hka2, hext1, Nat.le_trans hφ2 hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), hrt1,
                hroom1⟩,
              recFire_plain_notconst T.I hk' hs1 (by rw [T.store_eq]; exact hv) hfn (by rw [T.store_eq]; exact hvh)
                hnc⟩
            · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
            · rw [← h14']; exact h14
            · rw [← h15']; exact h15
          · refine give2_sat hinE hinH ?_
            rw [← hsi, ← hdi]
            rw [hbx, hbp, h12, h13] at hm
            delta Saved Rest
            rw [kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15])]
            xnormt
            xsep hm
        have hb4 : BitVec.setWidth 8 (x2.img.us.getD s2.regs.rdx.toBitVec.toNat 0#32) = 4#8 := by
          assumption
        rw [hrdx2'] at hb4
        have h4 := tag_eqU htag2 hb4 (by decide)
        obtain ⟨cn, us, rfl⟩ := (tag_const_iff vh).mp h4
        obtain ⟨hus, lvls, hls⟩ := const_us hwf2 har2 hvh
        obtain ⟨hcnt, hlvv, hlsb, hl32, hus1⟩ := lsnode hwf2 har2 hls
        dsimp only [Handle] at hlsb hus1
        have hu4 : (Node.e (.const cn us)).units = 8 := by simp [Node.units, Node.small, Node.words]
        have hb24 : s2.regs.rdx.toBitVec.toNat + 3 < x2.img.us.length := by
          rw [hrdx2']; have := hsp2.2; rw [hu4] at this; lia
        xstep 12
        have hr12 : BitVec.setWidth 64 (x2.img.us.getD (s2.regs.rdx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 us := by
          apply BitVec.eq_of_toNat_eq
          have e : (x2.img.us.getD (v2.2 + 3) 0#32).toNat = us := hus
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrdx2', e]
        have hmi' : (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 0))).toNat = a.a.rc.mI := by
          rw [BitVec.ushiftRight_zero, u32_toNat]; exact hmi
        have hrp' : (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32))).toNat = a.a.rc.rP := by
          rw [u32_toNat]; exact hrp
        simp only [sub_trunc, hmi', hrp', hr12] at *
        have hcap2 : x2.img.us.length ≤ 2 ^ 32 := by rw [har2.len]; exact hwf2.cap_le
        have hus32 : us < 2 ^ 32 := by simp only [Handle] at *; lia
        dsimp only [Handle] at hus32
        have hmi32 : a.a.rc.mI < 2 ^ 32 := by rw [← hmi]; exact (lo32 e 1).isLt
        have hnIv : (BitVec.ofNat 64 (a.a.rc.mI - a.a.rc.rP)).toNat = a.a.rc.mI - a.a.rc.rP := by
          rw [BitVec.toNat_ofNat]; lia
        have husv : (BitVec.ofNat 64 us).toNat = us := by rw [BitVec.toNat_ofNat]; lia
        have hb12 : (BitVec.ofNat 64 us).toNat + 2 + 1 < x2.img.us.length := by lia
        rw [hnIv, hrax2', hlen]
        obtain ⟨hlive, hlenle⟩ := getAppArgs_live T.I coreWalkFuel (by rw [T.store_eq]; exact hwf1.toWF) hargs1
        rw [T.store_eq] at hlive
        have hdom32 : dom < 2 ^ 32 := by rw [← hdom]; exact BitVec.isLt _
        have hA32 : args.length < 2 ^ 32 := by simp only [Handle] at *; lia
        have hnp32 : args.length - (a.a.rc.mI - a.a.rc.rP) < 2 ^ 32 := by lia
        have hφ2t : φ2 ≤ fuelTop := Nat.le_trans hφ2 hφ1t
        have hus32' : (BitVec.ofNat 64 us).toNat < 2 ^ 32 := by rw [husv]; exact hus32
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
          (MemRd.of_words32_ix_u64U (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 us) (us := x2.img.us) (c := 8)
            rfl rfl rfl (by decide) (by xent) hb12)
          (units_acc hrdB2 hus32' hb12 (by decide) (by decide)))) WrM.reg64 ?_
        xrun hk
        refine F2.Prove.F11.wpS_callIE _ (F := ?F3) (by xtgt) halloc (⟨a.S, a.B, a.fe, x2, σ1, φ2, a.lo, a.lim, a.rb, rt1, a.rl,
            ⟨fbOf lvls.length (args.length - (a.a.rc.mI - a.a.rc.rP))⟩⟩ : IArgs T AlA)
          ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
          ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
        case hmem =>
          delta IAt
          dsimp only
          rw [kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15])]
          xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs =>
          show (((u64At x2.img.us ((BitVec.ofNat 64 us).toNat + 2) + 1#64 &&&
              18446744073709551614#64) + (BitVec.ofNat 64 (args.length - (a.a.rc.mI - a.a.rc.rP)) + 2#64 &&&
              18446744073709551614#64)) * 4#64 + 8#64).toNat = _
          rw [husv, hcnt]
          exact fb_rdi _ _ hl32 hnp32
        case hxargs => trivial
        case hrep => exact hrep2
        case htop => exact hφ2t
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; lia
        case hroom => exact hroom1
        case hacc => exact hka2
        case hracc => exact hra.mono hrt1 hroom1.le2
        case hxacc => trivial
        case harea => exact harea80
        case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; lia
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
          · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
          · repeat (first | (with_reducible exact hm') | apply any_absorb)
        case hret =>
          intro s3 v3 σ3 x3 φ3 rt3 hM3 _ hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 hkeep
          dsimp only at hM3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
          have hσ3 := (pure_ok' hM3).2
          subst σ3
          delta IAt
          dsimp only
          refine wpS_pure_in4' (fun ⟨hax, hrt3'⟩ => ?_)
          have hax' : s3.regs.rax.toBitVec = rt1 := hax
          have hr8 : round8 (fbOf lvls.length (args.length - (a.a.rc.mI - a.a.rc.rP))) =
              fbOf lvls.length (args.length - (a.a.rc.mI - a.a.rc.rP)) := round8_mul8 _
          rw [hr8] at hrt3' ⊢
          have hfb16 : 16 ≤ fbOf lvls.length (args.length - (a.a.rc.mI - a.a.rc.rP)) := by unfold fbOf; lia
          have hrt3l := rt3.isLt
          rw [rec_split rt1 _ (by lia) (by lia), ← hax']
          have hwf3 := hrep3.1.wf2
          have har3 := hrep3.1.arena
          obtain ⟨hcnt3, -, hlsb3, -, -⟩ := lsnode hwf3 har3 hls
          dsimp only [Handle] at hlsb3
          have hb13 : (BitVec.ofNat 64 us).toNat + 2 + 1 < x3.img.us.length := by lia
          have hrdB3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := by
            rw [h15]; exact hka3.1.2.1
          have hwr8 : WrOK s3.regs.rax.toBitVec 8 := by
            rw [hax']
            refine hra.2.2.2.within ?_
            have := hroom3.le2; have := rt1.isLt; have := a.rt.isLt
            rw [BitVec.toNat_sub]; lia
          rw [kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15])]
          xstep 1
          refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
            (MemRd.of_words32_ix_u64U (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 us) (us := x3.img.us) (c := 8)
              rfl rfl rfl (by decide) (by xent) hb13)
            (units_acc hrdB3 hus32' hb13 (by decide) (by decide)))) WrM.reg64 ?_
          xrun hk
          have hcx : u64At x3.img.us ((BitVec.ofNat 64 us).toNat + 2) =
              BitVec.ofNat 64 lvls.length := by rw [husv, hcnt3]
          xcut (.lev ⟨σ1, x3, φ3, rt3, σ1, lvls, args, us, dom, rt1, [], 0⟩)
          · refine ⟨⟨?_, h14', h15', rfl, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩,
              ⟨⟨hrep3, ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2)) hgeo3, hka3, hext1,
                Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)), by show a.rt.toNat ≤ rt3.toNat; lia, hroom3⟩, hext1,
                Store.Ext.refl _, hargs1, hldom, hls, hlive, fun _ h => by simp at h, hA32, hl32, hrt1, hroom1.al_top,
                by show rt1.toNat + fbOf lvls.length (args.length - (a.a.rc.mI - a.a.rc.rP)) ≤ a.rl.toNat
                   have := hroom3.le2; lia,
                by show rt1.toNat + fbOf lvls.length (args.length - (a.a.rc.mI - a.a.rc.rP)) ≤ rt3.toNat; lia⟩,
              DoneP.start (fun ps σ' h => recFire_nested T.I hk' hs1 (by rw [T.store_eq]; exact hv) hfn
                (by rw [T.store_eq]; exact hvh) (by rw [T.store_eq]; exact hls) hargs1 h),
              rfl, rfl, Nat.zero_le _, hrt3', ?_, ?_, ?_, ?_, ?_⟩
            · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
            · rw [← h14']; exact h14
            · rw [← h15']; exact h15
            · rw [hcx, BitVec.toNat_ofNat]; lia
            · rw [ix4c _ 16 (by lia) (by decide), husv]; lia
            · rw [hax']
            · exact hdom'
            · exact hrax2'.trans hlen
          · refine give2_sat hinE hinH ?_
            rw [← hsi, ← hdi]
            rw [hbx, hbp, h12, h13, hcx, hax'] at hm
            delta Saved Rest Loc3
            rw [kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15]), hax']
            simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb, ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np, nIOf, Nat.sub_zero, List.take_zero, List.map_nil, w0Of,
              X86WP.Heap.pointsToWords32_nil, emp_sepConj]
            xnormt
            xsep hm
          · show lvls.length - 0 + (args.length - (a.a.rc.mI - a.a.rc.rP)) + 4 < 1180591620717411303424
            lia

end ConLecheX86.F2.Prove.F11.Tbl.RecFire
