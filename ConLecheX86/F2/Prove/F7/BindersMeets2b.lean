import ConLecheX86.F2.Prove.F7.Binders
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Binders
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.Binders

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem ix4s8 {c : Nat} (hc : c < 2 ^ 32) : (BitVec.ofNat 64 c * 4#64 + 8#64).toNat / 4 = c + 2 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 4000000 in
theorem r_domcmp {k : Nat} (hk : XInfixAt code k) (n : Nat) (hc : Callees V K n) (x : KArgs V HHD) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : BG) (lg : LG V) (dom1 dom2 : Nat) :
    (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) (.domcmp lg dom1 dom2) := by
  xenter hk
  obtain ⟨hlr, h13, hiL, hdi, hl1, hl2, T1, B1, T2, B2, σl, σ0, hat, hσl, hq0, hdom⟩ := hpre
  have hlr' := hlr
  obtain ⟨hfix, hsp, hbz, hlb, h12, hcs, hL, hrep, hgeo, hext, hφ, hext_pk, hlive, hd⟩ := hlr'
  have hfix' := hfix
  obtain ⟨hrbp, h14, h15, hdf, hkept, hS, hB, hal, hφn, hφt, hlim, hge, harea, hacc, hrep0, hva, hvb, hd64⟩ := hfix'
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hacc1 : KAcc V x.S x.B lg.y := hacc.of_geom hgeo
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨htr, -, hlr2, h16, hfr⟩ := fix_facts V hfix
  obtain ⟨hwz, hz16, harea', hneed, hslb⟩ := loop_facts V hlr
  have hspb : s.regs.rsp.toBitVec = s.regs.rbx.toBitVec := by rw [hsp]
  obtain ⟨vd, hvd⟩ := view_of_live hl2
  have hd2 := span_of_viewE hrep.1 hvd
  have hn2 : (BitVec.ofNat 64 dom2).toNat = dom2 := by rw [BitVec.toNat_ofNat]; omega
  have hdx : (s.regs.r13.toBitVec + BitVec.ofNat 64 x.a.d).toNat = x.a.d + lg.i := by
    rw [BitVec.toNat_add, h13]; simp only [BitVec.toNat_ofNat]; omega
  have hZ := szOf_ge lg.L
  simp only [LoopMem, Frame, Pushed, kc_split, kw_split]
  rw [← hS', ← hB']
  xrun hk
  xcallK2 hc.knot.defeq with
    ({ x with x := lg.y, σ := lg.σ, φ := lg.φ, a := (⟨dom1, dom2, x.a.d + lg.i⟩ : HHD) } : KArgs V HHD) (frame := F1)
  case hmem =>
    simp only [kat_unf, kc_split, kw_split]
    rw [← hS', ← hB', hspb]
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs => exact (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hdi, hn2, hdx, hl1, hl2⟩)
  case hrep => exact hrep
  case hn => show lg.φ ≤ n; omega
  case htop => show lg.φ ≤ fuelTop; omega
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspb]; omega
  case hacc => exact hacc1
  case hxacc => trivial
  case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hspb]; exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspb]; exact hz16
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (by xany2 hm')))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hq1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    dsimp only at hq1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hφ1' : φ1 + lg.i ≤ x.φ := by omega
    have hrv : s1.regs.rax.toBitVec = BitVec.ofNat 64 v1.toNat := (bvn hres1).symm
    simp only [kat_unf, kc_split, kw_split]
    rw [← hS', ← hB']
    have hfix1 : ∀ s' : MachineData, s'.regs.rbp = s.regs.rbp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
        s'.df = false → Kept t s' → Fix V n x t g s' := by
      intro s' e1 e2 e3 e4 e5
      exact ⟨by rw [e1]; exact hrbp, by rw [e2]; exact h14, by rw [e3]; exact h15, e4, e5, hS, hB, hal, hφn, hφt,
        hlim, hge, harea, hacc, hrep0, hva, hvb, hd64⟩
    cases v1 <;> simp only [Bool.toNat_false, Bool.toNat_true] at hrv
    ·
      xrun hk
      · rename_i hne; simp [hrv] at hne
      · xcut (.out false (putCtx σ1 x.σ.store.ctx) x1 φ1)
        · refine ⟨hfix1 _ rfl rfl rfl rfl hkept, rfl, ?_, hc.free.rep _ hrep1, hgeo.trans hgeo1, (hext.snoc hext1).back, by omega, (show KPadsKept x.σ.store σ1.store x.x.img x1.img from KPadsKept.transC hext (.of_ext hext1) hext_pk hext1_pk)⟩
          obtain ⟨-, -, -, hfull⟩ := hat
          exact hfull.done (dbH_false hq0 (hdom.trans hq1)) (hσl.trans hext1)
        · show m ⊨ OutMem V x R ra t x1 φ1 _
          refine loop_out V (g := g) (lg := ⟨lg.L, lg.i, lg.c1, lg.c2, σ1, x1, φ1, lg.cs⟩)
            (w := (s.regs.rbp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 dom2) (pointsTo64_memRegion _ _) hbz
            (by show 4 * lg.cs.length ≤ szOf lg.L; omega) (by show x.lo.toNat ≤ s.regs.rbx.toBitVec.toNat; omega) ?_
          simp only [LoopMem, Frame, Pushed, kc_split, kw_split]
          rw [← hS', ← hB']
          rw [hspb] at hm
          xsep hm
        · show 0 < 8 * (lg.L - lg.i) + 3
          omega
    ·
      xrun hk
      · xcut (.mkfv ⟨lg.L, lg.i, lg.c1, lg.c2, σ1, x1, φ1, lg.cs⟩ dom2)
        · exact ⟨⟨hfix1 _ rfl rfl rfl rfl hkept, hsp, hbz, hlb, h12, hcs, hL, hrep1, hgeo.trans hgeo1, hext.snoc hext1,
            hφ1', (KPadsKept.transC hext (.of_ext hext1) hext_pk hext1_pk), fun c hc => (hlive c hc).ext hext1, hd⟩, h13, hiL, hl2.ext hext1,
            T1, B1, T2, B2, σl, σ0, hat, hσl.trans hext1, hq0, hdom.trans hq1⟩
        · show m ⊨ LoopMem V x R ra t g _ _ _
          simp only [LoopMem, Frame, Pushed, kc_split, kw_split]
          rw [← hS', ← hB']
          rw [hspb] at hm
          xsep hm
        · show 8 * (lg.L - lg.i) + 2 < 8 * (lg.L - lg.i) + 3
          omega
      · rename_i heq _; simp [hrv] at heq

set_option maxHeartbeats 4000000 in
theorem r_mkfv {k : Nat} (hk : XInfixAt code k) (n : Nat) (hc : Callees V K n) (x : KArgs V HHD) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : BG) (lg : LG V) (dom2 : Nat) :
    (cuts V K n x R ra t g).Region ((bindersC V K n).Outcome 0 x R ra t) (.mkfv lg dom2) := by
  xenter hk
  obtain ⟨hlr, h13, hiL, hl2, T1, B1, T2, B2, σl, σ0, hat, hσl, hq0, hdom⟩ := hpre
  have hlr' := hlr
  obtain ⟨hfix, hsp, hbz, hlb, h12, hcs, hL, hrep, hgeo, hext, hφ, hext_pk, hlive, hd⟩ := hlr'
  have hfix' := hfix
  obtain ⟨hrbp, h14, h15, hdf, hkept, hS, hB, hal, hφn, hφt, hlim, hge, harea, hacc, hrep0, hva, hvb, hd64⟩ := hfix'
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hacc1 : KAcc V x.S x.B lg.y := hacc.of_geom hgeo
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨htr, -, hlr2, h16, hfr⟩ := fix_facts V hfix
  obtain ⟨hwz, hz16, harea', hneed, hslb⟩ := loop_facts V hlr
  have hspb : s.regs.rsp.toBitVec = s.regs.rbx.toBitVec := by rw [hsp]
  obtain ⟨vd, hvd⟩ := view_of_live hl2
  have hd2 := span_of_viewE hrep.1 hvd
  have hn2 : (BitVec.ofNat 64 dom2).toNat = dom2 := by rw [BitVec.toNat_ofNat]; omega
  have hdx : (s.regs.r13.toBitVec + BitVec.ofNat 64 x.a.d).toNat = x.a.d + lg.i := by
    rw [BitVec.toNat_add, h13]; simp only [BitVec.toNat_ofNat]; omega
  have hZ := szOf_ge lg.L
  have hrb := s.regs.rbp.toBitVec.isLt
  have hbuf := buf_split s.regs.rbx.toBitVec lg.cs.length lg.L (by omega) (by omega)
  have hcell : s.regs.rbx.toBitVec + BitVec.ofNat 64 (4 * lg.cs.length) =
      s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, h13, hcs]; simp only [BitVec.toNat_ofNat]; omega
  simp only [LoopMem, Frame, Pushed, kc_split, kw_split]
  rw [← hS', ← hB', hbuf, hcell]
  xrun hk
  xcallKF2 (show (ctxOpenK V opF2 calleeNeed).Meets 0 (Kraken.Labels.label! "ctx_open") from hc.fv) with
    ({ x with x := lg.y, σ := lg.σ, φ := lg.φ, a := (⟨x.a.d + lg.i, dom2, true⟩ : OA) } : KArgs V OA) (frame := F1)
  case hmem =>
    simp only [kat_unf, kc_split, kw_split]
    rw [← hS', ← hB', hspb]
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs => exact (show _ ∧ _ ∧ _ ∧ _ from ⟨hdx, hn2, ⟨fun _ => rfl, fun _ => rfl⟩, hl2⟩)
  case hxi => trivial
  case hxf => exact AfterOne.first _ _
  case hrep => exact hrep
  case hn => show lg.φ ≤ fuelTop; omega
  case htop => show lg.φ ≤ fuelTop; omega
  case hlo => exact hlim
  case hneed => show x.lo.toNat + calleeNeed + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspb]; exact hneed
  case hacc => exact hacc1
  case hxacc => trivial
  case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hspb]; exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspb]; exact hz16
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (by xany2 hm')))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hq1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    dsimp only at hq1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨hrax1, hl1⟩ := hres1
    obtain ⟨vf, hvf⟩ := view_of_live hl1
    have hf32 := (span_of_viewE hrep1.1 hvf).2.2.2
    have hrv : s1.regs.rax.toBitVec = BitVec.ofNat 64 v1 := (bvn hrax1).symm
    have hacc2 : KAcc V x.S x.B x1 := hacc.of_geom (hgeo.trans hgeo1)
    have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS']; exact hacc2.1.1
    have hw64 : WrOK (s.regs.r14.toBitVec + 64#64) 8 := hSw.sub 64 8 (by omega)
    have hφ64 : (BitVec.ofNat 64 φ1).toNat = φ1 := by
      have : fuelTop < 2 ^ 64 := by decide
      rw [BitVec.toNat_ofNat]; omega
    have hwb : WrOK (s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64) 4 := by
      rw [← hcell]; exact hwz.sub _ 4 (by omega)
    obtain ⟨hv1, hv2, hRest, hfull⟩ := id hat
    have hX : σl.store.Ext σ1.store := hσl.trans hext1
    have hXo : ExtC σl.store (putCtx σ1 (ctxAt (x.a.d + lg.i) v1 lg.σ.store.ctx)).store := (ExtC.of_ext hX).withCtx _
    have hrepo := hc.free.rep (ctxAt (x.a.d + lg.i) v1 lg.σ.store.ctx) hrep1
    have hrun := RunsTo.opened openOK_opF2 (hfull.go (dbH_open hq0 hdom) hσl) (hc.free.strict hrep) hrep.1.wf2 hl2 hq1
    have hv1' := hX.viewE? hv1
    have hv2' := hX.viewE? hv2
    have hc1 := span_of_viewE hrep1.1 hv1'
    have hc2 := span_of_viewE hrep1.1 hv2'
    have hk1 := bv_kids hrep1.1.wf hv1'
    have hk2 := bv_kids hrep1.1.wf hv2'
    have hT1 : T1 < 2 ^ 32 := by omega
    have hT2 : T2 < 2 ^ 32 := by omega
    have hB1 : B1 < 2 ^ 32 := by omega
    have hB2 : B2 < 2 ^ 32 := by omega
    have e1 : x1.img.us.getD ((BitVec.ofNat 64 lg.c1 * 4#64 + 8#64).toNat / 4) 0#32 = BitVec.ofNat 32 B1 := by
      rw [ix4s8 hc1.2.2.2]; exact (bv_word hrep1.1.arena hv1').2
    have e2 : x1.img.us.getD ((BitVec.ofNat 64 lg.c2 * 4#64 + 8#64).toNat / 4) 0#32 = BitVec.ofNat 32 B2 := by
      rw [ix4s8 hc2.2.2.2]; exact (bv_word hrep1.1.arena hv2').2
    obtain ⟨⟨-, hwC, -, -, -⟩, -, -, -, -⟩ := id hacc2
    have hwC' : X86WP.RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB' ▸ hwC
    have hdi : x.a.d + lg.i < 2 ^ 29 := (openOK_opF2.openC hrep.1.wf2 hl2 hq1).1
    have hfix1 : ∀ s' : MachineData, s'.regs.rbp = s.regs.rbp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
        s'.df = false → Kept t s' → Fix V n x t g s' := by
      intro s' e1 e2 e3 e4 e5
      exact ⟨by rw [e1]; exact hrbp, by rw [e2]; exact h14, by rw [e3]; exact h15, e4, e5, hS, hB, hal, hφn, hφt,
        hlim, hge, harea, hacc, hrep0, hva, hvb, hd64⟩
    have hshut : ShutE σ1.store v1 := by
      obtain ⟨-, -, st, kv, -, -, hv, -, -, e⟩ := openOK_opF2.openC hrep.1.wf2 hl2 hq1
      have es : σ1.store = st := by rw [e, nameS_store]
      exact ShutE.fvar hrep1.1.wf (by rw [es]; exact hv)
    have hlive' : ∀ c ∈ lg.cs ++ [BitVec.ofNat 32 v1], ShutE σ1.store c.toNat := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact (hlive c hc).ext hext1
      · rw [List.mem_singleton.mp hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf32]; exact hshut
    have hlen : (lg.cs ++ [BitVec.ofNat 32 v1]).length = lg.i + 1 := by
      rw [List.length_append, hcs]; rfl
    have hfvs : fvsOf (lg.cs ++ [BitVec.ofNat 32 v1]) = (fvsOf lg.cs).push v1 := by
      rw [fvsOf_push, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf32]
    have h13' : s.regs.r13.toBitVec.toNat + 1 < 2 ^ 64 := by omega
    have hr1 : (s.regs.r13.toBitVec + 1#64).toNat = lg.i + 1 := by
      rw [BitVec.toNat_add, h13]; simp only [BitVec.toNat_ofNat]; omega
    have hn1 : (BitVec.ofNat 64 lg.c1).toNat = lg.c1 := by rw [BitVec.toNat_ofNat]; omega
    have hn2' : (BitVec.ofNat 64 lg.c2).toNat = lg.c2 := by rw [BitVec.toNat_ofNat]; omega
    have f1 : x1.img.us.getD ((BitVec.ofNat 64 lg.c1).toNat + 2) 0#32 = BitVec.ofNat 32 B1 := by
      rw [hn1]; exact (bv_word hrep1.1.arena hv1').2
    have f2 : x1.img.us.getD ((BitVec.ofNat 64 lg.c2).toNat + 2) 0#32 = BitVec.ofNat 32 B2 := by
      rw [hn2']; exact (bv_word hrep1.1.arena hv2').2
    simp only [kat_unf, kc_split, kw_split]
    rw [← hS', ← hB']
    xrun hk
    all_goals (try simp only [e1, e2, sw64 hB1, sw64 hB2, beq_eq_false_iff_ne, ne_eq] at *)
    ·
      xend
      exact rmC.out_end V Exit.GiveUp.exhausted h14 h15 rfl hkept (by xany2 hm)
    ·
      rename_i hfu hlast
      have hφ1 : 1 ≤ φ1 := by
        simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, hφ64] at hfu; exact hfu
      have hiL' : lg.i + 1 = lg.L := by
        have := congrArg BitVec.toNat hlast
        rw [← hr1, ← h12]; exact this
      have hsub : BitVec.ofNat 64 φ1 - 1#64 = BitVec.ofNat 64 (φ1 - 1) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, hφ64]; simp only [BitVec.toNat_ofNat]
        have : fuelTop < 2 ^ 64 := by decide
        omega
      xcut (.inner ⟨lg.L, lg.L, lg.c1, lg.c2, putCtx σ1 (ctxAt (x.a.d + lg.i) v1 lg.σ.store.ctx), x1, φ1 - 1, lg.cs ++ [BitVec.ofNat 32 v1]⟩)
      · refine ⟨⟨hfix1 _ rfl rfl rfl rfl hkept, hsp, hbz, hlb, h12, by rw [hlen, hiL'], hL, hrepo, hgeo.trans hgeo1,
          (hext.snoc hext1).withCtx _, by show φ1 - 1 + lg.L ≤ x.φ; omega, (show KPadsKept x.σ.store σ1.store x.x.img x1.img from KPadsKept.transC hext (.of_ext hext1) hext_pk hext1_pk), hlive', by show x.a.d + lg.L < 2 ^ 64; omega⟩,
          ?_, rfl, by omega, T1, B1, T2, B2, hv1', hv2', ?_⟩
        · show (s.regs.r13.toBitVec + 1#64).toNat = lg.L
          rw [BitVec.toNat_add, h13]; simp only [BitVec.toNat_ofNat]; omega
        · rw [show lg.L - 1 - lg.i = 0 by omega] at hRest
          obtain ⟨w1, w2, hw1, hw2, hnone⟩ := hRest
          have h4 := bpH_ok (lam := g.lam) (hXo.viewE? hw1) (hXo.viewE? hw2)
          rw [hnone] at h4
          show RunsTo _ (full V K n x) (Red.instRevF2 B1 (fvsOf (lg.cs ++ [BitVec.ofNat 32 v1])) >>= fun b₁ =>
            Red.instRevF2 B2 (fvsOf (lg.cs ++ [BitVec.ofNat 32 v1])) >>= fun b₂ => defeqBindersInnerH (K x.fe n x.e) g.lam (x.a.d + (lg.L - 1)) b₁ b₂) _
          rw [hfvs, show lg.L - 1 = lg.i by omega]
          exact hrun.go (level_none h4) (Store.Ext.refl _)
      · show m ⊨ LoopMem V x R ra t g _ _ _
        refine mkfv_mem V (u := BitVec.ofNat 64 dom2) ?_
        simp only [Frame, Pushed, kc_split, kw_split]
        rw [← hS', ← hB']
        rw [hspb, ← hcell, hrv, sw32, hsub] at hm
        xsep hm
      · show 1 < 8 * (lg.L - lg.i) + 2
        omega
    ·
      rename_i hfu hlast
      have hφ1 : 1 ≤ φ1 := by
        simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, hφ64] at hfu; exact hfu
      have hiL' : lg.i + 1 ≠ lg.L := by
        intro h; apply hlast
        apply BitVec.eq_of_toNat_eq
        show (s.regs.r13.toBitVec + 1#64).toNat = s.regs.r12.toBitVec.toNat
        rw [hr1, h12]; exact h
      have hsub : BitVec.ofNat 64 φ1 - 1#64 = BitVec.ofNat 64 (φ1 - 1) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, hφ64]; simp only [BitVec.toNat_ofNat]
        have : fuelTop < 2 ^ 64 := by decide
        omega
      rw [show lg.L - 1 - lg.i = (lg.L - 1 - (lg.i + 1)) + 1 by omega] at hRest
      obtain ⟨t1, b1, t2, b2, hw1, hw2, hR'⟩ := hRest
      xcut (.level ⟨lg.L, lg.i + 1, B1, B2, putCtx σ1 (ctxAt (x.a.d + lg.i) v1 lg.σ.store.ctx), x1, φ1 - 1, lg.cs ++ [BitVec.ofNat 32 v1]⟩)
      · refine ⟨⟨hfix1 _ rfl rfl rfl rfl hkept, hsp, hbz, hlb, h12, hlen, hL, hrepo, hgeo.trans hgeo1,
          (hext.snoc hext1).withCtx _, by show φ1 - 1 + (lg.i + 1) ≤ x.φ; omega, (show KPadsKept x.σ.store σ1.store x.x.img x1.img from KPadsKept.transC hext (.of_ext hext1) hext_pk hext1_pk), hlive', by show x.a.d + (lg.i + 1) < 2 ^ 64; omega⟩,
          ?_, by first | trivial | omega, by show lg.i + 1 < lg.L; omega, t1, b1, t2, b2, hX.viewE? hw1, hX.viewE? hw2, Rest.ext hXo hR', ?_⟩
        · show (s.regs.r13.toBitVec + 1#64).toNat = lg.i + 1
          rw [BitVec.toNat_add, h13]; simp only [BitVec.toNat_ofNat]; omega
        · have h4 := bpH_ok (lam := g.lam) (hXo.viewE? hw1) (hXo.viewE? hw2)
          rw [bpN_bv] at h4
          show RunsTo _ (full V K n x) (defeqBindersHF2 (K x.fe n x.e) g.lam (bindersFuel - (lg.i + 1)) (x.a.d + (lg.i + 1))
            (fvsOf (lg.cs ++ [BitVec.ofNat 32 v1])) t1 b1 t2 b2) _
          rw [show bindersFuel - lg.i = (bindersFuel - (lg.i + 1)) + 1 by rw [bindersFuel_val]; omega] at hrun
          rw [hfvs, ← Nat.add_assoc]
          exact hrun.go (level_some h4) (Store.Ext.refl _)
      · show m ⊨ LoopMem V x R ra t g _ _ _
        refine mkfv_mem V (u := BitVec.ofNat 64 dom2) ?_
        simp only [Frame, Pushed, kc_split, kw_split]
        rw [← hS', ← hB']
        rw [hspb, ← hcell, hrv, sw32, hsub, f1, f2, sw64 hB1, sw64 hB2] at hm
        xsep hm
      · show 8 * (lg.L - (lg.i + 1)) + 4 < 8 * (lg.L - lg.i) + 2
        omega

end ConLecheX86.F2.Prove.F7.Binders
