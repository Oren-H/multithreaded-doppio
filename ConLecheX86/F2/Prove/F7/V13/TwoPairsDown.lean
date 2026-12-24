import ConLecheX86.F2.Prove.F7.V13.TwoPairsCuts
import ConLecheX86.F2.Prove.F5.Spine2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLecheX86.F2.Prove.F7.V13.DefeqLazy (IsApp InMemR)
open ConLecheX86.F2.Prove.F5.Spine (live_facts app_kids app_of_tag not_app_of_tag unit_zext appFnS_app appArgsAccS_app)

namespace ConLecheX86.F2.Prove.F7.V13.TwoPairs
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem Side.down {st : Store} {a c f u : Handle} {A : List Handle} (hwf : st.WF) (h : Side st a c A) (hv : st.viewE? c = some (.app f u)) : Side st a f (u :: A) := by
  obtain ⟨hf, hu, hlf, hlu⟩ := app_kids hwf hv
  exact ⟨h.fn.trans (appFnS_app hv hf), h.args.trans (appArgsAccS_app hv hf A), hlf, fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hlu
    · exact h.mem z hz⟩

theorem Now.regs {V : KView} {n : Nat} {x : KArgs V HHD} {t : MachineData} {b0 : BitVec 64} {σ : RState} {y : KImg V} {φ : Nat} {s s' : MachineData} (h : Now V n x t b0 σ y φ s)
    (hbx : s'.regs.rbx = s.regs.rbx) (hdf : s'.df = s.df) (hbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) : Now V n x t b0 σ y φ s' :=
  ⟨by rw [hbx]; exact h.bx, by rw [hdf]; exact h.df, Kept.intro, by rw [hbp]; exact h.bp, by rw [h12]; exact h.r12, by rw [h13]; exact h.r13, by rw [h14]; exact h.r14, by rw [h15]; exact h.r15,
    h.fn, h.ft, h.fx, h.rep, h.geo, h.ext, h.pk, h.la, h.lb⟩

variable {T : MachineState → Prop}

set_option maxHeartbeats 4000000 in
theorem r_down {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ0 : RState) (y0 : KImg V) (φ0 : Nat) (aw bw : BitVec 32) (dw b0 : BitVec 64) (hfix : Fix V x t dw b0) (c d : Handle) (A B : List Handle) :
    (cuts V K n x R ra t σ0 y0 φ0 aw bw dw b0).Region T (.down c d A B) := by
  xenter hk
  obtain ⟨N, ⟨f, g, u, v, A', B', rfl, rfl, hvc, hvd, hA, hB⟩, hS, hlen, hdi, hsi⟩ := hpre
  have hok := N.rep.1
  obtain ⟨-, ⟨hc1, -⟩, -, hch, -⟩ := live_facts hok hvc
  obtain ⟨-, ⟨hd1, -⟩, -, hdh, -⟩ := live_facts hok hvd
  obtain ⟨hfc, -, hlf, -⟩ := app_kids hok.wf hvc
  obtain ⟨-, -, hlg, -⟩ := app_kids hok.wf hvd
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨vg, hvg⟩ := Option.isSome_iff_exists.mp hlg
  obtain ⟨htf, -, -, hf2, hf32⟩ := live_facts hok hvf
  obtain ⟨htg, -, -, hg2, hg32⟩ := live_facts hok hvg
  have hacc := hfix.acc.of_geom N.geo
  have hB' : s.regs.r15.toBitVec = x.B := by rw [N.r15]; exact hfix.cells.2
  have hrB : RdOK s.regs.r15.toBitVec (4 * y0.img.us.length) := by rw [hB']; exact hacc.1.2.1
  have hc1' : y0.img.us.getD (c + 1) 0#32 = BitVec.ofNat 32 f := hc1
  have hd1' : y0.img.us.getD (d + 1) 0#32 = BitVec.ofNat 32 g := hd1
  have hb1 : s.regs.rdi.toBitVec.toNat + 1 < y0.img.us.length := by lia
  have hb2 : s.regs.rsi.toBitVec.toNat + 1 < y0.img.us.length := by lia
  have hfv : (BitVec.setWidth 64 (y0.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f := by rw [hdi, hc1']; exact unit_zext hf32
  have hgv : (BitVec.setWidth 64 (y0.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat = g := by rw [hsi, hd1']; exact unit_zext hg32
  have hb3 : (BitVec.setWidth 64 (y0.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < y0.img.us.length := by lia
  have hb4 : (BitVec.setWidth 64 (y0.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat < y0.img.us.length := by lia
  have hA2 := hA.down hok.wf hvc
  have hB2 := hB.down hok.wf hvd
  simp only [PMem]
  rw [kc_split, ← hB', memRegion_zero]
  xrun hk
  ·
    rename_i h5
    rw [hfv] at h5
    have hna := not_app_of_tag htf h5
    xcut (.fin f g (u :: A') (v :: B'))
    · refine ⟨N.regs rfl rfl rfl rfl rfl rfl rfl, ⟨hS.sp, hS.fit, hS.lim⟩, hA2, hB2, hlen, ?_, hfv, hgv⟩
      rintro ⟨⟨f', a', h1⟩, -⟩
      exact hna f' a' (Option.some.inj (hvf.symm.trans h1))
    · simp only [PMem]
      rw [kc_split, ← hB', memRegion_zero]
      xsep hm
    · show b0.toNat + 3 < b0.toNat + 3 + (3 * c + 1)
      lia
  ·
    rename_i h5 h6
    rw [hfv] at h5
    rw [hgv] at h6
    obtain ⟨f', a', rfl⟩ := app_of_tag htf h5
    obtain ⟨g', b', rfl⟩ := app_of_tag htg h6
    xcut (.walk f g (u :: A') (v :: B'))
    · exact ⟨N.regs rfl rfl rfl rfl rfl rfl rfl, ⟨hS.sp, hS.fit, hS.lim⟩, hA2, hB2, hlen, ⟨_, _, hvf⟩, ⟨_, _, hvg⟩, hfv, hgv⟩
    · simp only [PMem]
      rw [kc_split, ← hB', memRegion_zero]
      xsep hm
    · show b0.toNat + 3 + (3 * f + 2) < b0.toNat + 3 + (3 * c + 1)
      lia
  ·
    rename_i h5 h6
    rw [hgv] at h6
    have hna := not_app_of_tag htg h6
    xcut (.fin f g (u :: A') (v :: B'))
    · refine ⟨N.regs rfl rfl rfl rfl rfl rfl rfl, ⟨hS.sp, hS.fit, hS.lim⟩, hA2, hB2, hlen, ?_, hfv, hgv⟩
      rintro ⟨-, ⟨f', a', h1⟩⟩
      exact hna f' a' (Option.some.inj (hvg.symm.trans h1))
    · simp only [PMem]
      rw [kc_split, ← hB', memRegion_zero]
      xsep hm
    · show b0.toNat + 3 < b0.toNat + 3 + (3 * c + 1)
      lia

set_option maxHeartbeats 4000000 in
theorem r_fin {k : Nat} (hk : XInfixAt code k) (n : Nat) (hn1 : 1 ≤ n) (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ0 : RState) (y0 : KImg V) (φ0 : Nat) (aw bw : BitVec 32) (dw b0 : BitVec 64) (hfix : Fix V x t dw b0)
    (haa : IsApp σ0 x.a.a) (hab : IsApp σ0 x.a.b) {h : Handle} (hfa : Red.appFnS σ0.store x.a.a = some h) (hfb : Red.appFnS σ0.store x.a.b = some h) (c d : Handle) (A B : List Handle) :
    (cuts V K n x R ra t σ0 y0 φ0 aw bw dw b0).Region T (.fin c d A B) := by
  xenter hk
  obtain ⟨N, hS, hA, hB, hlen, hend, hdi, hsi⟩ := hpre
  have hwf := N.rep.1.wf
  obtain ⟨fa, ya, hva⟩ := haa
  obtain ⟨fb, yb, hvb⟩ := hab
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hA.live
  obtain ⟨vd, hvd⟩ := Option.isSome_iff_exists.mp hB.live
  have hc32 : c < 2 ^ 32 := LiveE.lt32 N.rep.1.wf2 hA.live
  have hd32 : d < 2 ^ 32 := LiveE.lt32 N.rep.1.wf2 hB.live
  obtain ⟨-, -, LA, -, -, -, hLA, -⟩ := Spine.head_total hwf c hA.live A
  obtain ⟨-, -, LB, -, -, -, hLB, -⟩ := Spine.head_total hwf d hB.live B
  have hrefl' : ∀ z σ, (K x.fe n x.e).defeq x.a.d z z σ = .ok (true, σ) := by
    intro z σ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    exact hrefl _ m _ _ z σ
  have hb0 := b0.isLt
  have hslack : cStackSlack = 331776 := rfl
  have hroom := hfix.lim
  have hlo8 := hfix.lo
  have hal := hfix.al
  have hfit := hS.fit
  have hrn : s.regs.rsp.toBitVec.toNat = b0.toNat - 8 * (Dif A B).length := by rw [hS.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hlim : (Dif A B).length = 0 ∨ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat + 8 := by
    by_cases h0 : Dif A B = []
    · exact .inl (by rw [h0]; rfl)
    · have := hS.lim h0
      exact .inr (by lia)
  have hlo : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hw24 : WrOK (b0 + 24#64) 8 := hfix.wr.sub 24 8 (by decide)
  have hsp := hS.sp
  have hbx := N.bx
  simp only [PMem]
  rw [← hbx] at hw24
  rw [show b0 + 24#64 = s.regs.rbx.toBitVec + 24#64 by rw [hbx], memRegion_zero]
  xrun hk
  ·
    rename_i he
    have hcd : c ≠ d := by
      rintro rfl
      rw [BitVec.eq_of_toNat_eq (hdi.trans hsi.symm), beq_self_eq_true] at he
      exact Bool.noConfusion he
    have hend' : (∀ f y, vc ≠ .app f y) ∨ ∀ f y, vd ≠ .app f y := by
      by_cases h1 : IsApp σ0 c
      · exact .inr fun f y e => hend ⟨h1, f, y, by rw [hvd, e]⟩
      · exact .inl fun f y e => h1 ⟨f, y, by rw [hvc, e]⟩
    have hM : Dst V K n x σ0 = M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b σ0 :=
      stuck_len hva hvb (hA.args.trans hLA) (hB.args.trans hLB) (ends_ne hwf hvc hvd (hA.fn.symm.trans hfa) (hB.fn.symm.trans hfb) hcd hend' hlen hLA hLB)
    xcut (.no σ0 y0 φ0)
    · exact ⟨N.regs rfl rfl rfl rfl rfl rfl rfl, hM⟩
    · refine SepProp.Satisfies.mono (PMem.back V (C := memRegion (b0 + 24#64) 8) (p := s.regs.rsp.toBitVec) (pd := 0) (ps := Dif A B) (entails_refl _) (by lia) (by lia)) ?_
      simp only [PMem]
      rw [memRegion_zero, ← hbx]
      rw [← hbx] at hm
      xsep hm
    · show 1 < b0.toNat + 3
      lia
  ·
    rename_i he _
    have hcd : c = d := by
      have h1 := congrArg BitVec.toNat he
      rwa [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi, hsi, Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt hd32] at h1
    subst hcd
    have hna : ∀ f y, vc ≠ .app f y := fun f y e => hend ⟨⟨f, y, by rw [hvc, e]⟩, ⟨f, y, by rw [hvc, e]⟩⟩
    obtain ⟨eA, eB⟩ := ends_same hvc hna A B
    have hp := DefeqStuck.DsAppApp.and_m16_toNat s.regs.rsp.toBitVec
    have e1 : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
        memRegion x.lo ((s.regs.rsp.toBitVec &&& 18446744073709551600#64).toNat - x.lo.toNat) ∗ memRegion (s.regs.rsp.toBitVec &&& 18446744073709551600#64) (s.regs.rsp.toBitVec.toNat % 16) := by
      rw [show s.regs.rsp.toBitVec.toNat - x.lo.toNat = ((s.regs.rsp.toBitVec &&& 18446744073709551600#64).toNat - x.lo.toNat) + s.regs.rsp.toBitVec.toNat % 16 by lia,
        memRegion_split _ _ _ (by lia)]
      congr 2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    xcut (.loop σ0 y0 φ0 (Dif A B) (Dif A B) (s.regs.rsp.toBitVec &&& 18446744073709551600#64) (s.regs.rsp.toBitVec.toNat % 16))
    · refine ⟨N.regs rfl rfl rfl rfl rfl rfl rfl, rfl, by lia, by lia, by lia, fun h0 => ?_, by lia, List.suffix_refl _, fun v σ' hr => ?_, fun q hq => ?_⟩
      · have := hS.lim h0
        lia
      · exact stuck_dif hrefl' hva hvb hfa hfb (hA.args.trans eA) (hB.args.trans eB) hlen hr
      · obtain ⟨h1, h2⟩ := dif_mem A B q hq
        exact ⟨hA.mem _ h1, hB.mem _ h2⟩
    · simp only [PMem]
      rw [e1, ← hsp, ← hbx] at hm
      rw [← hsp, ← hbx]
      xsep hm
    · show 2 + (Dif A B).length < b0.toNat + 3
      lia

end ConLecheX86.F2.Prove.F7.V13.TwoPairs
