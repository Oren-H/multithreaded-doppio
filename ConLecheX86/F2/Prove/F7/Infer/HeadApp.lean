import ConLecheX86.F2.Prove.F7.Infer.HeadCuts
import ConLecheX86.F2.Prove.F7.Infer.RawEnd
import ConLecheX86.F2.Prove.F7.Infer.HeadMark
import ConLecheX86.F2.Prove.F7.Infer.AppApp
import ConLecheX86.F2.Prove.F7.Infer.AppSl
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
import ConLecheX86.F2.Prove.UwL.RCBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.Head (rawF)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

omit [XHost] in
/-- A run of the model's knot at a term with a kept type. -/
theorem head_kept_run {n : Nat} {putT : EnvV → Bool → Handle → Handle → RM Unit}
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L rawF e (K fe f e) fe d i) i)
    (fe : EnvV) (d : Nat) (i r : Handle) (σ : RState) (h1 : 1 ≤ n) (h : probeT fe false i σ = .ok (some r, σ)) : (K fe n false).infer d i σ = .ok (r, σ) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  rw [hK]; exact ConLecheX86.Prove.F7.Infer.Entry.slotI_hit h

set_option maxHeartbeats 4000000 in
/-- **`infer_body__app`**: the spine is pushed, the frame made, and the text chooses how the head's type is found. -/
theorem r_app {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hn1 : 1 ≤ n)
    (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      ConLecheX86.Prove.F7.Infer.Entry.slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L rawF e (K fe f e) fe d i) i)
    (hCW : ConstWords W probeT)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE)
    (hv : ∃ f a, v = .app f a) :
    (ecuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) .app := by
  obtain ⟨f0, a0, rfl⟩ := hv
  xenter hk
  obtain ⟨hsp0, hdf, hkept, h14, h15, hbx, h12, h13, hax, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hv0, hrep, hacc⟩ := hpre
  delta ArmMem at hmem ⊢
  simp only [KCells_eq] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp0]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega
  have hwB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14' ▸ hacc.1.1
  rw [← hsp0, ← h15', ← h14', knotWords_eq]
  have hlv0 : LiveE y.σ.store y.a.i := by unfold LiveE; rw [hv0]; rfl
  have hwr : WrOK y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) := harea.2.2.within (by
    rw [BitVec.sub_self, BitVec.toNat_zero]; unfold cStackSlack at hslack; omega)
  xrun hk stops ["infer_body__sp"]
  refine ConLecheX86.Hand.Prove.F5.SpWalkR.sp_exit (hb_b27s hk) (hb_b27t3 hk) (hb_b27t2 hk) (hb_b27t1 hk)
    (hb_b27k hk) rfl (he_b27k k) ⟨y.σ.store, y.x.img, y.a.i⟩ y.lo y.lim
    (KRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) s.regs.r14.toBitVec s.regs.r15.toBitVec y.x ∗
      (ConLecheX86.Prove.F7.FuelCell s.regs.r14.toBitVec y.φ ∗ TowerCell s.regs.r14.toBitVec y.e) ∗ (BFrame ra t ∗ R))
    (zx32 hbx hi32) ⟨f0, a0, hv0⟩ hok (RdOK.within hwB (by simp)) hwS
    (by unfold cStackSlack at hslack; omega)
    (by show y.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack; omega) hwr
    (fun m hm => SepProp.Satisfies.mono (by xent) hm) ?_ ?_
  ·
    intro s' hK' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted
      (hK'.2.2.2.2.2.2.2.2.2.2.1.trans h14) (hK'.2.2.2.2.2.2.2.2.2.2.2.1.trans h15)
      (hK'.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hdf) Kept.intro (end_any hm' (by xent))))
  intro s1 args hd hargs hnum hfn hlhd hdih hle hrsiT hloq hrspT hlimT
  simp only at hrsiT hrspT hargs hnum hfn hlhd hle
  xstep 1
  xstep 1
  xstep 1
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) Kept.intro (end_any hm (by xent))
  rename_i hb1
  xstep 1
  have hQ := s1.regs.rsi.toBitVec.isLt
  have hW := s1.regs.rsp.toBitVec.isLt
  have hlimW : y.lim.toNat ≤ s1.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hb1
    omega
  have h48x : y.lo.toNat + 48 ≤ s1.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have e1 : s.regs.rsp.toBitVec - s1.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * args.length) :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e2 := shr2_eq (a := args.length) (by omega)
  have hspN1 : (s1.regs.rsp.toBitVec - 48#64).toNat = s1.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  generalize hspv : s1.regs.rsp.toBitVec - 48#64 = sp at hspN1 ⊢
  generalize hnd : 16 * ((args.length + 3) / 4) + 48 = nd
  rw [buf_split6 (sp := sp) (bp := s1.regs.rsi.toBitVec) (nd := nd) (k := args.length) (by omega) (by omega) (by omega)]
  have hbpE : s1.regs.rsi.toBitVec = sp + BitVec.ofNat 64 (nd - 4 * args.length) :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hAO : ArgsOK y.σ.store args :=
    ⟨fun a ha => (args_live hok.wf hlv0 hargs a ha).lt32 hok.wf, fun a ha => args_live hok.wf hlv0 hargs a ha⟩
  have hGeo : ∀ (q : MachineData), q.regs.rbp.toBitVec = s1.regs.rsi.toBitVec → q.regs.rsp.toBitVec = sp → q.df = false → q.regs.r14 = s.regs.r14 →
      q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 → HdGeo W n y t ⟨args, nd, y.σ, y.x, y.φ⟩ q :=
    fun q b1 b2 b3 b4 b5 b6 =>
      { bp := by rw [b1, b2]; exact hbpE
        sp := by rw [b2]; show sp.toNat + nd = _; omega
        df := b3, kept := Kept.intro, r14 := b4.trans h14, r15 := b5.trans h15, r12 := by rw [b6]; exact h12
        ent := ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩
        nd16 := by show nd % 16 = 0; omega
        ndk := by show 4 * args.length + 48 ≤ nd; omega
        lim := by rw [b2]; omega
        live := hAO, rep := hrep, geo := ConLecheX86.F2.Prove.F7.KGeom.refl _, ext := Store.Ext.refl _, fuel := Nat.le_refl _
        pads := ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, acc := hacc }
  have hApp : HdApp W y args hd := ⟨⟨f0, a0, hv0⟩, hfn, hargs, hlhd, hok.wf⟩
  have hs13 : BitVec.setWidth 32 s.regs.r13.toBitVec = BitVec.ofNat 32 y.a.f.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, h13, BitVec.toNat_ofNat]
  have HQ := fun (_ : Unit) => (⟨h14', h15', hsp0, hs13, e1, e2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  have hw6 : WrOK sp 48 := hwr.within (by
    simp only [BitVec.toNat_sub]; omega)
  clear e1 e2 hspv hbpE hsp0 h14' h15' hs13
  have hdil : s1.regs.rdi.toBitVec.toNat < y.x.img.us.length := by rw [hdih]; exact (live_facts hok hlhd).2.2.2.1
  have hbxl : s.regs.rbx.toBitVec.toNat < y.x.img.us.length := by rw [hbx]; exact (live_facts hok hlv0).2.2.2.1
  have hcap32 : y.x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  refine wpS_ent (P' := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us ∗ (((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
      (((s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat) ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
      (KRest (KView.withEnv W) s.regs.r14.toBitVec s.regs.r15.toBitVec y.x ∗ (memRegion y.lo (sp.toNat - y.lo.toNat) ∗
      ((memRegion sp 8 ∗ (memRegion (sp + 8#64) 8 ∗ (memRegion (sp + 16#64) 8 ∗ (memRegion (sp + 24#64) 8 ∗ (memRegion (sp + 32#64) 8 ∗ (memRegion (sp + 40#64) 8 ∗
        (X86WP.Heap.pointsToWords32 s1.regs.rsi.toBitVec (args.map (BitVec.ofNat 32)) ∗ memRegion (sp + 48#64) (nd - 48 - 4 * args.length)))))))) ∗ (BFrame ra t ∗ R))))))))) ?_ ?_
  · simp only [ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    xent
  have hMemG : ∀ (q : MachineData), q.regs.rbp.toBitVec = s1.regs.rsi.toBitVec → q.regs.rsp.toBitVec = sp →
      (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us ∗ (((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
      (((s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat) ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
      (KRest (KView.withEnv W) s.regs.r14.toBitVec s.regs.r15.toBitVec y.x ∗ (memRegion y.lo (sp.toNat - y.lo.toNat) ∗
      (((sp ↦₆₄ s.regs.rsp.toBitVec) ∗ (((sp + 8#64) ↦₆₄ BitVec.ofNat 64 args.length) ∗ (memRegion (sp + 16#64) 8 ∗ (memRegion (sp + 24#64) 8 ∗ (((sp + 32#64) ↦₆₄ BitVec.ofNat 64 (y.σ.store.lbr y.a.i)) ∗ (memRegion (sp + 40#64) 8 ∗
        (X86WP.Heap.pointsToWords32 s1.regs.rsi.toBitVec (args.map (BitVec.ofNat 32)) ∗ memRegion (sp + 48#64) (nd - 48 - 4 * args.length)))))))) ∗ (BFrame ra t ∗ R)))))))) ⊢
        RawMem W y R ra t ⟨args, nd, y.σ, y.x, y.φ⟩ (y.σ.store.lbr y.a.i) freeW q := by
    intro q b1 b2
    obtain ⟨q14, q15, qsp, -⟩ := HQ ()
    simp only [RawMem, KCells_eq, freeW, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
    rw [b1, b2, ← q14, ← q15, ← qsp]
    xent
  have hf32 : y.a.f.toNat < 2 ^ 32 := by cases y.a.f <;> decide
  have hsi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = y.a.f.toNat := zx32 h13 hf32
  have hRegs : ∀ (q : MachineData), q.regs.rbp.toBitVec = s1.regs.rsi.toBitVec → q.regs.rsp.toBitVec = sp → q.df = false → q.regs.r14 = s.regs.r14 →
      q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 → q.regs.rdi = s1.regs.rdi → q.regs.rsi.toBitVec.toNat = y.a.f.toNat → q.regs.rdx = s.regs.r12 →
      q.regs.r13 = s.regs.r13 → HdRegs W n y t ⟨args, nd, y.φ, hd⟩ q :=
    fun q b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 =>
      { geo := hGeo q b1 b2 b3 b4 b5 b6, app := hApp, rdi := by rw [b7]; exact hdih, rsi := b8, rdx := by rw [b9]; exact h12, r13 := by rw [b10]; exact h13 }
  have hOld : (y.e = false → y.a.f = false → rawHeadH constTyFirst false y.fe y.a.i hd args.length y.σ = .ok (none, y.σ)) →
      OldWay W y args hd := fun h hf => by
    cases he : y.e with
    | true => exact rawHead_eager _
    | false => exact h he hf
  clear hQ hW h48x hlimW hlimT hloq hb1 hle hnum hargs hax hlv0 hrsp htr hspN hwr hal hlimt harea hslack hd64 hi32 hAO hrsiT hrspT hspN1 hnd
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.1 hlhd
  obtain ⟨htb, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok htv
  xstep 4
  rw [(HQ ()).2.2.2.2.1, (HQ ()).2.2.2.2.2]
  xstep 5
  obtain ⟨X, hX⟩ : ∃ X, X = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16))) := ⟨_, rfl⟩
  rw [← hX]
  have hXr : X = BitVec.ofNat 64 (y.σ.store.lbr y.a.i) := by
    rw [hX, hbx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, rng_lbr hok hv0, BitVec.toNat_ofNat]
  clear hX
  subst hXr
  xstep 2
  ·
    rename_i hb
    rw [hdih] at hb
    have hn := ConLecheX86.F2.Prove.UwL.notconst_of_tag (v := tv) fun h => by
      rw [(ConLecheX86.F2.Prove.UwL.tag8_iff htb (by decide)).mpr h] at hb; exact absurd hb (by decide)
    xcut (.hc ⟨args, nd, y.φ, hd⟩)
    · exact ⟨hRegs _ rfl rfl hdf rfl rfl rfl rfl hsi rfl rfl, hOld fun _ _ => rawHead_other htv hn⟩
    · exact Satisfies.mono (entails_trans (by xent) (hMemG _ rfl rfl)) hm
  rename_i hb
  rw [hdih] at hb
  obtain ⟨nm, us, rfl⟩ := ConLecheX86.F2.Prove.UwL.const_of_tag ((ConLecheX86.F2.Prove.UwL.tag8_iff htb (by decide)).mp hb)
  clear hb htb
  obtain ⟨-, -, hd7, -, -, -, -, -⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hok htv
  have hdi7 : s1.regs.rdi.toBitVec.toNat + 7 < y.x.img.us.length := by rw [hdih]; exact hd7
  xstep 3
  ·
    rename_i hb
    rw [(HQ ()).2.2.2.1] at hb
    xcut (.hc ⟨args, nd, y.φ, hd⟩)
    · refine ⟨hRegs _ rfl rfl hdf rfl rfl rfl rfl hsi rfl rfl, hOld fun he hf => ?_⟩
      rw [he, hf] at hb; exact absurd hb (by decide)
    · exact Satisfies.mono (entails_trans (by xent) (hMemG _ rfl rfl)) hm
  rename_i hb
  rw [(HQ ()).2.2.2.1] at hb
  have hef : y.e = false ∧ y.a.f = false := by
    revert hb
    cases y.e <;> cases y.a.f <;> decide
  obtain ⟨he, hf⟩ := hef
  clear hb
  obtain ⟨hk1, hk0⟩ := hCW.kept hrep htv
  have hcty := hCW.cty hrep htv
  xstep 3
  ·
    rename_i hb
    rw [hdih] at hb
    have hne : (y.x.img.us.getD (hd + 4) 0#32).toNat ≠ 0 := fun h0 => by
      have h1 : y.x.img.us.getD (hd + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [h1] at hb; exact absurd hb (by decide)
    obtain ⟨hkt, hpr, hlt⟩ := hk1 hne
    xcut (.hg ⟨args, nd, y.σ, y.x, y.φ⟩ hd (y.x.img.us.getD (hd + 4) 0#32).toNat)
    · refine ⟨hGeo _ rfl rfl hdf rfl rfl rfl, hApp, hOld fun _ _ => rawHead_kept htv hkt, h13, ?_, hlt, ?_⟩
      · show (BitVec.setWidth 64 (y.x.img.us.getD (s1.regs.rdi.toBitVec.toNat + 4) 0#32)).toNat = _
        rw [hdih, BitVec.toNat_setWidth]
        have := (y.x.img.us.getD (hd + 4) 0#32).isLt
        omega
      · rw [ite_eq_right (by rw [hf]; decide), he]
        exact head_kept_run L K probeT hK y.fe y.a.d hd _ y.σ hn1 hpr
    · exact Satisfies.mono (entails_trans (by xent) (hMemG _ rfl rfl)) hm
  rename_i hb
  rw [hdih] at hb
  have hkn := hk0 (by rw [hb]; rfl)
  clear hb hk1 hk0
  xrun hk
  ·
    rename_i hb
    rw [hdih] at hb
    xcut (.raw ⟨args, nd, y.φ, hd⟩)
    · exact ⟨hRegs _ rfl rfl hdf rfl rfl rfl rfl hsi rfl rfl, hbx, hf, he, hkn, hcty.1 (by rw [hb]; rfl), nm, us, htv⟩
    · exact Satisfies.mono (entails_trans (by xent) (hMemG _ rfl rfl)) hm
  ·
    rename_i hb
    rw [hdih] at hb
    xcut (.hc ⟨args, nd, y.φ, hd⟩)
    · refine ⟨hRegs _ rfl rfl hdf rfl rfl rfl rfl hsi rfl rfl, hOld fun _ _ => rawHead_no2 htv hkn fun h => ?_⟩
      have h1 : y.x.img.us.getD (hd + 6) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [hcty.2 h.2.2]; rfl)
      rw [h1] at hb; exact absurd hb (by decide)
    · exact Satisfies.mono (entails_trans (by xent) (hMemG _ rfl rfl)) hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
