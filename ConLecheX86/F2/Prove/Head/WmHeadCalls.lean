import ConLecheX86.F2.Prove.Head.WmHeadSeam
import ConLecheX86.F2.Prove.Head.WmHeadStep
import ConLecheX86.F2.Prove.Head.WmHeadCall
import ConLecheX86.F2.Prove.Head.WmHeadPut
import ConLecheX86.F2.Prove.F11.Strict.M3c
import ConLecheX86.F2.Prove.F11.Strict.PropPW
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH resH HFD)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.WmHead

section

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {num : EnvV → Handle → Nat}
variable {n : Nat} {y : KArgs (KView.withEnv W) HA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}

/-- What a call keeps of the binders, the term under way and the arguments. -/
structure Aft (y : KArgs (KView.withEnv W) HA) (b : BitVec 64) (g : HG W) (Q E : Handle) (ts vs as : List Handle) (s : MachineData) : Prop where
  o : Open y g Q ts vs E s
  a : Args b g as

theorem Aft.step {g : HG W} {Q E : Handle} {ts vs as : List Handle} {s q : MachineData} (h : Aft y b g Q E ts vs as s) (hwf : g.σ.store.WF) (hs : g.σ.strict = false) {α : Type} {c : RM α}
    (hst : ConLecheX86.Prove.F11.Strict.St (y.a.d + vs.length) c) {r : α} {σ' : RState} (hr : c g.σ = .ok (r, σ')) (hx : g.σ.store.Ext σ'.store) (x' : KImg (KView.withEnv W)) (φ' : Nat)
    (h1 : q.regs.rbx = s.regs.rbx) (h2 : q.regs.r12 = s.regs.r12) : Aft y b (g.step σ' x' φ') Q E ts vs as q where
  o := { binds := h.o.binds.move (hst _ _ _ hs hr).1 hx rfl rfl
         pos := h.o.pos, w80 := h.o.w80, rbx := by rw [h1]; exact h.o.rbx, r12 := by rw [h2]; exact h.o.r12, liveE := h.o.liveE.ext hx }
  a := { le8 := h.a.le8, aw := h.a.aw, live := fun a ha => (h.a.live a ha).ext hx
         rng := fun a ha => by
           obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp (ConLecheX86.F2.Prove.F7.Infer.Body.App.dec_of_live hwf (h.a.live a ha))
           obtain ⟨ent, hent⟩ := ConLecheX86.F2.Prove.Walk.nodes_of_decodeE hX
           exact (ConLecheX86.F2.Prove.Walk.lbr_ext hx hent).trans (h.a.rng a ha) }

theorem Aft.regs {g : HG W} {Q E : Handle} {ts vs as : List Handle} {s q : MachineData} (h : Aft y b g Q E ts vs as s) (h1 : q.regs.rbx = s.regs.rbx) (h2 : q.regs.r12 = s.regs.r12) :
    Aft y b g Q E ts vs as q := ⟨{ h.o with rbx := by rw [h1]; exact h.o.rbx, r12 := by rw [h2]; exact h.o.r12 }, h.a⟩

omit [XHost] in
/-- The last `m` arguments in the frame's units. -/
theorem last_units {L : List (BitVec 32)} {as : List Handle} {m : Nat} (h8 : as.length ≤ 8) (hm : m ≤ as.length) (haw : L.drop (8 - as.length) = as.map (BitVec.ofNat 32)) :
    L.drop (8 - m) = (as.drop (as.length - m)).map (BitVec.ofNat 32) := by
  rw [show 8 - m = 8 - as.length + (as.length - m) by omega, ← List.drop_drop, haw, List.map_drop]

set_option maxHeartbeats 16000000 in
/-- **The three calls.** -/
theorem r_calls {k : Nat} (hk : XInfixAt code k) (hcf : CtxFree (KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e))
    (hcv : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at")) {nma : Nat} (hnma : nma + 144 ≤ hNeed)
    (han : (WhnfCore.mkAppNK W nma).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")) : HeadCalls K num k n y R ra t b := by
  intro g Q E ts vs j h as mb s nm us cv val hint hC hO hA hj hw8 hw88 hml hE0 hP hax hr13 hcore
  have hok := hC.rep.1
  have h8 := hA.le8
  have hT := t.regs.rsp.toBitVec.isLt
  have hs0 := hcf.strict hC.rep
  have hv0 := hP.view
  have hpiece := hP.piece
  have hh32 : h < 2 ^ 32 := by
    have hl : LiveE g.σ.store h := by show (g.σ.store.viewE? h).isSome = true; rw [hv0]; rfl
    exact hl.lt32 hok.wf
  have hAft : Aft y b g Q E ts vs as s := ⟨hO, hA⟩
  have hF := hC.facts
  have hwb : WrOK s.regs.rbp.toBitVec 136 := by rw [hC.rbp]; exact hF.fr
  have hmb : (BitVec.ofNat 64 mb).toNat = mb := by rw [BitVec.toNat_ofNat]; omega
  have hcells : ∀ g' : HG W, HMem y R ra t b g' = ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g'.x.img.us ∗ ConLecheX86.F2.Prove.F7.Infer.Body.Bind.BRest (KView.withEnv W) y.S s.regs.r15.toBitVec g'.x) ∗ KnotWords y.S y.lim g'.φ y.e ∗
      memRegion y.lo (s.regs.rbp.toBitVec.toNat - y.lo.toNat) ∗ Loc s.regs.rbp.toBitVec y.a.d g' ∗ Saved ra t ∗ R) := fun g' => by
    rw [hC.rbp, hF.h15, hmem_eq]
  have hcount : ((s.regs.rbp.toBitVec + 80#64 - s.regs.r13.toBitVec) >>> 2 - g.w88).toNat = as.length - mb := by
    have h1 := argAt_up b h8 (Nat.le_refl as.length)
    rw [Nat.sub_self] at h1
    have h2 : s.regs.rbp.toBitVec + 80#64 = argAt b as.length + BitVec.ofNat 64 (4 * as.length) := by rw [hC.rbp, ← h1]; rfl
    have h3 := argAt_count (argAt b as.length) h8
    rw [h2, hr13, BitVec.toNat_sub, h3, hw88, hmb]; omega
  unfold h5b
  xstep 1
  refine wpS_callH (hC.same rfl rfl hC.df rfl rfl) (by xtgt) hcv ({ k := h } : ConLecheX86.Prove.F5c.CK) (X := Loc b y.a.d g) (emp_sepConj _).symm
    ⟨ConLecheX86.Prove.F7.zx32 hax hh32, nm, us, hv0⟩ hF.ftop (by decide) trivial ?_ (fun ra' a' s' hg hm => Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg hC.r14 hC.r15 Kept.intro hm)))
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hCa hext1
  obtain ⟨hr1, hl1'⟩ := hres1
  replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
  replace hm1 : constValHF2 y.fe h g.σ = .ok (v1, σ1) := hm1
  have hAa := hAft.step (q := afterCall _ s1) hok.wf hs0 (ConLecheX86.F2.Prove.F11.Strict.M3c.st_constValH y.fe (ConLecheX86.F2.Prove.F11.Strict.PropPW.st_instLevelParamsH) h) hm1 hext1 x1 φ1 rfl rfl
  have hFa := hCa.facts
  have hok1 := hCa.rep.1
  have hv32 : v1 < 2 ^ 32 := hl1'.lt32 hok1.wf
  obtain ⟨e1, he1⟩ := Option.isSome_iff_exists.1 hl1'
  obtain ⟨-, -, -, hv3, -⟩ := F2.Prove.F5.Spine.live_facts hok1 he1
  have hBa : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hFa.bw
  have hra1 : s1.regs.rax.toBitVec.toNat < x1.img.us.length := by
    have e : (g.step σ1 x1 φ1).x.img.us.length = x1.img.us.length := rfl
    rw [hr1]; omega
  rw [hcells]
  simp only [Loc]
  xrun hk
  ·
    have hz : (BitVec.setWidth 16 (x1.img.us.getD s1.regs.rax.toBitVec.toNat 0#32 >>> 16) == 0#16) = false := by assumption
    rw [hr1] at hz
    have hvo := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok1 he1 hz
    xcut (.close (HG.step g σ1 x1 φ1) Q E ts vs)
    case pre => exact ⟨hCa.same rfl rfl rfl rfl rfl, { hAa.o with rbx := hAa.o.rbx, r12 := hAa.o.r12 }, hcore.trans (under_congr (steps_value_open hE0 hpiece hm1 hvo))⟩
    case mem => rw [hcells]; simp only [Loc]; xsep hm
    case meas => show 50 < 100 + 32 * j + 20; omega
  have hz : BitVec.setWidth 16 (x1.img.us.getD s1.regs.rax.toBitVec.toNat 0#32 >>> 16) = 0#16 := by assumption
  rw [hr1] at hz
  have hvc := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok1 he1 hz
  refine wp_ent (P' := HMem y R ra t b (HG.step g σ1 x1 φ1)) (by rw [hcells]; simp only [Loc]; xent) ?_
  refine wpS_mkn (hCa.same rfl rfl rfl rfl rfl) (by xtgt) han hnma hAa.a (p := 0) (c := as.length - mb) (by omega) hl1' (ConLecheX86.Prove.F7.zx32 hr1 hv32) (by rw [Nat.sub_zero]; exact hr13) rfl hcount ?_
    (fun ra' a' s' hg hm => Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg hC.r14 hC.r15 Kept.intro hm)))
  intro s2 C σ2 x2 φ2 hm2 hr2 hl2' hCb hext2
  have hAb := (hAa.regs (q := afterCall _ s1) rfl rfl).step (q := afterCall _ s2) hok1.wf (hcf.strict hCa.rep) (ConLecheX86.F2.Prove.F11.Strict.M3a.st_Red_mkAppRange _ _ _ _) hm2 hext2 x2 φ2 rfl rfl
  rw [List.drop_zero] at hm2
  have hplen : (as.take (as.length - mb)).length = as.length - mb := by rw [List.length_take]; omega
  have hm2' : Red.mkAppRangeF2 v1 (as.take (as.length - mb)).toArray 0 (as.take (as.length - mb)).length σ1 = .ok (C, σ2) := by rw [hplen]; exact hm2
  have hFb := hCb.facts
  have hC32 : C < 2 ^ 32 := hl2'.lt32 hCb.rep.1.wf
  have hvs4 := hO.binds.le4
  have hd64 := hO.binds.depth hC.ent.d64
  have hw80 := hO.w80
  rw [hcells]
  simp only [Loc]
  xrun hk
  refine wp_ent (P' := HMem y R ra t b (HG.step (HG.step g σ1 x1 φ1) σ2 x2 φ2)) (by rw [hcells]; simp only [Loc]; xent) ?_
  refine wpS_callH (hCb.same rfl rfl rfl rfl rfl) (by xtgt) hwc (⟨C, false, y.a.d + vs.length⟩ : HFD)
    (X := Loc b y.a.d (HG.step (HG.step g σ1 x1 φ1) σ2 x2 φ2)) (emp_sepConj _).symm ⟨ConLecheX86.Prove.F7.zx32 hr2 hC32, rfl, ?_, hl2'⟩ hFb.rank (by decide) trivial ?_
    (fun ra' a' s' hg hm => Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg hC.r14 hC.r15 Kept.intro hm)))
  · show (g.w80 + BitVec.ofNat 64 y.a.d).toNat = y.a.d + vs.length
    rw [hw80, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  intro s3 w σ3 x3 φ3 hm3 hres3 hCc hext3
  obtain ⟨hr3, hl3'⟩ := hres3
  replace hr3 : s3.regs.rax.toBitVec.toNat = w := hr3
  replace hm3 : (K y.fe n y.e).whnfCore false (y.a.d + vs.length) C σ2 = .ok (w, σ3) := hm3
  have hAc := (hAb.regs (q := afterCall _ s2) rfl rfl).step (q := afterCall _ s3) hCb.rep.1.wf (hcf.strict hCb.rep) ((hSt y.fe y.e).whnfCore false (y.a.d + vs.length) C) hm3 hext3 x3 φ3 rfl rfl
  have hFc := hCc.facts
  have hok3 := hCc.rep.1
  have hw32 : w < 2 ^ 32 := hl3'.lt32 hok3.wf
  obtain ⟨e3, he3⟩ := Option.isSome_iff_exists.1 hl3'
  obtain ⟨-, -, -, hw3, -⟩ := F2.Prove.F5.Spine.live_facts hok3 he3
  have hBc : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := hFc.bw
  have hra3 : s3.regs.rax.toBitVec.toNat < x3.img.us.length := by
    have e : (HG.step (HG.step (HG.step g σ1 x1 φ1) σ2 x2 φ2) σ3 x3 φ3).x.img.us.length = x3.img.us.length := rfl
    rw [hr3]; omega
  rw [hcells]
  simp only [Loc]
  xrun hk
  ·
    have hz : (BitVec.setWidth 16 (x3.img.us.getD s3.regs.rax.toBitVec.toNat 0#32 >>> 16) == 0#16) = false := by assumption
    rw [hr3] at hz
    have hwo := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok3 he3 hz
    xcut (.close (HG.step (HG.step (HG.step g σ1 x1 φ1) σ2 x2 φ2) σ3 x3 φ3) Q E ts vs)
    case pre => exact ⟨hCc.same rfl rfl rfl rfl rfl, { hAc.o with rbx := hAc.o.rbx, r12 := hAc.o.r12 }, hcore.trans (under_congr (steps_answer_open hE0 hpiece hm1 hvc hm2' hm3 hwo))⟩
    case mem => rw [hcells]; simp only [Loc]; xsep hm
    case meas => show 50 < 100 + 32 * j + 20; omega
  have hz : BitVec.setWidth 16 (x3.img.us.getD s3.regs.rax.toBitVec.toNat 0#32 >>> 16) = 0#16 := by assumption
  rw [hr3] at hz
  have hwc0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok3 he3 hz
  have hbl : (as.drop (as.length - mb)).length = mb := by rw [List.length_drop]; omega
  have hplace : s.regs.rbp.toBitVec + 80#64 - g.w88 <<< 2 = argAt b mb := by
    rw [hC.rbp, hw88]
    unfold argAt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  xcut (.take (HG.step (HG.step (HG.step g σ1 x1 φ1) σ2 x2 φ2) σ3 x3 φ3) Q ts vs j w (as.drop (as.length - mb)) 0 w)
  case pre =>
    refine ⟨hCc.same rfl rfl rfl rfl rfl, { hAc.o with rbx := hAc.o.rbx, r12 := ConLecheX86.Prove.F7.zx32 hr3 hw32, liveE := hl3' }, hj, hw8, ⟨by rw [hbl]; omega, ?_, fun a ha => hAc.a.live a (List.mem_of_mem_drop ha),
      fun a ha => hAc.a.rng a (List.mem_of_mem_drop ha)⟩, Nat.zero_le _, rfl, by rw [hbl]; exact hplace, by rw [hbl, Nat.sub_zero]; exact hplace,
      hcore.trans (under_congr (steps_answer hE0 hpiece hm1 hvc hm2' hm3 hwc0))⟩
    rw [hbl]
    exact last_units h8 hml hA.aw
  case mem => rw [hcells]; simp only [Loc]; xsep hm
  case meas => rw [hbl]; show 100 + 32 * j + 10 + (mb - 0) < 100 + 32 * j + 20; omega

end

end ConLecheX86.F2.Prove.Head.WmHead
