import ConLecheX86.F2.Prove.Head.RPkFrame
import ConLecheX86.F2.Prove.F5.Spine2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- **The value kept at a constant's node** (unit 7) is the state's. -/
def KeptOne [XHost] (W : KView) : Prop :=
  ∀ {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} {h n us : Handle}, KRep (KView.withEnv W) fe x σ → σ.store.viewE? h = some (.const n us) →
    σ.constVal.get? h = (if (x.img.us.getD (h + 7) 0#32).toNat = 0 then none else some (x.img.us.getD (h + 7) 0#32).toNat) ∧
      ∀ v, σ.constVal.get? h = some v → LiveE σ.store v

theorem tag8_of {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) :
    BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
  have h1 : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e v)) := ConLecheX86.F2.Prove.F7.Infer.Body.App.tag_val hok.arena hv
  have h2 := congrArg BitVec.toNat h1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2 ⊢
  have h3 : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
  omega

/-- An application's node: its function's unit; the function lies below it and is live. -/
theorem app_fn {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    h + 3 ≤ img.us.length ∧ img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ f < h ∧ LiveE st f ∧ h < 2 ^ 32 := by
  obtain ⟨-, hF, h2, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hF' : img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 a := hF
  obtain ⟨k2, -, k1, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  exact ⟨by simpa [Node.units, Node.small, Node.words] using hend, hF'.1, k2, k1, h32⟩

/-- The head of an application's spine is its function's. -/
theorem appFnS_app {st : Store} {h f a : Nat} (hv : st.viewE? h = some (.app f a)) (hf : f < h) : Red.appFnS st h = Red.appFnS st f := by
  rw [Red.appFnS.eq_def, hv]
  simp only
  rw [ite_eq_left hf]

theorem appFnS_self {st : Store} {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) (hn : ∀ f a, v ≠ .app f a) : Red.appFnS st h = some h := by
  rw [Red.appFnS.eq_def, hv]
  cases v <;> first | rfl | (exact absurd rfl (hn _ _))

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- What the frame's way asks of the state, beside the registers: the projection at the head, the area, the counter, the header. -/
structure PkOK (n : Nat) (y : KArgs (KView.withEnv W) RunA) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns) (b : BitVec 64) (g' : G W)
    (S : Handle) (i : Nat) (x : Handle) : Prop where
  v : g'.σ.store.viewE? g'.s.t = some (.proj S i x)
  x : LiveE g'.σ.store x
  A : g'.s.A.Wf
  c : g'.s.c ≤ 4096
  hw : HwOK (runP K C n y) b .pk g'.s g'.w
  nt : g'.w.nt = 0#64
  /-- no rank's run: such a run hands a projection over -/
  md : g'.s.mode ≠ 1

/-- The callees of a projection's step. -/
structure PkCallees (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns) (n ns : Nat) : Prop where
  wc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")
  seen : (seenK W K C ns n).Meets 0 (Kraken.Labels.label! "kr_x_seen_by")
  hns : ns + 48 ≤ cStackSlack
  kept : KeptOne W

theorem pkHead_ok {σ : RState} {x h : Handle} {v : NodeE} (hh : Red.appFnS σ.store x = some h) (hv : σ.store.viewE? h = some v) :
    pkHead x σ = .ok ((match v with | .proj .. => true | .const .. => (σ.constVal.get? h).isSome | _ => false), σ) := by
  unfold pkHead
  rw [runBind (ConLecheX86.Link.Red.appFn_ok.2 ⟨hh, rfl⟩), runBind (ConLecheX86.Link.Red.view_ok.2 ⟨hv, rfl⟩)]
  cases v <;> rfl

set_option maxHeartbeats 3200000 in
/-- **`wm_run__pk_h`**: the head `hd` of the structure's spine in `edx`. -/
theorem pk_h_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) {ns : Nat} (H : PkCallees W K C n ns) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (q : MachineData) {S x : Handle} {i : Nat} (hp : PkOK n y K C b g' S i x) {hd : Nat}
    (hh : Red.appFnS g'.σ.store x = some hd) (hl : LiveE g'.σ.store hd)
    (hw : FWay L K C n y t b l g (pkHead x >>= pkRest (runP K C n y) g'.s i x) g' q) (hhd : HdR b g'.s q) (hdx : q.regs.rdx.toBitVec.toNat = hd) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__pk_h") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hAc, hA2⟩ := hw.regs h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨-, h3, -, -, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hw.rep.1 hl
  have ht := tag8_of hw.rep.1 hv
  rw [← hdx] at ht
  obtain rfl := hw.rbp
  have hvt : LiveE g'.σ.store g'.s.t := by rw [LiveE, hp.v]; rfl
  have hback : ∀ m, SepProp.Satisfies ((X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec g'.x.img.us ∗ ConLecheX86.F2.Prove.F7.Infer.Body.App.KRest (KView.withEnv W) y.S q.regs.r15.toBitVec g'.x) ∗
      KnotWords y.S y.lim g'.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
      (HwC q.regs.rbp.toBitVec g'.w ∗ AreaC q.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)) m → SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec g') m := by
    intro m hm'
    simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]; rw [← h15]; exact hm'
  have hT : ∀ q' : MachineData, q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = q.df ∧ q'.regs.r14 = q.regs.r14 ∧ q'.regs.r15 = q.regs.r15 ∧
      q'.regs.rbx = q.regs.rbx ∧ q'.regs.r13 = q.regs.r13 ∧ q'.regs.r12 = q.regs.r12 → pkHead x g'.σ = .ok (true, g'.σ) →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t q.regs.rbp.toBitVec M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__pk_q") q'
        (SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec g')) := by
    rintro q' ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ hb
    exact pk_q_runs hk hkp hf H.wc H.seen H.hns hpost h hm g' q' hp.v hp.x
      (hw.next (s' := g'.s) (w' := g'.w) (runBind hb) ⟨e1, e2, by rw [e3]; exact hw.df, e4, e5⟩)
      ⟨by rw [e6]; exact hhd.1, by rw [e7]; exact hhd.2.1, by rw [e8]; exact hhd.2.2⟩ hp.A hp.c hp.hw hp.nt hp.md
  have hO : ∀ q' : MachineData, q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = q.df ∧ q'.regs.r14 = q.regs.r14 ∧ q'.regs.r15 = q.regs.r15 ∧
      q'.regs.rbx = q.regs.rbx ∧ q'.regs.r13 = q.regs.r13 ∧ q'.regs.r12 = q.regs.r12 → pkHead x g'.σ = .ok (false, g'.σ) →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t q.regs.rbp.toBitVec M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__pk_old") q'
        (SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec g')) := by
    rintro q' ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ hb
    refine pk_old_runs hk hkp hf H.wc hpost h hm g' q'
      (hw.next (s' := g'.s) (w' := g'.w) ((runBind hb).trans ?_) ⟨e1, e2, by rw [e3]; exact hw.df, e4, e5⟩) hvt
      ⟨by rw [e6]; exact hhd.1, by rw [e7]; exact hhd.2.1, by rw [e8]; exact hhd.2.2⟩ hp.c hp.hw hp.nt
    unfold pkRest; rw [ite_eq_right (by simp)]; rfl
  have hpk := pkHead_ok hh hv
  simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq] at hm0
  rw [← h15] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__pk_q", "wm_run__pk_old"]
  case ht =>
    rename_i hz
    rw [ht] at hz
    refine ExitS_mono hback (hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_)
    rw [hpk]; cases v <;> first | rfl | (exfalso; revert hz; simp [tagOf]; done)
  case ht =>
    rename_i hz1 hz2
    rw [ht] at hz1 hz2
    refine ExitS_mono hback (hO _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_)
    rw [hpk]; cases v <;> first | rfl | (exfalso; revert hz1 hz2; simp [tagOf]; done)
  rename_i hz1 hz2
  rw [ht] at hz1 hz2
  obtain ⟨nm, us, rfl⟩ : ∃ nm us, v = .const nm us := by
    cases v <;> first | exact ⟨_, _, rfl⟩ | (exfalso; revert hz2; simp [tagOf]; done)
  obtain ⟨-, -, -, hend, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hw.rep.1 hv
  have h8 : hd + 8 ≤ g'.x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hend
  have h7 : q.regs.rdx.toBitVec.toNat + 7 < g'.x.img.us.length := by rw [hdx]; omega
  obtain ⟨hkv, -⟩ := H.kept hw.rep hv
  rw [← hdx] at hkv
  xrun hk stops ["wm_run__pk_q", "wm_run__pk_old"]
  case ht =>
    rename_i hz
    refine ExitS_mono hback (hO _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_)
    rw [hpk]
    show Except.ok ((g'.σ.constVal.get? hd).isSome, g'.σ) = _
    rw [← hdx, hkv, hz]; rfl
  case h.h.hf.h.hf.h.hf =>
    rename_i hz
    refine ExitS_mono hback (hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_)
    rw [hpk]
    show Except.ok ((g'.σ.constVal.get? hd).isSome, g'.σ) = _
    have hne : (g'.x.img.us.getD (q.regs.rdx.toBitVec.toNat + 7) 0#32).toNat ≠ 0 := by
      intro e
      have : g'.x.img.us.getD (q.regs.rdx.toBitVec.toNat + 7) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
      rw [this] at hz; exact absurd hz (by decide)
    rw [← hdx, hkv, ite_eq_right hne]; rfl

set_option maxHeartbeats 3200000 in
/-- **`wm_run__pk_l`**: the spine is walked from an application `h` in `edx` to its head. -/
theorem pk_l_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) {ns : Nat} (H : PkCallees W K C n ns) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) {S x : Handle} {i : Nat} (hp : PkOK n y K C b g' S i x) (e : Nat) :
    ∀ (f a : Nat) (q : MachineData), g'.σ.store.viewE? e = some (.app f a) → Red.appFnS g'.σ.store x = Red.appFnS g'.σ.store e →
      FWay L K C n y t b l g (pkHead x >>= pkRest (runP K C n y) g'.s i x) g' q → HdR b g'.s q → q.regs.rdx.toBitVec.toNat = e →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__pk_l") q
        (SepProp.Satisfies (Mem y R ra t b g')) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
  intro f a q hv hx hw hhd hdx
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hAc, hA2⟩ := hw.regs h
  obtain ⟨h3, hu1, hfe, hfl, he32⟩ := app_fn hw.rep.1 hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hfl
  have hf32 : f < 2 ^ 32 := Nat.lt_trans hfe he32
  obtain ⟨-, hf3, -, -, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hw.rep.1 hfl
  have hd1 : q.regs.rdx.toBitVec.toNat + 1 < g'.x.img.us.length := by rw [hdx]; omega
  have hnew : (BitVec.setWidth 64 (g'.x.img.us.getD (q.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hf32 (by decide))
  have ht := tag8_of hw.rep.1 hvf
  rw [← hnew] at ht
  have hbd : (BitVec.setWidth 64 (g'.x.img.us.getD (q.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat < g'.x.img.us.length := by rw [hnew]; omega
  have hxf : Red.appFnS g'.σ.store x = Red.appFnS g'.σ.store f := hx.trans (appFnS_app hv hfe)
  obtain rfl := hw.rbp
  have hback : ∀ m, SepProp.Satisfies ((X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec g'.x.img.us ∗ ConLecheX86.F2.Prove.F7.Infer.Body.App.KRest (KView.withEnv W) y.S q.regs.r15.toBitVec g'.x) ∗
      KnotWords y.S y.lim g'.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
      (HwC q.regs.rbp.toBitVec g'.w ∗ AreaC q.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)) m → SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec g') m := by
    intro m hm'
    simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]; rw [← h15]; exact hm'
  simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq] at hm0
  rw [← h15] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__pk_l", "wm_run__pk_h"]
  case ht =>
    rename_i hz
    rw [ht] at hz
    obtain ⟨f', a', rfl⟩ : ∃ f' a', vf = .app f' a' := by
      cases vf <;> first | exact ⟨_, _, rfl⟩ | (exfalso; revert hz; simp [tagOf]; done)
    exact ExitS_mono hback (ih f hfe f' a' _ hvf hxf (hw.next (s' := g'.s) (w' := g'.w) rfl ⟨rfl, rfl, hw.df, rfl, rfl⟩) hhd hnew)
  rename_i hz
  rw [ht] at hz
  have hself := appFnS_self hvf (fun f' a' e' => by rw [e'] at hz; revert hz; simp [tagOf])
  exact ExitS_mono hback (pk_h_runs hk hkp hf H hpost h hm g' _ hp (hxf.trans hself) hfl (hw.next (s' := g'.s) (w' := g'.w) rfl ⟨rfl, rfl, hw.df, rfl, rfl⟩) hhd hnew)

end

end ConLecheX86.F2.Prove.Head
