import ConLecheX86.F2.Prove.Head.RPkOld
import ConLecheX86.F2.Prove.Head.ProjC
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.Prove.F7.WcR2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

omit [XHost] in
theorem envCells_n (S : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) :
    ∃ Rest : SepProp, ConLecheX86.Prove.Env.EnvCells S e = ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ Rest := by
  refine ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_⟩
  unfold ConLecheX86.Prove.Env.EnvCells; ac_rfl

/-- The environment's image of a knot's image. -/
def envI (x : KImg (KView.withEnv W)) : ConLecheX86.Prove.Env.EnvImg := x.env

/-- The overlay's count among the cells of the knot. -/
theorem kcells_ovl (S B : BitVec 64) (x : KImg (KView.withEnv W)) : ∃ Rest : SepProp,
    KCells (KView.withEnv W) S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ (((S + 536#64) ↦₆₄ BitVec.ofNat 64 (envI x).n) ∗ Rest) := by
  obtain ⟨R1, h1⟩ := envCells_n S (envI x)
  have key : KCells (KView.withEnv W) S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗
      (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
        HotCellsApp2 S x.img.tapp ∗ HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi ∗ (KView.withEnv W).T.cells S x.tv ∗
        ConLecheX86.Prove.Env.EnvCells S (envI x) ∗ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ (KView.withEnv W).keptCells S B x.kept) :=
    ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq _ S B x
  rw [key, h1]
  refine ⟨((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗ HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi ∗ (KView.withEnv W).T.cells S x.tv ∗ R1 ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ (KView.withEnv W).keptCells S B x.kept, ?_⟩
  ac_rfl

omit [XHost] in
/-- No overlay: its count is 0. -/
theorem ovl_zero [XHost] {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    (BitVec.ofNat 64 (envI x).n = 0#64) ↔ fe.ovl.isEmpty = true := by
  have h1 : fe.ovl.length = (envI x).n := h.2.2.1.1.ovl_len
  have h2 : (envI x).n ≤ ConLecheX86.Prove.Env.COVL := h.2.2.1.1.n_le
  have h3 : ConLecheX86.Prove.Env.COVL < 2 ^ 64 := by decide
  rw [List.isEmpty_iff_length_eq_zero, h1]
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; lia
  · intro e; rw [e]

omit [XHost] in
/-- The records' words from the next free place on. -/
theorem rc_split_nx (b : BitVec 64) {A : Area} (hA : A.Wf) :
    X86WP.Heap.pointsToWords32 (b + 8320#64) A.rc =
      X86WP.Heap.pointsToWords32 (b + 8320#64) (A.rc.take ((A.nx - Area.recLo) / 4)) ∗
        X86WP.Heap.pointsToWords32 (b + BitVec.ofNat 64 A.nx) (A.rc.drop ((A.nx - Area.recLo) / 4)) := by
  have h := ConLecheX86.Prove.F7.WhnfCore.p32_take_drop (b + 8320#64) A.rc ((A.nx - Area.recLo) / 4)
  simp only [← ConLecheX86.Prove.F7.p32_eq] at h
  have h1 := hA.lo; have h2 := hA.hi; have h3 := hA.al
  simp only [Area.recLo, Area.recHi] at h1 h2 ⊢
  have hl : (A.rc.take ((A.nx - 8320) / 4)).length = (A.nx - 8320) / 4 := by rw [List.length_take, hA.rc]; lia
  simp only [Area.recLo] at h
  rw [h, hl, show b + 8320#64 + BitVec.ofNat 64 (4 * ((A.nx - 8320) / 4)) = b + BitVec.ofNat 64 A.nx by
    rw [BitVec.add_assoc, show (8320#64 : BitVec 64) = BitVec.ofNat 64 8320 from rfl, BitVec.ofNat_add_ofNat]; congr 2; lia]

omit [XHost] in
/-- **The area with a new frame**: its four words behind the last record. -/
theorem area_newFrame (b : BitVec 64) {A : Area} (hA : A.Wf) (mode : Nat) (Kh : Handle) (a sb : Nat) :
    AreaC b (A.newFrame mode Kh a sb) = X86WP.Heap.pointsToWords32 (b + 128#64) A.hp ∗
      (X86WP.Heap.pointsToWords32 (b + 8320#64) (A.rc.take ((A.nx - Area.recLo) / 4)) ∗
        X86WP.Heap.pointsToWords32 (b + BitVec.ofNat 64 A.nx) ((((A.rc.drop ((A.nx - Area.recLo) / 4)).set 0 (BitVec.ofNat 32 mode)).set 1 (BitVec.ofNat 32 Kh)).set 2
          (BitVec.ofNat 32 (Area.off a)) |>.set 3 (BitVec.ofNat 32 (Area.off sb)))) := by
  have h1 := rc_split_nx b (((hA.setR A.nx 0 mode).setR A.nx 1 Kh).setR A.nx 2 (Area.off a) |>.setR A.nx 3 (Area.off sb))
  have hn : ((((A.setR A.nx 0 mode).setR A.nx 1 Kh).setR A.nx 2 (Area.off a)).setR A.nx 3 (Area.off sb)).nx = A.nx := rfl
  rw [hn] at h1
  show X86WP.Heap.pointsToWords32 (b + 128#64) A.hp ∗ X86WP.Heap.pointsToWords32 (b + 8320#64)
    ((((A.setR A.nx 0 mode).setR A.nx 1 Kh).setR A.nx 2 (Area.off a)).setR A.nx 3 (Area.off sb)).rc = _
  rw [h1]
  simp only [Area.setR, (set_drop _ _ _ _).1, (set_drop _ _ _ _).2]

/-- What `rPk` does behind the look at the structure's head (`hd`: worth a frame). -/
def pkRest (P : WmP) (s : MS) (i : Nat) (x : Handle) (hd : Bool) : RM Next := do
  let old : RM Next := do
    let v ← P.k.whnfCore false P.d s.t
    rPkAns s v
  if hd ∧ s.A.room ∧ !P.eager ∧ P.fe.ovl.isEmpty then
    if (← P.C.seenBy x (i % 2 ^ 32)) ≠ 0 then old
    else if s.c = 0 then pure (.hand, s)
    else pure (.disp, { s with A := s.A.newFrame s.mode s.t s.a s.sb, mode := s.A.nx, sb := s.a, t := x, c := s.c - 1 })
  else old

omit [XHost] in
/-- The words of a projection's node that the machine reads: the structure, the field's number. -/
theorem proj_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h S x i : Nat} (hv : st.viewE? h = some (.proj S i x)) :
    h + 8 ≤ img.us.length ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 S ∧ img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 x ∧
      img.us.getD (h + 6) 0#32 = BitVec.ofNat 32 i ∧ S < 2 ^ 32 ∧ x < 2 ^ 32 ∧ h < 2 ^ 32 := by
  obtain ⟨-, hF, h2, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hF' : u64At img.us (h + 2) = pack S x ∧ u64At img.us (h + 6) = BitVec.ofNat 64 i := hF
  obtain ⟨hs, hxh, hxl⟩ := ConLecheX86.Prove.F7.WhnfCore.proj_kids hok.wf hv
  have hx32 : x < 2 ^ 32 := (ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hxl).2.2.2.2
  have hS32 : S < 2 ^ 32 := Nat.lt_trans hs h32
  have hp := ConLecheX86.F2.Prove.F5.HLB.u64At_pack hF'.1 hS32 hx32
  refine ⟨by simpa [Node.units, Node.small, Node.words] using hend, hp.1, hp.2, ?_, hS32, hx32, h32⟩
  rw [show img.us.getD (h + 6) 0#32 = BitVec.setWidth 32 (u64At img.us (h + 6)) from (ConLecheX86.F2.Prove.F10.B3.u64At_lo32 img.us (h + 6)).symm, hF'.2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

set_option maxHeartbeats 6400000 in
/-- **`wm_run__pk_q`.** -/
theorem pk_q_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")) {ns : Nat}
    (hseen : (seenK W K C ns n).Meets 0 (Kraken.Labels.label! "asks_seen_by")) (hns : ns + 48 ≤ cStackSlack) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (q : MachineData) {S x : Handle} {i : Nat} (hv : g'.σ.store.viewE? g'.s.t = some (.proj S i x))
    (hx : LiveE g'.σ.store x) (hw : FWay L K C n y t b l g (pkRest (runP K C n y) g'.s i x true) g' q) (hhd : HdR b g'.s q) (hA : g'.s.A.Wf)
    (hc : g'.s.c ≤ 4096) (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) (hnt : g'.w.nt = 0#64) (hmd1 : g'.s.mode ≠ 1) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__pk_q") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hAc, hA2⟩ := hw.regs h
  obtain ⟨hbx, h13, h12⟩ := hhd
  obtain ⟨h8, hu2, hu3, hu6, hS32, hx32, ht32⟩ := proj_words hw.rep.1 hv
  have hbn : q.regs.rbx.toBitVec.toNat = g'.s.t := by rw [hbx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))
  have hnx : g'.w.nx = BitVec.ofNat 64 g'.s.A.nx := hhw.nx (by simp)
  obtain ⟨Rest, hR⟩ := kcells_ovl (W := W) y.S y.B g'.x
  have hvt : LiveE g'.σ.store g'.s.t := by rw [LiveE, hv]; rfl
  have hacc := KAcc.of_geom h.acc hw.geom
  have hφt : g'.φ ≤ fuelTop := Nat.le_trans (Nat.le_trans hw.fuel h.fuel) h.run.top
  obtain ⟨hal, hlo, harea⟩ := h.stk hw.rsp hns
  have hroom : g'.s.A.room = decide (g'.s.A.nx ≤ 24848) := rfl
  have hnx64 : g'.s.A.nx < 2 ^ 64 := by have := hA.hi; simp only [Area.recHi] at this; lia
  have hult : (24848#64).ult g'.w.nx = decide (24848 < g'.s.A.nx) := by
    rw [hnx]; simp only [BitVec.ult, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hnx64]
  obtain rfl := hw.rbp
  have hm1 := hm0
  simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR] at hm1
  rw [← h15, ← h14] at hm1
  have hold : ∀ (q' : MachineData), q'.regs = q.regs → q'.df = q.df →
      ¬ (True ∧ g'.s.A.room = true ∧ (!y.e) = true ∧ y.fe.ovl.isEmpty = true) →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t q.regs.rbp.toBitVec M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__pk_old") q'
        (SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec g')) := by
    intro q' hr hd hn
    refine pk_old_runs hk hkp hf hwc hpost h hm g' q' (hw.next (s' := g'.s) (w' := g'.w) ?_ (by rw [hr, hd]; exact ⟨rfl, rfl, hw.df, rfl, rfl⟩)) hvt
      (by unfold HdR; rw [hr]; exact ⟨hbx, h13, h12⟩) hc hhw hnt
    unfold pkRest
    rw [ite_eq_right (fun e => hn ⟨trivial, e.2⟩)]; rfl
  xgoto hk hm1
  xrun hk stops ["wm_run__pk_old"]
  case ht =>
    rename_i hz
    refine ExitS_mono (fun m hm' => ?_) (hold _ rfl rfl ?_)
    · simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]; rw [← h15, ← h14]; exact hm'
    · rw [hult, decide_eq_true_eq] at hz; rw [hroom]; simp; lia
  case ht =>
    rename_i hz
    refine ExitS_mono (fun m hm' => ?_) (hold _ rfl rfl ?_)
    · simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]; rw [← h15, ← h14]; exact hm'
    · cases he : y.e
      · rw [he] at hz; exact absurd hz (by decide)
      · simp
  case ht =>
    rename_i hz
    refine ExitS_mono (fun m hm' => ?_) (hold _ rfl rfl ?_)
    · simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]; rw [← h15, ← h14]; exact hm'
    · intro hc4
      rw [(ovl_zero hw.rep).2 hc4.2.2.2] at hz; exact absurd hz (by decide)
  rename_i hz1 hz2 hz3
  have hcond : (true = true) ∧ g'.s.A.room = true ∧ (!y.e) = true ∧ y.fe.ovl.isEmpty = true := by
    refine ⟨rfl, ?_, ?_, (ovl_zero hw.rep).1 hz3⟩
    · rw [hult, decide_eq_false_iff_not] at hz1; rw [hroom, decide_eq_true_eq]; lia
    · cases he : y.e
      · rfl
      · rw [he] at hz2; exact absurd hz2 (by decide)
  have hw1 := hw.next (q' := q) (s' := g'.s) (w' := g'.w) (run' := (do
      let k ← (runP K C n y).C.seenBy x (i % 2 ^ 32)
      if k ≠ 0 then (do let v ← (K y.fe n y.e).whnfCore false y.a.d g'.s.t; rPkAns g'.s v)
      else if g'.s.c = 0 then pure (.hand, g'.s)
      else pure (.disp, { g'.s with A := g'.s.A.newFrame g'.s.mode g'.s.t g'.s.a g'.s.sb, mode := g'.s.A.nx, sb := g'.s.a, t := x, c := g'.s.c - 1 })))
      (by
        have hc' : (true = true) ∧ g'.s.A.room = true ∧ (!(runP K C n y).eager) = true ∧ (runP K C n y).fe.ovl.isEmpty = true := hcond
        unfold pkRest; rw [ite_eq_left hc']; rfl) ⟨rfl, rfl, hw.df, rfl, rfl⟩
  xcallK2 hseen with { y with x := g'.x, σ := g'.σ, φ := g'.φ, a := ((x, i % 2 ^ 32) : Handle × Nat) } (frame := F)
  case F => exact (HwC q.regs.rbp.toBitVec g'.w ∗ AreaC q.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R)
  case hmem => simp only [KAt, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]; rw [hw.rsp, ← h15, ← h14]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨⟨?_, hx⟩, ?_⟩
    · show (BitVec.setWidth 64 (g'.x.img.us.getD (q.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = x
      rw [hbn, hu3, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hx32 (by decide))
    · show (BitVec.setWidth 64 (g'.x.img.us.getD (q.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = i % 2 ^ 32
      rw [hbn, hu6, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  case hrep => exact hw.rep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact h.run.slack
  case hneed => exact hlo
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => exact hw.df
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg hw.r14 hw.r15 Kept.intro) (any_absorb (any_absorb hm'))))
  case hret =>
    intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    obtain ⟨hax, hv2⟩ := h2
    have hax' : s'.regs.rax.toBitVec.toNat = v := hax
    have hdl : (g'.s.A.rc.drop ((g'.s.A.nx - Area.recLo) / 4)).length = 4140 - (g'.s.A.nx - 8320) / 4 := by rw [List.length_drop, hA.rc]; rfl
    have hrm : g'.s.A.nx ≤ 24848 := by have := hcond.2.1; rwa [hroom, decide_eq_true_eq] at this
    have hlo' := hA.lo
    simp only [Area.recLo] at hlo'
    have hWR : WrOK (q.regs.rbp.toBitVec + g'.w.nx) (4 * (g'.s.A.rc.drop ((g'.s.A.nx - Area.recLo) / 4)).length) := by
      rw [hnx]; exact hAc.sub g'.s.A.nx _ (by rw [hdl]; have := hA.al; lia)
    have hd0 : 0 < (g'.s.A.rc.drop ((g'.s.A.nx - Area.recLo) / 4)).length := by rw [hdl]; lia
    have hd1 : 1 < (g'.s.A.rc.drop ((g'.s.A.nx - Area.recLo) / 4)).length := by rw [hdl]; lia
    have hd2 : 2 < (g'.s.A.rc.drop ((g'.s.A.nx - Area.recLo) / 4)).length := by rw [hdl]; lia
    have hd3 : 3 < (g'.s.A.rc.drop ((g'.s.A.nx - Area.recLo) / 4)).length := by rw [hdl]; lia
    simp only [KAt, HwC, AreaC, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]
    rw [rc_split_nx _ hA, ← hnx, ← h15, ← h14]
    have hv' : σ'.store.viewE? g'.s.t = some (.proj S i x) := h5.viewE? hv
    obtain ⟨h8', -, hu3', -, -, -, -⟩ := proj_words h3.1 hv'
    have hacc' : KAcc (KView.withEnv W) y.S y.B x' := hacc.of_geom h4
    have hB' : RdOK q.regs.r15.toBitVec (4 * x'.img.us.length) := h15 ▸ hacc'.1.2.1
    have hb3 : q.regs.rbx.toBitVec.toNat + 3 < x'.img.us.length := by rw [hbn]; have h9 : (g'.s.t : Nat) + 8 ≤ x'.img.us.length := h8'; lia
    have hwc' : g'.w.c = BitVec.ofNat 64 g'.s.c := (hhw.c (by simp)).elim id (fun e => absurd e.1 (by simp [Lab.looseC]))
    obtain ⟨hc1, hc2, hc3⟩ := cnt_sub hwc' hc
    have hvt' : LiveE σ'.store g'.s.t := hvt.ext h5
    have hx' : LiveE σ'.store x := hx.ext h5
    have hrsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hw.rsp
    xrun hk stops ["wm_run__pk_old"]
    case ht =>
      rename_i hz
      have hv0 : v ≠ 0 := by
        intro e
        have : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hax', e]; rfl)
        rw [this] at hz; exact absurd hz (by decide)
      refine ExitS_mono (fun m hm' => ?_) (pk_old_runs hk hkp hf hwc hpost h hm ⟨g'.s, σ', x', φ', g'.w⟩ _
        ((hw1.after h1 h3 h4 h5 h6 h7 g'.s g'.w (q' := q) ⟨rfl, rfl, hw.df, rfl, rfl⟩).next (s' := g'.s) (w' := g'.w) ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩) hvt' ⟨hbx, h13, h12⟩ hc hhw hnt)
      · simp only [Mem, HwC, AreaC, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]
        rw [rc_split_nx _ hA, ← hnx, ← h15, ← h14, ← hrsp]
        xsep hm'
      · dsimp only; rw [ite_eq_left hv0]
    case ht =>
      rename_i hz hb
      have hv0 : v = 0 := by
        have h9 := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, hax'] at h9; simp only [BitVec.toNat_ofNat] at h9; lia
      have hc0 : g'.s.c = 0 := hc1.1 hb
      have hw2 := hw1.after h1 h3 h4 h5 h6 h7 g'.s g'.w (q' := q) ⟨rfl, rfl, hw.df, rfl, rfl⟩
      refine exit_lab hkp hf h hm .hand rfl (fun m hm' => ⟨⟨g'.s, σ', x', φ', { g'.w with c := g'.w.c - 1#64 }⟩, ?_, ?_⟩)
      · refine hw2.did (s' := g'.s) (w' := { g'.w with c := g'.w.c - 1#64 }) ?_ hvt' rfl rfl rfl rfl rfl ⟨hbx, h13, h12, trivial⟩
          { hhw.to (l' := .hand) (s' := g'.s) (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩ with
            c := fun _ => .inr ⟨trivial, hc0, hc2 hc0⟩ } (noteAt_zero hnt)
        dsimp only; rw [ite_eq_right (by simp [hv0]), ite_eq_left hc0]; rfl
      · simp only [Mem, HwC, AreaC, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]
        rw [rc_split_nx _ hA, ← hnx, ← h15, ← h14, ← hrsp]
        xsep hm'
    case h.hf.h.hf.h.h.h.h.h.h.h.h.h.h.h.h.h.h =>
      rename_i hz hb
      have hv0 : v = 0 := by
        have h9 := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, hax'] at h9; simp only [BitVec.toNat_ofNat] at h9; lia
      have hc0 : g'.s.c ≠ 0 := fun e => by rw [hc1.2 e] at hb; exact absurd hb (by decide)
      have hw2 := hw1.after h1 h3 h4 h5 h6 h7 g'.s g'.w (q' := q) ⟨rfl, rfl, hw.df, rfl, rfl⟩
      have hmd : BitVec.setWidth 32 g'.w.mode = BitVec.ofNat 32 g'.s.mode := by
        rw [hhw.mode]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      have hKh : BitVec.setWidth 32 q.regs.rbx.toBitVec = BitVec.ofNat 32 g'.s.t := by
        rw [hbx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      have hoff : ∀ k, BitVec.setWidth 32 (slotAt q.regs.rbp.toBitVec k - q.regs.rbp.toBitVec) = BitVec.ofNat 32 (Area.off k) := by
        intro k
        rw [slotAt, show q.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off k) - q.regs.rbp.toBitVec = BitVec.ofNat 64 (Area.off k) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      have hsbw : g'.w.sb = slotAt q.regs.rbp.toBitVec g'.s.sb := hhw.sb (by simp)
      have hnx16 : g'.w.nx + 16#64 = BitVec.ofNat 64 (g'.s.A.nx + 16) := by
        rw [hnx, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.ofNat_add_ofNat]
      have hmne : g'.s.A.nx ≠ 1 := by lia
      refine exit_lab hkp hf h hm .disp rfl (fun m hm' => ⟨⟨{ g'.s with A := g'.s.A.newFrame g'.s.mode g'.s.t g'.s.a g'.s.sb, mode := g'.s.A.nx, sb := g'.s.a, t := x, c := g'.s.c - 1 },
        σ', x', φ', { g'.w with c := g'.w.c - 1#64, mode := g'.w.nx, nx := g'.w.nx + 16#64, sb := q.regs.r13.toBitVec }⟩, ?_, ?_⟩)
      · refine hw2.did (s' := { g'.s with A := g'.s.A.newFrame g'.s.mode g'.s.t g'.s.a g'.s.sb, mode := g'.s.A.nx, sb := g'.s.a, t := x, c := g'.s.c - 1 })
          (w' := { g'.w with c := g'.w.c - 1#64, mode := g'.w.nx, nx := g'.w.nx + 16#64, sb := q.regs.r13.toBitVec }) ?_ hx' rfl rfl rfl rfl rfl ⟨?_, h13, h12, trivial⟩
          ⟨hhw.d, hhw.want, hhw.sn, hhw.i, hnx, ⟨fun e => absurd e hmne, fun _ => hhw.rk.2 hmd1⟩, fun _ => h13, fun _ => hnx16, fun _ => .inl (hc3 hc0),
            fun _ => (hhw.u (by simp)).elim .inl (fun e => absurd e.1 (by simp)), fun e => absurd e (by simp)⟩ (noteAt_zero hnt)
        · dsimp only; rw [ite_eq_right (by simp [hv0]), ite_eq_right hc0]; rfl
        · show BitVec.setWidth 64 (x'.img.us.getD (q.regs.rbx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 x
          rw [hbn, hu3']; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32]
      · simp only [Mem, HwC, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq]
        rw [area_newFrame _ hA, ← hnx, ← h15, ← h14, ← hrsp, ← hmd, ← hKh, ← hoff g'.s.a, ← hoff g'.s.sb, ← h13, ← hsbw]
        xsep hm'

end

end ConLecheX86.F2.Prove.Head
