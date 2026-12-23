import ConLecheX86.F2.Prove.Head.CoreLoops
import ConLecheX86.F2.Prove.Head.RunC
import ConLecheX86.F2.Prove.Head.TwinC
import ConLecheX86.F2.Prove.Head.Fns
import ConLecheX86.F2.Models.Head.Keeps

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open WmCode (code_wm_run code_wm_core)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (live_facts end_any)

section

variable [XHost]

/-- A table with one cut. -/
def nCuts (l : String) (P : MachineData → Prop) (Q : DataMem → Prop) : Cuts Unit where
  lab := fun _ => l
  pre := fun _ => P
  mem := fun _ _ => Q
  meas := fun _ _ => 1

/-- **`wm_run__noroom`**, where `wm_core` jumps too: 0, and the return. -/
theorem noroom_runs {k : Nat} (hk : XInfixAt code_wm_run k) {t : MachineData} {ra : Int64} {F : SepProp} {post : MachineState → Prop} (hdf : t.df = false)
    (hrd : RdOK t.regs.rsp.toBitVec 8) (hm : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ F)
    (hpost : ∀ q : MachineData, q.regs = { t.regs with rax := ⟨0#64⟩, rdx := ⟨0#64⟩, rsp := ⟨t.regs.rsp.toBitVec + 8#64⟩ } → q.df = false →
      (q.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ F) → post ⟨q, ra⟩) : Runs (Kraken.Labels.label! "wm_run__noroom") t post := by
  refine (nCuts "wm_run__noroom" (fun q => q.regs = t.regs ∧ q.df = false) (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ F))).runs_label
    (fun _ => ?_) () rfl ⟨rfl, hdf⟩ hm
  xenter hk
  obtain ⟨rg, z, st, df, dm⟩ := s
  obtain ⟨hr, hd⟩ := hpre
  dsimp only at hr hd
  subst hr; subst hd
  xrun hk
  refine exit_end fun mm hm' => ?_
  exact hpost _ rfl rfl hm'

omit [XHost] in
/-- The model's bound of the rounds is the text's of `S_FUEL`. -/
theorem fuel_eq : ConLeche.whnfLoopFuel = fuelTop := by unfold ConLeche.whnfLoopFuel fuelTop; decide

omit [XHost] in
theorem num_eq {v : BitVec 64} {n : Nat} (h : v.toNat = n) : v = BitVec.ofNat 64 n := by subst h; simp

omit [XHost] in
theorem num_lt {v : BitVec 64} {n : Nat} (h : v.toNat = n) : n < 2 ^ 64 := by subst h; exact v.isLt

omit [XHost] in
theorem num_lo {v : BitVec 64} {n : Nat} (h : v.toNat = n) : v.setWidth 32 = BitVec.ofNat 32 n := by
  subst h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

omit [XHost] in
/-- The units paid. -/
theorem fuel_ge {φ : Nat} (h : φ ≤ fuelTop) (h2 : (BitVec.ofNat 64 φ).ult 32768#64 = false) : 32768 ≤ φ := by
  have : fuelTop = 4611686018427387904 := rfl
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h2; omega

omit [XHost] in
theorem fuel_sub {φ φ1 : Nat} (h : φ1 = φ - 32768) (h2 : 32768 ≤ φ) (h3 : φ ≤ fuelTop) : BitVec.ofNat 64 φ - 32768#64 = BitVec.ofNat 64 φ1 := by
  have : fuelTop = 4611686018427387904 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- A pointer behind `i` arguments, as the text computes it. -/
theorem ptr_mul {p v w : BitVec 64} {i : Nat} (hp : p = w) (h : v.toNat = i) : p + v * 4#64 = w + BitVec.ofNat 64 (4 * i) := by
  subst hp; subst h
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem zext_num {v : BitVec 64} {n : Nat} (h : v.toNat = n) (hn : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 v) = BitVec.ofNat 64 n := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- The count's test, not taken. -/
theorem count_le {v : BitVec 64} {n : Nat} (h : v.toNat = n) (h2 : (512#64).ult v = false) : n ≤ 512 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h2; omega

omit [XHost] in
/-- The test of the room, not taken. -/
theorem room_le {lim top : BitVec 64} (h : lim.ult (top + 24880#64) = false) (h1 : top.toNat ≤ lim.toNat) (h2 : lim.toNat + 65536 ≤ 2 ^ 64) :
    top.toNat + 24880 ≤ lim.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega

/-- **A return** in the knot form with a fact at the return. -/
theorem rmCQ.out_ret {V : KView} {α β : Type} {sig : KSig α β} {pf : EnvV → RState → KImg V → α → Prop}
    {qf : α → RState → KImg V → Nat → β → RState → KImg V → Nat → Prop} {m : α → EnvV → Bool → RM β} {n : Nat} {a : KArgs V α}
    {F : SepProp} {ra : Int64} {t st : MachineData} (v : β) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' st.noMem ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧
      KPadsKept a.σ.store σ'.store a.x.img x'.img) ∧ qf a.a a.σ a.x a.φ v σ' x' φ')
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ sig.xcells a.a ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) : (rmCQ V sig pf qf m n).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (SepProp.pure_intro hres))))

variable (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
  (wm : WMem (KView.withEnv W))

variable {L hs K C wm}

set_option maxHeartbeats 16000000 in
/-- **`wm_core` meets its contract.** -/
theorem wm_core_meets {kc kr : Nat} (hk : XInfixAt code_wm_core kc) (hkr : XInfixAt code_wm_run kr) {n m : Nat} (hmn : m ≤ n)
    (hreg : ∀ m', m' ≤ m → Regions L hs K C wm n m') (hroom : RoomOK hs C)
    (nc : Nat) : (wmCoreC L W K C nc n m).Meets 0 (Kraken.Labels.label! "wm_core") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, h10, h11⟩, hrep, hφ, hφt, hslack, hneed⟩, hpf⟩ := hargs
  obtain ⟨hka, hxa, harea⟩ := hacc
  have hka5 := hs.acc hka.2.2.2.2
  obtain ⟨hstop, hswr, hlo2, hal8, hlim63⟩ := hka5
  have hlo2 : 266240 ≤ (hs.stk x.x).top.toNat := hlo2
  have hstop' : (hs.stk x.x).top.toNat ≤ (hs.stk x.x).lim.toNat := hstop
  have hsl : cStackSlack = 1048576 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hwS : WrOK t.regs.r14.toBitVec 4096 := h14 ▸ hka.1.1
  have hal2 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  have hwf := hrep.1.wf
  obtain ⟨T, T', hT, hL, hG⟩ := hpf.body
  have hi1 := hpf.i1
  have hik := hpf.ik
  obtain ⟨vb, hvb⟩ := ConLecheX86.Link.dE_view hT
  have hlive : LiveE x.σ.store x.a.b := by show (x.σ.store.viewE? x.a.b).isSome; rw [hvb]; rfl
  obtain ⟨-, hb3, hus32, hblt, hb32⟩ := live_facts hrep.1 hlive
  have hdi32 : t.regs.rdi.toBitVec.toNat = x.a.b := hdi
  have hwB : RdOK t.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hka.1.2.1
  have hsat : x.σ.store.lbr x.a.b < satLbr := by
    refine (noSat_iff hwf hT).2 ?_
    rcases hL with ⟨-, rfl⟩ | ⟨-, _, _, _, _, _, _, _, -, -, -, -, -, rfl⟩
    · exact hG.2
    · exact noSat_levels.1 hG.2
  have hlbi : x.σ.store.lbr x.a.b ≤ x.a.i := by
    refine (gdS_iff hwf hT hsat).1 ?_
    rcases hL with ⟨-, rfl⟩ | ⟨-, _, _, _, _, _, _, _, -, -, -, -, -, rfl⟩
    · exact hG
    · exact ⟨by rw [← ConLeche.Expr.looseBVarsBounded_instantiateLevelParams]; exact hG.1, noSat_levels.1 hG.2⟩
  have hkw : ∀ φ, KnotWords x.S x.lim φ x.e = (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗
      ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) := by intro φ; rw [h14]; rfl
  have hno : wmCoreHF2 L (coreP K C n x.fe x.e x.a) x.a.b x.a.L x.a.args x.a.i x.σ = .ok (none, x.σ) →
      ∀ q0 : MachineData, q0.regs.rsp = t.regs.rsp → Kraken.X64.SysV.SavedRegs t q0 → q0.df = false →
      (q0.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ CoA.cells x.a ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) →
      Runs (Kraken.Labels.label! "wm_run__noroom") q0 ((wmCoreC L W K C nc n m).Outcome 0 x R ra t) := by
    intro hrun q0 hq hsv hqd hqm
    rw [← hq] at hqm
    refine noroom_runs hkr hqd (by rw [hq]; simpa using hstk.1) hqm fun q g1 g2 g3 => ?_
    rw [hq] at g3
    refine rmCQ.out_ret none x.σ x.x x.φ (by rw [g1, hq]) g2 ⟨by rw [g1]; exact hsv.1, by rw [g1]; exact hsv.2.1, by rw [g1]; exact hsv.2.2.1,
        by rw [g1]; exact hsv.2.2.2.1, by rw [g1]; exact hsv.2.2.2.2.1, by rw [g1]; exact hsv.2.2.2.2.2⟩ Kept.intro
      ⟨⟨hrun, ?_, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _⟩, fun h => by cases h⟩
      (Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) g3)
    show q.regs.rax.toBitVec.toNat = 0
    rw [g1]; rfl
  have hexh : ∀ {q : MachineData} {P X : SepProp}, q.regs.r14 = t.regs.r14 → q.regs.r15 = t.regs.r15 → q.df = false → (q.dmem ⊨ P) → (P ⊢ R ∗ X) →
      (wmCoreC L W K C nc n m).Outcome 0 x R ra t ⟨q, Kraken.Labels.label! "cl_exhausted"⟩ := by
    intro q P X e1 e2 e3 hm he
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, e1, e2, e3, Kept.intro⟩, end_any hm he⟩
  have hn65 : BitVec.setWidth 16 (x.x.img.us.getD t.regs.rdi.toBitVec.toNat 0#32 >>> 16) ≠ 65535#16 := by
    intro h
    obtain ⟨h1, h2⟩ := nodeLbr hrep.1 hvb
    have h3 := congrArg BitVec.toNat h
    rw [hdi32] at h3
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1, BitVec.toNat_ofNat] at h3
    have : satLbr = 65535 := rfl
    omega
  by_cases hB : x.a.args.length ≤ 512 ∧ (hs.stk x.x).top.toNat + 24880 ≤ (hs.stk x.x).lim.toNat
  case neg =>
    have hrun : wmCoreHF2 L (coreP K C n x.fe x.e x.a) x.a.b x.a.L x.a.args x.a.i x.σ = .ok (none, x.σ) := by
      show wmCoreGF2 L (coreP K C n x.fe x.e x.a) Area.zero x.a.b x.a.L x.a.args x.a.i x.σ = _
      unfold wmCoreGF2
      by_cases h5 : 512 < x.a.args.length
      · rw [ite_eq_left h5]; rfl
      · rw [ite_eq_right h5]
        rw [runBind (show lbrM x.a.b x.σ = .ok (x.σ.store.lbr x.a.b, x.σ) from rfl), ite_eq_right (Nat.ne_of_lt hsat)]
        have hen := hroom.no (e := x.e) (k := K x.fe n x.e) hrep (by omega) hstop
        rw [runBind (show (coreP K C n x.fe x.e x.a).C.enter x.σ = _ from hen)]; rfl
    have hno := hno hrun
    refine (nCuts "wm_core" (fun q => q.regs = t.regs ∧ q.df = false) (SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (hs.kRest x.S x.B x.x ∗ (((t.regs.r14.toBitVec + 680#64) ↦₆₄ (hs.stk x.x).top) ∗ ((t.regs.r14.toBitVec + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
        memRegion (hs.stk x.x).top ((hs.stk x.x).lim.toNat - (hs.stk x.x).top.toNat))) ∗
      (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
        ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ CoA.cells x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R))).runs_label
      (fun _ => ?_) () rfl ⟨rfl, hdf⟩ ?_
    case refine_2 =>
      refine SepProp.Satisfies.mono ?_ hmem
      show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ CoA.cells x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) ⊢ _
      rw [hs.kcells_eq, XStk.cells, memRegion_zero, hkw, ← h14]
      xent
    xenter hk
    obtain ⟨rg, z, st, df, dm⟩ := s
    obtain ⟨hr, hd⟩ := hpre
    dsimp only at hr hd
    subst hr; subst hd
    simp only [KView.Stk.kRest, StoreCells2] at hmem ⊢
    rw [← h14, ← h15] at hmem ⊢
    xrun hk
    ·
      xend
      exact hexh rfl rfl rfl hm (by xent)
    ·
      refine exit_out (fun mm hm => hno _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by first | rfl | exact hdf) ?_)
      rw [hs.kcells_eq, XStk.cells, hkw]
      simp only [KView.Stk.kRest, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
    ·
      refine exit_out (fun mm hm => hno _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by first | rfl | exact hdf) ?_)
      rw [hs.kcells_eq, XStk.cells, hkw]
      simp only [KView.Stk.kRest, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
    ·
      rename_i h1 h2 h3 h4
      exact absurd ⟨count_le hcx h2, room_le h4 hstop' hlim63⟩ hB
  case pos =>
    obtain ⟨hcnt, hrm⟩ := hB
    obtain ⟨σ1, hen, hst1, hrep1⟩ := hroom.yes (e := x.e) (k := K x.fe n x.e) hrep hrm
    obtain ⟨b, hb⟩ : ∃ b, b = (hs.stk x.x).top := ⟨_, rfl⟩
    rw [← hb] at hrm hrep1
    have hbl : 266240 ≤ b.toNat := by rw [hb]; exact hlo2
    have hbN : (b + 24880#64).toNat = b.toNat + 24880 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨w, A, l1, l2, l3, hmem2⟩ : ∃ (w : HW) (A : Area), A.hp.length = 2048 ∧ A.rc.length = 4140 ∧ A.nx = Area.recLo ∧
        (t.dmem ⊨ (HwC b w ∗ AreaC b A) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ hs.kRest x.S x.B x.x ∗ ((t.regs.r14.toBitVec + 680#64) ↦₆₄ b) ∗
          ((t.regs.r14.toBitVec + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗ memRegion (b + 24880#64) ((hs.stk x.x).lim.toNat - (b + 24880#64).toNat) ∗
          (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
            ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ CoA.cells x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R)) := by
      have h1 : t.dmem ⊨ memRegion b 24880 ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ hs.kRest x.S x.B x.x ∗ ((t.regs.r14.toBitVec + 680#64) ↦₆₄ b) ∗
          ((t.regs.r14.toBitVec + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗ memRegion (b + 24880#64) ((hs.stk x.x).lim.toNat - (b + 24880#64).toNat) ∗
          (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
            ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ CoA.cells x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) := by
        refine SepProp.Satisfies.mono ?_ hmem
        show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ CoA.cells x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) ⊢ _
        rw [hs.kcells_open (n := 24880) (by rw [← hb]; exact hrm), memRegion_zero, hkw, ← h14, ← hb]
        xent
      obtain ⟨hh, g2, g1⟩ := SepProp.Satisfies.mono (sepConj_mono_left (region_area b)) h1
      simp only [sepExists_sepConj_left] at g2
      obtain ⟨w, A, g2⟩ := g2
      dsimp only at g2
      rw [sepConj_assoc, pure_sepConj] at g2
      exact ⟨w, A, g2.1.1, g2.1.2.1, g2.1.2.2, hh, g2.2, g1⟩
    have hAw : A.Wf := ⟨l1, l2, by rw [l3]; exact Nat.le_refl _, by rw [l3]; decide, by rw [l3]; decide⟩
    have h32 : ∀ a ∈ x.a.args, a < 2 ^ 32 := by
      intro a ha
      obtain ⟨X, hX, -⟩ := (hpf.args a ha).dec
      obtain ⟨va, hva⟩ := ConLecheX86.Link.dE_view hX
      exact (live_facts hrep.1 (h := a) (by show (x.σ.store.viewE? a).isSome; rw [hva]; rfl)).2.2.2.2
    have hpf1 : CoreOK x.fe σ1 x.a := ⟨hpf.i1, hpf.ik, hst1 ▸ hpf.args, hst1 ▸ hpf.body⟩
    obtain ⟨φ1, hφ1⟩ : ∃ φ1, φ1 = x.φ - 32768 := ⟨_, rfl⟩
    let y : KArgs (KView.withEnv W) RunA :=
      { S := x.S, B := x.B, fe := x.fe, x := hs.setTop x.x (b + 24880#64), σ := σ1, φ := φ1, e := x.e, lo := x.lo, lim := x.lim,
        a := { d := x.a.d, want := false, sn := 0, i := 0, rank := x.a.rank, m := φ1 } }
    have hP : runP K C n y = coreP K C n x.fe x.e x.a := rfl
    let w1 : HW := { w with d := t.regs.r8.toBitVec, want := 0#64, mode := 1#64, nt := 0#64, u := 0#64, rk := t.regs.r10.toBitVec, l := t.regs.r11.toBitVec,
                            nx := 8320#64, c := 4096#64 }
    let g : G W := { s := wmCoreStart A x.a.b x.a.L x.a.args x.a.i, σ := σ1, x := y.x, φ := y.φ, w := { w1 with sb := slotAt b (Area.nSlots - x.a.i) } }
    have hsafe : Safe (coreP K C n x.fe x.e x.a) σ1.store (coreLab x.a.L) (wmCoreStart A x.a.b x.a.L x.a.args x.a.i) :=
      coreStart_safe hrep1.1.wf rfl rfl hAw hcnt hpf1 h32
    obtain ⟨hka1, hwb⟩ : KAcc (KView.withEnv W) x.S x.B (hs.setTop x.x (b + 24880#64)) ∧ WrOK b 24880 := by
      have h1 := hs.kacc_setTop (n := 24880) (by rw [← hb]; exact hrm) (by decide) hka
      rw [← hb] at h1; exact h1
    have hLlt : x.a.L < 2 ^ 64 := num_lt h11
    have hfacts : ∀ q : MachineData, q.regs.rbp.toBitVec = b → q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 → q.df = false → q.regs.r14 = t.regs.r14 →
        q.regs.r15 = t.regs.r15 → q.regs.rbx.toBitVec = BitVec.ofNat 64 x.a.b → q.regs.r13.toBitVec = slotAt b (Area.nSlots - x.a.args.length) →
        q.regs.r12.toBitVec = slotAt b Area.nSlots → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat →
        Facts L hs K C wm n y t b (wmLoopF2 L (runP K C n y) (coreLab x.a.L) (wmCoreStart Area.zero x.a.b x.a.L x.a.args x.a.i) g.σ) (coreLab x.a.L) g q := by
      intro q q1 q2 q3 q4 q5 q6 q7 q8 q9
      have hlab : coreLab x.a.L = .disp ∨ coreLab x.a.L = .ldisp := by unfold coreLab; split <;> simp
      have hlr : coreLab x.a.L ≠ .round := by rcases hlab with h | h <;> rw [h] <;> intro h' <;> cases h'
      exact {
        run := { h14 := h14, h15 := h15, al := hal2, lim := q9, area := harea, slack := hslack, top := by show φ1 ≤ fuelTop; omega,
                 d := num_lt h8
                 acc := ⟨hwb, by omega⟩, low := hbl, al8 := (by rw [hb]; exact hal8), stk := by show (hs.stk (hs.setTop x.x (b + 24880#64))).top = _; rw [hs.stk_setTop] }
        rbp := q1, rsp := q2, df := q3, kept := Kept.intro, r14 := q4, r15 := q5
        head := by rcases hlab with h | h <;> rw [h] <;> exact ⟨q6, q7, q8, trivial⟩
        hw := { d := num_eq h8
                want := rfl, sn := fun hw => (by cases hw), i := fun hw => (by cases hw), mode := rfl
                rk := fun _ => ⟨num_eq h10, num_lt h10⟩
                sb := fun _ => rfl, nx := fun _ => rfl, c := fun _ => .inl rfl, u := fun _ => .inl rfl
                l := fun _ => num_lo h11 }
        rep := hrep1, geom := KGeom.refl _, ext := Store.Ext.refl _, fuel := Nat.le_refl _
        rank := by rw [ite_eq_right hlr]; exact Nat.le_refl _
        mn := by show φ1 ≤ n; omega
        units := by show φ1 ≤ ConLeche.whnfLoopFuel; rw [fuel_eq]; omega
        pads := KPadsKept.refl _ _, acc := hka1, safe := hsafe
        note := by rcases hlab with h | h <;> rw [h] <;> exact NoteOK.zero
        eq := .start_core hlr hAw hrep1.1.wf hcnt hpf1.args (Safe.live hsafe) (hst1 ▸ hlbi) hik }
    have hends : EndsAt t (CoA.cells x.a ∗ R) (fun q => (wmCoreC L W K C nc n m).Outcome 0 x R ra t q) := by
      intro a s hg hm
      refine Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg rfl rfl Kept.intro, any_absorb hm⟩
    have h32k : ∀ {φ' : Nat}, φ' ≤ φ1 → 32768 ≤ x.φ → φ' + 32768 ≤ x.φ := by intro φ' h1 h2; omega
    have hret : 32768 ≤ x.φ → ∀ v f σ' x' φ' q, Retd hs y t b (wmLoopF2 L (runP K C n y) (coreLab x.a.L) (wmCoreStart Area.zero x.a.b x.a.L x.a.args x.a.i) g.σ) (CoA.cells x.a ∗ R) ra v f σ' x' φ' q →
        (wmCoreC L W K C nc n m).Outcome 0 x R ra t ⟨q, ra⟩ := by
      intro hf32 v f σ' x' φ' q h
      obtain ⟨hgeo, hstk'⟩ := hs.kgeom_setTop h.geom
      rw [← hb] at hgeo
      obtain ⟨σ2, hlv, hst2, hrep2⟩ := hroom.back (e := x.e) (k := K x.fe n x.e) (b := b) h.rep (by rw [hstk']) (by omega)
        (by rw [hstk']; show (b + 24880#64).toNat ≤ (hs.stk x.x).lim.toNat; omega)
      have hrunH : wmCoreHF2 L (coreP K C n x.fe x.e x.a) x.a.b x.a.L x.a.args x.a.i x.σ = .ok (some v, σ2) := by
        unfold wmCoreHF2 wmCoreGF2
        rw [ite_eq_right (by omega : ¬ 512 < x.a.args.length), runBind (show lbrM x.a.b x.σ = .ok (x.σ.store.lbr x.a.b, x.σ) from rfl),
          ite_eq_right (Nat.ne_of_lt hsat), runBind (show (coreP K C n x.fe x.e x.a).C.enter x.σ = _ from hen)]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hr := h.run
        rw [hP] at hr
        rw [runBind (show wmLoopF2 L (coreP K C n x.fe x.e x.a) (if x.a.L = 0 then .disp else .ldisp) (wmCoreStart Area.zero x.a.b x.a.L x.a.args x.a.i) σ1 = _ from hr),
          runBind (show (coreP K C n x.fe x.e x.a).C.leave σ' = _ from hlv)]; rfl
      refine rmCQ.out_ret (some v) σ2 (hs.setTop x' b) φ' h.rsp h.df h.saved Kept.intro
        ⟨⟨hrunH, ⟨?_, ?_⟩, hrep2, hgeo, ?_, Nat.le_trans h.fuel (by show φ1 ≤ x.φ; omega), ?_⟩, fun _ => h32k h.fuel hf32⟩ ?_
      · show q.regs.rax.toBitVec.toNat = v
        rw [h.rax, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (live_facts h.rep.1 h.live).2.2.2.2 (by decide))
      · exact hst2 ▸ h.live
      · rw [hst2, ← hst1]; exact h.ext
      · rw [hst2, ← hst1]; exact h.pads
      · refine SepProp.Satisfies.mono (entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_) h.mem
        show _ ⊢ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells (KView.withEnv W) x.S x.B (hs.setTop x' b) ∗ KnotWords x.S x.lim φ' x.e ∗ CoA.cells x.a ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
        xent
    refine (nCuts "wm_core" (fun q => q.regs = t.regs ∧ q.df = false) (SepProp.Satisfies ((HwC b w ∗ AreaC b A) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ hs.kRest x.S x.B x.x ∗
      ((t.regs.r14.toBitVec + 680#64) ↦₆₄ b) ∗ ((t.regs.r14.toBitVec + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
      memRegion (b + 24880#64) ((hs.stk x.x).lim.toNat - (b + 24880#64).toNat) ∗
      (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
        ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ CoA.cells x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R)))).runs_label
      (fun _ => ?_) () rfl ⟨rfl, hdf⟩ hmem2
    xenter hk
    obtain ⟨rg, z, st, df, dm⟩ := s
    obtain ⟨hr, hd⟩ := hpre
    dsimp only at hr hd
    subst hr; subst hd
    simp only [KView.Stk.kRest, StoreCells2, HwC] at hmem ⊢
    rw [← h14, ← h15] at hmem ⊢
    have hcx' : (512#64).ult t.regs.rcx.toBitVec = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
      rw [show t.regs.rcx.toBitVec.toNat = x.a.args.length from hcx]; omega
    have hrm' : (hs.stk x.x).lim.ult (b + 24880#64) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hbN]; omega
    xrun hk stops ["wm_core__env"]
    ·
      xend
      exact hexh rfl rfl rfl hm (by xent)
    · rename_i h; rw [hcx'] at h; cases h
    · rename_i h; rw [hrm'] at h; cases h
    rename_i hgd _ _ _
    have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hgd; exact hgd
    have h40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by omega
    rw [memRegion_split_below (n := 40) h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
    xrun hk stops ["wm_core__env"]
    ·
      xend
      exact hexh rfl rfl rfl hm (by xent)
    rename_i _ _ _ hfl
    have hf32 := fuel_ge hφt hfl
    refine exit_out (fun mm hm => ?_)
    let a0 : CoreL.A0 := { b := b, A := A, w := w1, p := x.a.p, args := x.a.args, i := x.a.i, L := x.a.L }
    have hb32' : x.a.L < 2 ^ 32 := by
      rcases hL with ⟨h0, -⟩ | ⟨-, _, _, _, _, _, _, _, hv, -⟩
      · rw [h0]; decide
      · exact (live_facts hrep.1 (h := x.a.L) (by show (x.σ.store.viewE? x.a.L).isSome; rw [hv]; rfl)).2.2.2.2
    refine CoreL.core_runs (a := a0) (F := KCells (KView.withEnv W) x.S x.B y.x ∗ KnotWords x.S x.lim φ1 x.e ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗ (WFrame ra t ∗ R)) hk
      { wf := hAw, acc := ⟨hwb, by show b.toNat + 24880 < 2 ^ 64; omega⟩, i1 := hi1, ik := hik, k := hcnt, rd := hxa, rbp := rfl, rsi := hsi, r10 := ptr_mul hsi hdx
        l := num_eq h11, l32 := hb32' } rfl ?_ ?_ ?_ ?_ ?_
    · intro s' hr h13 hms
      refine (cuts L hs K C wm n y (CoA.cells x.a ∗ R) ra t b (wmLoopF2 L (runP K C n y) (coreLab x.a.L) (wmCoreStart Area.zero x.a.b x.a.L x.a.args x.a.i) g.σ)).runs_label
        (hreg φ1 (Nat.le_trans (by rw [hφ1]; exact Nat.sub_le _ _) hφ) y _ ra t b _ _ rfl (fun h => by cases h) hends (hret hf32)) (.lab (coreLab x.a.L) g) (cuts_lab L hs K C wm (coreLab x.a.L) g)
        (hfacts s' (by rw [hr.rbp]) (by rw [hr.rsp]) hr.df hr.r14 hr.r15 (by rw [hr.rbx]; exact zext_num hdi hb32) h13 (by rw [hr.r12]; rfl) hge) ?_
      show s'.dmem ⊨ KCells (KView.withEnv W) x.S x.B y.x ∗ KnotWords x.S x.lim φ1 x.e ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗ (HwC b g.w ∗ AreaC b (coreFill A x.a.args x.a.i)) ∗
          (WFrame ra t ∗ (CoA.cells x.a ∗ R))
      have hms' : s'.dmem ⊨ (HwC b g.w ∗ AreaC b (coreFill A x.a.args x.a.i)) ∗ (CoA.cells x.a ∗ (KCells (KView.withEnv W) x.S x.B y.x ∗
        KnotWords x.S x.lim φ1 x.e ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗ (WFrame ra t ∗ R))) := hms
      generalize HwC b g.w = H1 at hms' ⊢
      generalize AreaC b (coreFill A x.a.args x.a.i) = H2 at hms' ⊢
      generalize KCells (KView.withEnv W) x.S x.B y.x = H3 at hms' ⊢
      refine SepProp.Satisfies.mono ?_ hms'
      xent
    · show b + 4224#64 = slotAt b Area.nSlots
      rfl
    · exact ptr_mul hsi hdx
    · exact ptr_mul hsi hcx
    · show mm ⊨ (HwC b w1 ∗ AreaC b A) ∗ (CoA.cells x.a ∗ (KCells (KView.withEnv W) x.S x.B (hs.setTop x.x (b + 24880#64)) ∗ KnotWords x.S x.lim φ1 x.e ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗ (WFrame ra t ∗ R)))
      rw [hs.kcells_raised, hkw]
      rw [fuel_sub hφ1 hf32 hφt] at hm
      have hr40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [hr40]
      simp only [KView.Stk.kRest, StoreCells2, HwC, WFrame]
      rw [← h14, ← h15]
      xsep hm

end

end ConLecheX86.F2.Prove.Head
