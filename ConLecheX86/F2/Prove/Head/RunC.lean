import ConLecheX86.F2.Prove.Head.RetR
import ConLecheX86.F2.Prove.Head.TwinC
import ConLecheX86.F2.Prove.Head.OldR
import ConLecheX86.F2.Prove.Head.Fns
import ConLecheX86.F2.Prove.Head.ProjC
import ConLecheX86.F2.Models.Head.Keeps
import ConLecheX86.F2.Prove.F7.LitOk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (live_facts end_any)

section

variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
  (wm : WMem (KView.withEnv W))

/-- **All the regions**, with `S_FUEL` at most `m` behind the first round: whatever the end is that a caller of the table gives. -/
def Regions (n m : Nat) : Prop :=
  ∀ (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (M : Except Stop ((Handle × Bool) × RState))
    (post : MachineState → Prop), y.a.m = m → (y.a.want = true → (y.σ.store.decodeN y.a.sn).isSome) → EndsAt t R post →
    (∀ v f σ' x' φ' q, Retd hs y t b M R ra v f σ' x' φ' q → post ⟨q, ra⟩) → ∀ i, (cuts L hs K C wm n y R ra t b M).Region post i

/-- The entry alone, as a table with one cut. -/
def eCuts (P : MachineData → Prop) (Q : DataMem → Prop) : Cuts Unit where
  lab := fun _ => "wm_run"
  pre := fun _ => P
  mem := fun _ _ => Q
  meas := fun _ _ => 1

/-- A fact kept away from the automation. -/
structure Held (p : Prop) : Prop where
  h : p

variable {L hs K C wm}

omit [XHost] in
/-- A name's handle fits a word of 32 bits. -/
theorem name_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} (hd : (st.decodeN h).isSome) : h < 2 ^ 32 := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.1 hd
  obtain ⟨v, hv⟩ := ConLecheX86.F2.Prove.F7.LitOk.node_of_decodeN hN
  have h1 := ConLecheX86.F2.Prove.Env.name_word_lt hok hv
  have h2 := hok.wf.cap_le
  rw [hok.arena.len] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ 5) h1) h2

omit [XHost] in
/-- The units that `S_FUEL` can hold are twice the rounds that the model starts with. -/
theorem fuel_own : ConLecheX86.Prove.F7.fuelTop = 2 * ConLecheX86.Link.RoundBudget.ownRounds := by
  rw [ConLecheX86.Link.RoundBudget.ownRounds_eq]; rfl

omit [XHost] in
theorem fuel_whnf : ConLecheX86.Prove.F7.fuelTop ≤ 2 * (wmStart Area.zero 0).n := by
  show ConLecheX86.Prove.F7.fuelTop ≤ 2 * ConLecheX86.Link.RoundBudget.ownRounds
  exact Nat.le_of_eq fuel_own

/-- The start is safe. -/
theorem safe_start {n : Nat} {fe : EnvV} {e : Bool} {a : RunA} {A : Area} {t : Handle} {st : Store} (hwf : st.WF) (hl : LiveE st t) (h0 : st.lbr t = 0)
    (h1 : A.hp.length = 2048) (h2 : A.rc.length = 4140) (h3 : A.nx = Area.recLo) : Safe (runPA K C n fe e a) st .round (wmStart A t) where
  wf := ⟨h1, h2, by show Area.recLo ≤ A.nx; rw [h3]; exact Nat.le_refl _, by show A.nx ≤ _; rw [h3]; decide, by show A.nx % 16 = 0; rw [h3]; rfl⟩
  a := Nat.le_refl _
  sb := Nat.zero_le _
  e := by show Area.off 0 < _; decide
  c := Nat.zero_le _
  u := Nat.zero_le _
  want := fun h => by cases h
  fr := .none (Nat.zero_le _)
  run0 := fun _ => hl
  at' := ⟨Clo.ofRange hwf hl h0, rfl⟩

def Starts (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns) (wm : WMem (KView.withEnv W)) (n m m1 : Nat) : Prop :=
  ∀ (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (M : Except Stop ((Handle × Bool) × RState))
    (post : MachineState → Prop), y.a.m = m → (y.a.want = true → (y.σ.store.decodeN y.a.sn).isSome) → EndsAt t R post →
    (∀ v f σ' x' φ' q, Retd hs y t b M R ra v f σ' x' φ' q → post ⟨q, ra⟩) → y.φ ≤ m1 → ∀ (g : G W) (q : MachineData),
    Facts L hs K C wm n y t b M .round g q → q.dmem ⊨ Mem y R ra t b g → Runs (Kraken.Labels.label! "wm_run__round") q post

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`wm_run` meets its contract at the bound `m1`** once its first round ends well (`Starts`): the entry. -/
theorem wm_run_entry {k : Nat} (hk : XInfixAt code_wm_run k) {n m m1 : Nat} (hmn : m ≤ n) (hm1 : m1 ≤ m + 1) (hst : Starts L hs K C wm n m m1) (hroom : RoomOK hs C)
    (nr : Nat) :
    (wmRunC L W K C nr n m1).Meets 0 (Kraken.Labels.label! "wm_run") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hl, h0, hwant⟩, hrep, hφ, hφt, hslack, hneed⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  have hka5 := hs.acc hka.2.2.2.2
  obtain ⟨hstop, hswr, hslow0, hal8, hl63⟩ := hka5
  have hslow : (266240 : Nat) ≤ (hs.stk x.x).top.toNat := by rw [show (266240 : Nat) = ConLecheX86.Hand.Kept.FrXs.LOW from rfl]; exact hslow0
  clear hslow0
  have hal8 : (hs.stk x.x).top.toNat % 8 = 0 := hal8
  have hl63 : (hs.stk x.x).lim.toNat + 65536 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left (by decide) _) hl63
  have hstop : (hs.stk x.x).top.toNat ≤ (hs.stk x.x).lim.toNat := hstop
  have hsl : cStackSlack = 331776 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hwS : WrOK t.regs.r14.toBitVec 4096 := h14 ▸ hka.1.1
  have hal2 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  have hkw : ∀ φ, KnotWords x.S x.lim φ x.e = (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗
      ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) := by intro φ; rw [h14]; rfl
  by_cases hg : t.regs.rsp.toBitVec.ult x.lim = true
  case pos =>
    refine (eCuts (fun q => q.regs = t.regs ∧ q.df = false) (SepProp.Satisfies (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (KCells (KView.withEnv W) x.S x.B x.x ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
        ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))).runs_label (fun _ => ?_) () rfl
      ⟨rfl, hdf⟩ ?_
    case refine_2 =>
      refine SepProp.Satisfies.mono ?_ hmem
      show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ SepProp.emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) ⊢ _
      rw [memRegion_zero, hkw]
      xent
    xenter hk
    obtain ⟨rg, z, st, df, dm⟩ := s
    obtain ⟨hr, hd⟩ := hpre
    dsimp only at hr hd
    subst hr; subst hd
    have hold : Held (t.regs.rsp.toBitVec.ult x.lim = true) := ⟨hg⟩
    clear hg
    xrun hk stops ["wm_run__noroom"]
    case ht => exact exit_end fun mm hm => Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, rfl, rfl, (by first | rfl | exact hdf), Kept.intro⟩, end_any hm (by xent)⟩
    all_goals
      rename_i h1
      exact absurd (h1.symm.trans hold.h) (by decide)
  have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, Nat.not_lt] at hg; exact hg
  have hg' : t.regs.rsp.toBitVec.ult x.lim = false := Bool.eq_false_iff.mpr hg
  by_cases hrm : (hs.stk x.x).top.toNat + 24880 ≤ (hs.stk x.x).lim.toNat
  case neg =>
    have hno := hroom.no (e := x.e) (k := K x.fe n x.e) hrep (by omega) hstop
    refine (eCuts (fun q => q.regs = t.regs ∧ q.df = false) (SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (hs.kRest x.S x.B x.x ∗ (((t.regs.r14.toBitVec + 680#64) ↦₆₄ (hs.stk x.x).top) ∗ ((t.regs.r14.toBitVec + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
        memRegion (hs.stk x.x).top ((hs.stk x.x).lim.toNat - (hs.stk x.x).top.toNat))) ∗
      (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
        ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R))).runs_label (fun _ => ?_) () rfl
      ⟨rfl, hdf⟩ ?_
    case refine_2 =>
      refine SepProp.Satisfies.mono ?_ hmem
      show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ SepProp.emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) ⊢ _
      rw [hs.kcells_eq, XStk.cells, memRegion_zero, hkw, ← h14]
      xent
    xenter hk
    obtain ⟨rg, z, st, df, dm⟩ := s
    obtain ⟨hr, hd⟩ := hpre
    dsimp only at hr hd
    subst hr; subst hd
    have hsr : RdOK t.regs.rsp.toBitVec 8 := by have h1 := hstk.1; rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp] at h1
    have hold : Held (t.regs.rsp.toBitVec.ult x.lim = false) := ⟨hg'⟩
    clear hg' hge hg
    xrun hk
    case ht => rename_i h1; exact absurd (h1.symm.trans hold.h) (by decide)
    · rename_i h1 h2
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at h2
      have h3 : ((hs.stk x.x).top + 24880#64).toNat = (hs.stk x.x).top.toNat + 24880 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact absurd (h3 ▸ h2) hrm
    · refine exit_end fun mm hm => wmRunC.out_ret none x.σ x.x x.φ rfl (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ Kept.intro
        ⟨⟨?_, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _⟩, fun _ _ _ h => by cases h⟩ ?_
      · show wmRunHF2 L (runPA K C n x.fe x.e x.a.toRunA) x.a.t x.σ = _
        unfold wmRunHF2 wmRunGF2
        rw [runBind (show (runPA K C n x.fe x.e x.a.toRunA).C.enter x.σ = _ from hno)]; rfl
      · refine SepProp.Satisfies.mono (entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_) hm
        show _ ⊢ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ SepProp.emp ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
        rw [hs.kcells_eq, XStk.cells, hkw, ← h14]
        xent
  case pos =>
    obtain ⟨σ1, hen, hst1, hrep1⟩ := hroom.yes (e := x.e) (k := K x.fe n x.e) hrep hrm
    obtain ⟨b, hb⟩ : ∃ b, b = (hs.stk x.x).top := ⟨_, rfl⟩
    rw [← hb] at hrm hrep1
    have hbl : 266240 ≤ b.toNat := by rw [hb]; exact hslow
    have hal8' : b.toNat % 8 = 0 := by rw [hb]; exact hal8
    have hlimN : b.toNat + 24880 < 2 ^ 64 := Nat.lt_of_le_of_lt hrm (hs.stk x.x).lim.isLt
    have hlimb := (hs.stk x.x).lim.isLt
    have hbN : (b + 24880#64).toNat = b.toNat + 24880 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨w, A, l1, l2, l3, hmem2⟩ : ∃ (w : HW) (A : Area), A.hp.length = 2048 ∧ A.rc.length = 4140 ∧ A.nx = Area.recLo ∧
        (t.dmem ⊨ (HwC b w ∗ AreaC b A) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ hs.kRest x.S x.B x.x ∗ ((t.regs.r14.toBitVec + 680#64) ↦₆₄ b) ∗
          ((t.regs.r14.toBitVec + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗ memRegion (b + 24880#64) ((hs.stk x.x).lim.toNat - (b + 24880#64).toNat) ∗
          (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
            ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R)) := by
      have h1 : t.dmem ⊨ memRegion b 24880 ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ hs.kRest x.S x.B x.x ∗ ((t.regs.r14.toBitVec + 680#64) ↦₆₄ b) ∗
          ((t.regs.r14.toBitVec + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗ memRegion (b + 24880#64) ((hs.stk x.x).lim.toNat - (b + 24880#64).toNat) ∗
          (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
            ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) := by
        refine SepProp.Satisfies.mono ?_ hmem
        show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ SepProp.emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) ⊢ _
        rw [hs.kcells_open (n := 24880) (by rw [← hb]; exact hrm), memRegion_zero, hkw, ← h14, ← hb]
        xent
      have h2 := SepProp.Satisfies.mono (sepConj_mono_left (region_area b)) h1
      simp only [sepExists_sepConj_left] at h2
      obtain ⟨hh, ⟨w, A, g2⟩, g1⟩ := h2
      dsimp only at g2
      rw [sepConj_assoc, pure_sepConj] at g2
      exact ⟨w, A, g2.1.1, g2.1.2.1, g2.1.2.2, hh, g2.2, g1⟩
    let y : KArgs (KView.withEnv W) RunA :=
      { S := x.S, B := x.B, fe := x.fe, x := hs.setTop x.x (b + 24880#64), σ := σ1, φ := x.φ, e := x.e, lo := x.lo, lim := x.lim, a := { x.a.toRunA with m := m } }
    let w1 : HW := { w with d := t.regs.rsi.toBitVec, want := t.regs.rdx.toBitVec, sn := t.regs.rcx.toBitVec, i := t.regs.r8.toBitVec, mode := 0#64, rk := t.regs.rdi.toBitVec }
    let g : G W := { s := wmStart A x.a.t, σ := σ1, x := y.x, φ := x.φ, w := w1 }
    have hP : runP K C n y = runPA K C n x.fe x.e x.a.toRunA := rfl
    have hsafe : Safe (runPA K C n x.fe x.e x.a.toRunA) σ1.store .round (wmStart A x.a.t) := safe_start hrep1.1.wf (hst1 ▸ hl) (hst1 ▸ h0) l1 l2 l3
    obtain ⟨hka1, hwb⟩ : KAcc (KView.withEnv W) x.S x.B (hs.setTop x.x (b + 24880#64)) ∧ WrOK b 24880 := by
      have h1 := hs.kacc_setTop (n := 24880) (by rw [← hb]; exact hrm) (by decide) hka
      rw [← hb] at h1; exact h1
    have hfacts : ∀ q : MachineData, q.regs.rbp.toBitVec = b → q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 → q.df = false → q.regs.r14 = t.regs.r14 →
        q.regs.r15 = t.regs.r15 → q.regs.rbx.toBitVec = BitVec.ofNat 64 x.a.t → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat →
        Facts L hs K C wm n y t b (wmLoopF2 L (runP K C n y) .round (wmStart Area.zero x.a.t) g.σ) .round g q := by
      intro q q1 q2 q3 q4 q5 q6 q7
      exact {
        run := { h14 := h14, h15 := h15, al := hal2, lim := q7, area := harea, slack := hslack, top := hφt, d := by (have h1 := t.regs.rsi.toBitVec.isLt; rw [← hsi]; exact h1),
                 acc := ⟨hwb, hlimN⟩, low := hbl, al8 := hal8', stk := (by show (hs.stk (hs.setTop x.x (b + 24880#64))).top = _; rw [hs.stk_setTop]) }
        rbp := q1, rsp := q2, df := q3, kept := Kept.intro, r14 := q4, r15 := q5, head := q6
        hw := { d := by show t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.d; rw [← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                want := by show t.regs.rdx.toBitVec = BitVec.ofNat 64 x.a.want.toNat; rw [← hdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                sn := fun hw => ⟨by show t.regs.rcx.toBitVec = BitVec.ofNat 64 x.a.sn; rw [← (hwant hw).1, BitVec.ofNat_toNat, BitVec.setWidth_eq],
                  name_lt hrep.1 (hwant hw).2.2⟩
                i := fun hw => ⟨by show t.regs.r8.toBitVec = BitVec.ofNat 64 x.a.i; rw [← (hwant hw).2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq],
                  by have h1 := t.regs.r8.toBitVec.isLt; rw [(hwant hw).2.1] at h1; exact h1⟩
                mode := rfl, rk := ⟨fun h => (by cases h), fun _ => by show BitVec.setWidth 32 t.regs.rdi.toBitVec = BitVec.ofNat 32 x.a.t; rw [← hdi, BitVec.ofNat_toNat]⟩, sb := fun h => absurd rfl h, nx := fun h => absurd rfl h, c := fun h => absurd rfl h,
                u := fun h => absurd rfl h, l := fun h => (by cases h) }
        rep := hrep1, geom := KGeom.refl _, ext := Store.Ext.refl _, fuel := Nat.le_refl _, rank := (Nat.le_trans hφ hm1 : x.φ ≤ m + 1), mn := hmn, units := Nat.le_trans hφt fuel_whnf
        pads := KPadsKept.refl _ _, acc := hka1, safe := hsafe, note := trivial, eq := .start l1 l2 }
    have hends : EndsAt t R (fun q => (wmRunC L W K C nr n m1).Outcome 0 x R ra t q) := fun a s hg hm => Or.inr ⟨hg, hm⟩
    have hret : ∀ v f σ' x' φ' q, Retd hs y t b (wmLoopF2 L (runP K C n y) .round (wmStart Area.zero x.a.t) g.σ) R ra v f σ' x' φ' q →
        (wmRunC L W K C nr n m1).Outcome 0 x R ra t ⟨q, ra⟩ := by
      intro v f σ' x' φ' q h
      obtain ⟨hgeo, hstk'⟩ := hs.kgeom_setTop h.geom
      rw [← hb] at hgeo
      obtain ⟨σ2, hlv, hst2, hrep2⟩ := hroom.back (e := x.e) (k := K x.fe n x.e) (b := b) h.rep (by rw [hstk']) (by omega)
        (by rw [hstk']; show (b + 24880#64).toNat ≤ (hs.stk x.x).lim.toNat; omega)
      have hrunH : wmRunHF2 L (runPA K C n x.fe x.e x.a.toRunA) x.a.t x.σ = .ok (some (v, f), σ2) := by
        unfold wmRunHF2 wmRunGF2
        rw [runBind (show (runPA K C n x.fe x.e x.a.toRunA).C.enter x.σ = _ from hen)]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        rw [runBind (show wmLoopF2 L (runPA K C n x.fe x.e x.a.toRunA) .round (wmStart Area.zero x.a.t) σ1 = _ from h.run),
          runBind (show (runPA K C n x.fe x.e x.a.toRunA).C.leave σ' = _ from hlv)]; rfl
      refine wmRunC.out_ret (some (v, f)) σ2 (hs.setTop x' b) φ' h.rsp h.df h.saved Kept.intro
        ⟨⟨hrunH, ⟨?_, hst2 ▸ h.live⟩, hrep2, hgeo, ?_, h.fuel, ?_⟩, fun hw r b e => ?_⟩ ?_
      · show q.regs.rax.toBitVec.toNat = v
        rw [h.rax, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (live_facts h.rep.1 h.live).2.2.2.2 (by decide))
      · rw [hst2, ← hst1]; exact h.ext
      · rw [hst2, ← hst1]; exact h.pads
      · cases e
        show q.regs.rdx.toBitVec.toNat = f.toNat
        rw [h.rdx hw]; cases f <;> rfl
      · refine SepProp.Satisfies.mono ?_ h.mem
        show _ ⊢ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells (KView.withEnv W) x.S x.B (hs.setTop x' b) ∗ KnotWords x.S x.lim φ' x.e ∗ SepProp.emp ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
        xent
    have hround := hst y R ra t b (wmLoopF2 L (runP K C n y) .round (wmStart Area.zero x.a.t) g.σ) _ rfl (fun h => hst1 ▸ (hwant h).2.2) hends hret hφ
    refine (eCuts (fun q => q.regs = t.regs ∧ q.df = false) (SepProp.Satisfies ((HwC b w ∗ AreaC b A) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ hs.kRest x.S x.B x.x ∗
      ((t.regs.r14.toBitVec + 680#64) ↦₆₄ b) ∗ ((t.regs.r14.toBitVec + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
      memRegion (b + 24880#64) ((hs.stk x.x).lim.toNat - (b + 24880#64).toNat) ∗
      (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
        ((t.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ (memRegion x.lo (t.regs.rsp.toBitVec.toNat - 40 - x.lo.toNat) ∗
        memRegion (t.regs.rsp.toBitVec - 40#64) 40) ∗ R)))).runs_label (fun _ => ?_) () rfl
      ⟨rfl, hdf⟩ (by have h1 := hmem2; rw [memRegion_split_below (n := 40) (show x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat by omega), sepConj_comm (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 40) 40)] at h1; exact h1)
    xenter hk
    obtain ⟨rg, z, st, df, dm⟩ := s
    obtain ⟨hr, hd⟩ := hpre
    dsimp only at hr hd
    subst hr; subst hd
    simp only [HwC] at hmem ⊢
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by show x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat; omega)
    have hold : Held (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.ult x.lim = false) := ⟨hge, hg'⟩
    have holdN : Held ((b + 24880#64).toNat ≤ (hs.stk x.x).lim.toNat) := ⟨by rw [hbN]; exact hrm⟩
    clear hl63 hslow hal8 hal8' hlimN hlimb hbN hge hg hg'
    xrun hk stops ["wm_run__round"]
    case ht => rename_i h1; exact absurd (h1.symm.trans hold.h.2) (by decide)
    · refine exit_runs fun mm hm => Runs.mono (hround g _
        (hfacts _ rfl rfl (by first | rfl | exact hdf) rfl rfl ?_ hold.h.1) ?_) (fun _ h => Or.inl h)
      · show BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec) = BitVec.ofNat 64 x.a.t
        apply BitVec.eq_of_toNat_eq
        have h1 := (live_facts hrep.1 hl).2.2.2.2
        have h2 : t.regs.rdi.toBitVec.toNat = x.a.t := hdi
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h2]
        omega
      · show mm ⊨ Mem y R ra t b g
        have h40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
          have := hold.h.1; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        simp only [Mem, HwC, WFrame, y, g, w1, wmStart]
        rw [h40]
        rw [hs.kcells_raised, hkw]
        refine SepProp.Satisfies.mono ?_ hm
        rw [show t.regs.r14.toBitVec = x.S from h14]
        xent
    · have h2 : (hs.stk x.x).lim.ult (b + 24880#64) = true := by assumption
      rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h2
      exact absurd holdN.h (by omega)

/-- **`wm_run` meets its contract.** -/
theorem wm_run_meets {k : Nat} (hk : XInfixAt code_wm_run k) {n m : Nat} (hmn : m ≤ n) (hreg : Regions L hs K C wm n m) (hroom : RoomOK hs C)
    (nr : Nat) :
    (wmRunC L W K C nr n (m + 1)).Meets 0 (Kraken.Labels.label! "wm_run") :=
  wm_run_entry hk hmn (Nat.le_refl _) (fun y R ra t b M post hy hw hend hret _ g _ h hm =>
    (cuts L hs K C wm n y R ra t b M).runs_label (hreg y R ra t b M post hy hw hend hret) (.lab .round g) rfl h
      (SepProp.Satisfies.mono (mem_memA h.safe.wf.hp h.safe.wf.rc) hm)) hroom nr

end

end ConLecheX86.F2.Prove.Head
