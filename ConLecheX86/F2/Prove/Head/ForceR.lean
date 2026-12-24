import ConLecheX86.F2.Prove.Head.KnotC
import ConLecheX86.F2.Prove.Head.WmCode
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.F7.WcR1Aux
import ConLecheX86.Prove.Env.FindLemmas
import ConLecheX86.Prove.F7.WcR3Aux
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (KSig KnotWords LimitCell FuelCell TowerCell cStackSlack fuelTop)
open ConLecheX86.F2.Prove.Head.WmCode

namespace ConLecheX86.F2.Prove.Head

variable [XHost] {V : KView} {wm : WMem V} {Gd : Nat → Expr → Prop} {Lv : EnvV → Store → Handle → Expr → Expr → Prop} {lr : EnvV → Handle → Handle → Array Handle → RM Handle}

/-- The cuts: the entry; `wm_force__done`, where the two calls meet: the node `v`, the area `A1`, the note, the state, its image, the fuel. -/
inductive FoCut (V : KView)
  | entry
  | done (v : Handle) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)

def FoGot (y : KArgs V (ArA Nat)) (v : Handle) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) : Prop :=
  (y.a.A.h y.a.a = 0 ∧ y.a.A.rh (y.a.A.p y.a.a) = 0 ∧
    (if y.a.A.rl (y.a.A.p y.a.a) = 0 then wmInstHF2 (lr y.fe) y.a.A (y.a.A.rt (y.a.A.p y.a.a)) (Area.ix (y.a.A.rtop (y.a.A.p y.a.a)))
      else wmInstLHF2 (lr y.fe) y.a.A (y.a.A.rt (y.a.A.p y.a.a)) (Area.ix (y.a.A.rtop (y.a.A.p y.a.a))) (y.a.A.rl (y.a.A.p y.a.a))) y.σ = .ok ((v, A1), σ1)) ∧
  A1.Wf ∧ A1.Made (y.a.A.p y.a.a) ∧ v < 2 ^ 32 ∧ KRep V y.fe x1 σ1 ∧ KGeom V y.x x1 ∧ y.σ.store.Ext σ1.store ∧ φ1 ≤ y.φ ∧
  KPadsKept y.σ.store σ1.store y.x.img x1.img ∧ NoteOK wm y.a.lo nt1 A1 σ1.store x1.kept ∧ (A1.h y.a.a ≠ 0 → A1.h y.a.a = v)

def foCuts (n : Nat) (y : KArgs V (ArA Nat)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (FoCut V) where
  lab | .entry => "wm_force" | .done .. => "wm_force__done"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s
    | .done v A1 nt1 σ1 x1 φ1 => fun s => FoGot (wm := wm) (lr := lr) y v A1 nt1 σ1 x1 φ1 ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧
        s.regs.rax.toBitVec.toNat = v ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  mem
    | .entry => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((forceC Gd Lv lr V wm n).pre y t.noMem ∗ R))
    | .done _ A1 nt1 _ x1 φ1 => fun _ => SepProp.Satisfies (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ BitVec.ofNat 64 (y.a.A.p y.a.a)) ∗
        memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (KCells V y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗ (AreaC y.a.b A1 ∗ ((y.a.b + 56#64) ↦₆₄ nt1)) ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R)
  meas | .entry => fun _ => 1 | .done .. => fun _ => 0

/-- What a run of the callee gives. -/
theorem got_of {y : KArgs V (ArA Nat)} (hR : RelOK Gd (Lv y.fe)) (hlr : LrOK (Lv y.fe) (lr y.fe)) {v : Handle} {A1 : Area} {nt1 : BitVec 64} {σ1 : RState} {x1 : KImg V} {φ1 : Nat}
    (hwf : y.σ.store.WF) (hA : y.a.A.Wf) (h0 : y.a.A.h y.a.a = 0) (h1 : y.a.A.rh (y.a.A.p y.a.a) = 0)
    {lo bt hi : Nat} {X : Expr} (hs : SlotR Gd (Lv y.fe) y.σ.store y.a.A lo bt hi y.a.a X)
    (hrun : (if y.a.A.rl (y.a.A.p y.a.a) = 0 then wmInstHF2 (lr y.fe) y.a.A (y.a.A.rt (y.a.A.p y.a.a)) (Area.ix (y.a.A.rtop (y.a.A.p y.a.a)))
      else wmInstLHF2 (lr y.fe) y.a.A (y.a.A.rt (y.a.A.p y.a.a)) (Area.ix (y.a.A.rtop (y.a.A.p y.a.a))) (y.a.A.rl (y.a.A.p y.a.a))) y.σ = .ok ((v, A1), σ1))
    (hrep1 : KRep V y.fe x1 σ1) (hgeo1 : KGeom V y.x x1) (hext1 : y.σ.store.Ext σ1.store) (hφ1 : φ1 ≤ y.φ)
    (hpk1 : KPadsKept y.σ.store σ1.store y.x.img x1.img) (hnt1 : NoteOK wm y.a.lo nt1 A1 σ1.store x1.kept) :
    FoGot (wm := wm) (lr := lr) y v A1 nt1 σ1 x1 φ1 := by
  have hr : RecR Gd (Lv y.fe) y.σ.store y.a.A lo bt (y.a.A.p y.a.a) X := by
    cases hs with
    | node _ g0 _ _ => exact absurd h0 g0
    | rcd _ _ _ _ h => exact h
  obtain @⟨_, e, T, T', Vs, hm0, d1, dsat, d2, d3, dV, dg, db⟩ := hr
  have key : Built Gd (Lv y.fe) bt y.a.A y.σ A1 σ1 ∧ σ1.store.decodeE v = some (T'.instantiateList Vs) := by
    have hrun' := hrun
    rw [d3, Area.ix_off] at hrun'
    split at hrun'
    · rename_i hz
      rw [hz] at d2; have := hR.zero d2; subst this
      have h := (all_specF2 hR hlr).2.2.2 _ _ _ _ _ _ hrun' _ _ _ hwf hA d1 dsat dV dg
      exact h
    · have h := (all_specF2 hR hlr).2.1 _ _ _ _ _ _ _ hrun' _ _ _ _ hwf hA d1 dsat d2 dV dg
      exact h
  obtain ⟨hB, hY⟩ := key
  exact ⟨⟨h0, h1, hrun⟩, hB.awf, (hB.keep lo).made hm0, (dec_bounds hB.wf hY).2, hrep1, hgeo1, hext1, hφ1, hpk1, hnt1, fun h => by
    rcases (hB.keep lo).h (.inr trivial) hs with e | ⟨-, e⟩
    · exact absurd (e.trans h0) h
    · exact ConLecheX86.Link.decodeE_inj hB.wf e hY⟩

/-- The model's run behind the callee's. -/
theorem foGot_run {y : KArgs V (ArA Nat)} {v : Handle} {A1 : Area} {nt1 : BitVec 64} {σ1 : RState} {x1 : KImg V} {φ1 : Nat} (h : FoGot (wm := wm) (lr := lr) y v A1 nt1 σ1 x1 φ1) :
    wmForceHF2 (lr y.fe) y.a.A y.a.a y.σ = .ok ((v, (A1.setR (y.a.A.p y.a.a) 2 v).setH y.a.a v), σ1) := by
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := h
  rw [wmForceH_eqF2]
  simp only [ne_eq, h0, not_true_eq_false, ite_false, h1]
  by_cases hl : y.a.A.rl (y.a.A.p y.a.a) = 0
  · rw [ite_eq_left hl] at h2 ⊢; simp only [bind, StateT.bind, h2, Except.bind]; rfl
  · rw [ite_eq_right hl] at h2 ⊢; simp only [bind, StateT.bind, h2, Except.bind]; rfl

set_option maxHeartbeats 16000000 in
theorem done_region {k : Nat} (hk : XInfixAt code_wm_force k) (n : Nat) (y : KArgs V (ArA Nat)) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (forceC Gd Lv lr V wm n).args y t.noMem) (hacc : (forceC Gd Lv lr V wm n).acc y t.noMem)
    (v : Handle) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (foCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((forceC Gd Lv lr V wm n).Outcome 0 y R ra t) (.done v A1 nt1 σ1 x1 φ1) := by
  xenter hk
  obtain ⟨h14, h15, hbp, hdi, hrep, hφ, hlo, hneed, hwf, hA, hn, hnt⟩ := hargs
  obtain ⟨hka, ⟨haw, hanb⟩, harea⟩ := hacc
  obtain ⟨hgot, hsp, hax, gbp, gbx, g12, g13, g14, g15, hdfs, hkept, hlim⟩ := hpre
  have hrun := foGot_run hgot
  obtain ⟨-, hA1, hm1, hv, hrep1, hgeo1, hext1, hφ1, hpk1, hnt1, hsame⟩ := hgot
  change t.regs.rbp.toBitVec = y.a.b at hbp
  change t.regs.rdi.toBitVec = t.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off y.a.a) at hdi
  obtain ⟨bt, hi, X, hs⟩ := hwf
  have hin : y.a.a < Area.nSlots := by cases hs <;> assumption
  have hin' : y.a.a < 1024 := hin
  obtain ⟨o, ho⟩ : ∃ o, o = y.a.A.p y.a.a := ⟨_, rfl⟩
  rw [← ho] at hm1 hrun ⊢
  have q1 := hm1.lo; have q2 := hm1.hi; have q3 := hm1.al; have q4 := hA1.hi
  simp only [Area.recLo, Area.recHi] at q1 q4
  have hsbp : s.regs.rbp.toBitVec = y.a.b := by rw [gbp]; exact hbp
  have hl1 : (A1.hp.drop y.a.a).length = 2048 - y.a.a := by rw [List.length_drop, hA1.hp]
  have hl2 : (A1.rc.drop ((o - Area.recLo) / 4)).length = 4140 - (o - 8320) / 4 := by rw [List.length_drop, hA1.rc]; rfl
  have hoffb : (Area.off y.a.a) = 128 + 4 * y.a.a := rfl
  have hbN : (t.regs.rdi.toBitVec - y.a.b).toNat = Area.off y.a.a := by
    rw [hdi, hbp, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, hoffb]; lia
  have hoN : (s.regs.rbp.toBitVec + BitVec.ofNat 64 o - y.a.b).toNat = o := by
    rw [hsbp, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia
  have hw1 : WrOK t.regs.rdi.toBitVec (4 * (A1.hp.drop y.a.a).length) := haw.within (by rw [hbN, hl1, hoffb]; lia)
  have hw2 : WrOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 o) (4 * (A1.rc.drop ((o - Area.recLo) / 4)).length) := haw.within (by rw [hoN, hl2]; lia)
  have g0 : 0 < (A1.hp.drop y.a.a).length := by rw [hl1]; lia
  have k2 : 2 < (A1.rc.drop ((o - Area.recLo) / 4)).length := by rw [hl2]; lia
  have hroom : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have hsplit := memRegion_split_below (lo := y.lo) (r := t.regs.rsp.toBitVec) (n := 24) (by lia)
  have hrN : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    have := t.regs.rsp.toBitVec.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := StackArea.guard harea (show y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat by lia)
  simp only [AreaC]
  rw [hp_split y.a.b hA1 hin, rc_split y.a.b hA1 hm1, ← hbp, ← hdi, hbp, ← hsbp]
  have hts : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hts] at hsr hsw ⊢
  xrun hk
  xend
  have hvw : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hax, BitVec.toNat_ofNat]
  have ws : ((A1.setR o 2 v).setH y.a.a v).Wf := (hA1.setR o 2 v).setH y.a.a v
  have ms : ((A1.setR o 2 v).setH y.a.a v).Made o := ⟨hm1.lo, hm1.hi, hm1.al⟩
  have p1 := set_drop A1.hp y.a.a 0 (BitVec.ofNat 32 v)
  have p2 := set_drop A1.rc ((o - Area.recLo) / 4) 2 (BitVec.ofNat 32 v)
  have eh : ((A1.setR o 2 v).setH y.a.a v).hp = A1.hp.set (y.a.a + 0) (BitVec.ofNat 32 v) := rfl
  have er : ((A1.setR o 2 v).setH y.a.a v).rc = A1.rc.set ((o - Area.recLo) / 4 + 2) (BitVec.ofNat 32 v) := rfl
  refine arC.out_ret v ((A1.setR o 2 v).setH y.a.a v) nt1 σ1 x1 φ1 (by rw [hts]; show s.regs.rsp.toBitVec + 32#64 = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    (by first | rfl | exact hdfs) ⟨gbx, gbp, g12, g13, g14, g15⟩ Kept.intro ⟨hrun, by show (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = v; rw [hvw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv], hrep1, hgeo1, hext1, hφ1, hpk1, ?_⟩ ?_
  · refine hnt1.step (fun j _ hj => ?_) rfl rfl hrep1.1.wf2 hrep1.1.wf2 (Store.Ext.refl _)
    show ((A1.setR o 2 v).setH y.a.a v).h j = A1.h j
    rw [Area.h_setH (hA1.setR o 2 v) hin hv]
    split
    · rename_i e; subst e; exact (hsame hj).symm
    · rfl
  refine SepProp.Satisfies.mono ?_ hm
  simp only [AreaC]
  rw [hp_split y.a.b ws hin, rc_split y.a.b ws ms, eh, er, p1.1, p1.2, p2.1, p2.2, ← hbp, ← hdi, hbp, ← hsbp, hvw, hsplit, hts]
  have h24 : memRegion (s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24) 24 =
      memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 := by
    have hn := s.regs.rsp.toBitVec.isLt
    have hs1 : s.regs.rsp.toBitVec.toNat + 24 < 2 ^ 64 := by rw [hsp, hrN]; have := t.regs.rsp.toBitVec.isLt; lia
    rw [show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_split _ 8 16 (by lia), memRegion_split _ 8 8 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)),
      show s.regs.rsp.toBitVec + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have hlow : (s.regs.rsp.toBitVec + 24#64).toNat - 24 = s.regs.rsp.toBitVec.toNat := by
    have hs1 : s.regs.rsp.toBitVec.toNat + 24 < 2 ^ 64 := by rw [hsp, hrN]; have := t.regs.rsp.toBitVec.isLt; lia
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [h24, hlow]
  xent

theorem pack_zero {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : pack a b = 0#64) : a = 0 ∧ b = 0 := by
  have h' := congrArg BitVec.toNat h
  rw [ConLecheX86.Prove.Env.pack_toNat ha hb, BitVec.toNat_ofNat, Nat.zero_mod] at h'
  exact ⟨by lia, by lia⟩

theorem two32_lt : (2 : Nat) ^ 32 < 2 ^ 64 := by decide

set_option maxHeartbeats 16000000 in
theorem force_region {k : Nat} (hk : XInfixAt code_wm_force k) (hR : ∀ fe, RelOK Gd (Lv fe)) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (n : Nat)
    (hI : ∀ m, m < n → (instC Gd Lv lr V wm m).Meets 0 (Kraken.Labels.label! "wm_inst"))
    (hL : ∀ m, m < n → (instLC Gd Lv lr V wm m).Meets 0 (Kraken.Labels.label! "wm_inst_l"))
    (y : KArgs V (ArA Nat)) (R : SepProp) (ra : Int64) (t : MachineData) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hargs : (forceC Gd Lv lr V wm n).args y t.noMem) (hacc : (forceC Gd Lv lr V wm n).acc y t.noMem) :
    (foCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((forceC Gd Lv lr V wm n).Outcome 0 y R ra t) .entry := by
  xenter hk
  have hR := hR y.fe
  have hlr : LrOK (Lv y.fe) (lr y.fe) := hlr y.fe
  obtain ⟨hregs, hdfs, hkept⟩ := hpre
  obtain ⟨h14, h15, hbp, hdi, hrep, hφ, hlo, hneed, hwf, hA, hn, hnt⟩ := hargs
  obtain ⟨hka, ⟨haw, hanb⟩, harea⟩ := hacc
  obtain ⟨bt, hi, X, hs⟩ := hwf
  change t.regs.r14.toBitVec = y.S at h14
  change t.regs.r15.toBitVec = y.B at h15
  change t.regs.rbp.toBitVec = y.a.b at hbp
  change t.regs.rdi.toBitVec = t.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off y.a.a) at hdi
  change t.regs.rsp.toBitVec.toNat ≤ n at hn
  have hin : y.a.a < Area.nSlots := by cases hs <;> assumption
  have hin' : y.a.a < 1024 := hin
  have hS : WrOK t.regs.r14.toBitVec 4096 := by rw [h14]; exact hka.1.1
  have hl1 : (y.a.A.hp.drop y.a.a).length = 2048 - y.a.a := by rw [List.length_drop, hA.hp]
  have hoffb : (Area.off y.a.a) = 128 + 4 * y.a.a := rfl
  have hbN : (t.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off y.a.a) - y.a.b).toNat = Area.off y.a.a := by
    rw [hbp, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, hoffb]; lia
  have hw1 : WrOK t.regs.rdi.toBitVec (4 * (y.a.A.hp.drop y.a.a).length) := by
    rw [hdi]; exact haw.within (by rw [hbN, hl1, hoffb]; lia)
  have hr1 := RdOK.of_wr hw1
  have g0 : 0 < (y.a.A.hp.drop y.a.a).length := by rw [hl1]; lia
  have g1 : 1024 < (y.a.A.hp.drop y.a.a).length := by rw [hl1]; lia
  have e0 : (y.a.A.hp.drop y.a.a).getD 0 0#32 = BitVec.ofNat 32 (y.a.A.h y.a.a) := by
    rw [getD_drop, Nat.add_zero, Area.h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : (y.a.A.hp.drop y.a.a).getD 1024 0#32 = BitVec.ofNat 32 (y.a.A.p y.a.a) := by
    rw [getD_drop, Area.p, BitVec.ofNat_toNat, BitVec.setWidth_eq, Area.nSlots, Nat.add_comm]
  have hh32 : y.a.A.h y.a.a < 2 ^ 32 := (y.a.A.hp.getD y.a.a 0#32).isLt
  have hp32 : y.a.A.p y.a.a < 2 ^ 32 := (y.a.A.hp.getD (Area.nSlots + y.a.a) 0#32).isLt
  have hrd : RdOK t.regs.rsp.toBitVec 8 := by
    obtain ⟨h1, -⟩ : StackAt 0 t.regs.rsp.toBitVec := StackArea.guard (slack := 0) harea (by have := harea.1; lia)
    simpa using h1
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst { s with regs := t.regs } (by rw [← hregs]) ?_
  have hpre_eq : (forceC Gd Lv lr V wm n).pre y t.noMem = (KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ (AreaC y.a.b y.a.A ∗ ((y.a.b + 56#64) ↦₆₄ y.a.nt)) ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) := rfl
  rw [hpre_eq]
  simp only [AreaC, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [hp_split y.a.b hA hin, ← hbp, ← hdi, ← h14]
  xstep 4
  ·
    rename_i h0
    rw [e0] at h0
    have h0' : y.a.A.h y.a.a ≠ 0 := by intro h; rw [h] at h0; exact absurd h0 (by decide)
    xrun hk
    xend
    refine arC.out_ret (y.a.A.h y.a.a) y.a.A y.a.nt y.σ y.x y.φ rfl (by first | rfl | exact hdfs) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ Kept.intro
      ⟨?_, ?_, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hnt⟩ ?_
    · show wmForceHF2 (lr y.fe) y.a.A y.a.a y.σ = _
      rw [wmForceH_eqF2, ite_eq_left h0']; rfl
    · show (BitVec.setWidth 32 (BitVec.setWidth 64 ((y.a.A.hp.drop y.a.a).getD 0 0#32))).toNat = _
      rw [e0, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh32, Nat.mod_eq_of_lt (Nat.lt_trans hh32 two32_lt),
        Nat.mod_eq_of_lt hh32]
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [AreaC, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hp_split y.a.b hA hin, ← hbp, ← hdi, ← h14]
      xent
  ·
    rename_i h0
    rw [e0] at h0
    have h0' : y.a.A.h y.a.a = 0 := by
      have := congrArg BitVec.toNat h0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh32] at this; simpa using this
    have hr : RecR Gd (Lv y.fe) y.σ.store y.a.A y.a.lo bt (y.a.A.p y.a.a) X := by
      cases hs with
      | node _ g0 _ _ => exact absurd h0' g0
      | rcd _ _ _ _ h => exact h
    have hm0 : y.a.A.Made (y.a.A.p y.a.a) := by cases hr; assumption
    xstep 1
    obtain ⟨o, ho⟩ : ∃ o, o = y.a.A.p y.a.a := ⟨_, rfl⟩
    have ecx : BitVec.setWidth 64 ((y.a.A.hp.drop y.a.a).getD 1024 0#32) = BitVec.ofNat 64 o := by
      rw [e1, ← ho]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 32 by rw [ho]; exact hp32)]
    rw [ecx, hbp, rc_split y.a.b hA hm0, ← ho, ← hbp]
    obtain ⟨j, hj⟩ : ∃ j, j = (o - Area.recLo) / 4 := ⟨_, rfl⟩
    rw [← hj]
    rw [← ho] at hm0 hr
    have q1 := hm0.lo; have q2 := hm0.hi; have q3 := hm0.al; have q4 := hA.hi
    simp only [Area.recLo, Area.recHi] at q1 q4
    have hl2 : (y.a.A.rc.drop j).length = 4140 - (o - 8320) / 4 := by rw [List.length_drop, hA.rc, hj]; rfl
    have k0 : 0 < (y.a.A.rc.drop j).length := by rw [hl2]; lia
    have k1 : 1 < (y.a.A.rc.drop j).length := by rw [hl2]; lia
    have k2 : 2 < (y.a.A.rc.drop j).length := by rw [hl2]; lia
    have k3 : 3 < (y.a.A.rc.drop j).length := by rw [hl2]; lia
    have hoN : (t.regs.rbp.toBitVec + BitVec.ofNat 64 o - y.a.b).toNat = o := by
      rw [hbp, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia
    have hw2 : WrOK (t.regs.rbp.toBitVec + BitVec.ofNat 64 o) (4 * (y.a.A.rc.drop j).length) :=
      haw.within (by rw [hoN, hl2]; lia)
    have hr2 := RdOK.of_wr hw2
    have w0 : (y.a.A.rc.drop j).getD 0 0#32 = BitVec.ofNat 32 (y.a.A.rt o) := by
      rw [getD_drop, hj, Area.rt, Area.r, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have w1 : (y.a.A.rc.drop j).getD 1 0#32 = BitVec.ofNat 32 (y.a.A.rtop o) := by
      rw [getD_drop, hj, Area.rtop, Area.r, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have w2 : (y.a.A.rc.drop j).getD 2 0#32 = BitVec.ofNat 32 (y.a.A.rh o) := by
      rw [getD_drop, hj, Area.rh, Area.r, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have w3 : (y.a.A.rc.drop j).getD 3 0#32 = BitVec.ofNat 32 (y.a.A.rl o) := by
      rw [getD_drop, hj, Area.rl, Area.r, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have b0 : y.a.A.rt o < 2 ^ 32 := BitVec.isLt _
    have b1 : y.a.A.rtop o < 2 ^ 32 := BitVec.isLt _
    have b2 : y.a.A.rh o < 2 ^ 32 := BitVec.isLt _
    have b3 : y.a.A.rl o < 2 ^ 32 := BitVec.isLt _
    have w23 : u64At (y.a.A.rc.drop j) 2 = pack (y.a.A.rh o) (y.a.A.rl o) := u64At_eq_packU w2 w3 b2
    have hwf := hrep.1.wf
    have hr' := hr
    obtain @⟨_, e, T, T', Vs, _, d1, dsat, d2, d3, dV, dg, db⟩ := hr'
    have hrspN := t.regs.rsp.toBitVec.isLt
    have hw0 : (BitVec.setWidth 64 ((y.a.A.rc.drop j).getD 0 0#32)).toNat = y.a.A.rt o := by
      rw [w0, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b0, Nat.mod_eq_of_lt (Nat.lt_trans b0 two32_lt)]
    have hw1' : BitVec.setWidth 64 ((y.a.A.rc.drop j).getD 1 0#32) = BitVec.ofNat 64 (Area.off e) := by
      rw [w1, d3]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show Area.off e < 2 ^ 32 by rw [← d3]; exact b1)]
    have hrs : 24 ≤ t.regs.rsp.toBitVec.toNat → (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
      intro h; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    xstep 3
    ·
      rename_i hz
      have lo32 : (BitVec.setWidth 32 (u64At (y.a.A.rc.drop j) 2)).toNat = y.a.A.rh o := by
        rw [w23, BitVec.toNat_setWidth, ConLecheX86.Prove.Env.pack_toNat b2 b3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b2]
      xrun hk
      · xend
        exact arC.out_end ConLecheX86.Prove.Exit.GiveUp.exhausted rfl rfl (by first | rfl | exact hdfs) Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
      ·
        rename_i hc hg
        have z2 : y.a.A.rh o = 0 := by rw [← lo32, hc]; rfl
        have z3 : y.a.A.rl o ≠ 0 := by
          intro h; rw [w23, z2, h] at hz; exact absurd hz (by decide)
        have hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by simpa [BitVec.ult] using hg
        have hroom : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
        rw [memRegion_split_below (r := t.regs.rsp.toBitVec) (n := 24) (by lia)]
        obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := StackArea.guard harea (show y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat by lia)
        xrun hk
        have hw3 : (u64At (y.a.A.rc.drop j) 2 >>> 32).toNat = y.a.A.rl o := by
          rw [w23, BitVec.toNat_ushiftRight, ConLecheX86.Prove.Env.pack_toNat b2 b3, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by decide),
            Nat.div_eq_of_lt b2, Nat.zero_add]
        have hrs := hrs (by lia)
        have hL' := hL (t.regs.rsp.toBitVec.toNat - 32) (by lia)
        refine wpS_callA V (y := ⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨⟨y.a.A.rt o, e, y.a.A.rl o⟩, y.a.b, y.a.A, y.a.nt, y.a.lo⟩⟩)
          (F := ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ BitVec.ofNat 64 o) ∗
            memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
          (by xtgt) hL' ?_ h14 h15 hbp ⟨hw0, hw3, z3, Or.inr ?_⟩ hrep hφ hlo ?_
          ⟨bt, o, T, T', Vs, d1, dsat, d2, dV, dg⟩ hA ?_ hnt hka ⟨haw, hanb⟩ ?_ ?_ (by first | rfl | exact hdfs) ?_ ?_
        · simp only [ArAt, AreaC, KnotWords, LimitCell, FuelCell, TowerCell]
          rw [hp_split y.a.b hA hin, rc_split y.a.b hA hm0, ← hj, ← hbp, ← hdi, ← h14, hrs]
          xent
        · show t.regs.rbp.toBitVec + _ = t.regs.rbp.toBitVec + _
          rw [hw1']
        · show y.lo.toNat + 0 + 8 ≤ (t.regs.rsp.toBitVec - 24#64).toNat
          rw [hrs]; lia
        · show (t.regs.rsp.toBitVec - 24#64).toNat ≤ _
          rw [hrs]; lia
        · show StackArea y.lo (t.regs.rsp.toBitVec - 24#64 - 8#64)
          rw [show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact StackArea.below harea (by lia)
        · show (t.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
          rw [hrs]; lia
        · intro s' v A1 nt1 σ1 x1 φ1 hrun hres hrep1 hgeo1 hext1 hφ1 hpk1 hnt1
          simp only [ArAt]
          xrun hk
          xcut (.done v A1 nt1 σ1 x1 φ1)
          · refine ⟨got_of hR hlr hrep.1.wf hA h0' (ho ▸ z2) hs ?_ hrep1 hgeo1 hext1 hφ1 hpk1 hnt1, rfl, hres, rfl, rfl, rfl, rfl, rfl, rfl, by first | rfl | exact hdfs, Kept.intro, hlim⟩
            rw [← ho, ite_eq_right z3, d3, Area.ix_off]; exact hrun
          · rw [← ho]
            xsep hm
        · intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (arC.out_end_of hg' rfl rfl Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))
      ·
        rename_i hc
        have z2 : y.a.A.rh o ≠ 0 := by
          intro h
          have e : BitVec.setWidth 32 (u64At (y.a.A.rc.drop j) 2) = 0#32 := BitVec.eq_of_toNat_eq (by rw [lo32, h]; rfl)
          rw [e] at hc; exact absurd hc (by decide)
        xend
        have hvw : BitVec.setWidth 32 (u64At (y.a.A.rc.drop j) 2) = BitVec.ofNat 32 (y.a.A.rh o) := by
          apply BitVec.eq_of_toNat_eq; rw [lo32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b2]
        have ws : (y.a.A.setH y.a.a (y.a.A.rh o)).Wf := hA.setH y.a.a (y.a.A.rh o)
        have ms : (y.a.A.setH y.a.a (y.a.A.rh o)).Made o := ⟨hm0.lo, hm0.hi, hm0.al⟩
        have p1 := set_drop y.a.A.hp y.a.a 0 (BitVec.ofNat 32 (y.a.A.rh o))
        have eh : (y.a.A.setH y.a.a (y.a.A.rh o)).hp = y.a.A.hp.set (y.a.a + 0) (BitVec.ofNat 32 (y.a.A.rh o)) := rfl
        have er : (y.a.A.setH y.a.a (y.a.A.rh o)).rc = y.a.A.rc := rfl
        refine arC.out_ret (y.a.A.rh o) (y.a.A.setH y.a.a (y.a.A.rh o)) y.a.nt y.σ y.x y.φ rfl (by first | rfl | exact hdfs) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ Kept.intro
          ⟨?_, lo32, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, ?_⟩ ?_
        · show wmForceHF2 (lr y.fe) y.a.A y.a.a y.σ = _
          rw [wmForceH_eqF2, ite_eq_right (by simpa using h0'), ← ho, ite_eq_left z2]; rfl
        · refine hnt.step (fun j _ hj => ?_) rfl rfl hrep.1.wf2 hrep.1.wf2 (Store.Ext.refl _)
          show (y.a.A.setH y.a.a (y.a.A.rh o)).h j = y.a.A.h j
          rw [Area.h_setH hA hin b2]
          split
          · rename_i e; subst e; exact absurd h0' hj
          · rfl
        · refine SepProp.Satisfies.mono ?_ hm
          simp only [AreaC, KnotWords, LimitCell, FuelCell, TowerCell]
          rw [hp_split y.a.b ws hin, rc_split y.a.b ws ms, eh, er, p1.1, p1.2, ← hj, ← hbp, ← hdi, ← h14, hvw]
          xent
    ·
      rename_i hz
      rw [w23] at hz
      obtain ⟨z2, z3⟩ := pack_zero b2 b3 hz
      xstep 2
      · xend
        exact arC.out_end ConLecheX86.Prove.Exit.GiveUp.exhausted rfl rfl (by first | rfl | exact hdfs) Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
      · rename_i hg
        have hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by simpa [BitVec.ult] using hg
        have hroom : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
        rw [memRegion_split_below (r := t.regs.rsp.toBitVec) (n := 24) (by lia)]
        obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := StackArea.guard harea (show y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat by lia)
        xrun hk
        have hrs := hrs (by lia)
        have hI' := hI (t.regs.rsp.toBitVec.toNat - 32) (by lia)
        refine wpS_callA V (y := ⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨⟨y.a.A.rt o, e, 0⟩, y.a.b, y.a.A, y.a.nt, y.a.lo⟩⟩) (F := ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ BitVec.ofNat 64 o) ∗
            memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
          (by xtgt) hI' ?_ h14 h15 hbp ⟨hw0, rfl, Or.inr ?_⟩ hrep hφ hlo ?_
          ⟨bt, o, T, T, Vs, d1, dsat, ?_, dV, ?_⟩ hA ?_ hnt hka ⟨haw, hanb⟩ ?_ ?_ (by first | rfl | exact hdfs) ?_ ?_
        · simp only [ArAt, AreaC, KnotWords, LimitCell, FuelCell, TowerCell]
          rw [hp_split y.a.b hA hin, rc_split y.a.b hA hm0, ← hj, ← hbp, ← hdi, ← h14, hrs]
          xent
        · show t.regs.rbp.toBitVec + _ = t.regs.rbp.toBitVec + _
          rw [hw1']
        · show y.lo.toNat + 0 + 8 ≤ (t.regs.rsp.toBitVec - 24#64).toNat
          rw [hrs]; lia
        · rw [z3] at d2; have := hR.zero d2; subst this; exact d2
        · rw [z3] at d2; have := hR.zero d2; subst this; exact dg
        · show (t.regs.rsp.toBitVec - 24#64).toNat ≤ _
          rw [hrs]; lia
        · show StackArea y.lo (t.regs.rsp.toBitVec - 24#64 - 8#64)
          rw [show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact StackArea.below harea (by lia)
        · show (t.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
          rw [hrs]; lia
        · intro s' v A1 nt1 σ1 x1 φ1 hrun hres hrep1 hgeo1 hext1 hφ1 hpk1 hnt1
          simp only [ArAt]
          xrun hk
          xcut (.done v A1 nt1 σ1 x1 φ1)
          · refine ⟨got_of hR hlr hrep.1.wf hA h0' (ho ▸ z2) hs ?_ hrep1 hgeo1 hext1 hφ1 hpk1 hnt1, rfl, hres, rfl, rfl, rfl, rfl, rfl, rfl, by first | rfl | exact hdfs, Kept.intro, hlim⟩
            rw [← ho, ite_eq_left z3, d3, Area.ix_off]; exact hrun
          · rw [← ho]
            xsep hm
        · intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (arC.out_end_of hg' rfl rfl Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))

/-- **`wm_force` meets its contract at `n`**, from those of `wm_inst` and `wm_inst_l` below `n`. -/
theorem force_step {k : Nat} (hk : XInfixAt code_wm_force k) (hR : ∀ fe, RelOK Gd (Lv fe)) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (n : Nat)
    (hI : ∀ m, m < n → (instC Gd Lv lr V wm m).Meets 0 (Kraken.Labels.label! "wm_inst"))
    (hL : ∀ m, m < n → (instLC Gd Lv lr V wm m).Meets 0 (Kraken.Labels.label! "wm_inst_l")) :
    (forceC Gd Lv lr V wm n).Meets 0 (Kraken.Labels.label! "wm_force") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (foCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).runs_label (fun
      | .entry => force_region hk hR hlr n hI hL y R ra t hal hdf hargs hacc
      | .done v A1 nt1 σ1 x1 φ1 => done_region hk n y R ra t hargs hacc v A1 nt1 σ1 x1 φ1)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hmem

end ConLecheX86.F2.Prove.Head
