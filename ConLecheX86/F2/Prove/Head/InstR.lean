import ConLecheX86.F2.Prove.Head.ForceR
import ConLecheX86.F2.Prove.Head.RangeK
import ConLecheX86.F2.Models.Head.Safe
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Store.Height
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.Infer.AppMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (KSig KnotWords LimitCell FuelCell TowerCell cStackSlack fuelTop LiveE RangeA resH)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (KCells_eq rng_lbr lbr_zero lbr_ne_zero live_facts)
open ConLecheX86.F2.Prove.Head.WmCode

namespace ConLecheX86.F2.Prove.Head

variable [XHost] {V : KView} {wm : WMem V} {Gd : Nat → Expr → Prop} {Lv : EnvV → Store → Handle → Expr → Expr → Prop} {lr : EnvV → Handle → Handle → Array Handle → RM Handle}

/-- The cuts of `wm_inst`: the entry; before the slot that lies `j` below the top; behind it; the large term; its walk with a number of its own. -/
inductive InCut (V : KView)
  | entry
  | loop (j : Nat) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  | next (j : Nat) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  | big (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  | new (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)

/-- What holds at every cut behind the entry. -/
structure InSt (wm : WMem V) (Gd : Nat → Expr → Prop) (Lv : EnvV → Store → Handle → Expr → Expr → Prop) (y : KArgs V (ArA InA)) (t : MachineData) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState)
    (x1 : KImg V) (φ1 : Nat) (s : MachineData) : Prop where
  rep : KRep V y.fe x1 σ1
  geom : KGeom V y.x x1
  ext : y.σ.store.Ext σ1.store
  fuel : φ1 ≤ y.φ
  pads : KPadsKept y.σ.store σ1.store y.x.img x1.img
  awf : A1.Wf
  keep : ∀ lo, Keep Gd (Lv y.fe) y.σ.store y.a.A lo (fun _ => True) σ1.store A1
  note : NoteOK wm y.a.lo nt1 A1 σ1.store x1.kept
  lim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  lbr0 : y.σ.store.lbr y.a.a.t ≠ 0
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64
  rbx : s.regs.rbx.toBitVec.toNat = y.a.a.t
  r12 : s.regs.r12.toBitVec = y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)
  rbp : s.regs.rbp = t.regs.rbp
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s

/-- The memory behind the entry. -/
def InMem (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (A1 : Area) (nt1 : BitVec 64) (x1 : KImg V) (φ1 : Nat) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (KCells V y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗ (AreaC y.a.b A1 ∗ ((y.a.b + 56#64) ↦₆₄ nt1)) ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R

def InMemG (wm : WMem V) (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (A1 : Area) (nt1 : BitVec 64) (x1 : KImg V) (φ1 : Nat) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((KNoGen0 wm y.S y.B x1 ∗ ((y.S + 3640#64) ↦₃₂ wm.gen x1.kept) ∗ ((y.S + 3644#64) ↦₃₂ wm.old x1.kept)) ∗ KnotWords y.S y.lim φ1 y.e ∗ (AreaC y.a.b A1 ∗ ((y.a.b + 56#64) ↦₆₄ nt1)) ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R

omit [XHost] in
theorem inMem_opener (wm : WMem V) (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (A1 : Area) (nt1 : BitVec 64) (x1 : KImg V) (φ1 : Nat) :
    InMem y R ra t A1 nt1 x1 φ1 = (memRegion (y.S + 4020#64) 4 ∗ InMemG wm y R ra t A1 nt1 x1 φ1) := by
  unfold InMem InMemG
  rw [kcells_opener wm]
  generalize KNoGen0 wm y.S y.B x1 ∗ _ = K
  ac_rfl

/-- The number of slots asked for. -/
def InN (y : KArgs V (ArA InA)) : Nat := y.σ.store.lbr y.a.a.t

def inCuts (n : Nat) (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (InCut V) where
  lab | .entry => "wm_inst" | .loop .. => "wm_inst__l" | .next .. => "wm_inst__n" | .big .. => "wm_inst__big" | .new .. => "wm_inst__new"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s
    | .loop j A1 nt1 σ1 x1 φ1 => fun s => InSt wm Gd Lv y t A1 nt1 σ1 x1 φ1 s ∧ 1 ≤ j ∧ j ≤ InN y ∧ s.regs.r13.toBitVec = - BitVec.ofNat 64 j ∧
        wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (InN y) y.σ = wmSlotsHF2 (lr y.fe) A1 y.a.a.e j σ1
    | .next j A1 nt1 σ1 x1 φ1 => fun s => InSt wm Gd Lv y t A1 nt1 σ1 x1 φ1 s ∧ 1 ≤ j ∧ j ≤ InN y ∧ s.regs.r13.toBitVec = - BitVec.ofNat 64 j ∧
        wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (InN y) y.σ = wmSlotsHF2 (lr y.fe) A1 y.a.a.e (j - 1) σ1
    | .big A1 nt1 σ1 x1 φ1 => fun s => InSt wm Gd Lv y t A1 nt1 σ1 x1 φ1 s ∧ wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (InN y) y.σ = .ok (A1, σ1) ∧
        s.regs.rdi.toBitVec.toNat = y.a.a.t ∧ s.regs.rsi.toBitVec = y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e) ∧ s.regs.rdx.toBitVec.toNat = InN y ∧
        s.regs.rcx.toBitVec.toNat = 0 ∧ 240 ≤ (sizeMark x1.img.us y.a.a.t).toNat
    | .new A1 nt1 σ1 x1 φ1 => fun s => InSt wm Gd Lv y t A1 nt1 σ1 x1 φ1 s ∧ wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (InN y) y.σ = .ok (A1, σ1) ∧
        s.regs.rdi.toBitVec.toNat = y.a.a.t ∧ s.regs.rsi.toBitVec = y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e) ∧ s.regs.rdx.toBitVec.toNat = InN y ∧
        s.regs.rcx.toBitVec.toNat = 0 ∧ s.regs.r13.toBitVec = noteW y.a.a.e (wm.gen x1.kept) ∧ 240 ≤ (sizeMark x1.img.us y.a.a.t).toNat
  mem
    | .entry => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((instC Gd Lv lr V wm n).pre y t.noMem ∗ R))
    | .loop _ A1 nt1 _ x1 φ1 => fun _ => SepProp.Satisfies (InMem y R ra t A1 nt1 x1 φ1)
    | .next _ A1 nt1 _ x1 φ1 => fun _ => SepProp.Satisfies (InMem y R ra t A1 nt1 x1 φ1)
    | .big A1 nt1 _ x1 φ1 => fun _ => SepProp.Satisfies (InMem y R ra t A1 nt1 x1 φ1)
    | .new A1 nt1 _ x1 φ1 => fun _ => SepProp.Satisfies (InMem y R ra t A1 nt1 x1 φ1)
  meas
    | .entry => fun _ => 2 * InN y + 3
    | .loop j .. => fun _ => 2 * j + 2
    | .next j .. => fun _ => 2 * j + 1
    | .big .. => fun _ => 1
    | .new .. => fun _ => 0

/-- The slot `j` below the top. -/
theorem slot_addr {b : BitVec 64} {e j : Nat} (he : e ≤ 1024) (hj : j ≤ e) :
    b + BitVec.ofNat 64 (Area.off e) + (- BitVec.ofNat 64 j) * 4#64 = b + BitVec.ofNat 64 (Area.off (e - j)) := by
  obtain ⟨i, rfl⟩ : ∃ i, e = i + j := ⟨e - j, by lia⟩
  rw [Nat.add_sub_cancel]
  simp only [Area.off]
  have h1 : BitVec.ofNat 64 (128 + 4 * (i + j)) = BitVec.ofNat 64 (128 + 4 * i) + BitVec.ofNat 64 j * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  rw [h1]
  generalize BitVec.ofNat 64 (128 + 4 * i) = p
  generalize BitVec.ofNat 64 j = q
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 16000000 in
theorem inst_entry {k : Nat} (hk : XInfixAt code_wm_inst k) (hR : ∀ fe, RelOK Gd (Lv fe)) (n : Nat)
    (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (hdf : t.df = false)
    (hargs : (instC Gd Lv lr V wm n).args y t.noMem) (hacc : (instC Gd Lv lr V wm n).acc y t.noMem) :
    (inCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((instC Gd Lv lr V wm n).Outcome 0 y R ra t) .entry := by
  xenter hk
  have hR := hR y.fe
  obtain ⟨hregs, hdfs, hkept⟩ := hpre
  obtain ⟨h14, h15, hbp, ⟨hdi, hL0, hsi⟩, hrep, hφ, hlo, hneed, hwf, hA, hn, hnt⟩ := hargs
  obtain ⟨hka, ⟨haw, hanb⟩, harea⟩ := hacc
  obtain ⟨bt, hi, T, T', Vs, d1, dsat, d2, dV, dg⟩ := hwf
  change t.regs.r14.toBitVec = y.S at h14
  change t.regs.r15.toBitVec = y.B at h15
  change t.regs.rbp.toBitVec = y.a.b at hbp
  change t.regs.rdi.toBitVec.toNat = y.a.a.t at hdi
  change t.regs.rsp.toBitVec.toNat ≤ n at hn
  obtain ⟨nd, hv⟩ : ∃ nd, y.σ.store.viewE? y.a.a.t = some nd := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE d1
  have hlive : LiveE y.σ.store y.a.a.t := by show (y.σ.store.viewE? y.a.a.t).isSome; rw [hv]; rfl
  obtain ⟨hf0, hf3, hflen, hflt, hf32⟩ := live_facts hrep.1 hlive
  have hB : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := h15 ▸ hka.1.2.1
  have hS : WrOK t.regs.r14.toBitVec 4096 := by rw [h14]; exact hka.1.1
  have hrd : RdOK t.regs.rsp.toBitVec 8 := by
    obtain ⟨h1, -⟩ : StackAt 0 t.regs.rsp.toBitVec := StackArea.guard (slack := 0) harea (by have := harea.1; lia)
    simpa using h1
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst { s with regs := t.regs } (by rw [← hregs]) ?_
  have hpre_eq : (instC Gd Lv lr V wm n).pre y t.noMem = (KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ (AreaC y.a.b y.a.A ∗ ((y.a.b + 56#64) ↦₆₄ y.a.nt)) ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) := rfl
  rw [hpre_eq, KCells_eq, ← h14, ← h15]
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  have hin : InN y = y.σ.store.lbr y.a.a.t := rfl
  xrun hk
  ·
    xend
    exact arC.out_end ConLecheX86.Prove.Exit.GiveUp.exhausted rfl rfl (by first | rfl | exact hdfs) Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
  ·
    rename_i h0 hg
    rw [hdi] at h0
    have hl0 : y.σ.store.lbr y.a.a.t ≠ 0 := lbr_ne_zero hrep.1 hv h0
    have hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by simpa [BitVec.ult] using hg
    have hroom : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    have hrspN := t.regs.rsp.toBitVec.isLt
    rw [memRegion_split_below (r := t.regs.rsp.toBitVec) (n := 24) (by lia)]
    obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := StackArea.guard harea (show y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat by lia)
    have hrs : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    xrun hk
    have hr12 := hsi.resolve_left hl0
    change t.regs.rsi.toBitVec = t.regs.rbp.toBitVec + _ at hr12
    xcut (.loop (InN y) y.a.A y.a.nt y.σ y.x y.φ)
    · refine ⟨⟨hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hA, fun _ => Keep.ofExt (Store.Ext.refl _) _, hnt, hlim, hl0, rfl, ?_,
        by rw [← hbp]; exact hr12, rfl, rfl, rfl, by first | rfl | exact hdfs, Kept.intro⟩, by lia, Nat.le_refl _, ?_, rfl⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat = _
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; lia
      · show - (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.img.us.getD t.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = _
        have e := rng_lbr hrep.1 hv
        rw [← hdi] at e
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, e, hdi, hin, BitVec.toNat_ofNat]
    · simp only [InMem, KCells_eq, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14, ← h15, hrs]
      xsep hm
    · show 2 * InN y + 2 < 2 * InN y + 3
      lia
  ·
    rename_i h0
    rw [hdi] at h0
    have hl0 : y.σ.store.lbr y.a.a.t = 0 := lbr_zero hrep.1 hv h0
    xend
    refine arC.out_ret y.a.a.t y.a.A y.a.nt y.σ y.x y.φ rfl (by first | rfl | exact hdfs) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ Kept.intro
      ⟨?_, ?_, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hnt⟩ ?_
    · show wmInstHF2 (lr y.fe) y.a.A y.a.a.t y.a.a.e y.σ = _
      rw [wmInstH_eqF2]
      show (if y.σ.store.lbr y.a.a.t = 0 then (pure (y.a.a.t, y.a.A) : RM (Handle × Area)) else _) y.σ = _
      rw [ite_eq_left hl0]; rfl
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; lia
    · refine SepProp.Satisfies.mono ?_ hm
      simp only [KCells_eq, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14, ← h15]
      xent

/-- What the entry's facts say, as every later cut uses them. -/
structure InY (Gd : Nat → Expr → Prop) (Lv : EnvV → Store → Handle → Expr → Expr → Prop) (n : Nat) (y : KArgs V (ArA InA)) (t : MachineData) : Prop where
  h14 : t.regs.r14.toBitVec = y.S
  h15 : t.regs.r15.toBitVec = y.B
  hbp : t.regs.rbp.toBitVec = y.a.b
  top : y.φ ≤ fuelTop
  slack : y.lo.toNat + cStackSlack ≤ y.lim.toNat
  bnd : t.regs.rsp.toBitVec.toNat ≤ n
  wf : y.σ.store.WF
  awf : y.a.A.Wf
  env : ∃ bt hi T Vs, y.σ.store.decodeE y.a.a.t = some T ∧ y.σ.store.lbr y.a.a.t < satLbr ∧ EnvR Gd (Lv y.fe) y.σ.store y.a.A y.a.lo bt hi y.a.a.e Vs ∧ InN y ≤ Vs.length ∧ Gd Vs.length T
  acc : KAcc V y.S y.B y.x
  aacc : AreaAcc y.a.b
  area : StackArea y.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8

theorem InY.of (hR : ∀ fe, RelOK Gd (Lv fe)) {n : Nat} {y : KArgs V (ArA InA)} {t : MachineData} (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hargs : (instC Gd Lv lr V wm n).args y t.noMem) (hacc : (instC Gd Lv lr V wm n).acc y t.noMem) : InY Gd Lv n y t := by
  have hR := hR y.fe
  obtain ⟨h14, h15, hbp, ⟨hdi, hL0, hsi⟩, hrep, hφ, hlo, hneed, hwf, hA, hn, hnt⟩ := hargs
  obtain ⟨hka, haa, harea⟩ := hacc
  obtain ⟨bt, hi, T, T', Vs, d1, dsat, d2, dV, dg⟩ := hwf
  rw [hL0] at d2
  obtain rfl := hR.zero d2
  refine ⟨h14, h15, hbp, hφ, hlo, hn, hrep.1.wf, hA, ⟨bt, hi, _, Vs, d1, dsat, dV, ?_, dg⟩, hka, haa, harea, hal⟩
  show y.σ.store.lbr y.a.a.t ≤ _
  rw [(ConLecheX86.Link.lbr_spec hrep.1.wf d1).2 dsat]
  exact bounded_iff.mp (hR.bound dg)

/-- The cells of the `n` slots below the top `e`. -/
def csOf (A : Area) (e n : Nat) : List (BitVec 32) := (A.hp.drop (e - n)).take n

omit [XHost] in
theorem csOf_length {A : Area} (hA : A.Wf) {e n : Nat} (he : e ≤ 1024) (hn : n ≤ e) : (csOf A e n).length = n := by
  simp only [csOf, List.length_take, List.length_drop, hA.hp]; lia

omit [XHost] in
/-- Their handles. -/
theorem cs_hs {A : Area} (hA : A.Wf) {e n : Nat} (he : e ≤ 1024) (hn : n ≤ e) : hsOf (csOf A e n) = A.hsBelow e n := by
  apply Array.ext
  · simp [hsOf, csOf_length hA he hn, Area.hsBelow]
  · intro i h1 h2
    have hi : i < n := by simpa [Area.hsBelow] using h2
    have hl : e - n + i < A.hp.length := by rw [hA.hp]; lia
    simp only [hsOf, csOf, Area.hsBelow, List.getElem_toArray, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, Area.h]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl

omit [XHost] in
/-- The slots' words with those `n` apart, as the walk is given them. -/
theorem hp_range (b : BitVec 64) {A : Area} (hA : A.Wf) {e n : Nat} (he : e ≤ 1024) (hn : n ≤ e) (h0 : 1 ≤ n) :
    X86WP.Heap.pointsToWords32 (b + 128#64) A.hp =
      X86WP.Heap.pointsToWords32 (b + 128#64) (A.hp.take (e - n)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (b + BitVec.ofNat 64 (Area.off e) - BitVec.ofNat 64 (4 * (csOf A e n).length)) (csOf A e n) ∗
        X86WP.Heap.pointsToWords32 (b + BitVec.ofNat 64 (Area.off e)) (A.hp.drop e) := by
  · rw [hp_split b hA (i := e - n) (by simp only [Area.nSlots]; lia)]
    have h := ConLecheX86.Prove.F7.WhnfCore.p32_take_drop (b + BitVec.ofNat 64 (Area.off (e - n))) (A.hp.drop (e - n)) n
    simp only [← ConLecheX86.Prove.F7.p32_eq] at h
    have hl : ((A.hp.drop (e - n)).take n).length = n := csOf_length hA he hn
    rw [h, hl, csOf_length hA he hn, List.drop_drop, show e - n + n = e by lia, ← ConLecheX86.Prove.F7.p32_eq]
    have e1 : b + BitVec.ofNat 64 (Area.off (e - n)) + BitVec.ofNat 64 (4 * n) = b + BitVec.ofNat 64 (Area.off e) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; simp only [Area.off]; lia
    have e2 : b + BitVec.ofNat 64 (Area.off e) - BitVec.ofNat 64 (4 * n) = b + BitVec.ofNat 64 (Area.off (e - n)) := by
      rw [← e1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, e2]; rfl

omit [XHost] in
/-- The built slots below a top hold closed nodes. -/
theorem built_closed {Lv : Store → Handle → Expr → Expr → Prop} (hR : RelOK Gd Lv) (hN : ∀ {n X}, Gd n X → NoSat X) {st : Store} (hwf : st.WF) {A : Area} {lo bt hi e n : Nat} {W : List Expr} (hE : EnvR Gd Lv st A lo bt hi e W) (hn : n ≤ W.length)
    (h0 : ∀ j, j < n → A.h (e - 1 - j) ≠ 0) : ∀ j, j < n → (∃ X, st.decodeE (A.h (e - 1 - j)) = some X) ∧ st.lbr (A.h (e - 1 - j)) = 0 := by
  intro j hj
  obtain ⟨-, -, hs⟩ := hE.get (List.getElem?_eq_getElem (show j < W.length by lia))
  cases hs with
  | node _ _ h1 hg =>
    refine ⟨⟨_, h1⟩, ?_⟩
    rw [(ConLecheX86.Link.lbr_spec hwf h1).2 ((noSat_iff hwf h1).mpr (hN hg))]
    exact Nat.le_zero.mp (bounded_iff.mp (hR.bound hg))
  | rcd _ h1 _ _ _ => exact absurd h1 (h0 j hj)

omit [XHost] in
theorem deep_of {fe : EnvV} {x : KImg V} {σ : RState} (h : KRep V fe x σ) {t : Handle} (hd : (σ.store.decodeE t).isSome) :
    deepT σ.store t = decide (240 ≤ (sizeMark x.img.us t).toNat) := deepT_byte h.1.wf h.1.arena hd

omit [XHost] in
theorem inst_run {y : KArgs V (ArA InA)} {A1 : Area} {σ1 σ2 : RState} {v : Handle} (h0 : y.σ.store.lbr y.a.a.t ≠ 0)
    (h1 : wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (InN y) y.σ = .ok (A1, σ1)) (h2 : Red.instRevRangeF2 y.a.a.t (A1.hsBelow y.a.a.e (InN y)) 0 (InN y) 0 (if deepT σ1.store y.a.a.t then σ1.asked else σ1) = .ok (v, σ2)) :
    wmInstHF2 (lr y.fe) y.a.A y.a.a.t y.a.a.e y.σ = .ok ((v, A1), σ2) := by
  rw [wmInstH_eqF2]
  show (if y.σ.store.lbr y.a.a.t = 0 then (pure (y.a.a.t, y.a.A) : RM (Handle × Area)) else _) y.σ = _
  rw [ite_eq_right h0]
  change wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (y.σ.store.lbr y.a.a.t) y.σ = _ at h1
  have h3 : askRangeHF2 y.a.a.t (A1.hsBelow y.a.a.e (y.σ.store.lbr y.a.a.t)) 0 (y.σ.store.lbr y.a.a.t) σ1 = .ok (v, σ2) := (asksIf_run _ _ σ1).trans h2
  rw [runBind h1, runBind h3]; rfl

omit [XHost] in
theorem csOf_app {A : Area} {e n n' : Nat} (hn : n ≤ n') (he : n' ≤ e) : (csOf A e n').take (n' - n) ++ csOf A e n = csOf A e n' := by
  have h : (csOf A e n').drop (n' - n) = csOf A e n := by
    simp only [csOf, List.drop_take, List.drop_drop]
    rw [show n' - (n' - n) = n by lia, show e - n' + (n' - n) = e - n by lia]
  rw [← h, List.take_append_drop]

omit [XHost] in
/-- What holds of the slots' handles holds of the cells. -/
theorem csOf_all {A : Area} (hA : A.Wf) {e n : Nat} (he : e ≤ 1024) (hn : n ≤ e) {P : Nat → Prop} (h : ∀ j, j < n → P (A.h (e - 1 - j))) : ∀ v ∈ csOf A e n, P v.toNat := by
  intro v hv'
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv'
  have hin : i < n := by rwa [csOf_length hA he hn] at hi'
  have e1 : ((csOf A e n)[i]).toNat = A.h (e - 1 - (n - 1 - i)) := by
    have h2 : (hsOf (csOf A e n))[i]? = (A.hsBelow e n)[i]? := by rw [cs_hs hA he hn]
    simp only [hsOf, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi', Area.hsBelow, List.getElem?_range hin, Option.map_some, Option.some.injEq] at h2
    rw [h2]; congr 1; lia
  rw [e1]; exact h _ (by lia)

omit [XHost] in
/-- Slots that hold nodes are an array of terms. -/
theorem argsDec_of {st : Store} {A : Area} {e n : Nat} (hn : n ≤ e) (h : ∀ j, j < n → ∃ X, st.decodeE (A.h (e - 1 - j)) = some X) : ∃ As, ConLecheX86.Link.ArgsDec st (A.hsBelow e n) As := by
  refine ⟨(A.hsBelow e n).map fun h => (st.decodeE h).getD (.bvar 0), by simp, fun i h1 h2 => ?_⟩
  have hi : i < n := by simpa [Area.hsBelow] using h1
  obtain ⟨X, hX⟩ := h (n - 1 - i) (by lia)
  have e1 : (A.hsBelow e n)[i] = A.h (e - 1 - (n - 1 - i)) := by
    simp only [Area.hsBelow, List.getElem_toArray, List.getElem_map, List.getElem_range]; congr 1; lia
  rw [Array.getElem_map, e1, hX]; rfl

/-- The slots below the top that the term asks for are enough for it. -/
theorem InY.covers {n : Nat} {y : KArgs V (ArA InA)} {t s : MachineData} {A1 : Area} {nt1 : BitVec 64} {σ1 : RState} {x1 : KImg V} {φ1 : Nat} (hy : InY Gd Lv n y t)
    (hs : InSt wm Gd Lv y t A1 nt1 σ1 x1 φ1 s) {m : Nat} (hm : m = InN y) : Covers σ1.store y.a.a.t m := by
  obtain ⟨bt, hi, T, Vs, d1, dsat, -⟩ := hy.env
  intro E hE
  rw [ConLecheX86.Link.decodeE_ext hs.ext d1] at hE
  cases hE
  exact bounded_iff.mpr (Nat.le_of_eq (((ConLecheX86.Link.lbr_spec hy.wf d1).2 dsat).symm.trans hm.symm))

theorem InY.e1024 {n : Nat} {y : KArgs V (ArA InA)} {t s : MachineData} {A1 : Area} {nt1 : BitVec 64} {σ1 : RState} {x1 : KImg V} {φ1 : Nat} (hy : InY Gd Lv n y t)
    (hs : InSt wm Gd Lv y t A1 nt1 σ1 x1 φ1 s) : y.a.a.e ≤ 1024 := by
  have hln : 1 ≤ InN y := Nat.pos_of_ne_zero hs.lbr0
  obtain ⟨bt, hi, T, Vs, d1, dsat, dV, hnV, dg⟩ := hy.env
  obtain ⟨-, -, hs1⟩ := dV.get (j := 0) (List.getElem?_eq_getElem (show 0 < Vs.length by lia))
  have : y.a.a.e - 1 - 0 < Area.nSlots := by cases hs1 <;> assumption
  simp only [Area.nSlots] at this; lia

/-- The walk may read them. -/
theorem cs_acc {b : BitVec 64} (hb : AreaAcc b) {A : Area} (hA : A.Wf) {e n : Nat} (he : e ≤ 1024) (hn : n ≤ e) :
    RdOK (b + BitVec.ofNat 64 (Area.off e) - BitVec.ofNat 64 (4 * (csOf A e n).length)) (4 * (csOf A e n).length) := by
  rw [csOf_length hA he hn]
  refine RdOK.of_wr (hb.1.within ?_)
  have e2 : (b + BitVec.ofNat 64 (Area.off e) - BitVec.ofNat 64 (4 * n) - b).toNat = Area.off e - 4 * n := by
    rw [show b + BitVec.ofNat 64 (Area.off e) - BitVec.ofNat 64 (4 * n) - b = BitVec.ofNat 64 (Area.off e) - BitVec.ofNat 64 (4 * n) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [Area.off]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e2]; simp only [Area.off]; lia

/-- Facts kept out of the stepper's sight. -/
structure Aside (p : Prop) : Prop where
  get : p

set_option maxHeartbeats 16000000 in
theorem inst_loop {k : Nat} (hk : XInfixAt code_wm_inst k) (hR : ∀ fe, RelOK Gd (Lv fe)) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (n : Nat)
    (hF : ∀ m, m < n → (forceC Gd Lv lr V wm m).Meets 0 (Kraken.Labels.label! "wm_force"))
    (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (hy : InY Gd Lv n y t)
    (j : Nat) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (inCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((instC Gd Lv lr V wm n).Outcome 0 y R ra t) (.loop j A1 nt1 σ1 x1 φ1) := by
  xenter hk
  have hR := hR y.fe
  have hlr : LrOK (Lv y.fe) (lr y.fe) := hlr y.fe
  obtain ⟨hs, hj1, hjn, h13, hrun⟩ := hpre
  obtain ⟨bt, hi, T, Vs, d1, dsat, dV, hnV, dg⟩ := hy.env
  have dV1 := dV.keep hR.inst hR.ext (hs.keep y.a.lo)
  obtain ⟨hje, hlo', hslot⟩ := dV1.get (List.getElem?_eq_getElem (show j - 1 < Vs.length by lia))
  have hix : y.a.a.e - 1 - (j - 1) = y.a.a.e - j := by lia
  rw [hix] at hslot hlo'
  have hin : y.a.a.e - j < Area.nSlots := by cases hslot <;> assumption
  have he1024 : y.a.a.e ≤ 1024 := by
    obtain ⟨-, -, hs1⟩ := dV1.get (j := 0) (List.getElem?_eq_getElem (show 0 < Vs.length by lia))
    have : y.a.a.e - 1 - 0 < Area.nSlots := by cases hs1 <;> assumption
    simp only [Area.nSlots] at this; lia
  have hin' : y.a.a.e - j < 1024 := hin
  have hacc1 : KAcc V y.S y.B x1 := KAcc.of_geom hy.acc hs.geom
  have hb14 : s.regs.r14.toBitVec = y.S := by rw [hs.r14]; exact hy.h14
  have hb15 : s.regs.r15.toBitVec = y.B := by rw [hs.r15]; exact hy.h15
  have hbb : s.regs.rbp.toBitVec = y.a.b := by rw [hs.rbp]; exact hy.hbp
  have hrspN := t.regs.rsp.toBitVec.isLt
  have hroom : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by have := hy.slack; have := hs.lim; unfold cStackSlack at *; lia
  have hrs : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hl1 : (A1.hp.drop (y.a.a.e - j)).length = 2048 - (y.a.a.e - j) := by rw [List.length_drop, hs.awf.hp]
  have hadr : s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64 = y.a.b + BitVec.ofNat 64 (Area.off (y.a.a.e - j)) := by
    rw [hs.r12, h13]; exact slot_addr he1024 (by lia)
  have hoffb : Area.off (y.a.a.e - j) = 128 + 4 * (y.a.a.e - j) := rfl
  have hbN : (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64 - y.a.b).toNat = Area.off (y.a.a.e - j) := by
    rw [hadr, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, hoffb]; lia
  have hw1 : WrOK (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64) (4 * (A1.hp.drop (y.a.a.e - j)).length) := hy.aacc.1.within (by rw [hbN, hl1, hoffb]; lia)
  have hr1 := RdOK.of_wr hw1
  have g0 : 0 < (A1.hp.drop (y.a.a.e - j)).length := by rw [hl1]; lia
  have e0 : (A1.hp.drop (y.a.a.e - j)).getD 0 0#32 = BitVec.ofNat 32 (A1.h (y.a.a.e - j)) := by
    rw [getD_drop, Nat.add_zero, Area.h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hh32 : A1.h (y.a.a.e - j) < 2 ^ 32 := (A1.hp.getD (y.a.a.e - j) 0#32).isLt
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
  simp only [InMem, AreaC] at hmem ⊢
  rw [hp_split y.a.b hs.awf hin, ← hadr] at hmem ⊢
  xstep 3
  ·
    rename_i h0
    rw [e0] at h0
    have h0' : A1.h (y.a.a.e - (j' + 1)) ≠ 0 := by intro h; rw [h] at h0; exact absurd h0 (by decide)
    xcut (.next (j' + 1) A1 nt1 σ1 x1 φ1)
    · refine ⟨⟨hs.rep, hs.geom, hs.ext, hs.fuel, hs.pads, hs.awf, hs.keep, hs.note, hs.lim, hs.lbr0, hs.rsp, hs.rbx, hs.r12, hs.rbp, hs.r14, hs.r15, hs.df, Kept.intro⟩, trivial, hjn, h13, ?_⟩
      rw [hrun, wmSlotsH_succF2, ite_eq_left h0']
    · simp only [InMem, AreaC]
      rw [hp_split y.a.b hs.awf hin, ← hadr]
      xsep hm
    · show 2 * (j' + 1) + 1 < 2 * (j' + 1) + 2
      lia
  ·
    rename_i h0
    rw [e0] at h0
    have h0' : A1.h (y.a.a.e - (j' + 1)) = 0 := by
      have := congrArg BitVec.toNat h0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh32] at this; simpa using this
    xstep 1
    have hF' := hF (t.regs.rsp.toBitVec.toNat - 32) (by have := hy.bnd; lia)
    refine wpS_callA V (y := ⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.a.e - (j' + 1), y.a.b, A1, nt1, y.a.lo⟩⟩)
      (F := ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
      (by xtgt) hF' ?_ hb14 hb15 hbb ?_ hs.rep (Nat.le_trans hs.fuel hy.top) hy.slack ?_
      ⟨bt, hi, _, hslot⟩ hs.awf ?_ hs.note hacc1 hy.aacc ?_ ?_ (by first | rfl | exact hs.df) ?_ ?_
    · simp only [ArAt, AreaC]
      rw [hp_split y.a.b hs.awf hin, ← hadr]
      show _ ⊢ KCells V y.S y.B x1 ∗ _ ∗ _ ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ _
      rw [hs.rsp]
      xent
    · show s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64 = s.regs.rbp.toBitVec + _
      rw [hadr, hbb]
    · show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hs.rsp, hrs]; lia
    · show s.regs.rsp.toBitVec.toNat ≤ _
      rw [hs.rsp, hrs]; lia
    · show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
      rw [hs.rsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact StackArea.below hy.area (by lia)
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hy.al
      rw [hs.rsp, hrs]; lia
    · intro s' v A2 nt2 σ2 x2 φ2 hrun2 hres hrep2 hgeo2 hext2 hφ2 hpk2 hnt2
      have hB := (all_specF2 hR hlr).1 _ _ _ _ _ hrun2 _ _ hs.rep.1.wf hs.awf hslot
      simp only [ArAt]
      xrun hk
      xcut (.next (j' + 1) A2 nt2 σ2 x2 φ2)
      · refine ⟨⟨hrep2, KGeom.trans hs.geom hgeo2, hs.ext.trans hext2, Nat.le_trans hφ2 hs.fuel, KPadsKept.trans hs.ext hext2 hs.pads hpk2, hB.1.awf,
          fun l => (hs.keep l).trans hR.inst hR.ext (hB.1.keep l), hnt2, hs.lim, hs.lbr0, hs.rsp, hs.rbx, hs.r12, hs.rbp, hs.r14, hs.r15, by first | rfl | exact hs.df, Kept.intro⟩, trivial, hjn, h13, ?_⟩
        rw [hrun, wmSlotsH_succF2, ite_eq_right (by simpa using h0'), runBind hrun2]
      · simp only [InMem]
        rw [← congrArg BitVec.toNat hs.rsp]
        xsep hm
      · show 2 * (j' + 1) + 1 < 2 * (j' + 1) + 2
        lia
    · intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (arC.out_end_of hg' hs.r14 hs.r15 Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))

set_option maxHeartbeats 16000000 in
theorem inst_next {k : Nat} (hk : XInfixAt code_wm_inst k) (hR : ∀ fe, RelOK Gd (Lv fe)) (hN : ∀ {n X}, Gd n X → NoSat X) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (n nd : Nat) (hnd : nd ≤ 65536)
    (hW : (rangeNK V wm nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (hy : InY Gd Lv n y t)
    (j : Nat) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (inCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((instC Gd Lv lr V wm n).Outcome 0 y R ra t) (.next j A1 nt1 σ1 x1 φ1) := by
  xenter hk
  have hR := hR y.fe
  have hlr : LrOK (Lv y.fe) (lr y.fe) := hlr y.fe
  obtain ⟨hs, hj1, hjn, h13, hrun⟩ := hpre
  obtain ⟨bt, hi, T, Vs, d1, dsat, dV, hnV, dg⟩ := hy.env
  have dV1 := dV.keep hR.inst hR.ext (hs.keep y.a.lo)
  have he1024 : y.a.a.e ≤ 1024 := by
    obtain ⟨-, -, hs1⟩ := dV1.get (j := 0) (List.getElem?_eq_getElem (show 0 < Vs.length by lia))
    have : y.a.a.e - 1 - 0 < Area.nSlots := by cases hs1 <;> assumption
    simp only [Area.nSlots] at this; lia
  have hacc1 : KAcc V y.S y.B x1 := KAcc.of_geom hy.acc hs.geom
  have hb14 : s.regs.r14.toBitVec = y.S := by rw [hs.r14]; exact hy.h14
  have hb15 : s.regs.r15.toBitVec = y.B := by rw [hs.r15]; exact hy.h15
  have hbb : s.regs.rbp.toBitVec = y.a.b := by rw [hs.rbp]; exact hy.hbp
  have hrspN := t.regs.rsp.toBitVec.isLt
  have hroom : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by have := hy.slack; have := hs.lim; unfold cStackSlack at *; lia
  have hrs : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have d1' := ConLecheX86.Link.decodeE_ext hs.ext d1
  obtain ⟨nd1, hv⟩ : ∃ nd, σ1.store.viewE? y.a.a.t = some nd := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE d1'
  have hlive : LiveE σ1.store y.a.a.t := by show (σ1.store.viewE? y.a.a.t).isSome; rw [hv]; rfl
  obtain ⟨hf0, hf3, hflen, hflt, hf32⟩ := live_facts hs.rep.1 hlive
  have hB : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hb15 ▸ hacc1.1.2.1
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
  have hj' : j' + 1 ≤ InN y := hjn
  have hn16 : InN y < 65535 := dsat
  simp only [Nat.add_sub_cancel] at hrun
  have h13' : s.regs.r13.toBitVec + 1#64 = - BitVec.ofNat 64 j' := by
    rw [h13]
    have : BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [this]; generalize BitVec.ofNat 64 j' = q; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [InMem, KCells_eq] at hmem ⊢
  rw [← hb14, ← hb15] at hmem ⊢
  xrun hk
  ·
    rename_i hz
    rw [h13'] at hz
    have hj0 : 1 ≤ j' := by
      rcases Nat.eq_zero_or_pos j' with rfl | h
      · exact absurd hz (by decide)
      · exact h
    xcut (.loop j' A1 nt1 σ1 x1 φ1)
    · exact ⟨⟨hs.rep, hs.geom, hs.ext, hs.fuel, hs.pads, hs.awf, hs.keep, hs.note, hs.lim, hs.lbr0, hs.rsp, hs.rbx, hs.r12, hs.rbp, hs.r14, hs.r15, hs.df, Kept.intro⟩, hj0,
        by lia, h13', hrun⟩
    · simp only [InMem, KCells_eq]
      rw [← hb14, ← hb15]
      xsep hm
    · show 2 * j' + 2 < 2 * (j' + 1) + 1
      lia
  ·
    rename_i hz
    rw [h13'] at hz
    have hj0 : j' = 0 := by
      have h := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_neg, BitVec.toNat_ofNat] at h; lia
    subst hj0
    rw [wmSlotsH_zeroF2] at hrun
    change wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (InN y) y.σ = .ok (A1, σ1) at hrun
    have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = y.a.a.t := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hs.rbx]; lia
    have hbn := hs.rbx
    have hrng : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x1.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)))).toNat = InN y := by
      have e := rng_lbr hs.rep.1 hv
      rw [hs.rbx, BitVec.toNat_setWidth, e, ConLecheX86.Link.Head.lbr_ext hs.ext d1]
      show y.σ.store.lbr y.a.a.t % 2 ^ 64 = y.σ.store.lbr y.a.a.t
      have : y.σ.store.lbr y.a.a.t < 65535 := dsat
      lia
    xrun hk
    ·
      rename_i hsm
      have hsm : 240 ≤ (sizeMark x1.img.us y.a.a.t).toNat := by
        have h : ¬ (sizeMark x1.img.us y.a.a.t).toNat < 240 := by simpa [sizeMark, BitVec.ult, hbn] using hsm
        lia
      xcut (.big A1 nt1 σ1 x1 φ1)
      · exact ⟨⟨hs.rep, hs.geom, hs.ext, hs.fuel, hs.pads, hs.awf, hs.keep, hs.note, hs.lim, hs.lbr0, hs.rsp, hs.rbx, hs.r12, hs.rbp, hs.r14, hs.r15, hs.df, Kept.intro⟩, hrun,
          hbx, hs.r12, hrng, trivial, hsm⟩
      · simp only [InMem, KCells_eq]
        rw [← hb14, ← hb15]
        xsep hm
    ·
      rename_i hsm
      have hsl := (all_specF2 hR hlr).2.2.1 _ _ _ _ _ _ hrun _ _ hy.wf hy.awf dV hnV
      have hbc := built_closed hR hN hs.rep.1.wf dV1 hnV hsl.2
      have hcs := cs_hs hs.awf (e := y.a.a.e) (n := InN y) he1024 (by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).1; lia)
      have hsplit := hp_range y.a.b hs.awf (e := y.a.a.e) (n := InN y) he1024 (by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).1; lia) (by lia)
      have hje : InN y ≤ y.a.a.e := by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).1; lia
      have hoff : (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)).toNat = y.a.b.toNat + Area.off y.a.a.e := by
        have := hy.aacc.2; simp only [Area.off]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have hdec : ∀ v ∈ csOf A1 y.a.a.e (InN y), (∃ X, σ1.store.decodeE v.toNat = some X) ∧ σ1.store.lbr v.toNat = 0 := by
        intro v hv'
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv'
        have hin : i < InN y := by rwa [csOf_length hs.awf he1024 hje] at hi'
        have e1 : ((csOf A1 y.a.a.e (InN y))[i]).toNat = A1.h (y.a.a.e - 1 - (InN y - 1 - i)) := by
          have h2 : (hsOf (csOf A1 y.a.a.e (InN y)))[i]? = (A1.hsBelow y.a.a.e (InN y))[i]? := by rw [hcs]
          simp only [hsOf, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi', Area.hsBelow, List.getElem?_range hin, Option.map_some, Option.some.injEq] at h2
          rw [h2]; congr 1; lia
        rw [e1]; exact hbc _ (by lia)
      refine wpS_callQ V (y := ⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.a.t, y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e), csOf A1 y.a.a.e (InN y), 0⟩⟩)
        (F := ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          (X86WP.Heap.pointsToWords32 (y.a.b + 128#64) (A1.hp.take (y.a.a.e - InN y)) ∗ X86WP.Heap.pointsToWords32 (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)) (A1.hp.drop y.a.a.e) ∗
            X86WP.Heap.pointsToWords32 (y.a.b + 8320#64) A1.rc ∗ ((y.a.b + 56#64) ↦₆₄ nt1)) ∗ R)
        (by xtgt) hW ?_ hb14 hb15 ⟨hbx, hs.r12, ?_, rfl, ?_, ?_, ?_⟩ ⟨fun v hv' => ⟨by obtain ⟨X, hX⟩ := (hdec v hv').1; rw [hX]; rfl, (hdec v hv').2⟩, ?_, rfl, hy.covers hs (csOf_length hs.awf he1024 hje)⟩ hs.rep
        (Nat.le_trans hs.fuel hy.top) (Nat.le_trans hs.fuel hy.top) hy.slack ?_ hacc1 ?_ ?_ ?_ (by first | rfl | exact hs.df) ?_ ?_
      · simp only [KAt, AreaC, RangeA.xcells, KCells_eq]
        rw [hsplit, ← hb14, ← hb15]
        show _ ⊢ _ ∗ _ ∗ _ ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ _
        rw [hs.rsp]
        xent
      · show _ = (csOf A1 y.a.a.e (InN y)).length
        rw [csOf_length hs.awf he1024 hje]; exact hrng
      · show 4 * (csOf A1 y.a.a.e (InN y)).length ≤ (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)).toNat
        rw [csOf_length hs.awf he1024 hje, hoff]; simp only [Area.off]; lia
      · show (σ1.store.decodeE y.a.a.t).isSome; rw [d1']; rfl
      · intro v hv'; obtain ⟨X, hX⟩ := (hdec v hv').1; rw [hX]; rfl
      · show (csOf A1 y.a.a.e (InN y)).length < 2 ^ 16
        rw [csOf_length hs.awf he1024 hje]; lia
      · show y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
        rw [hs.rsp, hrs]; lia
      · show RdOK (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e) - BitVec.ofNat 64 (4 * (csOf A1 y.a.a.e (InN y)).length)) (4 * (csOf A1 y.a.a.e (InN y)).length)
        rw [csOf_length hs.awf he1024 hje]
        refine RdOK.of_wr (hy.aacc.1.within ?_)
        have e2 : (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e) - BitVec.ofNat 64 (4 * InN y) - y.a.b).toNat = Area.off y.a.a.e - 4 * InN y := by
          rw [show y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e) - BitVec.ofNat 64 (4 * InN y) - y.a.b = BitVec.ofNat 64 (Area.off y.a.a.e) - BitVec.ofNat 64 (4 * InN y) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          simp only [Area.off]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        rw [e2]; simp only [Area.off]; lia
      · show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
        rw [hs.rsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact StackArea.below hy.area (by lia)
      · show s.regs.rsp.toBitVec.toNat % 16 = 0
        have := hy.al
        rw [hs.rsp, hrs]; lia
      · intro s' v σ2 x2 φ2 hrun2 hres hrep2 hgeo2 hext2 hφ2 hpk2 hq
        have hts : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hs.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := StackArea.guard hy.area (show y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat by lia)
        have hspl := memRegion_split_below (lo := y.lo) (r := t.regs.rsp.toBitVec) (n := 24) (by lia)
        have hsame := hq.2 (by show (sizeMark x1.img.us y.a.a.t).toNat < 240; simpa [sizeMark, BitVec.ult, hbn] using hsm)
        simp only [KAt]
        rw [hts] at hsr hsw ⊢
        xrun hk
        xend
        refine arC.out_ret v A1 nt1 σ2 x2 φ2 (by rw [hts]; show s.regs.rsp.toBitVec + 32#64 = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hs.df)
          ⟨rfl, by first | rfl | exact hs.rbp, rfl, rfl, by first | rfl | exact hs.r14, by first | rfl | exact hs.r15⟩ Kept.intro
          ⟨?_, hres.1, hrep2, KGeom.trans hs.geom hgeo2, hs.ext.trans hext2, Nat.le_trans hφ2 hs.fuel, KPadsKept.trans hs.ext hext2 hs.pads hpk2,
            hs.note.step (fun _ _ _ => rfl) hsame.1 hsame.2 hs.rep.1.wf2 hrep2.1.wf2 hext2⟩ ?_
        · exact inst_run hs.lbr0 hrun (by rw [deep_of hs.rep (by rw [d1']; rfl), ite_eq_right (by rw [decide_eq_true_eq]; have h9 : (sizeMark x1.img.us y.a.a.t).toNat < 240 := by { simpa [sizeMark, BitVec.ult, hbn] using hsm }; lia), ← hcs]; have e := hrun2; simp only [RangeA.args, csOf_length hs.awf he1024 hje] at e; exact e)
        · refine SepProp.Satisfies.mono ?_ hm
          have h24 : memRegion (s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24) 24 =
              memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 := by
            have hs1 : s.regs.rsp.toBitVec.toNat + 24 < 2 ^ 64 := by rw [hs.rsp, hrs]; lia
            rw [show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_split _ 8 16 (by lia), memRegion_split _ 8 8 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)),
              show s.regs.rsp.toBitVec + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          have hlow : t.regs.rsp.toBitVec.toNat - 24 = s.regs.rsp.toBitVec.toNat := by rw [hs.rsp, hrs]
          simp only [AreaC, RangeA.xcells]
          rw [hsplit, hspl, hlow, hts, h24]
          xent
      · intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (arC.out_end_of hg' hs.r14 hs.r15 Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))

omit [XHost] in
/-- The note's word as the code makes it. -/
theorem noteW_eq {b : BitVec 64} {e : Nat} (he : e ≤ 1024) (g : BitVec 32) :
    (b + BitVec.ofNat 64 (Area.off e) - b) <<< 32 + BitVec.setWidth 64 g = noteW e g := by
  have hg := g.isLt
  apply BitVec.eq_of_toNat_eq
  rw [X86WP.bv_add_sub_cancel_left]
  simp only [noteW, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Area.off, Nat.shiftLeft_eq]
  lia

omit [XHost] in
theorem noteW_inj {e e' : Nat} {g g' : BitVec 32} (he : e ≤ 1024) (he' : e' ≤ 1024) (h : noteW e g = noteW e' g') : e = e' ∧ g = g' := by
  have hg := g.isLt; have hg' := g'.isLt
  have h' := congrArg BitVec.toNat h
  simp only [noteW, BitVec.toNat_ofNat, Area.off] at h'
  exact ⟨by lia, BitVec.eq_of_toNat_eq (by lia)⟩

omit [XHost] in
theorem noteW_lo {e : Nat} (he : e ≤ 1024) (g : BitVec 32) : BitVec.setWidth 32 (noteW e g) = g := by
  have hg := g.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [noteW, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Area.off]; lia

omit [XHost] in
/-- The note with another number, as the code makes it. -/
theorem noteW_re {e : Nat} (he : e ≤ 1024) (g g' : BitVec 32) :
    BitVec.setWidth 64 g' + (noteW e g - BitVec.setWidth 64 (BitVec.setWidth 32 (noteW e g))) = noteW e g' := by
  rw [noteW_lo he, ← noteW_eq (b := 0#64) he g, ← noteW_eq (b := 0#64) he g']
  generalize (0#64 + BitVec.ofNat 64 (Area.off e) - 0#64) <<< 32 = p
  generalize BitVec.setWidth 64 g = q
  generalize BitVec.setWidth 64 g' = r
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 16000000 in
theorem inst_big {k : Nat} (hk : XInfixAt code_wm_inst k) (hR : ∀ fe, RelOK Gd (Lv fe)) (hN : ∀ {n X}, Gd n X → NoSat X) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (n nd : Nat) (hnd : nd ≤ 65536)
    (hSh : (asksRangeShK V wm nd).Meets 0 (Kraken.Labels.label! "asks_range_big"))
    (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (hy : InY Gd Lv n y t)
    (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (inCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((instC Gd Lv lr V wm n).Outcome 0 y R ra t) (.big A1 nt1 σ1 x1 φ1) := by
  xenter hk
  have hR := hR y.fe
  have hlr : LrOK (Lv y.fe) (lr y.fe) := hlr y.fe
  obtain ⟨hs, hrun, hdi, hsi, hdx, hcx, hsm⟩ := hpre
  have hb14 : s.regs.r14.toBitVec = y.S := by rw [hs.r14]; exact hy.h14
  have hbb : s.regs.rbp.toBitVec = y.a.b := by rw [hs.rbp]; exact hy.hbp
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hb14]; exact (KAcc.of_geom hy.acc hs.geom).1.1
  have hW0 : WrOK s.regs.rbp.toBitVec 24880 := by rw [hbb]; exact hy.aacc.1
  rw [inMem_opener wm]
  refine wpS_word fun op => ?_
  simp only [InMemG]
  rw [← hb14, ← hbb]
  xstep 9
  ·
    have he1024 : y.a.a.e ≤ 1024 := hy.e1024 hs
    xcut (.new A1 nt1 σ1 x1 φ1)
    · exact ⟨⟨hs.rep, hs.geom, hs.ext, hs.fuel, hs.pads, hs.awf, hs.keep, hs.note, hs.lim, hs.lbr0, hs.rsp, hs.rbx, hs.r12, hs.rbp, hs.r14, hs.r15, hs.df, Kept.intro⟩, hrun,
          hdi, hsi, hdx, hcx, by
            show BitVec.setWidth 64 (wm.gen x1.kept) + (s.regs.r12.toBitVec - s.regs.rbp.toBitVec) <<< 32 = _
            rw [hs.r12, hbb, BitVec.add_comm]; exact noteW_eq he1024 _, hsm⟩
    · show SepProp.Satisfies (InMem y R ra t A1 nt1 x1 φ1) _
      rw [inMem_opener wm]
      refine SepProp.Satisfies.mono (sepConj_mono_left (ConLecheX86.Hand.Kept.WkTab.word_bytes _ op)) ?_
      simp only [InMemG]
      rw [← hb14, ← hbb]
      xsep hm
  ·
    rename_i hnt
    have hln : 1 ≤ InN y := Nat.pos_of_ne_zero hs.lbr0
    obtain ⟨bt, hi, T, Vs, d1, dsat, dV, hnV, dg⟩ := hy.env
    have dV1 := dV.keep hR.inst hR.ext (hs.keep y.a.lo)
    have he1024 : y.a.a.e ≤ 1024 := by
      obtain ⟨-, -, hs1⟩ := dV1.get (j := 0) (List.getElem?_eq_getElem (show 0 < Vs.length by lia))
      have : y.a.a.e - 1 - 0 < Area.nSlots := by cases hs1 <;> assumption
      simp only [Area.nSlots] at this; lia
    have hacc1 : KAcc V y.S y.B x1 := KAcc.of_geom hy.acc hs.geom
    have hb14 : s.regs.r14.toBitVec = y.S := by rw [hs.r14]; exact hy.h14
    have hb15 : s.regs.r15.toBitVec = y.B := by rw [hs.r15]; exact hy.h15
    have hbb : s.regs.rbp.toBitVec = y.a.b := by rw [hs.rbp]; exact hy.hbp
    have hrspN := t.regs.rsp.toBitVec.isLt
    have hroom : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by have := hy.slack; have := hs.lim; unfold cStackSlack at *; lia
    have hrs : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have d1' := ConLecheX86.Link.decodeE_ext hs.ext d1
    obtain ⟨nd1, hv⟩ : ∃ nd, σ1.store.viewE? y.a.a.t = some nd := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE d1'
    have hlive : LiveE σ1.store y.a.a.t := by show (σ1.store.viewE? y.a.a.t).isSome; rw [hv]; rfl
    obtain ⟨hf0, hf3, hflen, hflt, hf32⟩ := live_facts hs.rep.1 hlive
    have hB : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hb15 ▸ hacc1.1.2.1
    have hn16 : InN y < 65535 := dsat
    have hsl := (all_specF2 hR hlr).2.2.1 _ _ _ _ _ _ hrun _ _ hy.wf hy.awf dV hnV
    have hbc := built_closed hR hN hs.rep.1.wf dV1 hnV hsl.2
    have hcs := cs_hs hs.awf (e := y.a.a.e) (n := InN y) he1024 (by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).1; lia)
    have hsplit := hp_range y.a.b hs.awf (e := y.a.a.e) (n := InN y) he1024 (by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).1; lia) (by lia)
    have hje : InN y ≤ y.a.a.e := by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).1; lia
    have hoff : (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)).toNat = y.a.b.toNat + Area.off y.a.a.e := by
      have := hy.aacc.2; simp only [Area.off]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hdec : ∀ v ∈ csOf A1 y.a.a.e (InN y), (∃ X, σ1.store.decodeE v.toNat = some X) ∧ σ1.store.lbr v.toNat = 0 := by
      intro v hv'
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv'
      have hin : i < InN y := by rwa [csOf_length hs.awf he1024 hje] at hi'
      have e1 : ((csOf A1 y.a.a.e (InN y))[i]).toNat = A1.h (y.a.a.e - 1 - (InN y - 1 - i)) := by
        have h2 : (hsOf (csOf A1 y.a.a.e (InN y)))[i]? = (A1.hsBelow y.a.a.e (InN y))[i]? := by rw [hcs]
        simp only [hsOf, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi', Area.hsBelow, List.getElem?_range hin, Option.map_some, Option.some.injEq] at h2
        rw [h2]; congr 1; lia
      rw [e1]; exact hbc _ (by lia)
    have hnt' : nt1 = noteW y.a.a.e (wm.gen x1.kept) := by rw [hnt, hs.r12, hbb, BitVec.add_comm]; exact noteW_eq he1024 _
    obtain ⟨hg0, N, As, hN1, hN2, hN3, hN4⟩ := hs.note _ he1024 hnt'
    have hloe : y.a.lo + InN y ≤ y.a.a.e := by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).2.1; lia
    obtain ⟨N', hnN, hNe, hsN, htN⟩ : ∃ N', InN y ≤ N' ∧ y.a.lo + N' ≤ y.a.a.e ∧
        (∀ j, j < N' → A1.h (y.a.a.e - 1 - j) ≠ 0 ∧ (∃ X, σ1.store.decodeE (A1.h (y.a.a.e - 1 - j)) = some X) ∧ σ1.store.lbr (A1.h (y.a.a.e - 1 - j)) = 0) ∧
        TabTrue (A1.hsBelow y.a.a.e N') N' σ1.store (wm.gen x1.kept) (wm.walk x1.kept) := by
      by_cases hc : InN y ≤ N
      · exact ⟨N, hc, hN1, fun j hj => ⟨(hN2 j hj).1, argsDec_slot (by lia) hN3 hj, (hN2 j hj).2⟩, hN4⟩
      · exact ⟨InN y, Nat.le_refl _, hloe, fun j hj => ⟨hsl.2 j hj, hbc j hj⟩, hN4.grow (by lia) hje hs.rep.1.wf (argsDec_of hje fun j hj => (hbc j hj).1).choose_spec⟩
    have happ := csOf_app (A := A1) (e := y.a.a.e) hnN (show N' ≤ y.a.a.e by lia)
    have hlen := csOf_length hs.awf he1024 (show N' ≤ y.a.a.e by lia)
    have hsplitN := hp_range y.a.b hs.awf (e := y.a.a.e) (n := N') he1024 (by lia) (by lia)
    xstep 2
    refine wpS_callSh (y := ⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨⟨y.a.a.t, y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e), csOf A1 y.a.a.e (InN y), 0⟩,
        (csOf A1 y.a.a.e N').take (N' - InN y)⟩⟩)
      (F := ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (X86WP.Heap.pointsToWords32 (y.a.b + 128#64) (A1.hp.take (y.a.a.e - N')) ∗ X86WP.Heap.pointsToWords32 (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)) (A1.hp.drop y.a.a.e) ∗
          X86WP.Heap.pointsToWords32 (y.a.b + 8320#64) A1.rc ∗ ((y.a.b + 56#64) ↦₆₄ nt1)) ∗ R)
      (by xtgt) hSh ?_ ?_ ⟨hacc1, ?_, ?_⟩ ?_ ?_ (by first | rfl | exact hs.df) ?_ ?_
    · simp only [KAtE, KSetE, AreaC, ShA.xcells, ShA.all]
      rw [hbb, hsplitN, happ, ← hb14]
      show _ ⊢ _ ∗ _ ∗ _ ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ _
      rw [hs.rsp]
      xent
    · refine ⟨?_, ?_, ⟨hdi, hsi, ?_, hcx, ?_, ?_, ?_⟩, hs.rep, Nat.le_trans hs.fuel hy.top, hy.slack, ?_, rfl, hg0, hsm, ?_, ?_, ?_, ?_, hy.covers hs (csOf_length hs.awf he1024 hje)⟩
      · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hb14
      · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hb15
      · show _ = (csOf A1 y.a.a.e (InN y)).length
        rw [csOf_length hs.awf he1024 hje]; exact hdx
      · show 4 * (csOf A1 y.a.a.e (InN y)).length ≤ (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)).toNat
        rw [csOf_length hs.awf he1024 hje, hoff]; simp only [Area.off]; lia
      · show (σ1.store.decodeE y.a.a.t).isSome; rw [d1']; rfl
      · intro v hv'; obtain ⟨X, hX⟩ := (hdec v hv').1; rw [hX]; rfl
      · rw [ConLecheX86.Prove.F7.callEntry_rsp]
        show y.lo.toNat + nd ≤ (s.regs.rsp.toBitVec - 8#64).toNat
        rw [hs.rsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      · show ClosedCs σ1.store (_ ++ _)
        rw [happ]
        exact csOf_all hs.awf he1024 (by lia) (P := fun h => (σ1.store.decodeE h).isSome ∧ σ1.store.lbr h = 0) fun j hj => by
          obtain ⟨-, ⟨X, hX⟩, h0⟩ := hsN j hj
          exact ⟨by rw [hX]; rfl, h0⟩
      · show (_ ++ _ : List (BitVec 32)).length < _
        rw [happ, hlen]; lia
      · show 4 * (_ ++ _ : List (BitVec 32)).length ≤ (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)).toNat
        rw [happ, hlen, hoff]; simp only [Area.off]; lia
      · show TabTrue (hsOf (_ ++ _)) (_ ++ _ : List (BitVec 32)).length _ _ _
        rw [happ, hlen, cs_hs hs.awf he1024 (by lia)]; exact htN
    · show RdOK (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e) - BitVec.ofNat 64 (4 * (_ ++ _ : List (BitVec 32)).length)) (4 * (_ ++ _ : List (BitVec 32)).length)
      rw [happ]
      exact cs_acc hy.aacc hs.awf he1024 (by lia)
    · rw [ConLecheX86.Prove.F7.callEntry_rsp]
      show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
      rw [hs.rsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact StackArea.below hy.area (by lia)
    · show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hs.rsp, hrs]; lia
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hy.al
      rw [hs.rsp, hrs]; lia
    · intro s' v σ2 x2 g φ2 hrun2 hres hrep2 hgeo2 hext2 hφ2 hpk2 hg2 ht2
      have hts : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hs.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := StackArea.guard hy.area (show y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat by lia)
      have hspl := memRegion_split_below (lo := y.lo) (r := t.regs.rsp.toBitVec) (n := 24) (by lia)
      rw [kAtS_opener]
      refine wpS_word fun op' => ?_
      simp only [KAtG]
      rw [← hb14, ← hbb]
      rw [hts] at hsr hsw ⊢
      xrun hk
      xend
      have hgen : BitVec.setWidth 32 nt1 = wm.gen x2.kept := by
        rw [hnt', hg2]; exact noteW_lo he1024 _
      obtain ⟨As', hAs'⟩ := argsDec_of (st := σ2.store) (A := A1) (e := y.a.a.e) (n := N') (by lia) fun j hj => by
        obtain ⟨-, ⟨X, hX⟩, -⟩ := hsN j hj; exact ⟨X, ConLecheX86.Link.decodeE_ext hext2 hX⟩
      refine arC.out_ret v A1 nt1 σ2 x2 φ2 (by rw [hts]; show s.regs.rsp.toBitVec + 32#64 = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hs.df)
        ⟨rfl, by first | rfl | exact hs.rbp, rfl, rfl, by first | rfl | exact hs.r14, by first | rfl | exact hs.r15⟩ Kept.intro
        ⟨?_, hres.1, hrep2, KGeom.trans hs.geom hgeo2, hs.ext.trans hext2, Nat.le_trans hφ2 hs.fuel, KPadsKept.trans hs.ext hext2 hs.pads hpk2, ?_⟩ ?_
      · exact inst_run hs.lbr0 hrun (by rw [deep_of hs.rep (by rw [d1']; rfl), ite_eq_left (decide_eq_true hsm), ← hcs]; have e := hrun2; simp only [RangeA.args, csOf_length hs.awf he1024 hje] at e; exact e)
      · intro e' he' hn'
        obtain ⟨rfl, -⟩ := noteW_inj he1024 he' (hnt'.symm.trans hn')
        refine ⟨by rw [hg2]; exact hg0, N', As', hNe, fun j hj => ?_, hAs', ?_⟩
        · obtain ⟨h1, ⟨X, hX⟩, h2⟩ := hsN j hj
          exact ⟨h1, by rw [ConLecheX86.Link.Head.lbr_ext hext2 hX]; exact h2⟩
        · have e := ht2
          simp only [ShA.all, happ, hlen, cs_hs hs.awf he1024 (show N' ≤ y.a.a.e by lia)] at e
          exact e
      · refine SepProp.Satisfies.mono ?_ hm
        have h24 : memRegion (s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24) 24 =
            memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 := by
          have hs1 : s.regs.rsp.toBitVec.toNat + 24 < 2 ^ 64 := by rw [hs.rsp, hrs]; lia
          rw [show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_split _ 8 16 (by lia), memRegion_split _ 8 8 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)),
            show s.regs.rsp.toBitVec + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        have hlow : t.regs.rsp.toBitVec.toNat - 24 = s.regs.rsp.toBitVec.toNat := by rw [hs.rsp, hrs]
        simp only [AreaC, ShA.xcells, ShA.all]
        rw [kcells_opener wm, hsplitN, happ, hspl, hlow, hts, h24, ← hb14, ← hbb, hgen]
        xent
    · intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (arC.out_end_of hg' hs.r14 hs.r15 Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))

set_option maxHeartbeats 16000000 in
theorem inst_new {k : Nat} (hk : XInfixAt code_wm_inst k) (hR : ∀ fe, RelOK Gd (Lv fe)) (hN : ∀ {n X}, Gd n X → NoSat X) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (n nd : Nat) (hnd : nd ≤ 65536)
    (hW : (asksRangeNK V wm nd).Meets 0 (Kraken.Labels.label! "asks_range_big"))
    (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (hy : InY Gd Lv n y t)
    (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (inCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((instC Gd Lv lr V wm n).Outcome 0 y R ra t) (.new A1 nt1 σ1 x1 φ1) := by
  xenter hk
  have hR := hR y.fe
  have hlr : LrOK (Lv y.fe) (lr y.fe) := hlr y.fe
  obtain ⟨hs, hrun, hdi, hsi, hdx, hcx, h13, hsm⟩ := hpre
  have he1024 : y.a.a.e ≤ 1024 := hy.e1024 hs
  have hln : 1 ≤ InN y := Nat.pos_of_ne_zero hs.lbr0
  obtain ⟨bt, hi, T, Vs, d1, dsat, dV, hnV, dg⟩ := hy.env
  have dV1 := dV.keep hR.inst hR.ext (hs.keep y.a.lo)
  have he1024 : y.a.a.e ≤ 1024 := by
    obtain ⟨-, -, hs1⟩ := dV1.get (j := 0) (List.getElem?_eq_getElem (show 0 < Vs.length by lia))
    have : y.a.a.e - 1 - 0 < Area.nSlots := by cases hs1 <;> assumption
    simp only [Area.nSlots] at this; lia
  have hacc1 : KAcc V y.S y.B x1 := KAcc.of_geom hy.acc hs.geom
  have hb14 : s.regs.r14.toBitVec = y.S := by rw [hs.r14]; exact hy.h14
  have hb15 : s.regs.r15.toBitVec = y.B := by rw [hs.r15]; exact hy.h15
  have hbb : s.regs.rbp.toBitVec = y.a.b := by rw [hs.rbp]; exact hy.hbp
  have hrspN := t.regs.rsp.toBitVec.isLt
  have hroom : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by have := hy.slack; have := hs.lim; unfold cStackSlack at *; lia
  have hrs : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have d1' := ConLecheX86.Link.decodeE_ext hs.ext d1
  obtain ⟨nd1, hv⟩ : ∃ nd, σ1.store.viewE? y.a.a.t = some nd := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE d1'
  have hlive : LiveE σ1.store y.a.a.t := by show (σ1.store.viewE? y.a.a.t).isSome; rw [hv]; rfl
  obtain ⟨hf0, hf3, hflen, hflt, hf32⟩ := live_facts hs.rep.1 hlive
  have hB : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hb15 ▸ hacc1.1.2.1
  have hn16 : InN y < 65535 := dsat
  have hsl := (all_specF2 hR hlr).2.2.1 _ _ _ _ _ _ hrun _ _ hy.wf hy.awf dV hnV
  have hbc := built_closed hR hN hs.rep.1.wf dV1 hnV hsl.2
  have hcs := cs_hs hs.awf (e := y.a.a.e) (n := InN y) he1024 (by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).1; lia)
  have hsplit := hp_range y.a.b hs.awf (e := y.a.a.e) (n := InN y) he1024 (by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).1; lia) (by lia)
  have hje : InN y ≤ y.a.a.e := by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).1; lia
  have hoff : (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)).toNat = y.a.b.toNat + Area.off y.a.a.e := by
    have := hy.aacc.2; simp only [Area.off]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hdec : ∀ v ∈ csOf A1 y.a.a.e (InN y), (∃ X, σ1.store.decodeE v.toNat = some X) ∧ σ1.store.lbr v.toNat = 0 := by
    intro v hv'
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv'
    have hin : i < InN y := by rwa [csOf_length hs.awf he1024 hje] at hi'
    have e1 : ((csOf A1 y.a.a.e (InN y))[i]).toNat = A1.h (y.a.a.e - 1 - (InN y - 1 - i)) := by
      have h2 : (hsOf (csOf A1 y.a.a.e (InN y)))[i]? = (A1.hsBelow y.a.a.e (InN y))[i]? := by rw [hcs]
      simp only [hsOf, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi', Area.hsBelow, List.getElem?_range hin, Option.map_some, Option.some.injEq] at h2
      rw [h2]; congr 1; lia
    rw [e1]; exact hbc _ (by lia)
  have hloe : y.a.lo + InN y ≤ y.a.a.e := by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).2.1; lia
  have hS0 : WrOK s.regs.r14.toBitVec 4096 := by rw [hb14]; exact hacc1.1.1
  rw [inMem_opener wm]
  refine wpS_word fun op => ?_
  simp only [InMemG]
  rw [← hb14]
  xstep 2
  refine wpS_callQ V (y := ⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.a.t, y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e), csOf A1 y.a.a.e (InN y), 0⟩⟩)
    (F := ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (X86WP.Heap.pointsToWords32 (y.a.b + 128#64) (A1.hp.take (y.a.a.e - InN y)) ∗ X86WP.Heap.pointsToWords32 (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)) (A1.hp.drop y.a.a.e) ∗
        X86WP.Heap.pointsToWords32 (y.a.b + 8320#64) A1.rc ∗ ((y.a.b + 56#64) ↦₆₄ nt1)) ∗ R)
    (by xtgt) hW ?_ hb14 hb15 ⟨hdi, hsi, ?_, hcx, ?_, ?_, ?_⟩ ⟨fun v hv' => ⟨by obtain ⟨X, hX⟩ := (hdec v hv').1; rw [hX]; rfl, (hdec v hv').2⟩, ?_, rfl, hy.covers hs (csOf_length hs.awf he1024 hje)⟩ hs.rep
    (Nat.le_trans hs.fuel hy.top) (Nat.le_trans hs.fuel hy.top) hy.slack ?_ hacc1 ?_ ?_ ?_ (by first | rfl | exact hs.df) ?_ ?_
  · simp only [KAt, AreaC, RangeA.xcells]
    rw [hsplit, kcells_opener wm, ← hb14]
    show _ ⊢ _ ∗ _ ∗ _ ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ _
    rw [hs.rsp]
    xent
  · show _ = (csOf A1 y.a.a.e (InN y)).length
    rw [csOf_length hs.awf he1024 hje]; exact hdx
  · show 4 * (csOf A1 y.a.a.e (InN y)).length ≤ (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)).toNat
    rw [csOf_length hs.awf he1024 hje, hoff]; simp only [Area.off]; lia
  · show (σ1.store.decodeE y.a.a.t).isSome; rw [d1']; rfl
  · intro v hv'; obtain ⟨X, hX⟩ := (hdec v hv').1; rw [hX]; rfl
  · show (csOf A1 y.a.a.e (InN y)).length < 2 ^ 16
    rw [csOf_length hs.awf he1024 hje]; lia
  · show y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hs.rsp, hrs]; lia
  · show RdOK (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e) - BitVec.ofNat 64 (4 * (csOf A1 y.a.a.e (InN y)).length)) (4 * (csOf A1 y.a.a.e (InN y)).length)
    rw [csOf_length hs.awf he1024 hje]
    refine RdOK.of_wr (hy.aacc.1.within ?_)
    have e2 : (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e) - BitVec.ofNat 64 (4 * InN y) - y.a.b).toNat = Area.off y.a.a.e - 4 * InN y := by
      rw [show y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e) - BitVec.ofNat 64 (4 * InN y) - y.a.b = BitVec.ofNat 64 (Area.off y.a.a.e) - BitVec.ofNat 64 (4 * InN y) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      simp only [Area.off]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [e2]; simp only [Area.off]; lia
  · show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
    rw [hs.rsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackArea.below hy.area (by lia)
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    have := hy.al
    rw [hs.rsp, hrs]; lia
  · intro s' v σ2 x2 φ2 hrun2 hres hrep2 hgeo2 hext2 hφ2 hpk2 hq
    have hts : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hs.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := StackArea.guard hy.area (show y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat by lia)
    have hspl := memRegion_split_below (lo := y.lo) (r := t.regs.rsp.toBitVec) (n := 24) (by lia)
    have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hb14]; exact hacc1.1.1
    have hW0 : WrOK s.regs.rbp.toBitVec 24880 := by rw [hbb]; exact hy.aacc.1
    simp only [KAt]
    rw [kcells_opener wm, sepConj_assoc]
    refine wpS_word fun op' => ?_
    rw [← hb14, ← hbb]
    rw [hts] at hsr hsw ⊢
    have pk : Aside (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) := ⟨⟨hrs, hje, he1024, hoff, hn16, hln, hloe, hroom⟩⟩
    clear hrs hje he1024 hoff hn16 hln hloe hroom hrspN hf3 hflen hflt hf32 dsat hnV hdi hdx hcx
    xrun hk
    all_goals
      obtain ⟨⟨hrs, hje, he1024, hoff, hn16, hln, hloe, hroom⟩⟩ := pk
      have h24 : memRegion (s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24) 24 =
          memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 := by
        have hs1 : s.regs.rsp.toBitVec.toNat + 24 < 2 ^ 64 := by rw [hs.rsp, hrs]; have := t.regs.rsp.toBitVec.isLt; lia
        rw [show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_split _ 8 16 (by lia), memRegion_split _ 8 8 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)),
          show s.regs.rsp.toBitVec + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      have hlow : t.regs.rsp.toBitVec.toNat - 24 = s.regs.rsp.toBitVec.toNat := by rw [hs.rsp, hrs]
      have hg13 : BitVec.setWidth 32 s.regs.r13.toBitVec = wm.gen x1.kept := by
        rw [h13]; exact noteW_lo he1024 _
      have hres' : wmInstHF2 (lr y.fe) y.a.A y.a.a.t y.a.a.e y.σ = .ok ((v, A1), σ2) :=
        inst_run hs.lbr0 hrun (by rw [deep_of hs.rep (by rw [d1']; rfl), ite_eq_left (decide_eq_true hsm), ← hcs]; have e := hrun2; simp only [RangeA.args, csOf_length hs.awf he1024 hje] at e; exact e)
      xend
    ·
      rename_i he
      rw [hg13] at he
      have hsame : wm.gen x2.kept = wm.gen x1.kept ∧ wm.walk x2.kept = wm.walk x1.kept := by
        rcases hq.1 with h | ⟨h, -⟩
        · exact h
        · exact absurd he h
      refine arC.out_ret v A1 nt1 σ2 x2 φ2 (by rw [hts]; show s.regs.rsp.toBitVec + 32#64 = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hs.df)
        ⟨rfl, by first | rfl | exact hs.rbp, rfl, rfl, by first | rfl | exact hs.r14, by first | rfl | exact hs.r15⟩ Kept.intro
        ⟨hres', hres.1, hrep2, KGeom.trans hs.geom hgeo2, hs.ext.trans hext2, Nat.le_trans hφ2 hs.fuel, KPadsKept.trans hs.ext hext2 hs.pads hpk2,
          hs.note.step (fun _ _ _ => rfl) hsame.1 hsame.2 hs.rep.1.wf2 hrep2.1.wf2 hext2⟩ ?_
      refine SepProp.Satisfies.mono ?_ hm
      simp only [AreaC, RangeA.xcells]
      rw [kcells_opener wm, hsplit, hspl, hlow, hts, h24, ← hb14, ← hbb]
      xent
    ·
      rename_i he
      rw [hg13] at he
      have he : wm.gen x2.kept ≠ wm.gen x1.kept := by simpa using he
      obtain ⟨hg0, ht⟩ : wm.gen x2.kept ≠ 0#32 ∧ TabTrue (hsOf (csOf A1 y.a.a.e (InN y))) (csOf A1 y.a.a.e (InN y)).length σ2.store (wm.gen x2.kept) (wm.walk x2.kept) := by
        rcases hq.1 with h | ⟨-, h1, h2⟩
        · exact absurd h.1 he
        · exact ⟨h1, h2⟩
      have hnw : BitVec.setWidth 64 (wm.gen x2.kept) + (s.regs.r13.toBitVec - BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)) = noteW y.a.a.e (wm.gen x2.kept) := by
        rw [h13]; exact noteW_re he1024 _ _
      obtain ⟨As', hAs'⟩ := argsDec_of (st := σ2.store) (A := A1) (e := y.a.a.e) (n := InN y) hje fun j hj => by
        obtain ⟨⟨X, hX⟩, -⟩ := hbc j hj; exact ⟨X, ConLecheX86.Link.decodeE_ext hext2 hX⟩
      refine arC.out_ret v A1 (noteW y.a.a.e (wm.gen x2.kept)) σ2 x2 φ2 (by rw [hts]; show s.regs.rsp.toBitVec + 32#64 = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hs.df)
        ⟨rfl, by first | rfl | exact hs.rbp, rfl, rfl, by first | rfl | exact hs.r14, by first | rfl | exact hs.r15⟩ Kept.intro
        ⟨hres', hres.1, hrep2, KGeom.trans hs.geom hgeo2, hs.ext.trans hext2, Nat.le_trans hφ2 hs.fuel, KPadsKept.trans hs.ext hext2 hs.pads hpk2, ?_⟩ ?_
      · intro e' he' hn'
        obtain ⟨rfl, -⟩ := noteW_inj he1024 he' hn'
        refine ⟨hg0, InN y, As', hloe, fun j hj => ?_, hAs', ?_⟩
        · obtain ⟨⟨X, hX⟩, h2⟩ := hbc j hj
          exact ⟨hsl.2 j hj, by rw [ConLecheX86.Link.Head.lbr_ext hext2 hX]; exact h2⟩
        · have e := ht
          simp only [csOf_length hs.awf he1024 hje, hcs] at e
          exact e
      · refine SepProp.Satisfies.mono ?_ hm
        simp only [AreaC, RangeA.xcells]
        rw [kcells_opener wm, hsplit, hspl, hlow, hts, h24, hnw, ← hb14, ← hbb]
        xent
  · intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (arC.out_end_of hg' hs.r14 hs.r15 Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))

/-- **`wm_inst` meets its contract at `n`**, from `wm_force`'s below `n` and the substitution walk's two forms. -/
theorem inst_step {k : Nat} (hk : XInfixAt code_wm_inst k) (hR : ∀ fe, RelOK Gd (Lv fe)) (hN : ∀ {n X}, Gd n X → NoSat X) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (n nd : Nat) (hnd : nd ≤ 65536)
    (hF : ∀ m, m < n → (forceC Gd Lv lr V wm m).Meets 0 (Kraken.Labels.label! "wm_force"))
    (hW : (rangeNK V wm nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_c")) (hWb : (asksRangeNK V wm nd).Meets 0 (Kraken.Labels.label! "asks_range_big"))
    (hSh : (asksRangeShK V wm nd).Meets 0 (Kraken.Labels.label! "asks_range_big")) : (instC Gd Lv lr V wm n).Meets 0 (Kraken.Labels.label! "wm_inst") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hy := InY.of hR hal hargs hacc
  refine (inCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).runs_label (fun
      | .entry => inst_entry hk hR n y R ra t hdf hargs hacc
      | .loop j A1 nt1 σ1 x1 φ1 => inst_loop hk hR hlr n hF y R ra t hy j A1 nt1 σ1 x1 φ1
      | .next j A1 nt1 σ1 x1 φ1 => inst_next hk hR hN hlr n nd hnd hW y R ra t hy j A1 nt1 σ1 x1 φ1
      | .big A1 nt1 σ1 x1 φ1 => inst_big hk hR hN hlr n nd hnd hSh y R ra t hy A1 nt1 σ1 x1 φ1
      | .new A1 nt1 σ1 x1 φ1 => inst_new hk hR hN hlr n nd hnd hWb y R ra t hy A1 nt1 σ1 x1 φ1)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hmem

end ConLecheX86.F2.Prove.Head
