import ConLecheX86.F2.Prove.Head.InstR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (KSig KnotWords LimitCell FuelCell TowerCell cStackSlack fuelTop LiveE resH)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (KCells_eq rng_lbr lbr_zero lbr_ne_zero live_facts)
open ConLecheX86.F2.Prove.Head.WmCode

namespace ConLecheX86.F2.Prove.Head

/-- The arguments of `inst_lr`: the term, the values' cells and their end, the constant whose levels are put in. -/
structure LrA where
  e : Handle
  top : BitVec 64
  cs : List (BitVec 32)
  L : Handle

def LrA.regs (σ : RState) (x : LrA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.top ∧ t.regs.rdx.toBitVec.toNat = x.cs.length ∧ t.regs.rcx.toBitVec.toNat = x.L ∧
    4 * x.cs.length ≤ x.top.toNat ∧ (σ.store.decodeE x.e).isSome

def LrA.xcells (x : LrA) : SepProp := ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs

variable [XHost]

def LrA.xacc (x : LrA) : Prop := RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length)

/-- **`inst_lr` as `wm_inst_l` calls it**: as many closed values as the term's range, the levels of `L` still to come. -/
def lrK (Lv : EnvV → Store → Handle → Expr → Expr → Prop) (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (V : KView) (nd : Nat) : Contract (KArgs V LrA) :=
  rmCQ V { regs := LrA.regs, res := resH, xcells := LrA.xcells, xacc := LrA.xacc, need := nd }
    (fun fe σ _ x => x.L ≠ 0 ∧ ClosedCs σ.store x.cs ∧ x.cs.length < satLbr ∧ σ.store.lbr x.e = x.cs.length ∧ ∃ T T', σ.store.decodeE x.e = some T ∧ Lv fe σ.store x.L T T')
    (fun _ _ _ _ _ _ _ _ => True) (fun x fe _ => lr fe x.L x.e (hsOf x.cs)) fuelTop

variable {V : KView} {wm : WMem V} {Gd : Nat → Expr → Prop} {Lv : EnvV → Store → Handle → Expr → Expr → Prop} {lr : EnvV → Handle → Handle → Array Handle → RM Handle}

/-- The cuts of `wm_inst_l`: the entry; before the slot that lies `j` below the top; behind it; every slot is built. -/
inductive IlCut (V : KView)
  | entry
  | loop (j : Nat) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  | next (j : Nat) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  | go (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)

/-- What holds at every cut behind the entry. -/
structure IlSt (wm : WMem V) (Gd : Nat → Expr → Prop) (Lv : EnvV → Store → Handle → Expr → Expr → Prop) (y : KArgs V (ArA InA)) (t : MachineData) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState)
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
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  rbx : s.regs.rbx.toBitVec.toNat = y.a.a.t
  r12 : InN y ≠ 0 → s.regs.r12.toBitVec = y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)
  rbp : s.regs.rbp = t.regs.rbp
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s

/-- The memory behind the entry. -/
def IlMem (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (A1 : Area) (nt1 : BitVec 64) (x1 : KImg V) (φ1 : Nat) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 y.a.a.L) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (KCells V y.S y.B x1 ∗ KnotWords y.S y.lim φ1 y.e ∗ (AreaC y.a.b A1 ∗ ((y.a.b + 56#64) ↦₆₄ nt1)) ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R

def ilCuts (n : Nat) (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (IlCut V) where
  lab | .entry => "wm_inst_l" | .loop .. => "wm_inst_l__l" | .next .. => "wm_inst_l__n" | .go .. => "wm_inst_l__go"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s
    | .loop j A1 nt1 σ1 x1 φ1 => fun s => IlSt wm Gd Lv y t A1 nt1 σ1 x1 φ1 s ∧ 1 ≤ j ∧ j ≤ InN y ∧ s.regs.r13.toBitVec = - BitVec.ofNat 64 j ∧
        wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (InN y) y.σ = wmSlotsHF2 (lr y.fe) A1 y.a.a.e j σ1
    | .next j A1 nt1 σ1 x1 φ1 => fun s => IlSt wm Gd Lv y t A1 nt1 σ1 x1 φ1 s ∧ 1 ≤ j ∧ j ≤ InN y ∧ s.regs.r13.toBitVec = - BitVec.ofNat 64 j ∧
        wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (InN y) y.σ = wmSlotsHF2 (lr y.fe) A1 y.a.a.e (j - 1) σ1
    | .go A1 nt1 σ1 x1 φ1 => fun s => IlSt wm Gd Lv y t A1 nt1 σ1 x1 φ1 s ∧ wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (InN y) y.σ = .ok (A1, σ1)
  mem
    | .entry => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((instLC Gd Lv lr V wm n).pre y t.noMem ∗ R))
    | .loop _ A1 nt1 _ x1 φ1 => fun _ => SepProp.Satisfies (IlMem y R ra t A1 nt1 x1 φ1)
    | .next _ A1 nt1 _ x1 φ1 => fun _ => SepProp.Satisfies (IlMem y R ra t A1 nt1 x1 φ1)
    | .go A1 nt1 _ x1 φ1 => fun _ => SepProp.Satisfies (IlMem y R ra t A1 nt1 x1 φ1)
  meas
    | .entry => fun _ => 2 * InN y + 3
    | .loop j .. => fun _ => 2 * j + 2
    | .next j .. => fun _ => 2 * j + 1
    | .go .. => fun _ => 0

/-- What the entry's facts say, as every later cut uses them. -/
structure IlY (Gd : Nat → Expr → Prop) (Lv : EnvV → Store → Handle → Expr → Expr → Prop) (n : Nat) (y : KArgs V (ArA InA)) (t : MachineData) : Prop where
  h14 : t.regs.r14.toBitVec = y.S
  h15 : t.regs.r15.toBitVec = y.B
  hbp : t.regs.rbp.toBitVec = y.a.b
  top : y.φ ≤ fuelTop
  slack : y.lo.toNat + cStackSlack ≤ y.lim.toNat
  bnd : t.regs.rsp.toBitVec.toNat ≤ n
  wf : y.σ.store.WF
  awf : y.a.A.Wf
  env : ∃ bt hi T T' Vs, y.σ.store.decodeE y.a.a.t = some T ∧ y.σ.store.lbr y.a.a.t < satLbr ∧ EnvR Gd (Lv y.fe) y.σ.store y.a.A y.a.lo bt hi y.a.a.e Vs ∧ InN y ≤ Vs.length ∧
    Lv y.fe y.σ.store y.a.a.L T T' ∧ Gd Vs.length T'
  acc : KAcc V y.S y.B y.x
  aacc : AreaAcc y.a.b
  area : StackArea y.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  l0 : y.a.a.L ≠ 0
  l64 : y.a.a.L < 2 ^ 64

theorem IlY.of (hR : ∀ fe, RelOK Gd (Lv fe)) {n : Nat} {y : KArgs V (ArA InA)} {t : MachineData} (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hargs : (instLC Gd Lv lr V wm n).args y t.noMem) (hacc : (instLC Gd Lv lr V wm n).acc y t.noMem) : IlY Gd Lv n y t := by
  have hR := hR y.fe
  obtain ⟨h14, h15, hbp, ⟨hdi, hdL, hL0, hsi⟩, hrep, hφ, hlo, hneed, hwf, hA, hn, hnt⟩ := hargs
  obtain ⟨hka, haa, harea⟩ := hacc
  obtain ⟨bt, hi, T, T', Vs, d1, dsat, d2, dV, dg⟩ := hwf
  refine ⟨h14, h15, hbp, hφ, hlo, hn, hrep.1.wf, hA, ⟨bt, hi, T, T', Vs, d1, dsat, dV, ?_, d2, dg⟩, hka, haa, harea, hal, hL0, by rw [← hdL]; exact BitVec.isLt _⟩
  show y.σ.store.lbr y.a.a.t ≤ _
  rw [(ConLecheX86.Link.lbr_spec hrep.1.wf d1).2 dsat, ← hR.range d2]
  exact bounded_iff.mp (hR.bound dg)

set_option maxHeartbeats 16000000 in
theorem il_loop {k : Nat} (hk : XInfixAt code_wm_inst_l k) (hR : ∀ fe, RelOK Gd (Lv fe)) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (n : Nat)
    (hF : ∀ m, m < n → (forceC Gd Lv lr V wm m).Meets 0 (Kraken.Labels.label! "wm_force"))
    (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (hy : IlY Gd Lv n y t)
    (j : Nat) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (ilCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((instLC Gd Lv lr V wm n).Outcome 0 y R ra t) (.loop j A1 nt1 σ1 x1 φ1) := by
  xenter hk
  have hR := hR y.fe
  have hlr : LrOK (Lv y.fe) (lr y.fe) := hlr y.fe
  obtain ⟨hs, hj1, hjn, h13, hrun⟩ := hpre
  obtain ⟨bt, hi, T, T', Vs, d1, dsat, dV, hnV, dL, dg⟩ := hy.env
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
  have hrs : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hl1 : (A1.hp.drop (y.a.a.e - j)).length = 2048 - (y.a.a.e - j) := by rw [List.length_drop, hs.awf.hp]
  have hadr : s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64 = y.a.b + BitVec.ofNat 64 (Area.off (y.a.a.e - j)) := by
    rw [hs.r12 (by lia), h13]; exact slot_addr he1024 (by lia)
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
  simp only [IlMem, AreaC] at hmem ⊢
  rw [hp_split y.a.b hs.awf hin, ← hadr] at hmem ⊢
  xstep 3
  ·
    rename_i h0
    rw [e0] at h0
    have h0' : A1.h (y.a.a.e - (j' + 1)) ≠ 0 := by intro h; rw [h] at h0; exact absurd h0 (by decide)
    xcut (.next (j' + 1) A1 nt1 σ1 x1 φ1)
    · refine ⟨⟨hs.rep, hs.geom, hs.ext, hs.fuel, hs.pads, hs.awf, hs.keep, hs.note, hs.lim, hs.rsp, hs.rbx, hs.r12, hs.rbp, hs.r14, hs.r15, hs.df, Kept.intro⟩, trivial, hjn, h13, ?_⟩
      rw [hrun, wmSlotsH_succF2, ite_eq_left h0']
    · simp only [IlMem, AreaC]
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
    have hF' := hF (t.regs.rsp.toBitVec.toNat - 48) (by have := hy.bnd; lia)
    refine wpS_callA V (y := ⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.a.e - (j' + 1), y.a.b, A1, nt1, y.a.lo⟩⟩)
      (F := ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 y.a.a.L) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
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
      rw [hs.rsp, show t.regs.rsp.toBitVec - 40#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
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
          fun l => (hs.keep l).trans hR.inst hR.ext (hB.1.keep l), hnt2, hs.lim, hs.rsp, hs.rbx, hs.r12, hs.rbp, hs.r14, hs.r15, by first | rfl | exact hs.df, Kept.intro⟩, trivial, hjn, h13, ?_⟩
        rw [hrun, wmSlotsH_succF2, ite_eq_right (by simpa using h0'), runBind hrun2]
      · simp only [IlMem]
        rw [← congrArg BitVec.toNat hs.rsp]
        xsep hm
      · show 2 * (j' + 1) + 1 < 2 * (j' + 1) + 2
        lia
    · intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (arC.out_end_of hg' hs.r14 hs.r15 Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))

set_option maxHeartbeats 16000000 in
theorem il_entry {k : Nat} (hk : XInfixAt code_wm_inst_l k) (n : Nat)
    (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (instLC Gd Lv lr V wm n).args y t.noMem) (hacc : (instLC Gd Lv lr V wm n).acc y t.noMem) :
    (ilCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((instLC Gd Lv lr V wm n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdfs, hkept⟩ := hpre
  obtain ⟨h14, h15, hbp, ⟨hdi, hdL, hL0, hsi⟩, hrep, hφ, hlo, hneed, hwf, hA, hn, hnt⟩ := hargs
  obtain ⟨hka, ⟨haw, hanb⟩, harea⟩ := hacc
  obtain ⟨bt, hi, T, T', Vs, d1, dsat, d2, dV, dg⟩ := hwf
  change t.regs.r14.toBitVec = y.S at h14
  change t.regs.r15.toBitVec = y.B at h15
  change t.regs.rbp.toBitVec = y.a.b at hbp
  change t.regs.rdi.toBitVec.toNat = y.a.a.t at hdi
  change t.regs.rdx.toBitVec.toNat = y.a.a.L at hdL
  change t.regs.rsp.toBitVec.toNat ≤ n at hn
  obtain ⟨nd, hv⟩ : ∃ nd, y.σ.store.viewE? y.a.a.t = some nd := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE d1
  have hlive : LiveE y.σ.store y.a.a.t := by show (y.σ.store.viewE? y.a.a.t).isSome; rw [hv]; rfl
  obtain ⟨hf0, hf3, hflen, hflt, hf32⟩ := live_facts hrep.1 hlive
  have hB : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := h15 ▸ hka.1.2.1
  have hS : WrOK t.regs.r14.toBitVec 4096 := by rw [h14]; exact hka.1.1
  have hdx : t.regs.rdx.toBitVec = BitVec.ofNat 64 y.a.a.L := by rw [← hdL, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst { s with regs := t.regs } (by rw [← hregs]) ?_
  have hpre_eq : (instLC Gd Lv lr V wm n).pre y t.noMem = (KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ (AreaC y.a.b y.a.A ∗ ((y.a.b + 56#64) ↦₆₄ y.a.nt)) ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) := rfl
  rw [hpre_eq, KCells_eq, ← h14, ← h15]
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  have hin : InN y = y.σ.store.lbr y.a.a.t := rfl
  xstep 3
  ·
    xend
    exact arC.out_end ConLecheX86.Prove.Exit.GiveUp.exhausted rfl rfl (by first | rfl | exact hdfs) Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm (by xent))
  · rename_i hg
    have hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by simpa [BitVec.ult] using hg
    have hroom : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    have hrspN := t.regs.rsp.toBitVec.isLt
    rw [memRegion_split_below (r := t.regs.rsp.toBitVec) (n := 40) (by lia)]
    obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := StackArea.guard harea (show y.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat by lia)
    have hrs : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hst : ∀ q : MachineData, q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 → q.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec) →
        q.regs.r12 = t.regs.rsi → q.regs.rbp = t.regs.rbp → q.regs.r14 = t.regs.r14 → q.regs.r15 = t.regs.r15 → q.df = s.df →
        IlSt wm Gd Lv y t y.a.A y.a.nt y.σ y.x y.φ q := by
      intro q q1 q2 q3 q4 q5 q6 q7
      refine ⟨hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hA, fun _ => Keep.ofExt (Store.Ext.refl _) _, hnt, hlim, q1, ?_, ?_, q4, q5, q6, q7.trans hdfs, Kept.intro⟩
      · rw [q2, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; lia
      · intro h0
        have hr12 := hsi.resolve_left h0
        change t.regs.rsi.toBitVec = t.regs.rbp.toBitVec + _ at hr12
        rw [q3, ← hbp]; exact hr12
    have hz0 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.img.us.getD t.regs.rdi.toBitVec.toNat 0#32 >>> 16))) = BitVec.ofNat 64 (InN y) := by
      have e := rng_lbr hrep.1 hv
      rw [← hdi] at e
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, e, hdi, hin, BitVec.toNat_ofNat]
    xrun hk
    ·
      rename_i hz
      rw [hz0] at hz
      have h0 : InN y = 0 := by
        have h2 : BitVec.ofNat 64 (InN y) = 0#64 := by
          have h := congrArg (fun q : BitVec 64 => - q) hz
          simpa using h
        have h := congrArg BitVec.toNat h2
        rw [BitVec.toNat_ofNat] at h
        have h3 : InN y < 65535 := dsat
        change InN y % 2 ^ 64 = 0 at h
        rwa [Nat.mod_eq_of_lt (Nat.lt_trans h3 (by decide))] at h
      xcut (.go y.a.A y.a.nt y.σ y.x y.φ)
      · exact ⟨hst _ rfl rfl rfl rfl rfl rfl rfl, by rw [h0, wmSlotsH_zeroF2]; rfl⟩
      · simp only [IlMem, KCells_eq, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h14, ← h15, hrs, ← hdx]
        xsep hm
      · show 0 < 2 * InN y + 3
        lia
    ·
      rename_i hz
      rw [hz0] at hz
      have h0 : InN y ≠ 0 := by intro h; rw [h] at hz; exact absurd hz (by decide)
      xcut (.loop (InN y) y.a.A y.a.nt y.σ y.x y.φ)
      · exact ⟨hst _ rfl rfl rfl rfl rfl rfl rfl, by lia, Nat.le_refl _, by rw [← hz0], rfl⟩
      · simp only [IlMem, KCells_eq, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h14, ← h15, hrs, ← hdx]
        xsep hm
      · show 2 * InN y + 2 < 2 * InN y + 3
        lia

set_option maxHeartbeats 16000000 in
theorem il_next {k : Nat} (hk : XInfixAt code_wm_inst_l k) (n : Nat)
    (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (hy : IlY Gd Lv n y t)
    (j : Nat) (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (ilCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((instLC Gd Lv lr V wm n).Outcome 0 y R ra t) (.next j A1 nt1 σ1 x1 φ1) := by
  xenter hk
  obtain ⟨hs, hj1, hjn, h13, hrun⟩ := hpre
  have hn16 : InN y < 65535 := by obtain ⟨bt, hi, T, T', Vs, d1, dsat, -⟩ := hy.env; exact dsat
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
  simp only [Nat.add_sub_cancel] at hrun
  have h13' : s.regs.r13.toBitVec + 1#64 = - BitVec.ofNat 64 j' := by
    rw [h13]
    have : BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [this]; generalize BitVec.ofNat 64 j' = q; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xrun hk
  · rename_i hz
    rw [h13'] at hz
    have hj0 : 1 ≤ j' := by
      rcases Nat.eq_zero_or_pos j' with rfl | h
      · exact absurd hz (by decide)
      · exact h
    xcut (.loop j' A1 nt1 σ1 x1 φ1)
    · exact ⟨⟨hs.rep, hs.geom, hs.ext, hs.fuel, hs.pads, hs.awf, hs.keep, hs.note, hs.lim, hs.rsp, hs.rbx, hs.r12, hs.rbp, hs.r14, hs.r15, hs.df, Kept.intro⟩, hj0,
        by lia, h13', hrun⟩
    · exact hm
    · show 2 * j' + 2 < 2 * (j' + 1) + 1
      lia
  · rename_i hz
    rw [h13'] at hz
    have hj0 : j' = 0 := by
      have h := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_neg, BitVec.toNat_ofNat] at h; lia
    subst hj0
    rw [wmSlotsH_zeroF2] at hrun
    xcut (.go A1 nt1 σ1 x1 φ1)
    · exact ⟨⟨hs.rep, hs.geom, hs.ext, hs.fuel, hs.pads, hs.awf, hs.keep, hs.note, hs.lim, hs.rsp, hs.rbx, hs.r12, hs.rbp, hs.r14, hs.r15, hs.df, Kept.intro⟩, hrun⟩
    · exact hm

/-- The model's run behind the walk's. -/
theorem instL_run {y : KArgs V (ArA InA)} {A1 : Area} {σ1 σ2 : RState} {v : Handle}
    (h1 : wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (InN y) y.σ = .ok (A1, σ1)) (h2 : asks (lr y.fe y.a.a.L y.a.a.t (A1.hsBelow y.a.a.e (InN y))) σ1 = .ok (v, σ2)) :
    wmInstLHF2 (lr y.fe) y.a.A y.a.a.t y.a.a.e y.a.a.L y.σ = .ok ((v, A1), σ2) := by
  rw [wmInstLH_eqF2]
  change wmSlotsHF2 (lr y.fe) y.a.A y.a.a.e (y.σ.store.lbr y.a.a.t) y.σ = _ at h1
  change asks (lr y.fe y.a.a.L y.a.a.t (A1.hsBelow y.a.a.e (y.σ.store.lbr y.a.a.t))) σ1 = _ at h2
  rw [runBind (show (get : RM RState) y.σ = .ok (y.σ, y.σ) from rfl)]
  rw [runBind h1, runBind h2]; rfl

set_option maxHeartbeats 16000000 in
theorem il_go {k : Nat} (hk : XInfixAt code_wm_inst_l k) (hR : ∀ fe, RelOK Gd (Lv fe)) (hN : ∀ {n X}, Gd n X → NoSat X) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (n nd : Nat) (hnd : nd ≤ 65536)
    (hLr : (lrK Lv (fun fe L e hs => asks (lr fe L e hs)) V nd).Meets 0 (Kraken.Labels.label! "asks_inst_lr"))
    (y : KArgs V (ArA InA)) (R : SepProp) (ra : Int64) (t : MachineData) (hy : IlY Gd Lv n y t)
    (A1 : Area) (nt1 : BitVec 64) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (ilCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).Region ((instLC Gd Lv lr V wm n).Outcome 0 y R ra t) (.go A1 nt1 σ1 x1 φ1) := by
  xenter hk
  have hR := hR y.fe
  have hlr : LrOK (Lv y.fe) (lr y.fe) := hlr y.fe
  obtain ⟨hs, hrun⟩ := hpre
  have hb14 : s.regs.r14.toBitVec = y.S := by rw [hs.r14]; exact hy.h14
  have hb15 : s.regs.r15.toBitVec = y.B := by rw [hs.r15]; exact hy.h15
  have hbb : s.regs.rbp.toBitVec = y.a.b := by rw [hs.rbp]; exact hy.hbp
  have hacc1 : KAcc V y.S y.B x1 := KAcc.of_geom hy.acc hs.geom
  have hW0 : WrOK s.regs.rbp.toBitVec 24880 := by rw [hbb]; exact hy.aacc.1
  obtain ⟨bt, hi, T, T', Vs, d1, dsat, dV, hnV, dL, dg⟩ := hy.env
  have d1' := ConLecheX86.Link.decodeE_ext hs.ext d1
  obtain ⟨nd1, hv⟩ : ∃ nd, σ1.store.viewE? y.a.a.t = some nd := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE d1'
  have hlive : LiveE σ1.store y.a.a.t := by show (σ1.store.viewE? y.a.a.t).isSome; rw [hv]; rfl
  obtain ⟨hf0, hf3, hflen, hflt, hf32⟩ := live_facts hs.rep.1 hlive
  have hB : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hb15 ▸ hacc1.1.2.1
  have hbn := hs.rbx
  have hrspN := t.regs.rsp.toBitVec.isLt
  have hroom : y.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by have := hy.slack; have := hs.lim; unfold cStackSlack at *; lia
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := StackArea.guard hy.area (show y.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat by lia)
  have hts : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hs.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hts] at hsr hsw
  simp only [IlMem, KCells_eq] at hmem ⊢
  rw [← hb15, ← hbb, hts] at hmem ⊢
  xstep 6
  have hrs : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hn16 : InN y < 65535 := dsat
  have dV1 := dV.keep hR.inst hR.ext (hs.keep y.a.lo)
  have hsl := (all_specF2 hR hlr).2.2.1 _ _ _ _ _ _ hrun _ _ hy.wf hy.awf dV hnV
  have hbc := built_closed hR hN hs.rep.1.wf dV1 hnV hsl.2
  obtain ⟨P1, hsplit, hlen, hcs, hdec, hacc2, h4⟩ : ∃ P1 : SepProp, X86WP.Heap.pointsToWords32 (y.a.b + 128#64) A1.hp = (P1 ∗
        ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r12.toBitVec - BitVec.ofNat 64 (4 * (csOf A1 y.a.a.e (InN y)).length)) (csOf A1 y.a.a.e (InN y))) ∧
      (csOf A1 y.a.a.e (InN y)).length = InN y ∧ hsOf (csOf A1 y.a.a.e (InN y)) = A1.hsBelow y.a.a.e (InN y) ∧ ClosedCs σ1.store (csOf A1 y.a.a.e (InN y)) ∧
      RdOK (s.regs.r12.toBitVec - BitVec.ofNat 64 (4 * (csOf A1 y.a.a.e (InN y)).length)) (4 * (csOf A1 y.a.a.e (InN y)).length) ∧
      4 * (csOf A1 y.a.a.e (InN y)).length ≤ s.regs.r12.toBitVec.toNat := by
    by_cases h0 : InN y = 0
    · refine ⟨X86WP.Heap.pointsToWords32 (y.a.b + 128#64) A1.hp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h0] <;> simp only [csOf, List.take_zero, List.length_nil, Nat.mul_zero]
      · show _ = (_ ∗ emp)
        rw [sepConj_emp]
      · rfl
      · intro v hv'; exact absurd hv' (List.not_mem_nil)
      · exact RdOK.zero _
      · exact Nat.zero_le _
    · have hje : InN y ≤ y.a.a.e := by have := (dV1.get (List.getElem?_eq_getElem (show InN y - 1 < Vs.length by lia))).1; lia
      have he1024 : y.a.a.e ≤ 1024 := by
        obtain ⟨-, -, hs1⟩ := dV1.get (j := 0) (List.getElem?_eq_getElem (show 0 < Vs.length by lia))
        have : y.a.a.e - 1 - 0 < Area.nSlots := by cases hs1 <;> assumption
        simp only [Area.nSlots] at this; lia
      have hl := csOf_length hs.awf he1024 hje
      rw [hs.r12 h0]
      refine ⟨X86WP.Heap.pointsToWords32 (y.a.b + 128#64) (A1.hp.take (y.a.a.e - InN y)) ∗ X86WP.Heap.pointsToWords32 (y.a.b + BitVec.ofNat 64 (Area.off y.a.a.e)) (A1.hp.drop y.a.a.e),
        ?_, hl, cs_hs hs.awf he1024 hje, ?_, cs_acc hy.aacc hs.awf he1024 hje, ?_⟩
      · rw [hp_range y.a.b hs.awf he1024 hje (by lia)]; ac_rfl
      · exact csOf_all hs.awf he1024 hje (P := fun h => (σ1.store.decodeE h).isSome ∧ σ1.store.lbr h = 0) fun j hj => by
          obtain ⟨⟨X, hX⟩, h0⟩ := hbc j hj
          exact ⟨by rw [hX]; rfl, h0⟩
      · have := hy.aacc.2
        rw [hl]; simp only [Area.off]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hrng : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x1.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)))).toNat = InN y := by
    have e := rng_lbr hs.rep.1 hv
    rw [hs.rbx, BitVec.toNat_setWidth, e, ConLecheX86.Link.Head.lbr_ext hs.ext d1]
    show y.σ.store.lbr y.a.a.t % 2 ^ 64 = y.σ.store.lbr y.a.a.t
    have : y.σ.store.lbr y.a.a.t < 65535 := dsat
    lia
  refine wpS_callQ V (y := ⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.a.t, s.regs.r12.toBitVec, csOf A1 y.a.a.e (InN y), y.a.a.L⟩⟩)
    (F := ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 y.a.a.L) ∗
      ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ (P1 ∗ X86WP.Heap.pointsToWords32 (y.a.b + 8320#64) A1.rc ∗ ((y.a.b + 56#64) ↦₆₄ 0#64)) ∗ R)
    (by xtgt) hLr ?_ hb14 hb15 ⟨?_, rfl, ?_, ?_, h4, ?_⟩
    ⟨hy.l0, hdec, by show (csOf A1 y.a.a.e (InN y)).length < 65535; lia, ?_, T, T', d1', hR.ext _ _ _ _ _ hs.ext dL⟩ hs.rep
    (Nat.le_trans hs.fuel hy.top) (Nat.le_trans hs.fuel hy.top) hy.slack ?_ hacc1 hacc2 ?_ ?_ (by first | rfl | exact hs.df) ?_ ?_
  · simp only [KAt, AreaC, LrA.xcells, KCells_eq]
    rw [hbb, hsplit, ← hb15]
    show _ ⊢ _ ∗ _ ∗ _ ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ _
    xent
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = y.a.a.t
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hs.rbx]; lia
  · show _ = (csOf A1 y.a.a.e (InN y)).length
    rw [hlen]; exact hrng
  · show (BitVec.ofNat 64 y.a.a.L).toNat = y.a.a.L
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hy.l64
  · show (σ1.store.decodeE y.a.a.t).isSome; rw [d1']; rfl
  · show σ1.store.lbr y.a.a.t = (csOf A1 y.a.a.e (InN y)).length
    rw [hlen, ConLecheX86.Link.Head.lbr_ext hs.ext d1]; rfl
  · show y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hs.rsp, hrs]; lia
  · show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
    rw [hs.rsp, show t.regs.rsp.toBitVec - 40#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackArea.below hy.area (by lia)
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    have := hy.al
    rw [hs.rsp, hrs]; lia
  · intro s' v σ2 x2 φ2 hrun2 hres hrep2 hgeo2 hext2 hφ2 hpk2 _
    simp only [KAt]
    have hspl := memRegion_split_below (lo := y.lo) (r := t.regs.rsp.toBitVec) (n := 40) (by lia)
    xrun hk
    xend
    refine arC.out_ret v A1 0#64 σ2 x2 φ2 (by rw [hts]; show s.regs.rsp.toBitVec + 48#64 = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hs.df)
      ⟨rfl, by first | rfl | exact hs.rbp, rfl, rfl, by first | rfl | exact hs.r14, by first | rfl | exact hs.r15⟩ Kept.intro
      ⟨instL_run hrun (by rw [← hcs]; exact hrun2), hres.1, hrep2, KGeom.trans hs.geom hgeo2, hs.ext.trans hext2, Nat.le_trans hφ2 hs.fuel,
        KPadsKept.trans hs.ext hext2 hs.pads hpk2, NoteOK.zero⟩ ?_
    refine SepProp.Satisfies.mono ?_ hm
    have h40 : memRegion (s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 40) 40 =
        memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec + 32#64) 8 := by
      have hs1 : s.regs.rsp.toBitVec.toNat + 40 < 2 ^ 64 := by rw [hs.rsp, hrs]; lia
      have a1 : s.regs.rsp.toBitVec + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a2 : s.regs.rsp.toBitVec + 16#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a3 : s.regs.rsp.toBitVec + 24#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [show s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_split _ 8 32 (by lia), memRegion_split _ 8 24 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), a1,
        memRegion_split _ 8 16 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), a2, memRegion_split _ 8 8 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), a3]
    have hlow : t.regs.rsp.toBitVec.toNat - 40 = s.regs.rsp.toBitVec.toNat := by rw [hs.rsp, hrs]
    simp only [AreaC, LrA.xcells]
    rw [hsplit, hspl, hlow, hts, h40]
    xent
  · intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (arC.out_end_of hg' hs.r14 hs.r15 Kept.intro (ConLecheX86.Prove.F7.Whnf.end_any hm' (by xent))))

/-- **`wm_inst_l` meets its contract at `n`**, from `wm_force`'s below `n` and `inst_lr`'s. -/
theorem instL_step {k : Nat} (hk : XInfixAt code_wm_inst_l k) (hR : ∀ fe, RelOK Gd (Lv fe)) (hN : ∀ {n X}, Gd n X → NoSat X) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (n nd : Nat)
    (hnd : nd ≤ 65536) (hF : ∀ m, m < n → (forceC Gd Lv lr V wm m).Meets 0 (Kraken.Labels.label! "wm_force"))
    (hLr : (lrK Lv (fun fe L e hs => asks (lr fe L e hs)) V nd).Meets 0 (Kraken.Labels.label! "asks_inst_lr")) : (instLC Gd Lv lr V wm n).Meets 0 (Kraken.Labels.label! "wm_inst_l") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hy := IlY.of hR hal hargs hacc
  refine (ilCuts (wm := wm) (Gd := Gd) (Lv := Lv) (lr := lr) n y R ra t).runs_label (fun
      | .entry => il_entry hk n y R ra t hargs hacc
      | .loop j A1 nt1 σ1 x1 φ1 => il_loop hk hR hlr n hF y R ra t hy j A1 nt1 σ1 x1 φ1
      | .next j A1 nt1 σ1 x1 φ1 => il_next hk n y R ra t hy j A1 nt1 σ1 x1 φ1
      | .go A1 nt1 σ1 x1 φ1 => il_go hk hR hN hlr n nd hnd hLr y R ra t hy A1 nt1 σ1 x1 φ1)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hmem

/-- **The knot of the three**, by induction on the bound of the stack pointer: `wm_force`, `wm_inst` and `wm_inst_l` meet their contracts at every bound. -/
theorem force_knot {k1 k2 k3 : Nat} (h1 : XInfixAt code_wm_force k1) (h2 : XInfixAt code_wm_inst k2) (h3 : XInfixAt code_wm_inst_l k3)
    (hR : ∀ fe, RelOK Gd (Lv fe)) (hN : ∀ {n X}, Gd n X → NoSat X) (hlr : ∀ fe, LrOK (Lv fe) (lr fe)) (nd : Nat) (hnd : nd ≤ 65536)
    (hW : (rangeNK V wm nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_c")) (hWb : (asksRangeNK V wm nd).Meets 0 (Kraken.Labels.label! "asks_range_big"))
    (hSh : (asksRangeShK V wm nd).Meets 0 (Kraken.Labels.label! "asks_range_big"))
    (hLr : (lrK Lv (fun fe L e hs => asks (lr fe L e hs)) V nd).Meets 0 (Kraken.Labels.label! "asks_inst_lr")) :
    ∀ n, (forceC Gd Lv lr V wm n).Meets 0 (Kraken.Labels.label! "wm_force") ∧ (instC Gd Lv lr V wm n).Meets 0 (Kraken.Labels.label! "wm_inst") ∧
      (instLC Gd Lv lr V wm n).Meets 0 (Kraken.Labels.label! "wm_inst_l") := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact ⟨force_step h1 hR hlr n (fun m hm => (ih m hm).2.1) (fun m hm => (ih m hm).2.2),
      inst_step h2 hR hN hlr n nd hnd (fun m hm => (ih m hm).1) hW hWb hSh, instL_step h3 hR hN hlr n nd hnd (fun m hm => (ih m hm).1) hLr⟩

end ConLecheX86.F2.Prove.Head
