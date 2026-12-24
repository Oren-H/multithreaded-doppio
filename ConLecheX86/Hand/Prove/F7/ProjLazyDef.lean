import ConLecheX86.Hand.Prove.F7.ProjLazyBase
import ConLecheX86.Hand.Prove.Env.FindInline
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.Prove.F5c.CvalAt
import ConLecheX86.F2.Store.Facts2
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Hand.Model.ProjLazy

noncomputable section

/-! ## The model from `env_find` on -/

section DfModel

variable {L : Lim2} {fe : EnvV} {eg : Bool} {sn i pe h c us na : Nat} {σ : RState}

/-- A read of the store leaves the state. -/
theorem df_readS_run {α : Type} {f : Store → Option α} {a : α} (hf : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp [Red.readS, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

/-- `findC` reads the environment's view. -/
theorem df_findC_run {n : Nat} : Red.findC fe n σ = .ok (fe.findV σ.store n, σ) := by
  simp [Red.findC, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

/-- `lsLen` reads the level list's length. -/
theorem df_lsLen_run {u n : Nat} (hu : σ.store.lsLen? u = some n) : Red.lsLen u σ = .ok (n, σ) :=
  df_readS_run (f := fun st => st.lsLen? u) hu

/-- A step of a run that succeeded. -/
theorem df_bind_run {α β : Type} {m : RM α} {g : α → RM β} {σ1 : RState} {v : α}
    (hm : m σ = .ok (v, σ1)) : (m >>= g) σ = g v σ1 := by
  show StateT.bind m g σ = _
  simp only [StateT.bind, hm]
  rfl

/-- The name is no definition: `plDef` answers none. -/
theorem df_nodefn (hf : ∀ cv a b, fe.findV σ.store c ≠ some (.defnInfo cv a b)) :
    plDef L fe eg sn i pe h c us na σ = .ok (none, σ) := by
  unfold plDef
  rw [df_bind_run df_findC_run]
  cases hc : fe.findV σ.store c with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv a b => exact absurd hc (hf cv a b)
    | _ => rfl

/-- The level counts differ: `plDef` answers none. -/
theorem df_lps {cv : CValH} {a : Handle} {b : ConLeche.ReducibilityHint} {m : Nat}
    (hf : fe.findV σ.store c = some (.defnInfo cv a b)) (hl : σ.store.lsLen? us = some m)
    (hm : m ≠ cv.lps.length) :
    plDef L fe eg sn i pe h c us na σ = .ok (none, σ) := by
  unfold plDef
  rw [df_bind_run df_findC_run, hf]
  dsimp only
  rw [df_bind_run (df_lsLen_run hl), ite_cond_eq_false _ _ (eq_false hm)]
  rfl

theorem df_go {cv : CValH} {a : Handle} {b : ConLeche.ReducibilityHint}
    (hf : fe.findV σ.store c = some (.defnInfo cv a b)) (hl : σ.store.lsLen? us = some cv.lps.length) :
    plDef L fe eg sn i pe h c us na σ = plPeel L fe eg sn i pe h na na ((σ.constVal.get? h).getD a) σ := by
  unfold plDef
  rw [df_bind_run df_findC_run, hf]
  dsimp only
  rw [df_bind_run (df_lsLen_run hl), ite_cond_eq_true _ _ (eq_true rfl)]
  try dsimp only
  rw [df_bind_run (m := probeConstVal h) (v := σ.constVal.get? h) (σ1 := σ) rfl]

end DfModel

/-! ## Machine facts -/

/-- **The kept value of a constant node**, read at the node's unit `h + 7`: not 0, the constant cache's answer there; 0, no answer. -/
theorem slot_probe {W : ConLecheX86.F2.Prove.F7.KView} [XHost] (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W) {fe : EnvV}
    {x1 : KImg W} {σ : RState} (hrep : KRep W fe x1 σ) {h c us : Nat} (hv : σ.store.viewE? h = some (.const c us)) :
    ((x1.img.us.getD (h + 7) 0#32).toNat ≠ 0 →
        σ.constVal.get? h = some (x1.img.us.getD (h + 7) 0#32).toNat ∧ LiveE σ.store (x1.img.us.getD (h + 7) 0#32).toNat) ∧
      ((x1.img.us.getD (h + 7) 0#32).toNat = 0 → σ.constVal.get? h = none) := by
  obtain ⟨hget, hlive⟩ := hW hrep.2.2.2.2 h ⟨c, us, ConLecheX86.Link.node?_of_viewE hv⟩
  have hu : ConLecheX86.F2.Prove.Kept.cvalRead x1.img.us h = (x1.img.us.getD (h + 7) 0#32).toNat := rfl
  rw [hu, ConLecheX86.Prove.Kept.dec32_def] at hget
  constructor
  · intro h0
    rw [ite_eq_right h0] at hget
    exact ⟨hget, hlive _ hget⟩
  · intro h0
    rw [ite_eq_left h0] at hget
    exact hget

/-- A frame part dropped from a give-up's memory. -/
theorem df_any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem df_tie_of {W : ConLecheX86.F2.Prove.F7.KView} [XHost] {K : EnvV → Nat → Bool → KnotH} {L : Lim2} {f : Nat}
    {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {r1 r2 : RM (Option Handle)} {σ σ' : RState}
    (h : Tie W K L f x r1 σ) (he : r1 σ = r2 σ') : Tie W K L f x r2 σ' :=
  fun r σ'' h2 => h r σ'' (he ▸ h2)

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

set_option maxHeartbeats 40000000 in
theorem r_dfn {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat) (h c us na : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.dfn x1 φ1 h c us na) := by
  xenter hk
  obtain ⟨hb0, ⟨hbp, h12, hvh, hfn, hna⟩, htie⟩ := hpre
  have hb1 := hb0
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlimt, hargs, hacc0, hrep, hgeo1, hext1, hφ1, hpk1⟩ := hb1
  try dsimp only at hrep hgeo1 hext1 hφ1 hpk1
  have hargsT := hargs
  have haccT := hacc0
  obtain ⟨hS, hB, ⟨hdi, hsi, hdx, hcx, hdn, hlive, -⟩, -, hφf, hφt, hlo, hnpl⟩ := hargs
  obtain ⟨hacc00, -, harea⟩ := hacc0
  have hacc := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc00 hgeo1
  have hok := hrep.1
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hsl : cStackSlack = 331776 := rfl
  have hft : fuelTop = 4611686018427387904 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hsr := s.regs.rsp.toBitVec.isLt
  have harea' : StackArea x.lo t.regs.rsp.toBitVec := harea
  have hsN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    lia
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hlo8C : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea'.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvh
  obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvh
  have hu4 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hd3 : h + 3 < x1.img.us.length := by lia
  have hnmv : x1.img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 c := by
    have h1 := ConLecheX86.Prove.Store.u64At_low x1.img.us (h + 2)
    rw [hpk] at h1
    apply BitVec.eq_of_toNat_eq
    rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1, BitVec.toNat_ofNat]
    simp only [pack, BitVec.toNat_ofNat]
    lia
  have hrdi1 : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = c := by
    rw [hbp, hnmv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn32 (by decide))]
  have hB' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
    rw [h15']; exact hacc.1.2.1
  have hbpl : s.regs.rbp.toBitVec.toNat + 3 < x1.img.us.length := by lia
  obtain ⟨vN, hvN⟩ := hnd
  have hnw5 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
  have hb4 : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat + 4 <
      x1.img.us.length := by rw [hrdi1]; lia
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep x.σ.store x.fe x1.img x1.env) hrep.2.2.1.rep
  simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x1.env =
    ConLecheX86.Prove.Env.EnvCells x.S x1.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells]
  rw [← h15', ← h14']
  xrun hk
  ·
    rename_i hnz
    have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact RdOK.of_wr hacc.1.1
    have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
      refine RdOK.within hSt ?_
      rw [X86WP.bv_add_sub_cancel_left]
      simp only [BitVec.toNat_ofNat]
      lia
    xrun hk
    rw [hrdi1] at hnz
    obtain ⟨ci, hfv, hcr⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt henv hvN rfl hnz
    xcut (.dfk x1 h c us na φ1 ci)
    · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal, hlimt, hargsT, haccT, hrep,
        hgeo1, hext1, hφ1, hpk1⟩, ⟨hbp, h12, hvh, hfn, hna⟩, htie, hfv, ?_⟩
      simp only [hrdi1]
      exact hcr
    · show m ⊨ Mem W x R ra t x1 φ1 none s.regs.rsp.toBitVec
      refine Satisfies.mono ?_ hm
      simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x1.env =
        ConLecheX86.Prove.Env.EnvCells x.S x1.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15', ← h14']
      xent
    · lia
  ·
    refine ConLecheX86.F2.Prove.F7.wpS_callEnvFind W (by xtgt) hEF x x1 x.σ φ1 emp c ?_ h14' h15' hrdi1 ⟨vN, hvN⟩
      hrep (by lia) hacc hareaC hlo8C halC (by first | rfl | exact hdf) ?_ ?_
      (F := Fr ra t s.regs.rsp.toBitVec none ∗ R)
    · simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x1.env =
        ConLecheX86.Prove.Env.EnvCells x.S x1.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15', ← h14']
      xent
    · intro s2 φ2 hφ2 hans hdi2 h92 h102 h112
      cases hfv : x.fe.findV x.σ.store c with
      | none =>
        simp only [ConLecheX86.Prove.F7.FindAns, hfv] at hans
        obtain ⟨hrax0, hrdx0⟩ := hans
        refine ConLecheX86.Prove.F7.UnfoldDef.wpS_rax_rdx hrax0 hrdx0 ?_
        xrun hk
        xcut (.none_ ⟨x1, x.σ, φ2⟩)
        · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal, hlimt, hargsT, haccT, hrep,
            hgeo1, hext1, Nat.le_trans hφ2 hφ1, hpk1⟩,
            htie none x.σ (df_nodefn (by intro cv a b hc; rw [hfv] at hc; cases hc))⟩
        · show m ⊨ Mem W x R ra t x1 φ2 none s.regs.rsp.toBitVec
          refine Satisfies.mono ?_ hm
          simp only [Mem, ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← h15']
          xent
        · lia
      | some ci =>
        simp only [ConLecheX86.Prove.F7.FindAns, hfv] at hans
        have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero henv hans
        xrun hk
        xcut (.dfk x1 h c us na φ2 ci)
        · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal, hlimt, hargsT, haccT, hrep,
            hgeo1, hext1, Nat.le_trans hφ2 hφ1, hpk1⟩, ⟨hbp, h12, hvh, hfn, hna⟩, htie, hfv, hans⟩
        · show m ⊨ Mem W x R ra t x1 φ2 none s.regs.rsp.toBitVec
          refine Satisfies.mono ?_ hm
          simp only [Mem, ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← h15']
          xent
        · lia
    · intro ra' a' s'' hg hm'
      exact Runs.done (Or.inl (rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg h14 h15 hkept
        (df_any_absorb hm')))

set_option maxHeartbeats 40000000 in
theorem r_dfk {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (h c us na φ2 : Nat) (ci : CInfoH) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.dfk x1 h c us na φ2 ci) := by
  xenter hk
  obtain ⟨hb0, ⟨hbp, h12, hvh, hfn, hna⟩, htie, hfv, hans⟩ := hpre
  have hb1 := hb0
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlimt, hargs, hacc0, hrep, hgeo1, hext1, hφ2', hpk1⟩ := hb1
  try dsimp only at hrep hgeo1 hext1 hφ2' hpk1
  have hφ2 : φ2 ≤ x.φ := hφ2'
  have hargsT := hargs
  have haccT := hacc0
  obtain ⟨hS, hB, ⟨hdi, hsi, hdx, hcx, hdn, hlive, -⟩, -, hφf, hφt, hlo, hnpl⟩ := hargs
  obtain ⟨hacc00, -, harea⟩ := hacc0
  have hacc := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc00 hgeo1
  have hok := hrep.1
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hsl : cStackSlack = 331776 := rfl
  have hft : fuelTop = 4611686018427387904 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hsr := s.regs.rsp.toBitVec.isLt
  have harea' : StackArea x.lo t.regs.rsp.toBitVec := harea
  have hsN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    lia
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hlo8C : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea'.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvh
  obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvh
  have hu4 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hd3 : h + 3 < x1.img.us.length := by lia
  have hnmv : x1.img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 c := by
    have h1 := ConLecheX86.Prove.Store.u64At_low x1.img.us (h + 2)
    rw [hpk] at h1
    apply BitVec.eq_of_toNat_eq
    rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1, BitVec.toNat_ofNat]
    simp only [pack, BitVec.toNat_ofNat]
    lia
  have hrdi1 : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = c := by
    rw [hbp, hnmv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn32 (by decide))]
  have hB' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
    rw [h15']; exact hacc.1.2.1
  have hbpl : s.regs.rbp.toBitVec.toNat + 3 < x1.img.us.length := by lia
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep x.σ.store x.fe x1.img x1.env) hrep.2.2.1.rep
  obtain ⟨base, ws, lim, o, ob, Rest, hraxv, hob, hrdxv, hcr, hlim, hb64, hrd, hcells⟩ :=
    ConLecheX86.Hand.Prove.F7.ProjLazy.UW.crec_split2 x.S henv hacc.2.2.1 hans
  have ho6 : o + 6 ≤ lim := hcr.1
  have hows : o + 6 ≤ ws.length := by lia
  have hidx0 : (ob * 8#64).toNat / 8 = o := by
    rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; lia
  have hidxo : (ob * 8#64).toNat / 8 < ws.length := by rw [hidx0]; lia
  refine ConLecheX86.Prove.F7.UnfoldDef.wpS_rax_rdx hraxv hrdxv ?_
  simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x1.env =
    ConLecheX86.Prove.Env.EnvCells x.S x1.env from rfl, hcells]
  rw [← h15']
  xstep 5
  ·
    have hkne : (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) == 2#8) = false := by
      assumption
    have hck : ConLecheX86.Prove.Env.ckOf ci ≠ 2 :=
      ConLecheX86.Prove.F7.UnfoldDef.ck_ne hob (by lia) hcr hkne (by decide)
    xcut (.none_ ⟨x1, x.σ, φ2⟩)
    · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal, hlimt, hargsT, haccT, hrep,
        hgeo1, hext1, hφ2, hpk1⟩, htie none x.σ (df_nodefn ?_)⟩
      intro cv a b hc
      rw [hfv] at hc
      have hcd : ci = .defnInfo cv a b := by injection hc
      exact absurd (ConLecheX86.Prove.Env.ckOf_eq_defn.mpr ⟨cv, a, b, hcd⟩) hck
    · show m ⊨ Mem W x R ra t x1 φ2 none s.regs.rsp.toBitVec
      refine Satisfies.mono ?_ hm
      simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x1.env =
        ConLecheX86.Prove.Env.EnvCells x.S x1.env from rfl, hcells]
      rw [← h15']
      xent
    · lia
  ·
    have hk2 : BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = 2#8 := by assumption
    have hck : ConLecheX86.Prove.Env.ckOf ci = 2 :=
      ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob (by lia) hcr hk2 (by decide)
    obtain ⟨cv, av, bv, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp hck
    have hplist : ConLecheX86.Prove.Env.ListAt ws lim (Prove.Store.fld (ws.getD (o + 1) 0) 32 32) cv.lps :=
      hcr.2.2.1
    have hpv : (BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat = Prove.Store.fld (ws.getD (o + 1) 0) 32 32 := by
      rw [hob]; exact ConLecheX86.Prove.F7.UnfoldDef.hi32_fld _
    have hple := hplist.1
    have hidxp : (BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64).toNat / 8 < ws.length := by
      rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (ConLecheX86.Prove.F7.UnfoldDef.fld_lt32 _ _)]
      exact ConLecheX86.Prove.F7.UnfoldDef.lt_of_listAt hple hlim
    have hidxc1 : (ob * 8#64 + 12#64).toNat / 8 = o + 1 := ConLecheX86.Prove.F7.UnfoldDef.idx12 hob (by lia)
    have hidxc1b : (ob * 8#64 + 12#64).toNat / 8 < ws.length := by rw [hidxc1]; lia
    have hXlt : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
    have hrdl : RdOK (base + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64) 4 := by
      refine hrd.within ?_
      rw [show base + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64 - base
        = BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat] at hidxp ⊢
      lia
    xstep 1
    have hcxu : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = us := by
      rw [hbp]
      exact ConLecheX86.Hand.Prove.F7.ProjLazy.UW.zext_unit
        (ConLecheX86.Hand.Prove.F7.ProjLazy.UW.unit_hi_pack hpk hn32 hus32)
    obtain ⟨hlw, hlsN, hlu4⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewLs_len2 hok hlus
    have hlsb : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat + 8 / 4 + 1 <
        x1.img.us.length := by
      rw [hcxu]; exact ConLecheX86.Hand.Prove.F7.ProjLazy.UW.lsb_of hlsN hlu4
    have hlusb : lus.length < 2 ^ 64 :=
      ConLecheX86.Prove.F7.UnfoldDef.lt64_of_lt33 (ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewLs_len_lt2 hok hlus)
    have hlpsb : cv.lps.length < 2 ^ 64 := ConLecheX86.Prove.F7.UnfoldDef.lps_lt hple hlim hb64
    have hlpsv : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (BitVec.toNat
        (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64)
          / 8) 0#64))).toNat = cv.lps.length := by
      rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (ConLecheX86.Prove.F7.UnfoldDef.fld_lt32 _ _),
        ConLecheX86.Prove.F7.UnfoldDef.lo32_fld]
      exact hplist.2.1
    have harena : u64At x1.img.us ((BitVec.setWidth 64 (x1.img.us.getD
        (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat + 2) = BitVec.ofNat 64 lus.length := by
      rw [hcxu]; exact hlw
    have hlsl : x.σ.store.lsLen? us = some lus.length := by
      simp only [Store.lsLen?, hlus, Option.map_some]
    xstep 2
    ·
      rename_i hcmp
      have hne : lus.length ≠ cv.lps.length :=
        ConLecheX86.Prove.F7.UnfoldDef.len_ne harena hlpsv hlusb hlpsb hcmp
      xcut (.none_ ⟨x1, x.σ, φ2⟩)
      · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal, hlimt, hargsT, haccT, hrep,
          hgeo1, hext1, hφ2, hpk1⟩, htie none x.σ (df_lps hfv hlsl hne)⟩
      · show m ⊨ Mem W x R ra t x1 φ2 none s.regs.rsp.toBitVec
        refine Satisfies.mono ?_ hm
        simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x1.env =
          ConLecheX86.Prove.Env.EnvCells x.S x1.env from rfl, hcells]
        rw [← h15']
        xent
      · lia
    ·
      rename_i heqc
      have heq : lus.length = cv.lps.length :=
        ConLecheX86.Prove.F7.UnfoldDef.len_eq harena hlpsv hlusb hlpsb (beq_iff_eq.mpr heqc)
      have hl : x.σ.store.lsLen? us = some cv.lps.length := by rw [hlsl, heq]
      have hend8 : s.regs.rbp.toBitVec.toNat + 7 < x1.img.us.length := by rw [hbp]; lia
      obtain ⟨hs1, hs0⟩ := slot_probe (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_withEnv hW) hrep hvh
      obtain ⟨v0, hv0, hvw⟩ := ConLecheX86.Prove.F5c.CtAt.Cval.kind2 hcr.2.2.2.2 (by rw [← hidx0]; exact hk2)
      obtain rfl := Option.some.inj hv0
      have hvlive : LiveE x.σ.store av :=
        ConLecheX86.Prove.F7.liveE_of_decodeE (hrep.2.2.1.decs.val hfv rfl)
      have hidxc2 : (ob * 8#64 + 20#64).toNat / 8 = o + 2 := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
      have hidxc2b : (ob * 8#64 + 20#64).toNat / 8 < ws.length := by rw [hidxc2]; lia
      have hav : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 2) 0#64 >>> 32))).toNat = av := by
        rw [hob]; exact (ConLecheX86.Prove.F7.UnfoldDef.hi32_fld _).trans hvw
      have hbase' : Base W K L npl f x t ⟨x1, x.σ, φ2⟩ s := hb0
      have hHd : HdK x.fe x.σ h s := ⟨hbp, c, us, hvh, cv, _, _, hfv, hl⟩
      have hrsi0 : s.regs.r12.toBitVec.toNat = na - 0 := by rw [Nat.sub_zero]; exact h12
      xrun hk
      ·
        rename_i hnz
        have hne : (x1.img.us.getD (h + 7) 0#32).toNat ≠ 0 := by
          intro h0
          have e : x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 7) 0#32 = 0#32 := by
            rw [hbp]; exact BitVec.eq_of_toNat_eq h0
          rw [e] at hnz
          exact absurd hnz (by decide)
        obtain ⟨hg, hlv⟩ := hs1 hne
        xcut (.peel ⟨x1, x.σ, φ2⟩ h na 0 (x1.img.us.getD (h + 7) 0#32).toNat)
        · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal, hlimt, hargsT, haccT, hrep, hgeo1, hext1, hφ2, hpk1⟩,
            hHd, h12, hna, hrsi0, ?_, Nat.zero_le _, hlv, ?_⟩
          · show (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 7) 0#32)).toNat = _
            rw [hbp, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]
          · exact df_tie_of htie (by rw [df_go hfv hl, Nat.sub_zero, hg]; rfl)
        · show m ⊨ Mem W x R ra t x1 φ2 none s.regs.rsp.toBitVec
          refine Satisfies.mono ?_ hm
          simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x1.env =
            ConLecheX86.Prove.Env.EnvCells x.S x1.env from rfl, hcells]
          rw [← h15']
          xent
        · lia
      ·
        rename_i hz
        have h0 : (x1.img.us.getD (h + 7) 0#32).toNat = 0 := by
          have := congrArg BitVec.toNat hz
          rw [hbp] at this
          simpa using this
        have hg := hs0 h0
        xcut (.peel ⟨x1, x.σ, φ2⟩ h na 0 av)
        · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal, hlimt, hargsT, haccT, hrep, hgeo1, hext1, hφ2, hpk1⟩,
            hHd, h12, hna, hrsi0, hav, Nat.zero_le _, hvlive, ?_⟩
          exact df_tie_of htie (by rw [df_go hfv hl, Nat.sub_zero, hg]; rfl)
        · show m ⊨ Mem W x R ra t x1 φ2 none s.regs.rsp.toBitVec
          refine Satisfies.mono ?_ hm
          simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x1.env =
            ConLecheX86.Prove.Env.EnvCells x.S x1.env from rfl, hcells]
          rw [← h15']
          xent
        · lia

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
