import ConLecheX86.F2.Prove.F7.DefeqBody
import ConLecheX86.F2.Prove.F7.QuickDefeq
import ConLecheX86.F2.Prove.F7.V13.ArmNe
import ConLecheX86.F2.Prove.F7.V13.CtorTarget
import ConLecheX86.F2.Prove.F7.ByteLit.TailAt
import ConLecheX86.Prove.Walk.AbsModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.V13.BodyM
open_if_ns ConLecheX86.Prove
open ConLecheX86.F2.Prove.F7.DefeqBody (t1T t2T hitA hitB secT body_t1 body_sec t1_none t1_some t2_none t2_some sec_t2 sec_lazy hitA_true hitA_false hitA_none hitB_true hitB_false hitB_none fv_true2 fv_false2 tower_ne tower_eq on_none on_some ob_none eq32 ne32 sub40_add add40_lits MidPre MidMem mid_ret)

section Model
variable {e : Bool} {k : KnotH} {fe : EnvV} {PI : Nat → H → H → RM Bool} {LDS : Nat → H → H → RM DeltaStepH} {LR : Nat → H → H → RM LazyResH}
  {d : Nat} {a b : Handle}

/-- The lazy procedure on one handle twice: `true`, nothing changed. -/
theorem lazy_refl (σ : RState) : M3c.defeqLazyLHF2 e k fe PI LDS LR d a a σ = .ok (true, σ) := by
  unfold M3c.defeqLazyLHF2
  rw [RM.bind_ok (ConLecheX86.F2.Prove.F7.QuickDefeq.qd_same k d a σ)]
  rfl

/-- In the plain tower a free variable in either side leaves the lazy procedure alone. -/
theorem body_lazy {σ : RState} (hab : a ≠ b) (he : e = false) (hf : σ.store.hasFV a = true ∨ σ.store.hasFV b = true) :
    M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe PI LDS LR) d a b σ = M3c.defeqLazyLHF2 e k fe PI LDS LR d a b σ := by
  by_cases ha : σ.store.hasFV a = true
  · rw [body_sec hab he ha]
    by_cases hb : σ.store.hasFV b = true
    · rw [sec_lazy he hb]
    · have hb' : σ.store.hasFV b = false := by simpa using hb
      rw [sec_t2 (by rw [hb', he]; rfl), t2_none (ConLecheX86.F2.Prove.F7.DefeqCtor.ct_fv ha)]
  · have ha' : σ.store.hasFV a = false := by simpa using ha
    have hb : σ.store.hasFV b = true := hf.resolve_left ha
    rw [body_t1 hab (by rw [ha', he]; rfl), t1_none (ConLecheX86.F2.Prove.F7.DefeqCtor.ct_fv hb), sec_lazy he hb]

end Model

/-- The stack pointer behind the frame of 40 bytes and the return cell. -/
theorem sub40_ret (r : BitVec 64) : r + 8#64 = r - 40#64 + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- What the entry's tests leave for the copy of the shortcut that runs: the eager tower, or the plain tower and no free
variable in either side. -/
def Gate (E e : Bool) (σ : RState) (a b : Handle) : Prop :=
  match E with
  | true => e = true
  | false => e = false ∧ σ.store.hasFV a = false ∧ σ.store.hasFV b = false
theorem gate_ext {e : Bool} {σ σ' : RState} {a b : Handle} (hx : σ.store.Ext σ'.store) (ha : LiveE σ.store a)
    (hb : LiveE σ.store b) (h : Gate false e σ a b) : Gate false e σ' a b := by
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hb
  exact ⟨h.1, (ConLecheX86.Prove.Walk.hasFV_ext hx hva).trans h.2.1, (ConLecheX86.Prove.Walk.hasFV_ext hx hvb).trans h.2.2⟩

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
  (PI : KnotH → EnvV → Nat → H → H → RM Bool) (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

/-- The cuts: the entry, and in each of the two copies the head, the second shortcut and the call of `defeq_lazy`. -/
inductive Cut (V : KView) where
  | entry
  | full (E : Bool)
  | second (E : Bool) (x' : KImg V) (σ' : RState) (φ' : Nat)
  | lazy (E : Bool) (x' : KImg V) (σ' : RState) (φ' : Nat) (a' b' : Handle)

/-- What holds at the entry and at the head of a copy, before its frame. -/
def EntPre (n : Nat) (x : KArgs V HHD) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    (armNeC V K (fun e k fe => M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe))) n).args x s ∧
    (armNeC V K (fun e k fe => M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe))) n).acc x s

/-- The memory there. -/
def EntMem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (c : BitVec 64) : SepProp :=
  (c ↦₆₄ ra.toBitVec) ∗
    ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
      ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (c.toNat - x.lo.toNat)) ∗ R)

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "defeq_body"
    | .full false => "defeq_body__full"
    | .full true => "defeq_body__e_full"
    | .second false .. => "defeq_body__second"
    | .second true .. => "defeq_body__e_second"
    | .lazy false .. => "defeq_body__lazy"
    | .lazy true .. => "defeq_body__e_lazy"
  pre
    | .entry => fun s => EntPre V K PI LDS LR n x t s
    | .full E => fun s => EntPre V K PI LDS LR n x t s ∧ Gate E x.e x.σ x.a.a x.a.b
    | .second E x' σ' φ' => fun s => MidPre V K PI LDS LR n x t x' σ' φ' x.a.a x.a.b
        (t2T x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b) s ∧
        Gate E x.e σ' x.a.a x.a.b ∧ x.a.a ≠ x.a.b
    | .lazy _ x' σ' φ' a' b' => fun s => MidPre V K PI LDS LR n x t x' σ' φ' a' b'
        (M3c.defeqLazyLHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d a' b') s ∧
        a' ≠ b'
  mem
    | .entry => fun s => SepProp.Satisfies (EntMem V x R ra s.regs.rsp.toBitVec)
    | .full _ => fun s => SepProp.Satisfies (EntMem V x R ra s.regs.rsp.toBitVec)
    | .second _ x' _ φ' => fun s => SepProp.Satisfies (MidMem V x R ra t x' φ' s.regs.rsp.toBitVec)
    | .lazy _ x' _ φ' _ _ => fun s => SepProp.Satisfies (MidMem V x R ra t x' φ' s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 3
    | .full _ => fun _ => 2
    | .second .. => fun _ => 1
    | .lazy .. => fun _ => 0

theorem mid_tail {n : Nat}
    (hlz : (armNeC V K (fun e k fe => M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe)) n).Meets 0 (Kraken.Labels.label! "defeq_lazy"))
    {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s st : MachineData} {x' : KImg V} {σ' : RState} {φ' : Nat} {a' b' : Handle}
    (hpre : MidPre V K PI LDS LR n x t x' σ' φ' a' b'
      (M3c.defeqLazyLHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d a' b') s)
    (hne : a' ≠ b') (harea : StackArea x.lo t.regs.rsp.toBitVec) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdi : st.regs.rdi.toBitVec.toNat = a') (hsi : st.regs.rsi.toBitVec.toNat = b') (hdx : st.regs.rdx.toBitVec.toNat = x.a.d)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hdf : st.df = false) (hkept : Kept t st)
    {M : DataMem → Prop} (hM : ∀ mm, M mm → mm ⊨ MidMem V x R ra t x' φ' s.regs.rsp.toBitVec) {T : MachineState → Prop}
    (hT : ∀ st, (armC V K (fun e k fe => M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe))) n).Outcome 0 x R ra t st → T st) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "defeq_lazy") st M := by
  obtain ⟨hc, hs14, hs15, -, -, h14, h15, -, -, -, hrep, hG, hX, hΦ, hX_pk, hφn, hφt, hla, hlb, hrun, hlim, hcn, hslk, -, hacc, -, -, -⟩ := hpre
  have ht : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec := hrsp.trans hc
  have hrt : st.regs.rsp = t.regs.rsp := by rw [← UInt64.ofBitVec_toBitVec st.regs.rsp, ht, UInt64.ofBitVec_toBitVec]
  refine ConLecheX86.F2.Prove.F7.tail_exit_at V hlz x x' σ' φ' (⟨a', b', x.a.d⟩ : HHD) id hG hX hΦ hX_pk hT ?_ hrt hsaved hkept hdf (by rw [ht]; exact hal) ?_ ?_
    (fun v σ2 h => hrun.trans h) rfl rfl (fun _ _ _ h => h)
  · intro mm hmm
    have hm := hM mm hmm
    have h40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; lia
    rw [ht, ← hc, ProofIrrel.frame5 (by rw [hc]; exact h40)]
    obtain ⟨e8, e16, e24, e32, e40⟩ := add40_lits s.regs.rsp.toBitVec
    rw [e8, e16, e24, e32, e40]
    simp only [MidMem] at hm
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
    simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xsep hm'
  · refine ⟨?_, ?_, ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hne⟩, hrep, Nat.le_trans hΦ hφn, Nat.le_trans hΦ hφt, hlim, ?_⟩
    · show st.regs.r14.toBitVec = x.S; rw [hsaved.2.2.2.2.1, ← hs14]; exact h14
    · show st.regs.r15.toBitVec = x.B; rw [hsaved.2.2.2.2.2, ← hs15]; exact h15
    · show x.lo.toNat + 0 ≤ st.regs.rsp.toBitVec.toNat; rw [ht]; lia
  · refine ⟨hacc.of_geom hG, trivial, ?_⟩
    show StackArea x.lo st.regs.rsp.toBitVec; rw [ht]; exact harea

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_body`**: the three tests before the guard and the frame. In the plain tower a free variable in either
side jumps to `defeq_lazy` at the body's own entry state, and `defeq_lazy`'s contract gives the body's outcome (`body_lazy`). -/
theorem r_entry {k : Nat} (hk : XInfixAt DefeqBody.code k) (n : Nat)
    (hlz : (armNeC V K (fun e k fe => M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_lazy"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K PI LDS LR n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqBodyLH e k fe (M3c.defeqLazyLHF2 e k fe (PI k fe) (LDS e k fe) (LR e k fe))) n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0⟩ := hpre
  have hargs0 := hargs
  have hacc1 := hacc0
  obtain ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hab⟩, hrep, hφn, hφt, hlim, hneed⟩ := hargs
  obtain ⟨hacc, -, harea⟩ := hacc0
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB
  obtain ⟨nva, hnva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨nvb, hnvb⟩ := Option.isSome_iff_exists.mp hlb
  have hwa := viewE_span hrep.1 hnva
  have hwb := viewE_span hrep.1 hnvb
  simp only [handle_eq] at hwa hwb
  simp only [EntMem, KCells, StoreCells2]
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i htw
    xcut (.full true)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hargs0, hacc1⟩, tower_ne htw⟩
    · simp only [EntMem, KCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  ·
    rename_i htw _ hta
    have he := tower_eq htw
    rw [hdi] at hta
    have hfa := fv_true2 hrep.1.arena hnva hta
    refine ConLecheX86.F2.Prove.F7.Infer.Darg.tail_exit V hlz x x.a (fun st h => Or.inl h) ?_ hsp hsaved hkept
      hdf hal hargs0 hacc1 (body_lazy hab he (Or.inl hfa)).symm rfl rfl rfl
    intro mm hmm
    simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14, ← h15]
    xsep hmm
  ·
    rename_i htw _ hta _ htb
    have he := tower_eq htw
    rw [hsi] at htb
    have hfb := fv_true2 hrep.1.arena hnvb htb
    refine ConLecheX86.F2.Prove.F7.Infer.Darg.tail_exit V hlz x x.a (fun st h => Or.inl h) ?_ hsp hsaved hkept
      hdf hal hargs0 hacc1 (body_lazy hab he (Or.inr hfb)).symm rfl rfl rfl
    intro mm hmm
    simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14, ← h15]
    xsep hmm
  ·
    rename_i htw _ hta _ htb
    have he := tower_eq htw
    rw [hdi] at hta
    rw [hsi] at htb
    xcut (.full false)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, hargs0, hacc1⟩, he, fv_false2 hrep.1.arena hnva hta,
        fv_false2 hrep.1.arena hnvb htb⟩
    · simp only [EntMem, KCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm

end ConLecheX86.F2.Prove.F7.V13.BodyM
