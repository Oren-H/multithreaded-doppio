import ConLecheX86.F2.Prove.Head.WmHeadBase
import ConLecheX86.F2.Prove.Head.WmHeadLams
import ConLecheX86.F2.Prove.F7.StkView

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE HFD resH resOH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind

namespace ConLecheX86.F2.Prove.Head.WmHead

section

variable [XHost] {W : KView}

/-- The single words with the word set. -/
def onW (hs : W.Stk) (x : KImg (KView.withEnv W)) : HmWords := { hs.sws x with headOn := 1 }

/-- **The call with the word set.** -/
def onY (hs : W.Stk) (y : KArgs (KView.withEnv W) HA) : KArgs (KView.withEnv W) HA := { y with σ := headOnS 1 y.σ, x := hs.setSws y.x (onW hs y.x) }

theorem onY_twice (hs : W.Stk) (y : KArgs (KView.withEnv W) HA) : headOnS 1 (onY hs y).σ = (onY hs y).σ := rfl

theorem onY_rep (hs : W.Stk) {y : KArgs (KView.withEnv W) HA} (h : KRep (KView.withEnv W) y.fe y.x y.σ) : KRep (KView.withEnv W) y.fe (onY hs y).x (onY hs y).σ := by
  have h1 := hs.krep_setSws (onW hs y.x) h
  have e : ({ y.σ with hm := { y.σ.hm with w := onW hs y.x } } : RState) = headOnS 1 y.σ := by
    unfold headOnS onW
    rw [hs.krep_sw h]
  rw [e] at h1
  exact h1

/-- A way out of the entry: a cut of the table of `onY y`. -/
def Way (K : EnvV → Nat → Bool → KnotH) (num : EnvV → Handle → Nat) (n : Nat) (hs : W.Stk) (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  ∃ i, st.pc = (cuts K num n (onY hs y) R ra t (t.regs.rsp.toBitVec - 136#64)).addr i ∧ (cuts K num n (onY hs y) R ra t (t.regs.rsp.toBitVec - 136#64)).pre i st.data ∧
    (cuts K num n (onY hs y) R ra t (t.regs.rsp.toBitVec - 136#64)).mem i st.data st.data.dmem

/-- The entry's cut: the words that stand in the frame before anything is written. -/
inductive SCut
  | start (w0 w8 w80 w88 : BitVec 64) (L16 L32 L48 : List (BitVec 32))

/-- The memory at the entry, the frame's places apart. -/
def SMem (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (w0 w8 w80 w88 : BitVec 64) (L16 L32 L48 : List (BitVec 32)) : SepProp :=
  KCells (KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 136#64).toNat - y.lo.toNat) ∗
    (((t.regs.rsp.toBitVec - 136#64) ↦₆₄ w0) ∗ ((t.regs.rsp.toBitVec - 128#64) ↦₆₄ w8) ∗ X86WP.Heap.pointsToWords32 (t.regs.rsp.toBitVec - 120#64) L16 ∗
      X86WP.Heap.pointsToWords32 (t.regs.rsp.toBitVec - 104#64) L32 ∗ X86WP.Heap.pointsToWords32 (t.regs.rsp.toBitVec - 88#64) L48 ∗ ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w80) ∗
      ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w88) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8) ∗
    ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8) ∗ R

def scuts (K : EnvV → Nat → Bool → KnotH) (num : EnvV → Handle → Nat) (n : Nat) (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts SCut where
  lab _ := "wm_head"
  pre
    | .start _ _ _ _ L16 L32 L48 => fun s => s.regs = t.regs ∧ s.df = false ∧ (wmHeadC W K num n).args y t.noMem ∧ (wmHeadC W K num n).acc y t.noMem ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ L16.length = 4 ∧ L32.length = 4 ∧ L48.length = 8
  mem
    | .start w0 w8 w80 w88 L16 L32 L48 => fun _ => SepProp.Satisfies (SMem y R ra t w0 w8 w80 w88 L16 L32 L48)
  meas _ := fun _ => 0

variable {K : EnvV → Nat → Bool → KnotH} {num : EnvV → Handle → Nat}
variable {n : Nat} {y : KArgs (KView.withEnv W) HA} {R : SepProp} {ra : Int64} {t : MachineData}

/-! ## The model -/

omit [XHost] in
/-- The answer of the first question is no lambda without a variable. -/
theorem form_none {fe : EnvV} {nm : Handle → Nat} {k : KnotH} {d nk : Nat} {P Q : Handle} {σ σ₁ : RState} (h1 : k.whnfCore false d P σ = .ok (Q, σ₁))
    (h : (∀ ty e, σ₁.store.viewE? Q ≠ some (.lam ty e)) ∨ ¬ (σ₁.store.lbr Q = 0 ∧ σ₁.store.hasFV Q = false)) : headFormHF2 fe nm k d P nk σ = .ok (0, σ₁) := by
  unfold headFormHF2
  rw [runBind h1]
  show (match σ₁.store.viewE? Q with
    | some (.lam _ _) => (if σ₁.store.lbr Q = 0 ∧ σ₁.store.hasFV Q = false then headOpenHF2 fe nm k d Q (min nk 4) Q [] [] else pure 0 : RM Handle)
    | _ => pure 0) σ₁ = _
  generalize σ₁.store.viewE? Q = o at h ⊢
  cases o with
  | none => rfl
  | some x =>
    cases x <;> first | rfl | skip
    rename_i ty e
    rcases h with h | h
    · exact absurd rfl (h _ _)
    · dsimp only; rw [ite_eq_right h]; rfl

omit [XHost] in
theorem form_open {fe : EnvV} {nm : Handle → Nat} {k : KnotH} {d nk : Nat} {P Q ty e : Handle} {σ σ₁ : RState} (h1 : k.whnfCore false d P σ = .ok (Q, σ₁))
    (hv : σ₁.store.viewE? Q = some (.lam ty e)) (h : σ₁.store.lbr Q = 0 ∧ σ₁.store.hasFV Q = false) :
    headFormHF2 fe nm k d P nk σ = headOpenHF2 fe nm k d Q (min nk 4) Q [] [] σ₁ := by
  unfold headFormHF2
  rw [runBind h1]
  show (match σ₁.store.viewE? Q with
    | some (.lam _ _) => (if σ₁.store.lbr Q = 0 ∧ σ₁.store.hasFV Q = false then headOpenHF2 fe nm k d Q (min nk 4) Q [] [] else pure 0 : RM Handle)
    | _ => pure 0) σ₁ = _
  rw [hv]
  dsimp only
  rw [ite_eq_left h]

set_option maxHeartbeats 4000000 in
theorem r_start {k : Nat} (hk : XInfixAt code k) (hs : W.Stk) (hKM : KnotMeets (KView.withEnv W) K n) (w0 w8 w80 w88 : BitVec 64) (L16 L32 L48 : List (BitVec 32)) :
    (scuts K num n y R ra t).Region (fun st => (wmHeadC W K num n).Outcome 0 y R ra t st ∨ Way K num n hs y R ra t st) (.start w0 w8 w80 w88 L16 L32 L48) := by
  xenter hk
  obtain ⟨hreg, hdf, ⟨a14, a15, ⟨hdi, hsi, hdx, hnk, hlP⟩, hrep, hrk, htp, hslack, hneed⟩, ⟨hacc, -, harea⟩, hal, hl16, hl32, hl48⟩ := hpre
  obtain ⟨regs, zm, fl, df, dm⟩ := s
  dsimp only at hreg hdf
  subst hreg hdf
  have hrep' := onY_rep hs hrep
  have hacc' : KAcc (KView.withEnv W) y.S y.B (onY hs y).x := hs.kacc_setSws _ hacc
  have hSw : WrOK t.regs.r14.toBitVec 4096 := by rw [a14]; exact hacc.1.1
  have hn : hNeed = 131072 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hneed' : y.lo.toNat + 131072 ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hb : (t.regs.rsp.toBitVec - 136#64).toNat + 136 = t.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hfr : WrOK (t.regs.rsp.toBitVec - 136#64) 144 := by
    refine harea.2.2.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [SMem, hs.kcells_sw, ConLecheX86.Hand.Kept.HmW.cells]
  rw [← a14]
  have hmin : (if (4#64).ult t.regs.rdx.toBitVec = true then 4#64 else t.regs.rdx.toBitVec) = BitVec.ofNat 64 (min y.a.nk 4) := by
    have hdx' : t.regs.rdx.toBitVec.toNat = y.a.nk := hdx
    apply BitVec.eq_of_toNat_eq
    have hu : (4#64).ult t.regs.rdx.toBitVec = decide (4 < y.a.nk) := by unfold BitVec.ult; rw [hdx']; rfl
    rw [hu]
    by_cases h4 : 4 < y.a.nk
    · rw [ite_eq_left (by simpa using h4), Nat.min_eq_right (Nat.le_of_lt h4)]
    · rw [ite_eq_right (by simpa using h4), Nat.min_eq_left (by lia), hdx', BitVec.toNat_ofNat]; lia
  have hsd : t.regs.rsi.toBitVec = BitVec.ofNat 64 y.a.d := by
    apply BitVec.eq_of_toNat_eq
    rw [show t.regs.rsi.toBitVec.toNat = y.a.d from hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hsi ▸ BitVec.isLt _)]
  obtain ⟨y', hy'⟩ : ∃ y', onY hs y = y' := ⟨_, rfl⟩
  have hS' : y'.S = y.S := hy' ▸ rfl
  have hB' : y'.B = y.B := hy' ▸ rfl
  have hEnt : Ent n y' t := by
    subst hy'
    exact ⟨a14, a15, hal, harea, hslack, hneed, hrk, htp, hacc', hnk, hsi ▸ BitVec.isLt _⟩
  have hP' : LiveE y'.σ.store y.a.P := by subst hy'; exact hlP
  xrun hk
  rw [hmin]
  refine wp_ent (P' := HMem y' R ra t (t.regs.rsp.toBitVec - 136#64) ⟨y'.σ, y'.x, y.φ, L16, L32, L48, 8#64, w80, BitVec.ofNat 64 (min y.a.nk 4)⟩) ?_ ?_
  · unfold HMem Loc Saved
    subst hy'
    rw [show KCells (KView.withEnv W) (onY hs y).S (onY hs y).B (onY hs y).x = (hs.kRestSw y.S y.B y.x ∗ ConLecheX86.Hand.Kept.HmW.cells y.S (onW hs y.x)) from hs.kcells_setSws _ _ _ _]
    simp only [ConLecheX86.Hand.Kept.HmW.cells]
    rw [show (onY hs y).a.d = y.a.d from rfl, ← hsd, show (onY hs y).S = y.S from rfl, ← a14]
    rw [show t.regs.rsp.toBitVec - 136#64 + 8#64 = t.regs.rsp.toBitVec - 128#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show t.regs.rsp.toBitVec - 136#64 + 16#64 = t.regs.rsp.toBitVec - 120#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 136#64 + 32#64 = t.regs.rsp.toBitVec - 104#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show t.regs.rsp.toBitVec - 136#64 + 48#64 = t.regs.rsp.toBitVec - 88#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 136#64 + 80#64 = t.regs.rsp.toBitVec - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show t.regs.rsp.toBitVec - 136#64 + 88#64 = t.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 136#64 + 96#64 = t.regs.rsp.toBitVec - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    dsimp only [onY, onW]
    xent
  rw [hmem_eq]
  xcallK hKM.whnfCore with ({ y' with φ := y.φ, a := (⟨y.a.P, false, y.a.d⟩ : HFD) } : KArgs (KView.withEnv W) HFD) (frame := F1)
  case hmem =>
    simp only [KAt, bKCells_eq]
    xent
  case h14 => exact hEnt.h14
  case h15 => exact hEnt.h15
  case hregs => exact ⟨by rw [show y.a.P = _ from hdi.symm]; rfl, rfl, hsi, hP'⟩
  case hrep => exact hy' ▸ hrep'
  case hn => exact hrk
  case htop => exact htp
  case hlo => exact hEnt.slack
  case hneed =>
    show y'.lo.toNat + 0 + 8 ≤ (t.regs.rsp.toBitVec - 136#64).toNat
    have := hEnt.need; lia
  case hacc => exact hEnt.acc
  case hxacc => trivial
  case harea =>
    show StackArea y'.lo (t.regs.rsp.toBitVec - 136#64 - 8#64)
    have h1 := hEnt.area.below (n := 144) (by have := hEnt.need; lia)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = t.regs.rsp.toBitVec - 136#64 - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rwa [e] at h1
  case hal => show (t.regs.rsp.toBitVec - 136#64).toNat % 16 = 0; lia
  case hdf => rfl
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (Or.inl (rmC.out_end_of (KView.withEnv W) hg' rfl rfl Kept.intro (bend_any hm' (by xent)))))
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpad1
  dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpad1
  obtain ⟨hr1, hl1⟩ := hres1
  replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
  have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
  refine wp_ent (P' := HMem y' R ra t (t.regs.rsp.toBitVec - 136#64) ⟨σ1, x1, φ1, L16, L32, L48, 8#64, w80, BitVec.ofNat 64 (min y.a.nk 4)⟩) ?_ ?_
  · rw [hmem_eq]
    simp only [KAt, bKCells_eq, Loc]
    xent
  obtain ⟨-, -, -, hv1l, -⟩ := blive_facts hrep1.1 hl1
  have hBw : RdOK y'.B (4 * x1.img.us.length) := (hEnt.acc.of_geom hgeo1).1.2.1
  have h15 : t.regs.r15.toBitVec = y'.B := hEnt.h15
  rw [← h15] at hBw
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hl1
  obtain ⟨r, hr⟩ : ∃ r, BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec) = r := ⟨_, rfl⟩
  have hrn : r.toNat = v1 := by rw [← hr]; exact ConLecheX86.Prove.F7.zx32 hr1 hv1
  have htg : (x1.img.us.getD r.toNat 0#32).toNat % 256 = tagOf (.e u) := by rw [hrn]; exact tag_word hrep1.1.arena hu
  have hqt := q_test hrep1.1 hu
  have hcore : ∀ s' : MachineData, s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 136#64 → s'.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 136#64 → s'.df = false → s'.regs.r14 = t.regs.r14 →
      s'.regs.r15 = t.regs.r15 → Core n y' t (t.regs.rsp.toBitVec - 136#64) ⟨σ1, x1, φ1, L16, L32, L48, 8#64, w80, BitVec.ofNat 64 (min y.a.nk 4)⟩ s' :=
    fun s' a b c d e => ⟨hEnt, a, b, rfl, c, d, e, hrep1, hgeo1, .of_ext hext1, Nat.le_trans hφ1 (hy' ▸ Nat.le_refl _), hpad1, hl16, hl32, hl48⟩
  have hrL : r.toNat < x1.img.us.length := by lia
  have hbase : ∀ R1 : Handle, LiveE σ1.store R1 → Binds y' (⟨σ1, x1, φ1, L16, L32, L48, 8#64, w80, BitVec.ofNat 64 (min y.a.nk 4)⟩ : HG W) R1 [] [] := fun R1 hR1 =>
    ⟨hR1, rfl, Nat.zero_le _, rfl, rfl, fun _ h => (nomatch h), fun _ h => (nomatch h), ⟨fun _ h => (nomatch h), NestAt.nil _ _⟩, fun _ => hext1.ctx⟩
  rw [hmem_eq, ← h15]
  xstep 2
  rw [hr]
  have hEx : ∀ {a : Int64} {q : MachineData} {A : DataMem → Prop} {T : MachineState → Prop} {n₀ : Nat}, (∀ m, A m → T ⟨{ q with dmem := m }, a⟩) →
      ExitS (fun a s' => Runs a s' ((scuts K num n y R ra t).Tgt T n₀)) a q A := fun h => exit_end h
  xrun hk stops ["wm_head__none", "wm_head__bind"]
  ·
    rename_i hne
    refine hEx fun m' hm' => Or.inr ⟨Cut.none ⟨σ1, x1, φ1, L16, L32, L48, 8#64, w80, BitVec.ofNat 64 (min y.a.nk 4)⟩, rfl, ⟨hy' ▸ hcore _ rfl rfl rfl rfl rfl, ?_, hy' ▸ hext1⟩, ?_⟩
    · subst hy'
      refine form_none hm1 (.inl fun ty e he => ?_)
      rw [hu] at he
      cases he
      have : BitVec.setWidth 8 (x1.img.us.getD r.toNat 0#32) = 6#8 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth]; exact htg
      rw [this] at hne; exact absurd hne (by decide)
    · subst hy'
      show SepProp.Satisfies (HMem (onY hs y) R ra t _ _) m'
      rw [hmem_eq, ← h15]
      exact hm'
  ·
    rename_i h6 hnt
    refine hEx fun m' hm' => Or.inr ⟨Cut.none ⟨σ1, x1, φ1, L16, L32, L48, 8#64, w80, BitVec.ofNat 64 (min y.a.nk 4)⟩, rfl, ⟨hy' ▸ hcore _ rfl rfl rfl rfl rfl, ?_, hy' ▸ hext1⟩, ?_⟩
    · subst hy'
      refine form_none hm1 (.inr fun hq => ?_)
      rw [hrn, hqt.mpr hq] at hnt; exact absurd hnt (by decide)
    · subst hy'
      show SepProp.Satisfies (HMem (onY hs y) R ra t _ _) m'
      rw [hmem_eq, ← h15]
      exact hm'
  ·
    rename_i h6 _ hz _
    have hlam : ∃ ty2 e2, σ1.store.viewE? v1 = some (.lam ty2 e2) := by
      have h6' : tagOf (.e u) = 6 := by
        have := congrArg BitVec.toNat h6
        rw [BitVec.toNat_setWidth] at this
        rw [← htg]; exact this
      rw [hu]
      cases u <;> simp only [tagOf] at h6' <;> first | exact ⟨_, _, rfl⟩ | exact absurd h6' (by decide)
    rw [hrn] at hz
    obtain ⟨ty2, e2, hlv⟩ := hlam
    refine hEx fun m' hm' => Or.inr ⟨Cut.bind ⟨σ1, x1, φ1, L16, L32, L48, 8#64, w80, BitVec.ofNat 64 (min y.a.nk 4)⟩ v1 v1 [] [], rfl,
      ⟨hy' ▸ hcore _ rfl rfl rfl rfl rfl, hy' ▸ hbase v1 hl1, ⟨ty2, e2, hlv⟩, ?_, hrn, hrn, rfl, rfl, by subst hy'; rfl, ?_⟩, ?_⟩
    · subst hy'; show 0 < min y.a.nk 4; lia
    · subst hy'; exact form_open hm1 hlv (hqt.mp hz)
    · subst hy'
      show SepProp.Satisfies (HMem (onY hs y) R ra t _ _) m'
      rw [hmem_eq, ← h15]
      exact hm'

end

end ConLecheX86.F2.Prove.Head.WmHead
