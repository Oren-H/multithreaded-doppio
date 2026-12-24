import ConLecheX86.F2.Prove.F7.WcNext
import ConLecheX86.F2.Prove.F7.InstSpine
import ConLecheX86.F2.Prove.Head.CoreC
import ConLecheX86.Prove.F7.WcR1Aux
import ConLecheX86.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.Head.ArmBase
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 coreAgainHF2 wmCoreHF2 wmCoreGF2 wmPt wmPm WmFns lbrM runBind Area)

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Head (Co1 wmCore1C wmCore1Q coreP nodeLbr)

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-! ## The table of all counts -/

/-- The memory at a cut with the count that is left, behind a constant (`xenter` looks for an application). -/
def memA (n : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat × Cut (KView.withEnv W)) : MachineData → DataMem → Prop :=
  (cuts W K (L.at j.1) n y R ra t).mem j.2

/-- The cuts with the count that is left. -/
def cutsA (n : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Nat × Cut (KView.withEnv W)) where
  lab j := (cuts W K (L.at j.1) n y R ra t).lab j.2
  pre j := (cuts W K (L.at j.1) n y R ra t).pre j.2
  mem := memA W K L n y R ra t
  meas j := (cuts W K (L.at j.1) n y R ra t).meas j.2

/-- **A region of the table at one count is a region of the table of all counts.** -/
theorem reg_all {n r : Nat} {y : KArgs (KView.withEnv W) HFD} {R : SepProp} {ra : Int64} {t : MachineData} {j : Cut (KView.withEnv W)}
    (h : Reg W K (L.at r) n y R ra t j) : (cutsA W K L n y R ra t).Region ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t) (r, j) := by
  intro s hp m hm
  refine Runs.mono (h s hp m hm) fun st hst => ?_
  rcases hst with hst | ⟨j', h1, h2, h3⟩
  · exact Or.inl hst
  · exact Or.inr ⟨(r, j'), h1, h2, h3⟩

/-! ## The model behind a counted step -/

variable {W K L}

omit [XHost] in
theorem cheap_nextL {fe : EnvV} {e : Bool} {k : KnotH} {d m r : Nat} {P : List Handle} {i : Handle} (h : r ≠ 1) :
    nextL (L.at r) fe e k d true m P i = whnfCoreLoopWF2 L.lim L.C fe e k d true m (r - 1) P i := by
  unfold nextL
  rw [ite_eq_left rfl, ite_eq_right (show ¬ (L.at r).r = 1 from h)]; rfl

omit [XHost] in
/-- The head machine has no answer: the loop, the count begun again. -/
theorem again_none {fe : EnvV} {e : Bool} {k : KnotH} {d m : Nat} {P : List Handle} {i : Handle} {σ : RState}
    (h : coreAgainHF2 L.lim L.C fe e k d i σ = .ok (none, σ)) :
    nextL (L.at 1) fe e k d true m P i σ = whnfCoreLoopWF2 L.lim L.C fe e k d true m 4 P i σ := by
  unfold nextL
  rw [ite_eq_left rfl, ite_eq_left (show (L.at 1).r = 1 from rfl)]
  exact runBind h

omit [XHost] in
theorem again_some {fe : EnvV} {e : Bool} {k : KnotH} {d m : Nat} {P : List Handle} {i a : Handle} {σ σ' : RState}
    (h : coreAgainHF2 L.lim L.C fe e k d i σ = .ok (some a, σ')) : nextL (L.at 1) fe e k d true m P i σ = .ok (a, σ') := by
  unfold nextL
  rw [ite_eq_left rfl, ite_eq_left (show (L.at 1).r = 1 from rfl)]
  exact runBind h

omit [XHost] in
/-- An open term is not the machine's. -/
theorem again_open {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {i : Handle} {σ : RState} (h : σ.store.lbr i ≠ 0) :
    coreAgainHF2 L.lim L.C fe e k d i σ = .ok (none, σ) := by
  unfold coreAgainHF2
  rw [runBind (show lbrM i σ = .ok (σ.store.lbr i, σ) from rfl), ite_eq_right h]; rfl

omit [XHost] in
theorem again_closed {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {i : Handle} {σ : RState} (h : σ.store.lbr i = 0) :
    coreAgainHF2 L.lim L.C fe e k d i σ = wmCoreHF2 L.lim (wmPt L.C fe e k d) i 0 [i] 1 σ := by
  unfold coreAgainHF2
  rw [runBind (show lbrM i σ = .ok (σ.store.lbr i, σ) from rfl), ite_eq_left h]

omit [XHost] in
/-- No room for a run's area: no answer. -/
theorem core_noroom {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {i : Handle} {σ : RState} (h : σ.store.lbr i = 0) (hen : (L.C fe e k).enter σ = .ok (false, σ)) :
    wmCoreHF2 L.lim (wmPt L.C fe e k d) i 0 [i] 1 σ = .ok (none, σ) := by
  show wmCoreGF2 L.lim (wmPt L.C fe e k d) Area.zero i 0 [i] 1 σ = _
  unfold wmCoreGF2
  rw [ite_eq_right (by simp), runBind (show lbrM i σ = .ok (σ.store.lbr i, σ) from rfl), ite_eq_right (by rw [h]; decide),
    runBind (show (wmPt L.C fe e k d).C.enter σ = _ from hen)]; rfl

/-! ## The words -/

omit [XHost] in
theorem cnt_cell {r : Nat} (h : 1 ≤ r ∧ r ≤ 4) (b : BitVec 64) : CntC r true b = ((b + 80#64) ↦₆₄ BitVec.ofNat 64 (4 - r)) := by
  rw [cnt_cheap, pure_sepConj_of_true h]

omit [XHost] in
theorem region_half (S : BitVec 64) : memRegion (S + 3712#64) 8 = memRegion (S + 3712#64) 4 ∗ memRegion (S + 3716#64) 4 := by
  have h := memRegion_split (S + 3712#64) 4 4 (by decide)
  rw [BitVec.add_assoc] at h; exact h

omit [XHost] in
/-- The test of the room, not taken: there is room. -/
theorem again_room {lim top : BitVec 64} (h : lim.ult (top + 24880#64) = false) (h1 : top.toNat ≤ lim.toNat) (h2 : lim.toNat + 65536 ≤ 2 ^ 64) :
    top.toNat + 24880 ≤ lim.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega

omit [XHost] in
theorem again_full {lim top : BitVec 64} (h : lim.ult (top + 24880#64) = true) (h1 : top.toNat ≤ lim.toNat) (h2 : lim.toNat + 65536 ≤ 2 ^ 64) :
    lim.toNat < top.toNat + 24880 := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega

omit [XHost] in
theorem pure_sat {φ : Prop} {F : SepProp} {m : DataMem} (h : m ⊨ ⌜φ⌝ ∗ F) : φ := by
  obtain ⟨hh, h1, -⟩ := h
  rw [pure_sepConj] at h1
  exact h1.1

/-- A `wpS` goal may use what its memory says. -/
theorem wpS_mem {p Q E s M} (h : ∀ m, M m → wpS p Q E s M) : wpS p Q E s M := fun m hm => h m hm m hm

variable (W K L)

/-! ## The key's tail in the cheap mode -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem r_contk_cheap {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (q : Nat) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur r : Handle) (hd : y.a.d < 2 ^ 64) (hf : y.a.f = true) :
    (cutsA W K L n y R ra t).Region ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t) (q, .contk σ x φ mf P cur r) := by
  obtain ⟨hs, hroom, hcore⟩ := H.again
  xenter hk
  obtain ⟨f, hC, hbx, hax, hcur, hr, hφm⟩ := hpre
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ := id hC
  obtain rfl := hcheap hf
  refine wpS_exists (fun l => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hfbn := fb_toNat (t := t) (by omega)
  have hspf : s.regs.rbp = s.regs.rsp := UInt64.toBitVec_inj.mp (by rw [hsp, hbp, pk_nil])
  have hslk : cStackSlack = 331776 := rfl
  have hfb : fb t = s.regs.rsp.toBitVec := by rw [hsp, pk_nil]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 := by rw [← hfb]; exact ConLecheX86.Prove.F7.WhnfCore.R1Aux.rsp_of_fb t
  have hbn : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by rw [← hfb]; omega
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hacc.1.2.1
  have hFr : WrOK s.regs.rsp.toBitVec 128 := hfb ▸ wr_in harea (by omega) (by omega)
  obtain ⟨-, hr3, hrlen, -, hr32⟩ := Whnf.live_facts hrep.1 hr
  obtain ⟨vr, hvr⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨hl1, hl2⟩ := nodeLbr hrep.1 hvr
  obtain ⟨hstop, -, -, -, hslim⟩ := hs.acc hacc.2.2.2.2
  have hstop : (hs.stk x).top.toNat ≤ (hs.stk x).lim.toNat := hstop
  have hslim : (hs.stk x).lim.toNat + 65536 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left (by decide) _) hslim
  refine wpS_mem fun mm hmm => ?_
  have hq : 1 ≤ q ∧ q ≤ 4 := by
    have h1 := hmm
    simp only [Fr, hf, cnt_cheap] at h1
    refine pure_sat (φ := 1 ≤ q ∧ q ≤ 4) (F := ?F) (SepProp.Satisfies.mono ?h h1)
    case h => show _ ⊢ ⌜1 ≤ (L.at q).r ∧ (L.at q).r ≤ 4⌝ ∗ _; xent
  clear hmm
  show wpS _ _ _ _ (SepProp.Satisfies (Fr q ra t y.a.d y.a.f l [] ∗ (KCells (KView.withEnv W) y.S y.B x ∗
    KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t []).toNat - y.lo.toNat)) ∗ R))
  rw [hs.kcells_word, region_half]
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst { s with regs := { s.regs with rbp := s.regs.rsp } } (by rw [← hspf]) ?_
  simp only [Fr, hf, cnt_cell hq, pk_nil, PendAt, ConLecheX86.Prove.F7.WhnfCore.R1Aux.saved_rel, KView.Stk.kScr, KView.Stk.kRestW, StoreCells2, XStk.cells, KnotWords, LimitCell,
    LocCells, hS, hB, hfb]
  have hloop : ∀ (r' : Nat) (s' : MachineData), NL W K (L.at q) f y mf (pushKey (!y.a.f) cur []) r σ = ML W K (L.at r') f y mf [] r σ →
      s'.regs.rsp = s.regs.rsp → s'.regs.rbp = s.regs.rsp → s'.regs.r12 = s.regs.r12 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false →
      s'.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) → (cutsA W K L n y R ra t).pre (r', .loop σ x φ mf [] r) s' := by
    intro r' s' e0 e1 e2 e3 e4 e5 e6 e7
    exact ⟨f, Com.next W K hC (by rw [e1, hsp]) (by rw [e2, hspf]) (by rw [e3]; exact h12) e4 e5 e6 Kept.intro hal hlim hsppk hP120 (Nat.le_refl _) e0 hrep (KGeom.refl _)
      (Store.Ext.refl _) (fun _ _ _ => rfl) (fun _ h => absurd h (List.not_mem_nil)) (fun _ => rfl), by rw [e7]; exact Whnf.zext32 hax hr32, hr, hφm⟩
  have hmeas : φ * 2 ^ 66 + 0 < φ * 2 ^ 66 + (2 ^ 64 + 3) := by omega
  have hrn : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = r := Whnf.zext32 hax hr32
  xstep 3
  rotate_left
  · xrun hk stops ["whnf_core__loop", "wm_core", "whnf_core__push_cont"]
  intro m0 hm0
  xgoto hk hm0
  xstep 5
  rotate_left
  xstep 1
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hBw (fun hU => ?_)
  obtain ⟨rdr, acr⟩ := hU.high (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)) (by rw [hrn]; omega)
  xstep 8
  rotate_left 2
  have hFrd := RdOK.of_wr hFr
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rsp.toBitVec + 88#64) (w := .W64) (X86WP.Heap.MemRd.of_pts64 (by xent)) (fun r88 => ?_)
  have a88 : RdOK (s.regs.rsp.toBitVec + 88#64) 8 := hFrd.sub 88 8 (by decide)
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rsp.toBitVec + 96#64) (w := .W64) (X86WP.Heap.MemRd.of_pts64 (by xent)) (fun r96 => ?_)
  have a96 : RdOK (s.regs.rsp.toBitVec + 96#64) 8 := hFrd.sub 96 8 (by decide)
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rsp.toBitVec + 104#64) (w := .W64) (X86WP.Heap.MemRd.of_pts64 (by xent)) (fun r104 => ?_)
  have a104 : RdOK (s.regs.rsp.toBitVec + 104#64) 8 := hFrd.sub 104 8 (by decide)
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rsp.toBitVec + 112#64) (w := .W64) (X86WP.Heap.MemRd.of_pts64 (by xent)) (fun r112 => ?_)
  have a112 : RdOK (s.regs.rsp.toBitVec + 112#64) 8 := hFrd.sub 112 8 (by decide)
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rsp.toBitVec) (w := .W64) (X86WP.Heap.MemRd.of_pts64 (by xent)) (fun r0 => ?_)
  have a0 : RdOK s.regs.rsp.toBitVec 8 := hFrd.within (by rw [BitVec.sub_self]; decide)
  xrun hk stops ["whnf_core__loop", "wm_core", "whnf_core__push_cont"]
  rotate_right 3
  ·
    rename_i hne
    have hq1 : q ≠ 1 := by rintro rfl; exact absurd hne (by decide)
    refine exit_cut (C := cutsA W K L n y R ra t) (q - 1, .loop σ x φ mf [] r) rfl fun m hm => ⟨hloop (q - 1) _ ?_ rfl rfl rfl rfl rfl (by first | rfl | exact hdf) rfl, ⟨l, ?_⟩, hmeas⟩
    · show nextL (L.at q) y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf (pushKey (!y.a.f) cur []) r σ = whnfCoreLoopWF2 L.lim L.C y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf (q - 1) [] r σ
      rw [hf, cheap_nextL hq1]; rfl
    · rw [hs.kcells_word, region_half]
      simp only [Fr, hf, cnt_cell (r := (L.at (q - 1)).r) (show 1 ≤ q - 1 ∧ q - 1 ≤ 4 by omega), pk_nil, PendAt, ConLecheX86.Prove.F7.WhnfCore.R1Aux.saved_rel, KView.Stk.kScr, KView.Stk.kRestW,
        StoreCells2, XStk.cells, KnotWords, LimitCell, LocCells, hS, hB, hfb]
      rw [show BitVec.ofNat 64 (4 - (L.at (q - 1)).r) = BitVec.ofNat 64 (4 - q) + 1#64 by
        apply BitVec.eq_of_toNat_eq
        show (BitVec.ofNat 64 (4 - (q - 1))).toNat = _
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
      xsep hm
  ·
    rename_i heq hop
    have hq1 : q = 1 := by
      have h1 := congrArg BitVec.toNat (by simpa using heq : BitVec.ofNat 64 (4 - q) + 1#64 = 4#64)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    subst hq1
    have hlb : σ.store.lbr r ≠ 0 := by
      intro h0
      rw [hrn] at hop
      have h2 : BitVec.setWidth 16 (x.img.us.getD r 0#32 >>> 16) = 0#16 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hl1, h0]; rfl
      rw [h2] at hop; exact absurd hop (by decide)
    refine exit_cut (C := cutsA W K L n y R ra t) (4, .loop σ x φ mf [] r) rfl fun m hm => ⟨hloop 4 _ ?_ rfl rfl rfl rfl rfl (by first | rfl | exact hdf) rfl, ⟨l, ?_⟩, hmeas⟩
    · show nextL (L.at 1) y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf (pushKey (!y.a.f) cur []) r σ = whnfCoreLoopWF2 L.lim L.C y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf 4 [] r σ
      rw [hf]; exact again_none (again_open hlb)
    · rw [hs.kcells_word, region_half]
      simp only [Fr, hf, cnt_cell (r := (L.at 4).r) (show 1 ≤ 4 ∧ 4 ≤ 4 by decide), pk_nil, PendAt, ConLecheX86.Prove.F7.WhnfCore.R1Aux.saved_rel, KView.Stk.kScr, KView.Stk.kRestW,
        StoreCells2, XStk.cells, KnotWords, LimitCell, LocCells, hS, hB, hfb]
      rw [show BitVec.ofNat 64 (4 - (L.at 4).r) = 0#64 from rfl]
      xsep hm
  ·
    rename_i heq hop hfull
    have hq1 : q = 1 := by
      have h1 := congrArg BitVec.toNat (by simpa using heq : BitVec.ofNat 64 (4 - q) + 1#64 = 4#64)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    subst hq1
    have hno := hroom (e := y.e) (k := K y.fe f y.e) hrep (again_full hfull hstop hslim) hstop
    refine exit_cut (C := cutsA W K L n y R ra t) (4, .loop σ x φ mf [] r) rfl fun m hm => ⟨hloop 4 _ ?_ rfl rfl rfl rfl rfl (by first | rfl | exact hdf) rfl, ⟨l, ?_⟩, hmeas⟩
    · show nextL (L.at 1) y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf (pushKey (!y.a.f) cur []) r σ = whnfCoreLoopWF2 L.lim L.C y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf 4 [] r σ
      rw [hf]
      by_cases h0 : σ.store.lbr r = 0
      · exact again_none ((again_closed h0).trans (core_noroom h0 hno))
      · exact again_none (again_open h0)
    · rw [hs.kcells_word, region_half]
      simp only [Fr, hf, cnt_cell (r := (L.at 4).r) (show 1 ≤ 4 ∧ 4 ≤ 4 by decide), pk_nil, PendAt, ConLecheX86.Prove.F7.WhnfCore.R1Aux.saved_rel, KView.Stk.kScr, KView.Stk.kRestW,
        StoreCells2, XStk.cells, KnotWords, LimitCell, LocCells, hS, hB, hfb]
      rw [show BitVec.ofNat 64 (4 - (L.at 4).r) = 0#64 from rfl]
      xsep hm
  ·
    rename_i heq hop hfull af
    have hq1 : q = 1 := by
      have h1 := congrArg BitVec.toNat (by simpa using heq : BitVec.ofNat 64 (4 - q) + 1#64 = 4#64)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    subst hq1
    have hrm := again_room hfull hstop hslim
    have hlb : σ.store.lbr r = 0 := by
      rw [hrn] at hop
      have h2 := congrArg BitVec.toNat (by simpa using hop : BitVec.setWidth 16 (x.img.us.getD r 0#32 >>> 16) = 0#16)
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hl1, Nat.mod_eq_of_lt hl2] at h2
      exact h2
    subst hn
    have h120 : (s.regs.rsp.toBitVec + 120#64).toNat = s.regs.rsp.toBitVec.toNat + 120 := by rw [← ht, hbn]
    refine ConLecheX86.F2.Prove.F7.IotaB.ISpine.exitS_tail (hcore f hbelow) (x := ⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨r, y.a.d, 2 ^ 64 - 1⟩⟩) (R := R) (ra := ra) (by decide) ?_ ?_ (by first | rfl | exact hdf)
      ⟨⟨hS.symm, hB.symm, ⟨hrn, rfl, rfl, rfl, ?_, rfl, rfl⟩, hrep, (by show φ ≤ f; omega), (by show φ ≤ fuelTop; omega), hslack, ?_⟩, hr, hlb⟩ ⟨hacc, trivial, ?_⟩ ?_ ?_
    ·
      simp only [wmCore1C, wmCore1Q, ConLecheX86.F2.Prove.Head.rmCQ, KView.Stk.kScr, KView.Stk.kRestW, StoreCells2, XStk.cells, KnotWords, LimitCell, hS, hB, BitVec.sub_zero, memRegion_zero, emp_sepConj]
      rw [ConLecheX86.Prove.F7.WhnfCore.R1Aux.area_frame (by omega) (by omega)]
      rw [show BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hax, BitVec.toNat_ofNat]]
      xent
    · show (s.regs.rsp.toBitVec + 120#64).toNat % 16 = 8
      rw [← ht]; exact hal8
    · show (BitVec.ofNat 64 y.a.d).toNat = y.a.d
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd
    · show y.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec + 120#64).toNat
      omega
    · show StackArea y.lo (s.regs.rsp.toBitVec + 120#64)
      rw [← ht]; exact harea
    · show StackOK 0 _
      have h1 := harea.guard (slack := 0) (by omega)
      rw [ht] at h1; exact h1
    · intro m1 st _ ho
      refine Or.inl ?_
      rcases ho with ⟨hpc, ⟨h1, h2, h3, hm⟩, hkp, hrs⟩ | ⟨⟨hg, h14', h15', hdf', hkp⟩, hm⟩
      ·
        refine Or.inl ⟨hpc, ⟨?_, h2, ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1.trans h14, h3.2.2.2.2.2.trans h15⟩, ?_⟩, Kept.intro, trivial⟩
        · rw [h1]; show s.regs.rsp.toBitVec + 120#64 + 8#64 = t.regs.rsp.toBitVec + 8#64
          rw [ht]
        · have hm' := hm
          simp only [MachineData.noMem] at hm'
          rw [show ({ t with dmem := t.dmem } : MachineData).regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from ht]
          refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono ?_ h) h) hm'
          simp only [wmCore1C, wmCore1Q, ConLecheX86.F2.Prove.Head.rmCQ, whnfCoreC, rmC, sepExists_sepConj_left]
          refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' => Entails.sepExists_elim fun φ' => ?_
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_elim fun ⟨⟨g1, g2, g3, g4, g5, g6, g7⟩, _, g8⟩ => ?_)
          obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp (g8 hrm)
          have g1' : coreAgainHF2 L.lim L.C y.fe y.e (K y.fe f y.e) y.a.d r σ = .ok (some a, σ') := (again_closed hlb).trans g1
          have hrun : (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = .ok (a, σ') := by
            rw [hmod]
            show nextL (L.at 1) y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf (pushKey (!y.a.f) cur []) r σ = _
            rw [hf]; exact again_some g1'
          refine Entails.sepExists_right a (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' ?_)))
          refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
          refine Entails.pure_right ⟨hrun, g2, g3, hgeo.trans g4, hext.trans g5, by omega, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext g5 hpk0 g7⟩ ?_
          rw [ht]
          exact Entails.of_eq (by ac_rfl)
      ·
        exact Or.inr ⟨⟨hg, h14'.trans h14, h15'.trans h15, hdf', Kept.intro⟩, hm⟩

end ConLecheX86.F2.Prove.F7.WhnfCore
