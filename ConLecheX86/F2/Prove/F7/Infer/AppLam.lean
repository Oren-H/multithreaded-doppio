import ConLecheX86.F2.Prove.F7.Infer.AppCuts
import ConLecheX86.F2.Prove.F7.Infer.AppBuf
import ConLecheX86.F2.Prove.F7.Infer.AppSl
import ConLecheX86.F2.Prove.F7.Infer.WantSig
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
import X86WP.Heap.Narrow

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-! ## The flag is only set on the wanted type -/

/-- Every answer of `m` with the flag set is `P`. -/
def FlagP (P : Handle) (m : RM (Handle × Bool)) : Prop := ∀ σ v σ', m σ = .ok (v, σ') → v.2 = true → v.1 = P

theorem FlagP.bind {α : Type} {P : Handle} {m : RM α} {f : α → RM (Handle × Bool)} (h : ∀ a, FlagP P (f a)) :
    FlagP P (m >>= f) := by
  intro σ v σ' hr hv
  cases hm : m σ with
  | error e => rw [RM.bind_err hm] at hr; cases hr
  | ok p =>
    obtain ⟨a, σ₁⟩ := p
    rw [RM.bind_ok hm] at hr
    exact h a σ₁ v σ' hr hv

theorem FlagP.pure0 {P v : Handle} : FlagP P (pure (v, false)) := by
  intro σ w σ' hr hw
  cases hr
  cases hw

theorem FlagP.pureP {P : Handle} {b : Bool} : FlagP P (pure (P, b)) := by
  intro σ w σ' hr _
  cases hr
  rfl

theorem FlagP.fail {P : Handle} {e : ConLeche.CheckError} : FlagP P (failE e) := by
  intro σ w σ' hr _
  cases hr

theorem flagP_close (P : Handle) (d n : Nat) (fvs : Array Handle) (stk : List Handle) (bt : Handle) :
    FlagP P (lamCloseWHF2 d n fvs stk bt) :=
  FlagP.bind fun _ => FlagP.bind fun _ => FlagP.pure0

theorem flagP_leaf (k : KnotH) (d : Nat) (P t : Handle) (n : Nat) (fvs : Array Handle) (stk : List Handle) :
    FlagP P (inferLamsLeafWHF2 k d P t n fvs stk) := by
  refine FlagP.bind fun _ => FlagP.bind fun bt => ?_
  unfold lamLeafTailWHF2
  split
  · exact flagP_close P d n fvs stk bt
  refine FlagP.bind fun b => ?_
  split
  · refine FlagP.bind fun o => ?_
    cases o with
    | none => exact flagP_close P d n fvs stk bt
    | some p =>
      refine FlagP.bind fun b => ?_
      split
      · exact FlagP.pureP
      refine FlagP.bind fun p' => ?_
      split
      · exact FlagP.pureP
      refine FlagP.bind fun b => ?_
      split
      · exact FlagP.pureP
      · exact flagP_close P d n fvs stk bt
  · exact flagP_close P d n fvs stk bt

theorem flagP_lams (k : KnotH) (d : Nat) (P : Handle) : ∀ (f : Nat) (t : Handle) (n : Nat) (fvs : Array Handle)
    (stk : List Handle), FlagP P (inferLamsWHF2 k d P f t n fvs stk)
  | 0, t, n, fvs, stk => flagP_leaf k d P t n fvs stk
  | f + 1, t, n, fvs, stk => by
    refine FlagP.bind (m := viewE t) fun v => ?_
    cases v
    case lam ty body =>
      refine FlagP.bind fun _ => FlagP.bind fun _ => FlagP.bind fun _ => FlagP.bind fun w => ?_
      cases w
      case sort u => exact FlagP.bind fun _ => flagP_lams k d P f _ _ _ _
      all_goals exact FlagP.fail
    all_goals exact flagP_leaf k d P t n fvs stk

/-- **An accepted answer is the wanted type.** -/
theorem inferLamW_flag {k : KnotH} {d : Nat} {P a T : Handle} {σ σ' : RState}
    (h : inferLamWHF2 k d P a σ = .ok ((T, true), σ')) : T = P := by
  refine (show FlagP P (inferLamWHF2 k d P a) from ?_) σ _ σ' h rfl
  refine FlagP.bind (m := viewE a) fun v => ?_
  cases v
  case lam ty body =>
    refine FlagP.bind fun _ => FlagP.bind fun _ => FlagP.bind fun w => ?_
    cases w
    case sort u => exact FlagP.bind fun _ => flagP_lams k d P _ _ _ _ _
    all_goals exact FlagP.fail
  all_goals exact FlagP.fail

/-! ## The word of an answer with a flag -/

/-- The wanted type in the upper half of `rsi`. -/
theorem lam_shl {r : BitVec 64} {P : Nat} (h : r.toNat = P) (hP : P < 2 ^ 32) : (r <<< 32).toNat = P * 2 ^ 32 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h]
  omega

/-- The lower half of the answer. -/
theorem lam_lo {r : BitVec 64} {v : Nat} {fl : Bool} (h : r.toNat = v + fl.toNat * 2 ^ 32) (_hv : v < 2 ^ 32) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]
  cases fl <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- The upper half is the flag. -/
theorem lam_hi {r : BitVec 64} {v : Nat} {fl : Bool} (h : r.toNat = v + fl.toNat * 2 ^ 32) (_hv : v < 2 ^ 32) :
    (r >>> 32).toNat = fl.toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h]
  cases fl <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Equal lower halves: the answer is the wanted type. -/
theorem lam_eq {r q : BitVec 64} {v P : Nat} {fl : Bool} (h : r.toNat = v + fl.toNat * 2 ^ 32) (hv : v < 2 ^ 32)
    (hq : q.toNat = P) (hP : P < 2 ^ 32) (he : BitVec.setWidth 32 r = BitVec.setWidth 32 q) : v = P := by
  have h1 := congrArg BitVec.toNat ((lam_lo h hv).symm.trans he)
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hq, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hP] at h1
  exact h1

/-- Different lower halves: it is another handle. -/
theorem lam_ne {r q : BitVec 64} {v P : Nat} {fl : Bool} (h : r.toNat = v + fl.toNat * 2 ^ 32) (hv : v < 2 ^ 32)
    (hq : q.toNat = P) (hP : P < 2 ^ 32) (he : (BitVec.setWidth 32 r == BitVec.setWidth 32 q) = false) : v ≠ P := by
  rintro rfl
  rw [beq_eq_false_iff_ne] at he
  apply he
  rw [lam_lo h hv]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hq]

/-- The upper half `0`: the flag is not set. -/
theorem lam_flag0 {r : BitVec 64} {v : Nat} {fl : Bool} (h : r.toNat = v + fl.toNat * 2 ^ 32) (hv : v < 2 ^ 32)
    (he : r >>> 32 = 0#64) : fl = false := by
  have h1 := lam_hi h hv
  rw [he] at h1
  cases fl
  · rfl
  · exact absurd h1 (by decide)

/-- The upper half not `0`: the flag is set. -/
theorem lam_flag1 {r : BitVec 64} {v : Nat} {fl : Bool} (h : r.toNat = v + fl.toNat * 2 ^ 32) (hv : v < 2 ^ 32)
    (he : (r >>> 32 == 0#64) = false) : fl = true := by
  have h1 := lam_hi h hv
  cases fl
  · rw [beq_eq_false_iff_ne] at he
    exact absurd (BitVec.eq_of_toNat_eq h1) he
  · rfl

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

set_option maxHeartbeats 8000000 in
/-- `infer_body__ni_lam`. -/
theorem r_nl {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hlamW : ∀ P, (lamWC W K P n).Meets 0 (Kraken.Labels.label! "infer_body"))
    (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hputE : ∀ fe h v s, putT fe false h v s = putUMF2 L fe false .infer h v s)
    {np : Nat} (hnp : np + 512 ≤ cStackSlack)
    (hput : (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT np).Meets 0
      (Kraken.Labels.label! "kr_type_put"))
    (hdarg : (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    {nr : Nat} (hnr : nr + 512 ≤ cStackSlack)
    (hrr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.nl g a Fr) := by
  xenter hk
  obtain ⟨⟨hR, hf, hM, hi', hφ1, he, hdi, hT, hp0, hkt⟩, hdx, ⟨dom, body, hv0⟩, lty, lb, hva⟩ := id hpre
  have hP := hpre.1
  obtain ⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hwi, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := id hR
  have heq := hT.1
  dsimp only [kargs] at heq
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlo8' : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlo8 : y.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hnr; omega
  have hlo9 : y.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hnp; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  refine sl_ent (loop_ofN W (q := s) heq he hlo8') ?_
  replace hmem := SepProp.Satisfies.mono (loop_ofN W (q := s) heq he hlo8') hmem
  simp only [LoopMem, KCells_eq, free24] at hmem ⊢
  obtain ⟨-, hty3, -, -, hty32⟩ := live_facts hok hlty
  have hwB : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK (s.regs.rbp.toBitVec - 48#64) 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  rw [← h15', ← h14']
  have hk64 : g.args.length < 2 ^ 64 := by omega
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have hty : s.regs.rbx.toBitVec.toNat < g.x.img.us.length := by omega
  have hty1 : s.regs.rbx.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have hpw := pi_word hok.arena hv0
  obtain ⟨hld, hlb⟩ := pi_live hok.wf hv0
  obtain ⟨-, hd3, -, -, hd32⟩ := live_facts hok hld
  have hb32 := (live_facts hok hlb).2.2.2.2
  have ha32 : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := h32 _ (getD_mem hi')
  have hla : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hwi hi'
  have h32p : ∀ a ∈ accOf g.args g.w s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => h32 a (accOf_mem ha)
  have hdomU : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = dom :=
    zx_unit hpw.1 hd32
  have hdlen : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat < g.x.img.us.length := by
    rw [hdomU]; omega
  obtain ⟨vd, hvd⟩ := Option.isSome_iff_exists.1 hld
  have hφ' : g.φ - 1 ≤ y.φ := by omega
  have hLR : ∀ (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat),
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x' σ' →
      KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x' → g.σ.store.Ext σ'.store → φ' ≤ y.φ →
      ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ'.store g.x.img x'.img →
      ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → Kept t q →
        q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 →
        q.regs.rbx = s.regs.rbx → LoopRegs W n y t ⟨g.args, g.nd, g.w, σ', x', φ'⟩ q := by
    intro σ' x' φ' hr' hg' hx' hφ' hp' q e1 e2 e3 e4 e5 e6 e7 e8 e9
    refine ⟨by rw [e1, e2]; exact hbp, by rw [e2]; exact hsp, e3, e4, by rw [e5]; exact h14, by rw [e6]; exact h15,
      by rw [e7]; exact h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hnd16, hnd,
      by rw [e2]; exact hlim, by rw [e8]; exact hwi, by rw [e8]; exact hik, by rw [e9]; exact hlty.ext hx',
      hlargs.ext hx', hr', hgeo.trans hg', hext.trans hx', hφ',
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hx' hext_pk hp', hacc.of_geom hg'⟩
  xrun hk
  case ht =>
    rename_i h7
    rw [hdomU] at h7
    have hne := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_ne7b hok hvd h7
    xcut (.nc g a Fr)
    case pre =>
      refine ⟨hP, hdx, dom, body, hv0, ?_⟩
      show caseH (!y.e) (keptTypeH y.e) dom (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ = .ok (false, g.σ)
      rw [he]
      exact caseH_not_pi hva hkt hvd hne
    case mem =>
      refine SepProp.Satisfies.mono (loopN_of W (q := s) heq he hlo8') ?_
      simp only [LoopMem, KCells_eq, free24]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega
  rename_i h7 _
  rw [hdomU] at h7
  obtain ⟨domA, domB, rfl⟩ := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_eq7b hok hvd h7
  have hcase : caseH (!y.e) (keptTypeH y.e) dom (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ = .ok (true, g.σ) := by
    rw [he]
    exact caseH_yes hva hkt hvd
  rw [arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom hwi hi' rfl,
    ← xcells_rr dom _ _ 0]
  xcallK hrr with (kargs W y g.x g.σ (g.φ - 1)
      (⟨dom, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64,
        (accOf g.args g.w s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32), 0⟩ : RangeA))
      (frame := F1)
  case hmem =>
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨zx_unit hpw.1 hd32, rfl, ?_, rfl, ?_, dec_of_live hok.wf hld,
      dec_of_live32 hok.wf hlargs.acc h32p⟩
    · show (s.regs.r13.toBitVec - BitVec.ofNat 64 g.w).toNat = _
      rw [sub_toNat hwi, List.length_map, accOf_length hwi (Nat.le_of_lt hi')]
    · show 4 * ((accOf g.args g.w _).map (BitVec.ofNat 32)).length ≤
        (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
      rw [List.length_map, accOf_length hwi (Nat.le_of_lt hi')]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ' hφt
  case htop => exact Nat.le_trans hφ' hφt
  case hlo => exact hslack
  case hneed => exact hlo8
  case hacc => exact hacc
  case hxacc =>
    show RdOK _ (4 * ((accOf g.args g.w _).map (BitVec.ofNat 32)).length)
    refine RdOK.within_wr hw2 ?_
    rw [List.length_map, accOf_length hwi (Nat.le_of_lt hi')]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 P σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    obtain ⟨hax1, hlP⟩ := hres1
    have hX1 : g.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ y.φ := Nat.le_trans hφ1' hφ'
    have hm1' : instListRevHF2 dom (pend W g s.regs.r13.toBitVec.toNat) 0 g.σ = .ok (P, σ1) := by
      rw [← range_model dom (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32p]; exact hm1
    have hla1 : LiveE σ1.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hla.ext hX1
    have hP32 : P < 2 ^ 32 := (live_facts hrep1.1 hlP).2.2.2.2
    have hax1' : s1.regs.rax.toBitVec.toNat = P := hax1
    xrun hk
    xcallK (hlamW P) with (kargs W y x1 σ1 φ1 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
      (frame := F2)
    case hmem =>
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      exact ⟨zx_unit rfl ha32, lam_shl hax1' hP32, h12, rfl, hla1, Or.inr hlP, lty, lb, hX1.viewE? hva⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφn
    case htop => exact Nat.le_trans hΦ1 hφt
    case hlo => exact hslack
    case hneed => exact hlo0
    case hacc => exact hacc.of_geom hgeo1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s2 r σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      obtain ⟨T, fl⟩ := r
      obtain ⟨hax2, hlT⟩ := hres2
      have hax2' : s2.regs.rax.toBitVec.toNat = T + fl.toNat * 2 ^ 32 := hax2
      have hm2' : inferLamWHF2 (K y.fe n y.e) y.a.d P (g.args.getD s.regs.r13.toBitVec.toNat 0) σ1 =
          .ok ((T, fl), σ2) := hm2
      have hX2 : σ1.store.Ext σ2.store := hext2
      have hX02 : g.σ.store.Ext σ2.store := hX1.trans hX2
      have hX02_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX2 hX1_pk hext2_pk
      have hG02 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x2 := hgeo1.trans hgeo2
      have hΦ2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hΦ1
      have hla2 : LiveE σ2.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hla.ext hX02
      have hT32 : T < 2 ^ 32 := (live_facts hrep2.1 hlT).2.2.2.2
      have hv2 : σ2.store.viewE? s.regs.rbx.toBitVec.toNat = some (.forallE dom body) := hX02.viewE? hv0
      xrun hk
      case ht =>
        rename_i hlo _ _ hhi
        have hTP : T = P := lam_eq hax2' hT32 hax1' hP32 hlo
        have hfl : fl = true := lam_flag1 hax2' hT32 hhi
        subst hTP
        subst hfl
        xcut (.sn ⟨g.args, g.nd, g.w, σ2, x2, φ2⟩ T)
        case pre =>
          refine ⟨hLR σ2 x2 φ2 hrep2 hG02 hX02 hΦ2 hX02_pk _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl
            rfl, hf, hi', dom, body, hv2, ?_⟩
          show _ = spW L W K n y body (pend W g (s.regs.r13.toBitVec.toNat + 1))
            (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) σ2
          rw [hM, drop_consD hi', spW_lam_acc hv0 hcase hm1' hm2', accOf_pushD hwi hi']
        case mem =>
          simp only [LoopMem, KCells_eq, free24]
          rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom hwi hi' rfl,
            ← xcells_rr dom _ _ 0]
          xsep hm
        case meas => omega
      ·
        rename_i hlo _ _ hhi
        have hTP : T = P := lam_eq hax2' hT32 hax1' hP32 hlo
        have hfl : fl = false := lam_flag0 hax2' hT32 hhi
        subst hTP
        subst hfl
        have hax2'' : s2.regs.rax.toBitVec.toNat = T := by rw [hax2']; simp
        xcallK hput with (kargs W y x2 σ2 φ2 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, T⟩ : HH)) (frame := F3)
        case hmem =>
          simp only [KAt, KCells_eq]
          rw [← h14', ← h15']
          xent
        case h14 => exact h14'
        case h15 => exact h15'
        case hregs => exact ⟨zx_unit rfl ha32, hax2'', hla2, hlT⟩
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hΦ2 hφt
        case htop => exact Nat.le_trans hΦ2 hφt
        case hlo => exact hslack
        case hneed => exact hlo9
        case hacc => exact hacc.of_geom hG02
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret =>
          intro s3 _u σ3 x3 φ3 hm3 _ hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [KAt, KCells_eq]
          rw [← h14', ← h15']
          have hm3' : putUMF2 L y.fe y.e .infer (g.args.getD s.regs.r13.toBitVec.toNat 0) T σ2 = .ok ((), σ3) := by
            rw [he, ← hputE, ← he]; exact hm3
          have hX3 : σ2.store.Ext σ3.store := hext3
          have hX03 : g.σ.store.Ext σ3.store := hX02.trans hX3
          have hX03_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX02 hX3 hX02_pk hext3_pk
          have hG03 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x3 := hG02.trans hgeo3
          have hΦ3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hΦ2
          xrun hk
          xcut (.sn ⟨g.args, g.nd, g.w, σ3, x3, φ3⟩ T)
          case pre =>
            refine ⟨hLR σ3 x3 φ3 hrep3 hG03 hX03 hΦ3 hX03_pk _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl
              rfl, hf, hi', dom, body, hX3.viewE? hv2, ?_⟩
            show _ = spW L W K n y body (pend W g (s.regs.r13.toBitVec.toNat + 1))
              (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) σ3
            rw [hM, drop_consD hi', spW_lam_same hv0 hcase hm1' hm2' hm3',
              accOf_pushD hwi hi']
          case mem =>
            simp only [LoopMem, KCells_eq, free24]
            rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom hwi hi' rfl,
              ← xcells_rr dom _ _ 0]
            xsep hm
          case meas => omega
      ·
        rename_i hlo
        have hTP : T ≠ P := lam_ne hax2' hT32 hax1' hP32 hlo
        have hfl : fl = false := by
          cases fl
          · rfl
          · exact absurd (inferLamW_flag hm2') hTP
        subst hfl
        have hax2'' : s2.regs.rax.toBitVec.toNat = T := by rw [hax2']; simp
        xcallK hput with (kargs W y x2 σ2 φ2 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, T⟩ : HH)) (frame := F5)
        case hmem =>
          simp only [KAt, KCells_eq]
          rw [← h14', ← h15']
          xent
        case h14 => exact h14'
        case h15 => exact h15'
        case hregs => exact ⟨zx_unit rfl ha32, zx_unit (lam_lo hax2' hT32) hT32, hla2, hlT⟩
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hΦ2 hφt
        case htop => exact Nat.le_trans hΦ2 hφt
        case hlo => exact hslack
        case hneed => exact hlo9
        case hacc => exact hacc.of_geom hG02
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret =>
          intro s3 _u σ3 x3 φ3 hm3 _ hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [KAt, KCells_eq]
          rw [← h14', ← h15']
          have hm3' : putUMF2 L y.fe y.e .infer (g.args.getD s.regs.r13.toBitVec.toNat 0) T σ2 = .ok ((), σ3) := by
            rw [he, ← hputE, ← he]; exact hm3
          have hX3 : σ2.store.Ext σ3.store := hext3
          have hX03 : g.σ.store.Ext σ3.store := hX02.trans hX3
          have hX03_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX02 hX3 hX02_pk hext3_pk
          have hG03 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x3 := hG02.trans hgeo3
          have hΦ3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hΦ2
          xrun hk
          xcallK hdarg with (kargs W y x3 σ3 φ3 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, T, P, y.a.d⟩ : DA))
            (frame := F6)
          case hmem =>
            simp only [KAt, KCells_eq]
            rw [← h14', ← h15']
            xent
          case h14 => exact h14'
          case h15 => exact h15'
          case hregs => exact ⟨hax2'', hax1', h12, zx_unit rfl ha32, hla.ext hX03, hlT.ext hX3, hlP.ext (hX2.trans hX3)⟩
          case hrep => exact hrep3
          case hn => exact Nat.le_trans hΦ3 hφn
          case htop => exact Nat.le_trans hΦ3 hφt
          case hlo => exact hslack
          case hneed => exact hlo0
          case hacc => exact hacc.of_geom hG03
          case hxacc => trivial
          case harea => exact harea8
          case hal => exact hal0
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
          case hret =>
            intro s4 b σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
            simp only [KAt, KCells_eq]
            rw [← h14', ← h15']
            have hX4 : σ3.store.Ext σ4.store := hext4
            have hX04 : g.σ.store.Ext σ4.store := hX03.trans hX4
            have hX04_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX03 hX4 hX03_pk hext4_pk
            have hG04 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x4 := hG03.trans hgeo4
            have hΦ4 : φ4 ≤ y.φ := Nat.le_trans hφ4 hΦ3
            xrun hk
            case ht =>
              xend
              exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (end_any hm (by xent))
            rename_i hb0
            have hbt : b = true := resB_true hres4 hb0
            subst hbt
            have hm4' : defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) T P σ3
                = .ok (true, σ4) := hm4
            xcut (.sn ⟨g.args, g.nd, g.w, σ4, x4, φ4⟩ T)
            case pre =>
              refine ⟨hLR σ4 x4 φ4 hrep4 hG04 hX04 hΦ4 hX04_pk _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl
                rfl rfl, hf, hi', dom, body, hX04.viewE? hv0, ?_⟩
              show _ = spW L W K n y body (pend W g (s.regs.r13.toBitVec.toNat + 1))
                (g.args.drop (s.regs.r13.toBitVec.toNat + 1)) σ4
              rw [hM, drop_consD hi', spW_lam_other hv0 hcase hm1' hm2' hTP hm3' hm4',
                accOf_pushD hwi hi']
            case mem =>
              simp only [LoopMem, KCells_eq, free24]
              rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom hwi hi' rfl,
                ← xcells_rr dom _ _ 0]
              xsep hm
            case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
