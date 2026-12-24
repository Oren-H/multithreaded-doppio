import ConLecheX86.F2.Prove.F7.AsksMeets
import ConLecheX86.F2.Prove.Head.KForm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.DefeqFrame

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop)
open ConLecheX86.F2.Prove.Head (rmCQ)

namespace ConLecheX86.F2.Prove.F7.Asks

variable [XHost] {W : KView} (hs : W.Stk) {α β : Type}

abbrev QF (W : KView) (α β : Type) := α → RState → KImg (KView.withEnv W) → Nat → β → RState → KImg (KView.withEnv W) → Nat → Prop

def CallMem (y : KArgs (KView.withEnv W) α) (sg : KSig α β) (x : KImg (KView.withEnv W)) (φ : Nat) (r : BitVec 64) (ra : Int64) (R : SepProp) : SepProp :=
  KAt (KView.withEnv W) y x φ (sg.xcells y.a) (r - 8#64) (memRegion (r - 8#64) 8 ∗ (r ↦₆₄ ra.toBitVec) ∗ R)

inductive CC (W : KView) (β : Type) where
  | entry
  | old (v : β) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat)

def RetFacts (sg : KSig α β) (q : QF W α β) (M : α → EnvV → Bool → RM β) (y : KArgs (KView.withEnv W) α) (v : β) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat)
    (s : MachineData) : Prop :=
  (M y.a y.fe y.e y.σ = .ok (v, σ') ∧ sg.res v σ' s ∧ KRep (KView.withEnv W) y.fe x' σ' ∧ KGeom (KView.withEnv W) y.x x' ∧
    y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ KPadsKept y.σ.store σ'.store y.x.img x'.img) ∧ q y.a y.σ y.x y.φ v σ' x' φ'

def ccuts (l lo : String) (sg : KSig α β) (q : QF W α β) (M : α → EnvV → Bool → RM β) (n : Nat) (y : KArgs (KView.withEnv W) α) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (CC W β) where
  lab | .entry => l | .old .. => lo
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        (rmCQ (KView.withEnv W) sg (fun _ _ _ _ => True) q M n).args y s.noMem ∧ (rmCQ (KView.withEnv W) sg (fun _ _ _ _ => True) q M n).acc y s.noMem ∧
        RdOK s.regs.rsp.toBitVec 8
    | .old v σ' x' φ' => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ y.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat ∧
        RdOK s.regs.rsp.toBitVec 8 ∧ RetFacts sg q M y v σ' x' φ' s.noMem
  mem
    | .entry => fun s => SepProp.Satisfies (CallMem y sg y.x y.φ s.regs.rsp.toBitVec ra R)
    | .old _ _ x' φ' => fun s => SepProp.Satisfies (CallMem y sg x' φ' s.regs.rsp.toBitVec ra R)
  meas | .entry => fun _ => 1 | .old .. => fun _ => 0

theorem call_ret {sg : KSig α β} {q : QF W α β} {M : α → EnvV → Bool → RM β} {n : Nat} {y : KArgs (KView.withEnv W) α} {R : SepProp} {ra : Int64} {t st : MachineData}
    (v : β) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat) (h8 : y.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : RetFacts sg q M y v σ' x' φ' st.noMem)
    (hm : st.dmem ⊨ CallMem y sg x' φ' t.regs.rsp.toBitVec ra R) :
    (rmCQ (KView.withEnv W) sg (fun _ _ _ _ => True) q M n).Outcome 0 y R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  have hsub : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
  have hsplit : memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  have hm2 : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells (KView.withEnv W) y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ sg.xcells y.a ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) := by
    rw [hsplit]
    unfold CallMem KAt at hm
    xsep hm
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm2
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (SepProp.pure_intro hres))))

theorem call_up {y : KArgs (KView.withEnv W) α} {sg : KSig α β} {x : KImg (KView.withEnv W)} {φ : Nat} {r : BitVec 64} {ra : Int64} {R : SepProp} :
    CallMem y sg x φ r ra R = ((hs.kRestSw y.S y.B x ∗ ConLecheX86.Hand.Kept.HmW.cells y.S (hs.sws x)) ∗ KnotWords y.S y.lim φ y.e ∗ sg.xcells y.a ∗
      memRegion y.lo ((r - 8#64).toNat - y.lo.toNat) ∗ memRegion (r - 8#64) 8 ∗ (r ↦₆₄ ra.toBitVec) ∗ R) := by
  unfold CallMem KAt
  rw [hs.kcells_sw]

theorem meets_of_call {l lo : String} {sg : KSig α β} {q : QF W α β} {M : α → EnvV → Bool → RM β} {n : Nat} (hneed : 8 ≤ sg.need)
    (h : ∀ y R ra t i, (ccuts l lo sg q M n y R ra t).Region ((rmCQ (KView.withEnv W) sg (fun _ _ _ _ => True) q M n).Outcome 0 y R ra t) i) :
    (rmCQ (KView.withEnv W) sg (fun _ _ _ _ => True) q M n).Meets 0 (Kraken.Labels.label! l) := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have h8 : y.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by have : y.lo.toNat + sg.need ≤ t.regs.rsp.toBitVec.toNat := hargs.1.2.2.2.2.2.2.2; lia
  refine (ccuts l lo sg q M n y R ra t).runs_label (fun i => h y R ra t i) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.ret (by decide)⟩ ?_
  have hsub : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
  have hsplit : memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  have hmem2 : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (KView.withEnv W) y.S y.B y.x ∗
      KnotWords y.S y.lim y.φ y.e ∗ sg.xcells y.a ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) := hmem
  rw [memRegion_zero, emp_sepConj, hsplit] at hmem2
  show SepProp.Satisfies (CallMem y sg y.x y.φ t.regs.rsp.toBitVec ra R) t.dmem
  unfold CallMem KAt
  xsep hmem2

structure CallOK (sg : KSig α β) (nd : Nat) (qo q : QF W α β) (m M : α → EnvV → Bool → RM β) (c : β → Bool) : Prop where
  need : nd + 16 ≤ sg.need
  slack : sg.need ≤ cStackSlack
  regs : ∀ (σ : RState) (a : α) (t t' : MachineData), t'.regs.rdi = t.regs.rdi → t'.regs.rsi = t.regs.rsi → sg.regs σ a t → sg.regs σ a t'
  res : ∀ (v : β) (σ σ1 : RState) (s s' : MachineData), σ1.store = σ.store → s'.regs.rax = s.regs.rax → sg.res v σ s → sg.res v σ1 s'
  run : ∀ (a : α) (fe : EnvV) (e : Bool) (σ : RState) (v : β) (σ' : RState), m a fe e σ = .ok (v, σ') → M a fe e σ = .ok (v, if c v then σ'.asked else σ')
  q0 : ∀ a σ x φ v σ' x' φ', c v = false → qo a σ x φ v σ' x' φ' → q a σ x φ v σ' x' φ'
  q1 : ∀ a σ x φ v σ' x' φ', c v = true → qo a σ x φ v σ' x' φ' → q a σ x φ v σ'.asked (hs.setSws x' (up (hs.sws x'))) φ'

theorem asks_get_of {k n nd : Nat} (hk : XInfixAt codeGet k) {sg : KSig α β} {qo q : QF W α β} {f M : α → EnvV → Bool → RM β} {c : β → Bool}
    (H : CallOK hs sg nd qo q f M c) (hc : ∀ (v : β) (fe : EnvV) (x : KImg (KView.withEnv W)) (σ : RState) (s : MachineData), KRep (KView.withEnv W) fe x σ → sg.res v σ s → c v = !(BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32))
    (hX : (rmCQ (KView.withEnv W) { sg with need := nd } (fun _ _ _ _ => True) qo f n).Meets 0 (Kraken.Labels.label! "kr_x_get")) :
    (rmCQ (KView.withEnv W) sg (fun _ _ _ _ => True) q M n).Meets 0 (Kraken.Labels.label! "asks_get") := by
  refine meets_of_call (lo := "asks_get__none") (by have := H.need; lia) fun y R ra t i => ?_
  cases i with
  | old v σ' x' φ' =>
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, h8, hrd, hf⟩ := hpre
    unfold CallMem KAt
    xrun hk
    xend
    refine call_ret v σ' x' φ' h8 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ⟨⟨hf.1.1, H.res v σ' σ' _ _ rfl (by rfl) hf.1.2.1, hf.1.2.2⟩, hf.2⟩ ?_
    rw [hsp] at hm
    unfold CallMem KAt
    xsep hm
  | entry =>
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hregs, hrep, hφn, hφt, hlo, hneed⟩, -⟩, ⟨hacc, hxacc, harea⟩, hrd⟩ := hpre
    obtain ⟨hbx, hbp, h12, h13, hs14, hs15⟩ := id hsaved
    have hn := H.need
    have hsl := H.slack
    have h14' : s.regs.r14.toBitVec = y.S := h14
    have h15' : s.regs.r15.toBitVec = y.B := h15
    have hneed' : y.lo.toNat + sg.need ≤ s.regs.rsp.toBitVec.toNat := hneed
    have hr := s.regs.rsp.toBitVec.isLt
    have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    xstep 2
    refine ConLecheX86.F2.Prove.Head.wpS_callQ (KView.withEnv W) (F := memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) (by xtgt) hX y ?hmem h14' h15' ?hregs
      trivial hrep hφn hφt hlo ?hneed hacc hxacc ?harea ?hal hdf ?hret ?hend
    case hmem => exact Entails.refl _
    case hregs => exact H.regs _ _ s.noMem _ rfl rfl hregs
    case hneed => show y.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; rw [hr8]; lia
    case harea =>
      show StackArea y.lo (s.regs.rsp.toBitVec - 8#64 - 8#64)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea.below (n := 16) (by show y.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat; lia)
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [hr8]; lia
    case hend =>
      intro ra' a' s2 hg hm'
      obtain ⟨e1, e2, e3, e4, e5⟩ := hg
      refine Runs.done (Or.inl (Or.inr ⟨⟨e1, e2.trans ?_, e3.trans ?_, e4, ?_⟩, ?_⟩))
      · show s.regs.r14 = t.regs.r14; exact hs14
      · show s.regs.r15 = t.regs.r15; exact hs15
      · exact ⟨e5.1.trans hkept.1, e5.2.1.trans hkept.2.1, e5.2.2.1.trans hkept.2.2.1, e5.2.2.2.trans hkept.2.2.2⟩
      · exact ConLecheX86.F2.Prove.F7.Defeq.any_drop (X := memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) hm' (by xent)
    case hret =>
      intro s2 v σ2 x2 φ2 hrun hres hrep2 hG hX2 hφ2 hpk hq
      have hres' : sg.res v σ2 (afterCall _ s2).noMem := hres
      have hcv := hc v _ _ σ2 _ hrep2 hres'
      have hacc2 := hacc.of_geom hG
      have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc2.1.1
      have hSr := RdOK.of_wr hSw
      have hrun2 := H.run _ _ _ _ _ _ hrun
      have h8 : y.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by rw [← hsp]; lia
      show wpS _ _ _ _ (SepProp.Satisfies (CallMem y sg x2 φ2 s.regs.rsp.toBitVec ra R))
      rw [call_up hs, ← h14']
      unfold ConLecheX86.Hand.Kept.HmW.cells
      xrun hk
      ·
        have h0 : c v = false := by rw [hcv, Bool.not_eq_false']; exact beq_iff_eq.mpr (by assumption)
        rw [h0] at hrun2
        xcut (.old v σ2 x2 φ2)
        · exact ⟨hsp, hsaved, rfl, hkept, h8, hrd, ⟨hrun2, H.res v σ2 σ2 _ _ rfl (by rfl) hres', hrep2, hG, hX2, hφ2, hpk⟩, H.q0 _ _ _ _ _ _ _ _ h0 hq⟩
        · rw [h14'] at hm
          rw [call_up hs]
          unfold ConLecheX86.Hand.Kept.HmW.cells
          xsep hm
      ·
        have h1 : c v = true := by rw [hcv, Bool.not_eq_true']; assumption
        rw [h1] at hrun2
        xcut (.old v σ2.asked (hs.setSws x2 (up (hs.sws x2))) φ2)
        · exact ⟨hsp, hsaved, rfl, hkept, h8, hrd, ⟨hrun2, H.res v σ2 σ2.asked _ _ rfl (by rfl) hres', krep_counted hs hrep2, hs.kgeom_setSws _ hG, hX2, hφ2, hpk⟩,
            H.q1 _ _ _ _ _ _ _ _ h1 hq⟩
        · rw [h14'] at hm
          rw [call_up hs, hs.kRestSw_setSws, hs.sws_setSws, cells_up]
          xsep hm

end ConLecheX86.F2.Prove.F7.Asks
