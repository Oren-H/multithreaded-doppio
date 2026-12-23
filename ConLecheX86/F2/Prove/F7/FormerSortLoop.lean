import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.M3b.Runs
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.FormerSortLoop
open_if_ns ConLecheX86.Prove

/-! ## The model's run equations -/

section Model

variable {k : KnotH}

theorem m_zero_sort {d e w s : Nat} {σ σ1 : RState} (h1 : k.whnf d e σ = .ok (w, σ1))
    (hv : σ1.store.viewE? w = some (.sort s)) : formerSortLoopHF2 k d 0 e σ = .ok (some s, σ1) := by
  rw [formerSortLoopHF2]
  rm_simp [h1, Red.view, Red.readS, hv]

theorem m_zero_other {d e w : Nat} {v : NodeE} {σ σ1 : RState} (h1 : k.whnf d e σ = .ok (w, σ1))
    (hv : σ1.store.viewE? w = some v) (hne : ∀ u, v ≠ .sort u) : formerSortLoopHF2 k d 0 e σ = .ok (none, σ1) := by
  rw [formerSortLoopHF2]
  cases v with
  | sort u => exact absurd rfl (hne u)
  | _ => rm_simp [h1, Red.view, Red.readS, hv]

theorem m_succ_other {m d e w : Nat} {v : NodeE} {σ σ1 : RState} (h1 : k.whnf d e σ = .ok (w, σ1))
    (hv : σ1.store.viewE? w = some v) (hne : ∀ a b, v ≠ .forallE a b) :
    formerSortLoopHF2 k d (m + 1) e σ = .ok (none, σ1) := by
  rw [formerSortLoopHF2]
  cases v with
  | forallE a b => exact absurd rfl (hne a b)
  | _ => rm_simp [h1, Red.view, Red.readS, hv]

theorem m_succ_step {m d e w dom b fv b' : Nat} {σ σ1 σ2 σ3 : RState} (h1 : k.whnf d e σ = .ok (w, σ1))
    (hv : σ1.store.viewE? w = some (.forallE dom b)) (h2 : mkFVarHF2 d dom σ1 = .ok (fv, σ2))
    (h3 : Red.inst1F2 b fv 0 σ2 = .ok (b', σ3)) :
    formerSortLoopHF2 k d (m + 1) e σ = formerSortLoopHF2 k (d + 1) m b' σ3 := by
  have h2' : Red.mkEF2 (.fvar d dom) σ1 = .ok (fv, σ2) := h2
  rw [formerSortLoopHF2]
  rm_simp [h1, Red.view, Red.readS, hv, h2', h3]

theorem mkFVar_idx2 {d dom fv : Nat} {σ σ' : RState} (hwf : σ.store.WF) (h : mkFVarHF2 d dom σ = .ok (fv, σ')) :
    d < 2 ^ 32 := by
  unfold mkFVarHF2 ConLecheX86.Model.mkEF2 at h
  obtain ⟨st', hi, -⟩ := ConLecheX86.Link.liftW_ok.mp h
  have hf : (Node.e (.fvar d dom)).fits = true := by
    rcases ConLecheX86.Link.intern2_cases (v := Node.e (.fvar d dom)) hi with ⟨hidx, -⟩ | ⟨-, hf, -⟩
    · have hn := (hwf.index _ fv).mp hidx
      simp only [Store.node?, Option.map_eq_some_iff] at hn
      obtain ⟨ent, he, hen⟩ := hn
      rw [← hen]; exact hwf.fits fv ent he
    · exact hf
  simpa [Node.fits] using hf

end Model

/-! ## Small facts of the machine side -/

theorem zext32 {v : BitVec 64} {n : Nat} (hv : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; omega

theorem sub24_toNat {r : BitVec 64} (h : 24 ≤ r.toNat) : (r - 24#64).toNat = r.toNat - 24 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The cut table -/

inductive Cut (V : KView) where
  | entry
  /-- the loop head: the depth `dc` reached, the binders `m` left, the model state, the image, `S_FUEL`, the
  current term -/
  | loop (dc m : Nat) (σc : RState) (xc : KImg V) (φc : Nat) (cur : Handle)

/-- The return cell and the three pushed words below it (`t` the entry). -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec)

/-- The same frame relative to the loop's stack pointer `b` (`b = t.rsp - 24`). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (b ↦₆₄ t.regs.r12.toBitVec)

omit [XHost] in
theorem frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 24#64) :
    FrameCells ra t = FrameS ra t b := by
  have e1 : b + 24#64 - 8#64 = b + 16#64 := by bv_omega
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by bv_omega
  have e3 : b + 24#64 - 24#64 = b := by bv_omega
  simp only [FrameCells, FrameS, hb, e1, e2, e3]

omit [XHost] in
theorem t_of_s {s t : BitVec 64} (h : s = t - 24#64) : t = s + 24#64 := by
  rw [h]; bv_omega

/-- What holds at the loop head besides the memory. -/
def LoopPre (n : Nat) (x : KArgs V HND) (t : MachineData) (dc m : Nat) (σc : RState) (xc : KImg V) (φc : Nat)
    (cur : Handle) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rbp.toBitVec.toNat = m ∧ s.regs.r12.toBitVec.toNat = dc ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  formerSortLoopHF2 (K x.fe n x.e) x.a.d x.a.k x.a.e x.σ = formerSortLoopHF2 (K x.fe n x.e) dc m cur σc ∧
  KRep V x.fe xc σc ∧ KGeom V x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧ LiveE σc.store cur ∧
  KAcc V x.S x.B xc

def cuts (n : Nat) (x : KArgs V HND) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab | .entry => "former_sort_loop" | .loop .. => "former_sort_loop__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (formerSortLoopC V K n).args x s ∧
        (formerSortLoopC V K n).acc x s
    | .loop dc m σc xc φc cur => LoopPre V K n x t dc m σc xc φc cur
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells V x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop _ _ _ xc φc _ => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ m _ _ _ _ => fun _ => m

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.FormerSortLoop.code k) (n : Nat) (x : KArgs V HND) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((formerSortLoopC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hle⟩, hrep, hφn, hφt, hlo, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have he32 : x.a.e < 2 ^ 32 := hle.lt32 hrep.1.wf
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← hsp]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
    rw [memRegion_split_below (n := 24) h24]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by omega)
    xrun hk
    xcut (.loop x.a.d x.a.k x.σ x.x x.φ x.a.e)
    · refine ⟨by rw [hsp], hdf, hkept, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, zext32 hdi he32, hsi,
        hdx, by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15, by rw [← hsp]; exact hal,
        by rw [← hsp]; omega, by rw [← hsp]; exact harea, hlo, hφn, hφt, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _,
        Nat.le_refl _, fun _ _ _ => rfl, hle, hacc⟩
    · simp only [FrameCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← hsp, sub24_toNat (by omega), ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← h14]
      xsep hm
    · have := s.regs.rsi.toBitVec.isLt
      omega

omit [XHost] in
/-- **The memory at the return**: the return cell and the three saved words given back to the stack area, the
post's parts `A B C`, the caller's frame. -/
theorem ret_mem {m : DataMem} {b lo ra v1 v2 v3 : BitVec 64} {A B C R : SepProp}
    (h24 : lo.toNat + 24 ≤ (b + 24#64).toNat)
    (hm : m ⊨ ((b + 24#64) ↦₆₄ ra) ∗ ((b + 16#64) ↦₆₄ v1) ∗ ((b + 8#64) ↦₆₄ v2) ∗ (b ↦₆₄ v3) ∗
      memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 24#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 24#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame3 h24]
  have e1 : b + 24#64 - 24#64 = b := by bv_omega
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by bv_omega
  have e3 : b + 24#64 - 8#64 = b + 16#64 := by bv_omega
  rw [e1, e2, e3]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  xent

omit [XHost] in
/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem tag_val {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  exact ConLecheX86.Prove.Store.tagXu ht hlt

omit [XHost] in
/-- The machine's tag test, taken: the node's tag is `c`. -/
theorem tag_of {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 256)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 c) : tagOf (.e e) = c := by
  rw [tag_val har hv] at ht
  have := congrArg BitVec.toNat ht
  simp only [BitVec.toNat_ofNat] at this
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  omega

omit [XHost] in
/-- The machine's tag test, not taken: the node's tag is not `c`. -/
theorem tag_ne {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat}
    (ht : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == BitVec.ofNat 32 c) = false) :
    tagOf (.e e) ≠ c := by
  intro hte
  rw [tag_val har hv, hte] at ht
  simp at ht

omit [XHost] in
theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

omit [XHost] in
/-- The children of a live `forallE` node are below it and live. -/
theorem forall_kids2 {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hty, hbb, live_of_decode (by rw [ht]; rfl), live_of_decode (by rw [hb]; rfl)⟩

omit [XHost] in
/-- `movl 4(%r15,%rax,4)` of a `forallE` node: its domain, unit `w + 1`. -/
theorem ld_lo {us : List (BitVec 32)} {r : BitVec 64} {w dom : Nat} (hr : r.toNat = w)
    (hu : us.getD (w + 1) 0 = BitVec.ofNat 32 dom) (hd : dom < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 1) 0#32)).toNat = dom := by
  rw [hr]; exact ConLecheX86.Prove.Store.unit_val hu hd

omit [XHost] in
/-- `movl 8(%r15,%rax,4)` of a `forallE` node: its body, unit `w + 2`. -/
theorem ld_hi {us : List (BitVec 32)} {r : BitVec 64} {w body : Nat} (hr : r.toNat = w)
    (hu : us.getD (w + 2) 0 = BitVec.ofNat 32 body) (hb : body < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = body := by
  rw [hr]; exact ConLecheX86.Prove.Store.unit_val hu hb

/-- **A return of the loop** (`former_sort_loop__out`): the three saved words and the return cell given back to the
stack area (`b` the loop's stack pointer). -/
theorem ret_out {n : Nat} {x : KArgs V HND} {R : SepProp} {ra : Int64} {t st : MachineData} {b : BitVec 64}
    (v : Option Handle) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 24#64) (hlo1 : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : formerSortLoopHF2 (K x.fe n x.e) x.a.d x.a.k x.a.e x.σ = .ok (v, σ') ∧ resOL v σ' st.noMem ∧
      KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (b ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗
      KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ R) :
    (formerSortLoopC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hb]; bv_omega) hdf hsaved hkept hres ?_
  rw [hb]
  exact ret_mem (by rw [← hb]; unfold cStackSlack at hlo1; omega) (SepProp.Satisfies.mono hP hm)

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.FormerSortLoop.code k) (n : Nat) (hK : KnotMeets V K n) (nd : Nat)
    (hnd : nd ≤ 65536)
    (hfv : (mkFVarK V nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin : (inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (x : KArgs V HND) (R : SepProp) (ra : Int64) (t : MachineData)
    (dc j : Nat) (σc : RState) (xc : KImg V) (φc : Nat) (cur : Handle) :
    (cuts V K n x R ra t).Region ((formerSortLoopC V K n).Outcome 0 x R ra t) (.loop dc j σc xc φc cur) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hbp, h12, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, hmod, hrep,
    hgeo, hext, hφc, hext_pk, hcur, hacc⟩ := hpre
  have hb := t_of_s hsp
  have ht24 : 24 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsp]; exact sub24_toNat ht24
  have hc32 : cur < 2 ^ 32 := hcur.lt32 hrep.1.wf
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel hb, ← hsp]
    exact fun _ h => h
  simp only [FrameS]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by unfold cStackSlack at hlo1; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; bv_omega] at this
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hneedM : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; omega)
  rw [hb] at hsr hsw
  xrun hk
  xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next V x xc σc φc (⟨cur, dc⟩ : HD)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zext32 hbx hc32, h12, hcur⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφc hφn
  case htop => exact Nat.le_trans hφc hφt
  case hlo => exact hlo
  case hneed => exact hneed0
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 w σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hax1 : s1.regs.rax.toBitVec.toNat = w := hres1.1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hres1.2
    obtain ⟨htag1, hfl1, hw1, hw2, hw32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep1.1 hv
    have hG1 : KGeom V x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφc
    have hacc1 : KAcc V x.S x.B x1 := hacc.of_geom hgeo1
    have hB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
      rw [← hB]; exact RdOK.of_wr hacc1.1.2.1
    have hax1' : s1.regs.rax.toBitVec.toNat < x1.img.us.length := by omega
    have hax1'1 : s1.regs.rax.toBitVec.toNat + 1 < x1.img.us.length := by omega
    have hax1'2 : s1.regs.rax.toBitVec.toNat + 2 < x1.img.us.length := by omega
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    xrun hk
    ·
      rename_i hj0 h7
      rw [hax1] at h7
      have hte := tag_of hrep1.1.arena hv (by decide) h7
      obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by
        cases v <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
      have hpk : x1.img.us.getD (w + 1) 0 = BitVec.ofNat 32 dom ∧ x1.img.us.getD (w + 2) 0 = BitVec.ofNat 32 body :=
        hfl1
      obtain ⟨hdw, hbw, hld, hlb⟩ := forall_kids2 hrep1.1.wf hv
      have hd32 : dom < 2 ^ 32 := Nat.lt_trans hdw hw32
      have hb32 : body < 2 ^ 32 := Nat.lt_trans hbw hw32
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by
        have : j ≠ 0 := by
          intro h0
          have e : s.regs.rbp.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hbp, h0]; rfl)
          rw [e] at hj0; exact absurd hj0 (by decide)
        omega⟩
      xcallK hfv with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨dc, dom⟩ : NH)) (frame := F2)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        simp only [hS, hB]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs => exact ⟨h12, ld_lo hax1 hpk.1 hd32, hld⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hΦ1 hφt
      case htop => exact Nat.le_trans hΦ1 hφt
      case hlo => exact hlo
      case hneed => exact hneedM
      case hacc => exact hacc1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
      case hret =>
        intro s2 fv σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        have hfv2 : s2.regs.rax.toBitVec.toNat = fv := hres2.1
        have hlfv : LiveE σ2.store fv := hres2.2
        have hdc32 : dc < 2 ^ 32 := mkFVar_idx2 hrep1.1.wf hm2
        have hfv32 : fv < 2 ^ 32 := hlfv.lt32 hrep2.1.wf
        have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
        have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
        have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        simp only [hS, hB]
        xrun hk
        xcallK hin with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨body, fv, 0⟩ : HHN)) (frame := F3)
        case hmem =>
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs => exact ⟨ld_hi hax1 hpk.2 hb32, zext32 hfv2 hfv32, rfl, hlb.ext hext2, hlfv⟩
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hΦ2 hφt
        case htop => exact Nat.le_trans hΦ2 hφt
        case hlo => exact hlo
        case hneed => exact hneedM
        case hacc => exact hacc.of_geom (hgeo1.trans hgeo2)
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret =>
          intro s3 b' σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          have hb3 : s3.regs.rax.toBitVec.toNat = b' := hres3.1
          have hlb3 : LiveE σ3.store b' := hres3.2
          have hb'32 : b' < 2 ^ 32 := hlb3.lt32 hrep3.1.wf
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          xrun hk
          xcut (.loop (dc + 1) j' σ3 x3 φ3 b')
          · refine ⟨hsp, rfl, hkept, h13, h14, h15, zext32 hb3 hb'32, ?_, ?_, hS14, hB15, hal, hlo1, harea, hlo, hφn,
              hφt, hmod.trans (m_succ_step hm1 hv hm2 hm3), hrep3, hG2.trans hgeo3, hX2.trans hext3,
              Nat.le_trans hφ3 hΦ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk), hlb3, hacc.of_geom ((hgeo1.trans hgeo2).trans hgeo3)⟩
            · have := s.regs.rbp.toBitVec.isLt
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
            · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          · rw [frame_rel hb, ← hsp]
            simp only [FrameS, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
            simp only [hS, hB]
            xsep hm
          · show j' < j' + 1
            omega
    ·
      rename_i hj0 h7 _
      rw [hax1] at h7
      have hne := tag_ne hrep1.1.arena hv h7
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by
        have : j ≠ 0 := by
          intro h0
          have e : s.regs.rbp.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hbp, h0]; rfl)
          rw [e] at hj0; exact absurd hj0 (by decide)
        omega⟩
      xend
      refine ret_out V K none σ1 x1 φ1 hb hlo1 ?_ rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
        ⟨hmod.trans (m_succ_other hm1 hv (fun a b he => hne (by rw [he]; rfl))), rfl, hrep1, hG1, hX1, hΦ1, hX1_pk⟩ hm ?_
      · rfl
      · simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        simp only [hS, hB]
        xent
    ·
      rename_i hj0 h3 _
      rw [hax1] at h3
      have hne := tag_ne hrep1.1.arena hv h3
      have hj : j = 0 := by rw [← hbp, hj0]; rfl
      subst hj
      xend
      refine ret_out V K none σ1 x1 φ1 hb hlo1 ?_ rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
        ⟨hmod.trans (m_zero_other hm1 hv (fun u he => hne (by rw [he]; rfl))), rfl, hrep1, hG1, hX1, hΦ1, hX1_pk⟩ hm ?_
      · rfl
      · simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        simp only [hS, hB]
        xent
    ·
      rename_i hj0 h3
      rw [hax1] at h3
      have hte := tag_of hrep1.1.arena hv (by decide) h3
      obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by
        cases v <;> simp [tagOf] at hte <;> exact ⟨_, rfl⟩
      obtain ⟨hdl, hu32, hlo32⟩ := viewE_sort hrep1.1 hv
      have hj : j = 0 := by rw [← hbp, hj0]; rfl
      subst hj
      xend
      refine ret_out V K (some u) σ1 x1 φ1 hb hlo1 ?_ rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
        ⟨hmod.trans (m_zero_sort hm1 hv), ⟨?_, hdl⟩, hrep1, hG1, hX1, hΦ1, hX1_pk⟩ hm ?_
      · rfl
      · show (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = u
        have h1 : (u64At x1.img.us (w + 2)).toNat % 2 ^ 32 = (x1.img.us.getD (w + 2) 0#32).toNat :=
          ConLecheX86.Prove.Store.u64At_low _ _
        rw [BitVec.toNat_setWidth] at hlo32
        have h2 := (x1.img.us.getD (w + 2) 0#32).isLt
        rw [hax1, BitVec.toNat_setWidth]
        omega
      · simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        simp only [hS, hB]
        xent

/-- **`former_sort_loop` meets its contract** on every host that holds its code, at every placement `k`, at every
rank `n`, whenever the knot's entries meet theirs at rank `n` and `st_mk_fvar`, `inst1_m` meet their knot forms at
`fuelTop` with a stack need `nd` of at most 64 KiB. -/
theorem former_sort_loop_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.FormerSortLoop.code k) (n nd : Nat)
    (hnd : nd ≤ 65536) (hK : KnotMeets V K n)
    (hfv : (mkFVarK V nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin : (inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (formerSortLoopC V K n).Meets 0 (Kraken.Labels.label! "former_sort_loop") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K n x R ra t).runs_label
    (fun
      | .entry => r_entry V K hk n x R ra t
      | .loop dc j σc xc φc cur => r_loop V K hk n hK nd hnd hfv hin x R ra t dc j σc xc φc cur)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`former_sort_loop` meets its contract.** The code the reader reads from the pinned text of `former_sort_loop`, placed anywhere in any host program, meets `formerSortLoopC V K n` whenever the knot's entries meet theirs at rank `n`
(`KnotMeets`) and `st_mk_fvar`, `inst1_m` meet their knot forms at `fuelTop` with a stack need of at most 64 KiB:
for every model state the bytes stand for (`KRep`), a live handle `e` in `rdi`, a count `n` in `rsi` and a depth `d`
in `rdx`, the call returns `rax` = 0 where `formerSortLoopH (K fe n eager) d n e` answers `none`, else its level
handle (a level node that decodes), with the new state's image in memory, or ends at a give-up. -/
theorem former_sort_loop_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.former_sort_loop k) (n nd : Nat)
    (hnd : nd ≤ 65536) (hK : KnotMeets V K n)
    (hfv : (mkFVarK V nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin : (inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (formerSortLoopC V K n).Meets 0 (Kraken.Labels.label! "former_sort_loop") :=
  former_sort_loop_meets_code V K (ConLecheX86.F2.Prove.F7.FormerSortLoop.code_eq_text ▸ hk) n nd hnd hK hfv hin

end ConLecheX86.F2.Prove.F7.FormerSortLoop
