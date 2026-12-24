import ConLecheX86.F2.Prove.F7.ByteLit.Callees
import ConLecheX86.F2.Prove.F7.ByteLit.Facts
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.LitType
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- `lit_type:` (14 instructions). -/
def b0 : Program := ⸨prog|
lit_type:
  pushq %rbx
  movl %edi, %ebx
  movl %edi, %edi
  callq lit_stored
  testl %eax, %eax
  je cl_decline
  cmpl $0, 12(%r15,%rbx,4)
  jne lit_type__byte
  callq str_table_ok
  testl %eax, %eax
  je cl_decline
  movl 8520(%r14), %eax
  popq %rbx
  retq⸩

/-- `lit_type__byte:` (6 instructions). -/
def b1 : Program := ⸨prog|
lit_type__byte:
  callq byte_table_ok
  testl %eax, %eax
  je cl_decline
  movl 8604(%r14), %eax
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1

/-! ## The model's runs -/

theorem run_str {fe : EnvV} {w : Nat} {σ σ1 σ2 : RState} {r : Handle} (hw : w < byteMark)
    (h1 : litStoredM w fe σ = .ok (true, σ1)) (h2 : fe.strTableH σ1 = .ok (true, σ2))
    (h3 : (do let si ← nameString fe; let nil ← lsNilF2; mkEF2 (.const si nil)) σ2 = .ok (r, σ2)) :
    litTypeHF2 fe w σ = .ok (r, σ2) := by
  unfold litStoredM at h1
  rw [ite_eq_left hw] at h1
  unfold litTypeHF2
  rw [ite_eq_left hw]
  have h1' : fe.strLitH σ = .ok (true, σ1) := h1
  rw [RM.bind_ok h1']
  show (fe.strTableH >>= _) σ1 = _
  rw [RM.bind_ok h2]
  exact h3

theorem run_byte {fe : EnvV} {w : Nat} {σ σ1 σ2 : RState} {r : Handle} (hw : ¬ w < byteMark)
    (h1 : litStoredM w fe σ = .ok (true, σ1)) (h2 : fe.byteTableH σ1 = .ok (true, σ2))
    (h3 : (do let bi ← nameByteArray fe; let nil ← lsNilF2; mkEF2 (.const bi nil)) σ2 = .ok (r, σ2)) :
    litTypeHF2 fe w σ = .ok (r, σ2) := by
  unfold litStoredM at h1
  rw [ite_eq_right hw] at h1
  unfold litTypeHF2
  rw [ite_eq_right hw]
  have h1' : fe.byteLitH σ = .ok (true, σ1) := h1
  rw [RM.bind_ok h1']
  show (fe.byteTableH >>= _) σ1 = _
  rw [RM.bind_ok h2]
  exact h3

theorem zext32 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))

section Unit

variable [XHost]

/-- The access of unit `idx + c / 4` of the arena, `c(%a,%idx,4)`, stays in the arena. -/
theorem unit_acc {a idx : BitVec 64} {n c : Nat} (h : RdOK a (4 * n)) (hi : idx.toNat < 2 ^ 32)
    (hb : idx.toNat + c / 4 < n) (hc : c % 4 = 0) (hc' : c < 2 ^ 32) :
    RdOK (a + idx * 4#64 + BitVec.ofNat 64 c) 4 := by
  refine h.within ?_
  rw [show a + idx * 4#64 + BitVec.ofNat 64 c - a = idx * 4#64 + BitVec.ofNat 64 c by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia

/-- `c(%r14)` with `c = 8192 + 4 * i`: slot `i` of the H area. -/
theorem slot_rd {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)} (c i : Nat)
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs ∗ F) (hi : i < hs.length) (hc : c = 8192 + 4 * i)
    (hc2 : c < 2 ^ 32) : MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) := by
  have := ConLecheX86.Prove.Store.MemRd.of_words32_in (ea := S + BitVec.ofNat 64 c) (off := 4 * i) h
    (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia) (by lia)
  rwa [show 4 * i / 4 = i by lia] at this

/-- The access of `slot_rd` stays in the H area. -/
theorem slot_acc {S : BitVec 64} {n : Nat} (c i : Nat) (h : RdOK (S + 8192#64) (4 * n)) (hi : i < n)
    (hc : c = 8192 + 4 * i) : RdOK (S + BitVec.ofNat 64 c) 4 :=
  h.within (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia)

end Unit

section Region

variable [XHost] (V : KView)

inductive Cut | entry

def cuts (nd : Nat) (x : KArgs V LTA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lit_type"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (litTypeK V nd).args x s ∧ (litTypeK V nd).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
  meas
    | .entry => fun _ => 0

/-- **The return through the frame** of one pushed word (given back to the stack area). -/
theorem ret1 {nd : Nat} {x : KArgs V LTA} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Handle) (σ' : RState) (x' : KImg V) (φ' : Nat) {w1 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : litTypeHF2 x.fe x.a.w x.σ = .ok (v, σ') ∧ resH v σ' st.noMem ∧
      KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w1) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (litTypeK V nd).Outcome 0 x R ra t ⟨st, ra⟩ := by
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept hres ?_
  rw [← hsp, memRegion_split_below (n := 8) h8, ← hsub]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {nd nc : Nat} (hnd : nc + 16 ≤ nd)
    (hst : (litStoredK V nc).Meets 0 (Kraken.Labels.label! "lit_stored"))
    (hstr : (strTableK V nc).Meets 0 (Kraken.Labels.label! "str_table_ok"))
    (hbyt : (byteTableK V nc).Meets 0 (Kraken.Labels.label! "byte_table_ok"))
    (hview : LitView V)
    (x : KArgs V LTA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V nd x R ra t).Region ((litTypeK V nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hv⟩, hrep, hφn, hφt, hlim, hneed0⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hok := hrep.1
  obtain ⟨-, -, hi2, hiu, hi32⟩ := live_facts2 hok hv
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hzx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.h := zx32 hdi hi32
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hneed1 : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed0
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [memRegion_split_below (n := 8) h8]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) (by lia)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by lia
  simp only [KCells, StoreCells2]
  rw [← h14, ← h15]
  xrun hk
  xcallK2 hst with
    (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim, x.a⟩ : KArgs V LTA) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
    rw [← h14, ← h15, hr8]
    xent
  case hregs => exact ⟨hzx, hv⟩
  case h14 => exact h14
  case h15 => exact h15
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + nc + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
      (any_absorb (any_absorb hm'))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hG1 hX1 hΦ1 hP1
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hv1 : σ1.store.viewE? x.a.h = some (.strLit x.a.w) := hX1.viewE? hv
    have hok1 := hrep1.1
    obtain ⟨-, -, -, hiu1, -⟩ := live_facts2 hok1 hv1
    have hu6 : (Node.e (.strLit x.a.w)).units = 6 := rfl
    have hi1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 3 < x1.img.us.length := by
      rw [hzx]; lia
    have hB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
      rw [h15]; exact (hacc.of_geom hG1).1.2.1
    have hr32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < 2 ^ 32 := by rw [hzx]; exact hi32
    simp only [KCells, StoreCells2]
    rw [← h14, ← h15]
    xstep 2
    rotate_left 1
    refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
      (MemRd.of_words32_ix (a := s.regs.r15.toBitVec) (idx := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec))
        (vs := x1.img.us) (c := 12) rfl rfl rfl (by decide) (by xent) hi1)
      (unit_acc hB1 hr32 hi1 (by decide) (by decide))) OpRdM.imm ?_
    rotate_right 1
    xrun hk
    · xend
      exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.decline hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
        (by first | rfl | exact hdf) hkept (any_absorb (any_absorb (any_absorb (any_absorb (any_frame hm)))))
    · rename_i hb hz
      have hv0 := resB_true hres1 hb
      subst hv0
      rw [hzx] at hz
      have hw := ByteLit.lt_of_hi hok1 hv1 hz

      xcallK2 hstr with
        (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, ()⟩ : KArgs V Unit) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
        rw [← h14, ← h15, hr8]
        xent
      case hregs => trivial
      case h14 => exact h14
      case h15 => exact h15
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hΦ1 hφt
      case htop => exact Nat.le_trans hΦ1 hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nc + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia
      case hacc => exact hacc.of_geom hG1
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
          (any_absorb (any_absorb hm'))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
        have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
        have hP2 := KPadsKept.trans hX1 hext2 hP1 hpk2
        have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
        have hL := hview _ _ _ hrep2
        have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x2.hs.length) := by
          rw [h14]; exact (hacc.of_geom hG2).2.2.2.1
        have hlen := hL.len
        simp only [KCells, StoreCells2]
        rw [← h14, ← h15]
        xstep 2
        rotate_left 1
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
          (slot_rd (S := s.regs.r14.toBitVec) (hs := x2.hs) 8520 82 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen) (by decide) (by decide))
          (slot_acc 8520 82 hHr (Nat.lt_of_lt_of_le (by decide) hlen) (by decide)))) WrM.reg32 ?_
        rotate_right 1
        xrun hk
        · xend
          exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.decline hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
            (by first | rfl | exact hdf) hkept (any_absorb (any_absorb (any_absorb (any_absorb (any_frame hm)))))
        · rename_i hb
          have hv0 := resB_true hres2 hb
          subst hv0
          xend
          refine ret1 V (w1 := s.regs.rbx.toBitVec) (x2.hs.getD 82 0#32).toNat σ2 x2 φ2 hsp h8 rfl (by first | rfl | exact hdf) hsaved hkept
            ⟨run_str hw hm1 hm2 (hL.string σ2 rfl), ⟨zext32 _, hL.live82⟩, hrep2, hG2, hX2, hΦ2, hP2⟩ ?_
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15]
          xsep hm

    · rename_i hb hz
      have hv0 := resB_true hres1 hb
      subst hv0
      rw [hzx] at hz
      have hw := ByteLit.ge_of_hi hok1 hv1 hz

      xcallK2 hbyt with
        (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, ()⟩ : KArgs V Unit) (frame := F3)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
        rw [← h14, ← h15, hr8]
        xent
      case hregs => trivial
      case h14 => exact h14
      case h15 => exact h15
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hΦ1 hφt
      case htop => exact Nat.le_trans hΦ1 hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nc + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia
      case hacc => exact hacc.of_geom hG1
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
          (any_absorb (any_absorb hm'))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
        have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
        have hP2 := KPadsKept.trans hX1 hext2 hP1 hpk2
        have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
        have hL := hview _ _ _ hrep2
        have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x2.hs.length) := by
          rw [h14]; exact (hacc.of_geom hG2).2.2.2.1
        have hlen := hL.len
        simp only [KCells, StoreCells2]
        rw [← h14, ← h15]
        xstep 2
        rotate_left 1
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
          (slot_rd (S := s.regs.r14.toBitVec) (hs := x2.hs) 8604 103 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen) (by decide) (by decide))
          (slot_acc 8604 103 hHr (Nat.lt_of_lt_of_le (by decide) hlen) (by decide)))) WrM.reg32 ?_
        rotate_right 1
        xrun hk
        · xend
          exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.decline hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
            (by first | rfl | exact hdf) hkept (any_absorb (any_absorb (any_absorb (any_absorb (any_frame hm)))))
        · rename_i hb
          have hv0 := resB_true hres2 hb
          subst hv0
          xend
          refine ret1 V (w1 := s.regs.rbx.toBitVec) (x2.hs.getD 103 0#32).toNat σ2 x2 φ2 hsp h8 rfl (by first | rfl | exact hdf) hsaved hkept
            ⟨run_byte hw hm1 hm2 (hL.byteArray σ2 rfl), ⟨zext32 _, hL.live103⟩, hrep2, hG2, hX2, hΦ2, hP2⟩ ?_
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15]
          xsep hm

/-- **`lit_type` meets its contract** (`litTypeK`) at every placement of its code, when its three callees meet theirs. -/
theorem lit_type_meets_code {k : Nat} (hk : XInfixAt code k) {nd nc : Nat} (hnd : nc + 16 ≤ nd)
    (hst : (litStoredK V nc).Meets 0 (Kraken.Labels.label! "lit_stored"))
    (hstr : (strTableK V nc).Meets 0 (Kraken.Labels.label! "str_table_ok"))
    (hbyt : (byteTableK V nc).Meets 0 (Kraken.Labels.label! "byte_table_ok"))
    (hview : LitView V) : (litTypeK V nd).Meets 0 (Kraken.Labels.label! "lit_type") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [litTypeK, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V nd x R ra t).runs_label
    (fun | .entry => r_entry V hk hnd hst hstr hbyt hview x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Region
end ConLecheX86.F2.Prove.F7.LitType
