import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G0.FormerShape
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.Prove.F11.G0 (StackMem Arena ArenaAcc ArenaR optOr0 zOf)
open ConLecheX86.F2.Prove.F11.G0.FormerShapeCode (b0 b1 code)
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of zclass)
open ConLecheX86.Link.Ind ConLecheX86.Link.Ind.Facts

/-! ## The model: the result sort, given `piResult`'s run -/

/-- The level of a sort node's view, `none` for another node. -/
def sortOf : NodeE → Option Handle
  | .sort u => some u
  | _ => none

theorem bind_run {σ : Type} {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s1 : σ} {a : α}
    (hx : x s = .ok (a, s1)) : (x >>= f) s = f a s1 := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [hx]; rfl

/-- **`formerResSortSh` runs** wherever `piResult` runs: the sort's level of the result's node, `none` for
another node. -/
theorem frs_ok {σ : Type} [IndCtx σ] {s : σ} {ty pr : Handle}
    (hpr : (piResult coreWalkFuel ty : AM σ Handle) s = .ok (pr, s)) {v : NodeE}
    (hv : (IndCtx.store s).viewE? pr = some v) :
    (formerResSortSh ty : AM σ (Option Handle)) s = .ok (sortOf v, s) := by
  have htag : (tagOf pr : AM σ ETag) s = .ok (ExprOpsAux.tagV v, s) := by
    rw [ExprOpsAux.tagOf_apply, hv]
  delta formerResSortSh
  rw [bind_run hpr, bind_run htag]
  cases v with
  | sort u =>
    have hvs : (viewSort pr : AM σ (Option Handle)) s = .ok (some u, s) := by
      show (match (IndCtx.store s).viewE? pr with | some (.sort u) => pure (some u) | _ => pure none :
        AM σ (Option Handle)) s = _
      rw [hv]; rfl
    rw [ite_eq_left (by rfl), bind_run hvs]
    rfl
  | _ => rw [ite_eq_right (by simp [ExprOpsAux.tagV])]; rfl

/-- Every expression node takes at least 3 units. -/
theorem units_e_ge (v : NodeE) : 3 ≤ (Node.e v).units := by
  have := ConLecheX86.Prove.F11.words_e_ge v
  unfold Node.units; split <;> lia

/-! ## The stack area -/

/-- The stack area's two top words (the slot at `T - 8`, the callees' return cell at `T - 16`). -/
theorem split16 {lo T : BitVec 64} (h : lo.toNat + 16 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion lo ((T - 16#64).toNat - lo.toNat) := by
  have hT := T.isLt
  rw [split8 (by lia), split8 (r := T - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
    show T - 8#64 - 8#64 = T - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

inductive Cut | entry

variable [XHost]

def cuts (σ : Type) [IndCtx σ] (x : GArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_former_shape"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (formerShapeC σ).args x s ∧
        (formerShapeC σ).acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((formerShapeC σ).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- A return of `ib_former_shape`: the stack area whole again (the slot and the return cell back in it). -/
theorem fs_ret {σ : Type} [IndCtx σ] {x : GArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (formerShapeC σ).res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗
      ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (formerShapeC σ).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  simp only [formerShapeC, FSCells, StackMem, Arena, MachineData.noMem, memRegion_zero, emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

set_option maxHeartbeats 4000000 in
theorem r_entry (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (hpr : (piResultC σ).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (x : GArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts σ x R ra t).Region ((formerShapeC σ).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdi, hsaved, hdf, hkept, hal, ⟨⟨hwf, har⟩, hview, hlo, hlim⟩, ⟨hrA, hrL, hsa⟩, hstk⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have epre : (formerShapeC σ).pre x t.noMem = X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗
      ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) := rfl
  have hT := s.regs.rsp.toBitVec.isLt
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  rw [epre, ← h14, ← h15, e0, split16 (by lia)]
  have ⟨hr16, hw16⟩ := StackArea.guard (slack := 16) hsa (by lia)
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hrA
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hview
  obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv0)
  xrun hk
  xcallHe hpr with (⟨x.s, x.img⟩ : RArgs σ) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [piResultC, Arena, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [piResultC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hwf, har⟩, hview⟩
  case hacc =>
    simp only [piResultC, ArenaAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact hrA
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hr16.within ?_, hw16.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s' hends hm'
    exact hends.elim
  case hret =>
    intro s' hres
    simp only [piResultC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
    obtain ⟨pr, hprun, hrax⟩ := hres
    simp only [piResultC, Arena, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
      emp_sepConj]
    obtain ⟨-, hpi⟩ := ExprOpsAux.piResult_run coreWalkFuel hwf.toWF hprun
    have hdpr := hpi x0 hx0
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (viewE_of_decodeE (by rw [hdpr]; rfl))
    have hfrs := frs_ok hprun hv
    obtain ⟨hpr1, hspan⟩ := viewE_span hwf har hv
    replace hspan : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd pr (Node.e v).units)
      x.img.us.length := hspan
    have htag := viewE_tag har hv
    have hw3 := units_e_ge v
    have hj : s'.regs.rax.toBitVec.toNat < x.img.us.length := by lia
    have hj2 : s'.regs.rax.toBitVec.toNat + 2 < x.img.us.length := by lia
    have hcap := hwf.cap_le
    have hlen := har.len
    have hr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := hr16.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hw16.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hbyte : (BitVec.setWidth 8 (x.img.us.getD s'.regs.rax.toBitVec.toNat 0#32)).toNat =
        Store.tagOf (Node.e v) := by
      rw [hrax, BitVec.toNat_setWidth, ← htag]; rfl
    xrun hk
    ·
      have h3 := ‹BitVec.setWidth 8 (x.img.us.getD s'.regs.rax.toBitVec.toNat 0#32) = 3#8›
      rw [h3] at hbyte
      obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by
        cases v <;> simp [Store.tagOf] at hbyte
        exact ⟨_, rfl⟩
      have hfo : u64At x.img.us (pr + 2) = pack u 0 := viewE_fields har hv
      have hul : @LT.lt Nat instLTNat u pr :=
        hwf.toWF.kids_lt (ConLecheX86.Prove.F11.node_of_viewE hv) u (by simp [Node.kids])
      have hu32 : @LT.lt Nat instLTNat u (2 ^ 32) := by lia
      have hfu := (u64At_pack hfo hu32 (by decide)).1
      obtain ⟨l, hdl⟩ : ∃ l, (IndCtx.store x.s).decodeL u = some l := by
        have e := ConLecheX86.Link.decodeE_of_view hwf.toWF hv
        rw [hdpr] at e
        dsimp only at e
        cases hd : (IndCtx.store x.s).decodeL u with
        | none => rw [hd] at e; simp at e
        | some l => exact ⟨l, rfl⟩
      have hrdi : (BitVec.setWidth 64 (x.img.us.getD (s'.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = u := by
        rw [hrax]; exact unit_val hfu hu32
      have hT16 : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 16 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      xcallHe hz with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, IndCtx.store x.s, x.img.us, x.lo, x.lim, u, l⟩ :
        F2.Prove.Lvl.Zeroness.Args) (frame := F2)
      case hd => decide
      case hmem =>
        simp only [F2.Prove.Lvl.Zeroness.zC, F2.Prove.Lvl.Zeroness.Cells, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        simp only [F2.Prove.Lvl.Zeroness.zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨by trivial, by trivial, ?_, hwf, har, hdl, hlim⟩
        rw [hrdi]; lia
      case hacc =>
        simp only [F2.Prove.Lvl.Zeroness.zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hrB, hrL, ?_⟩
        have h16 := StackArea.below (n := 16) hsa (by lia)
        rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h16
        exact h16
      case hstk =>
        simp only [Reg64s.get64]
        refine ⟨hr16.within ?_, hw16.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hend =>
        intro ra' a' s'' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s'' hres
        simp only [F2.Prove.Lvl.Zeroness.zC, afterCall, callEntry, MachineData.noMem] at hres
        simp only [F2.Prove.Lvl.Zeroness.zC, F2.Prove.Lvl.Zeroness.Cells, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj]
        have hc := ConLecheX86.Prove.Lvl.Zeroness.zclass_le l
        xrun hk
        xend
        refine fs_ret ?_ rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨some u, ?_, ?_, ?_⟩ ?_
        · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
          rw [e0]
        · show formerResSortSh (t.regs.rdi.toBitVec.toNat % 2 ^ 32) x.s = .ok (some u, x.s)
          rw [← hdi, hfrs]; rfl
        · exact hrdi
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s''.regs.rax.toBitVec)).toNat = zOf (IndCtx.store x.s) (some u)
          rw [hres]
          simp only [zOf, hdl, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          lia
        · rw [← h14, ← h15, e0, split16 (by lia)]
          xsep hm
    ·
      have h3 := ‹(BitVec.setWidth 8 (x.img.us.getD s'.regs.rax.toBitVec.toNat 0#32) == 3#8) = false›
      have hns : sortOf v = none := by
        cases v <;> try rfl
        exfalso
        simp only [Store.tagOf] at hbyte
        rw [beq_eq_false_iff_ne, ne_eq] at h3
        exact h3 (BitVec.eq_of_toNat_eq (by rw [hbyte]; rfl))
      xend
      refine fs_ret ?_ rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨none, ?_, rfl, rfl⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [e0]
      · show formerResSortSh (t.regs.rdi.toBitVec.toNat % 2 ^ 32) x.s = .ok (none, x.s)
        rw [← hdi, hfrs, hns]
      · rw [← h14, ← h15, e0, split16 (by lia)]
        xsep hm

/-- **`ib_former_shape` meets `formerShapeC σ`** relative to `ib_pi_result`'s `piResultC σ` and `lvl_zeroness`'s
`zC`, on every host that holds the file's code, at every placement `k`. -/
theorem fs_meets_code (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (hpr : (piResultC σ).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) :
    (formerShapeC σ).Meets 0 (Kraken.Labels.label! "ib_former_shape") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts σ x R ra t).runs_label (fun | .entry => r_entry σ hk hpr hz x R ra t) .entry rfl
    ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F11.G0.FormerShape
