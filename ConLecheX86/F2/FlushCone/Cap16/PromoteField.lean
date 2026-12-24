import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMeets2
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import X86WP.Mech.CallRoom

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16.Field
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

open_if_ns ConLecheX86.F2.Prove.Cap16

variable [XHost]

/-- The two blocks of `cap_promote_field`. -/
def code : Program := ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_field ++ ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_field__ret

/-- The same program as the reader's run of the function. -/
theorem code_eq : code = ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_field := rfl

section
variable {k : Nat} (hk : XInfixAt code k)
include hk

theorem infix_b0 : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_field k := infix_append_left hk

theorem infix_b1 : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_field__ret (k + ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_field.length) :=
  infix_append_right hk

end

theorem promotedW_of_promoted {src st st' : Store} {sb h h' : Handle} (hge : sb ≤ h)
    (hp : Promoted src st st' sb h h') : PromotedW src st st' sb h h' :=
  ⟨fun hlow => absurd hge (Nat.not_le.mpr hlow), fun _ => hp⟩

/-- **The memory at the `retq`**, in the form `sysv_ret_mem` takes with the reservation `0`: the return cell as
an owned region, the empty reservation, and `fieldC`'s own cells (the `S_SCR_BASE` word and the field cell put
back where they were before the stepping tactic needed them in front). -/
theorem ret_ent {V : Tables2} (x : FieldArgs V) {B S r : BitVec 64} {ra : BitVec 64} {ws : BitVec 32}
    {img : StoreImg2} {vi : V.Img} {ea : BitVec 64} {R : SepProp} :
    (ea ↦₃₂ ws) ∗ ((S + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗ (r ↦₆₄ ra) ∗
      ((StoreCells2 B S img ∗ V.cells S vi ∗ LitCell S x.lr ∗
        ConLecheX86.Prove.F7.LimitCell S x.lim ∗
        memRegion x.lo (r.toNat - x.lo.toNat) ∗ ConLecheX86.F2.Flush.Promote.ScratchCells2 B x.img.limit (x.sus.cur vi)) ∗ R) ⊢
      memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 0) 0 ∗
        ((x.toCallArgs.cells B S img vi r ∗ (ea ↦₃₂ ws)) ∗ R) := by
  rw [memRegion_zero, SepProp.emp_sepConj]
  rw [show (ea ↦₃₂ ws) ∗ ((S + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗ (r ↦₆₄ ra) ∗
      ((StoreCells2 B S img ∗ V.cells S vi ∗ LitCell S x.lr ∗
        ConLecheX86.Prove.F7.LimitCell S x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗
        ConLecheX86.F2.Flush.Promote.ScratchCells2 B x.img.limit (x.sus.cur vi)) ∗ R)
      = (r ↦₆₄ ra) ∗ ((x.toCallArgs.cells B S img vi r ∗ (ea ↦₃₂ ws)) ∗ R) from by
    simp only [ConLecheX86.F2.Prove.Cap16.CallArgs.cells, O_SCR_BASE]
    ac_rfl]
  exact SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)

omit [XHost] in
theorem sat_open3' {α β γ : Type} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3' {α β γ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3' hm; h a b c hφ m hm'

omit [XHost] in
/-- **The stack area splits a second time** for the callee's return cell: the push has already taken 8 bytes
off the top, and the `callq` takes the next 8. -/
theorem area_split16 {lo r : BitVec 64} (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - 8 - lo.toNat)
      = memRegion (r - 8#64 - BitVec.ofNat 64 8) 8 ∗ memRegion lo ((r - 8#64 - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (r - 8#64 - 8#64).toNat = r.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have etail : (r - 8#64).toNat - 8 - lo.toNat = (r - 8#64 - 8#64).toNat - lo.toNat := by
    rw [e8, e16]; lia
  rw [show r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat from by rw [e8],
    memRegion_split_below (lo := lo) (r := r - 8#64) (n := 8) (by rw [e8]; lia), etail]

omit [XHost] in
/-- **The stack area, whole again**: the 8 bytes the `pushq` took and the 8 the `callq` took are the two
cells below the entry `rsp`, and the area from `lo` up to the return cell is their join with the rest. -/
theorem area_join_eq {lo r : BitVec 64} (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat)
      = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
        memRegion lo ((r - 16#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (r - 16#64).toNat = r.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have esF2 : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [memRegion_split_below (lo := lo) (r := r) (n := 8) (by lia),
    show r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat from by rw [e8],
    memRegion_split_below (lo := lo) (r := r - 8#64) (n := 8) (by rw [e8]; lia), esF2,
    show (r - 8#64).toNat - 8 - lo.toNat = (r - 16#64).toNat - lo.toNat from by rw [e8, e16]; lia]

omit [XHost] in
/-- **The memory at the `retq` of the promoting path**: the field cell holds the new handle, the cell the
`callq` took for the callee's return address and the word the `pushq` took are given back to the stack area,
and what is left is `fieldC`'s own. `ret_ent` is the same for the path that writes nothing. -/
theorem ret_ent_call {V : Tables2} (x : FieldArgs V) {B S r ea : BitVec 64} {ra sv : BitVec 64}
    {ws : BitVec 32} {img : StoreImg2} {vi : V.Img} {R : SepProp} (h : x.lo.toNat + 16 ≤ r.toNat) :
    (ea ↦₃₂ ws) ∗ memRegion (r - 16#64) 8 ∗
      ((StoreCells2 B S img ∗ V.cells S vi ∗ ((S + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
          LitCell S x.lr ∗ ConLecheX86.Prove.F7.LimitCell S x.lim ∗
          memRegion x.lo ((r - 16#64).toNat - x.lo.toNat) ∗ ConLecheX86.F2.Flush.Promote.ScratchCells2 B x.img.limit (x.sus.cur vi)) ∗
        ((r - 8#64) ↦₆₄ sv) ∗ (r ↦₆₄ ra) ∗ R) ⊢
      memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 0) 0 ∗
        ((x.toCallArgs.cells B S img vi r ∗ (ea ↦₃₂ ws)) ∗ R) := by
  rw [memRegion_zero, SepProp.emp_sepConj]
  simp only [ConLecheX86.F2.Prove.Cap16.CallArgs.cells, O_SCR_BASE, area_join_eq h]
  refine SepProp.entails_trans
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
        (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

omit [XHost] in
theorem drop_frame {m : Mem 64} {P R X : SepProp} (h : P ⊢ R ∗ X) (hm : m ⊨ anyHeap ∗ P) :
    m ⊨ anyHeap ∗ R := by
  have h1 : m ⊨ anyHeap ∗ (R ∗ X) := Satisfies.mono (sepConj_mono_right h) hm
  have h2 : m ⊨ anyHeap ∗ (X ∗ R) := by rw [sepConj_comm R X] at h1; exact h1
  rw [← sepConj_assoc] at h2
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h2

/-- **The frame across the call to `cap_promote_go`**: the saved `rdi`, the field cell, this function's own
return cell, and the caller's own frame. None of them is `cap_promote_go`'s business. -/
def Frame {V : Tables2} (x : FieldArgs V) (t : MachineData) (ra : Int64) (R : SepProp) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    ((t.regs.rbx.toBitVec + t.regs.rdi.toBitVec) ↦₃₂ x.h) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R

set_option maxHeartbeats 2000000 in
/-- **`cap_promote_field` meets its contract whenever `cap_promote_go` meets its own.** -/
theorem field_meets_of_go (V : Tables2) {k : Nat} (hk : XInfixAt code k)
    (hgo : (goCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_go")) :
    (fieldC V).Meets 0 (Kraken.Labels.label! "cap_promote_field") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  have hal8 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  obtain ⟨hbx, hdi, himg, hvok, hwf, hsb32, hlr, hscr, hsrc, hlimsb, hnode, hfit, hpz⟩ := hargs
  obtain ⟨hsacc, hvacc, hwfield, harea, hscacc⟩ := hacc
  have hdiv : BitVec.ofNat 64 x.off = t.regs.rdi.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hdi, Nat.mod_eq_of_lt t.regs.rdi.toBitVec.isLt]
  have hea : x.a + BitVec.ofNat 64 x.off = t.regs.rbx.toBitVec + t.regs.rdi.toBitVec := by
    rw [hbx, hdiv]
  rw [hea] at hwfield
  have hslack : x.lo.toNat + 331776 ≤ x.lim.toNat := hfit.1
  have hneed : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := hfit.2
  have h8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hat16 : StackAt 16 t.regs.rsp.toBitVec := harea.guard hneed
  have hat8 : StackAt 8 t.regs.rsp.toBitVec := harea.guard h8
  have hmem' : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
        V.cells t.regs.r14.toBitVec x.vi ∗
        ((t.regs.r14.toBitVec + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
        LitCell t.regs.r14.toBitVec x.lr ∗
        ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
        ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.img.limit (x.sus.cur x.vi)) ∗
        ((t.regs.rbx.toBitVec + t.regs.rdi.toBitVec) ↦₃₂ x.h)) ∗ R) := by
    rw [← hea]; exact hmem
  have hmem2 : t.dmem ⊨ ((t.regs.rbx.toBitVec + t.regs.rdi.toBitVec) ↦₃₂ x.h) ∗
      ((t.regs.r14.toBitVec + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
        V.cells t.regs.r14.toBitVec x.vi ∗
        LitCell t.regs.r14.toBitVec x.lr ∗
        ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
        ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.img.limit (x.sus.cur x.vi)) ∗ R) := by
    refine SepProp.Satisfies.mono ?_ hmem'
    rw [memRegion_zero, SepProp.emp_sepConj]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  have hrdS : RdOK (t.regs.r14.toBitVec + 2048#64) 8 := by
    refine RdOK.within_wr hsacc.1 ?_
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [BitVec.toNat_ofNat]
    lia
  have hrdF : RdOK (t.regs.rbx.toBitVec + t.regs.rdi.toBitVec) 4 := RdOK.of_wr hwfield
  rw [label_addr hk (j := 0) (by rfl)]
  refine runs_of_wpS_cont (s := t) (infix_b0 hk) hmem2 ?_
  xstep 4
  case ht =>
    rename_i hlow
    have hlow' : x.h.toNat < x.sb := by
      simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show x.sb < 2 ^ 64 by lia)] at hlow
      lia
    intro m hm
    rw [label_addr hk (j := ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_field.length) (by rfl)]
    refine runs_of_wpS_cont (infix_b1 hk) hm ?_
    xstep
    case' hrok =>
      show RdOK t.regs.rsp.toBitVec 8
      simpa using hstk.1
    intro m' hm'
    refine Runs.done (Or.inl ⟨rfl, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩,
      ⟨rfl, rfl, rfl, rfl⟩, trivial⟩)
    have hpure : PromotedW x.src x.st x.st x.sb x.h.toNat x.h.toNat ∧ StoreImgOK2 x.st x.img ∧
        V.ok x.st x.img x.vi ∧ V.acc t.regs.r14.toBitVec x.vi ∧ Grow2 x.img x.img ∧
        LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus.old ∧ SrcAgree x.src x.st x.sb ∧
        x.st.decl = x.st.decl ∧
        (∀ (hh : Handle) (v : NodeN), x.st.node? hh = some (.n v) → x.st.node? hh = none →
          F2.Prove.Env.nw x.img.us hh = 0) ∧
        ConLecheX86.F2.Flush.Promote.CacheZero2 x.st x.img.us x.st.top ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us :=
      ⟨PromotedW.of_low hlow', himg, hvok, hvacc, Grow2.refl _, hlr, hscr, hsrc, rfl,
        fun hh v h1 h2 => absurd (h1.symm.trans h2) (Option.some_ne_none _),
        by intro h hP htop; exact absurd htop (Nat.not_lt.mpr hP), hpz⟩
    refine sysv_ret_mem (d := 0) (by lia) (SepProp.Satisfies.mono ?_ hm')
    rw [← hea]
    refine SepProp.entails_trans (ret_ent (V := V) x (r := t.regs.rsp.toBitVec)) ?_
    refine SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left ?_))
    refine SepProp.entails_trans (SepProp.pure_intro hpure) ?_
    intro h hp
    exact ⟨x.st, x.img, x.vi, x.h, hp⟩
  case hf =>
    rename_i hge0
    have hge : x.sb ≤ x.h.toNat := by
      simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show x.sb < 2 ^ 64 by lia)] at hge0
      lia
    rw [memRegion_split_below (n := 8) h8]
    xstep 2
    case' hwok =>
      refine hat8.2.within ?_
      show ((t.regs.rsp.toBitVec - 8#64) - (t.regs.rsp.toBitVec - 8#64)).toNat + 8 ≤ 8 + 8
      rw [BitVec.sub_self]
      decide
    have hrsp8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by
      have := t.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have espr : t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      have := t.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    have hrsp16 : (t.regs.rsp.toBitVec - 8#64 - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 16 := by
      have := t.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hh32 : (BitVec.setWidth 64 x.h).toNat = x.h.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.h.isLt (by lia))]
    have e16b : t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by
      apply BitVec.eq_of_toNat_eq
      have := t.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have harea16 : StackArea x.lo (t.regs.rsp.toBitVec - 8#64 - 8#64) := by
      rw [e16b]; exact harea.below (n := 16) (by lia)
    rw [area_split16 (lo := x.lo) (r := t.regs.rsp.toBitVec) hneed]
    refine X86WP.Mech.wpS_callR' (x := x.toCallArgs) (F := Frame x t ra R) (D := 8)
      (by xtgt) hgo (by lia) (by lia) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
    case hmem =>
      simp only [goCallC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        O_SCR_BASE, Frame]
      rw [show (t.regs.rsp.toBitVec - 8#64 - 8 : BitVec 64) = t.regs.rsp.toBitVec - 8#64 - 8#64 from rfl]
      xent
    case hal =>
      show (t.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hrsp8]; lia
    case hdf => exact hdf
    case hargs =>
      simp only [goCallC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨himg, hvok, hwf, hsb32, hlr, hscr, hsrc, hlimsb, by rw [hh32]; exact x.h.isLt,
        by rw [hh32]; exact hge,
        by rw [hh32]; exact (hnode hge).1, by rw [hh32]; exact (hnode hge).2, ⟨hslack, ?_⟩, hpz⟩
      show x.lo.toNat + needGo ≤ (t.regs.rsp.toBitVec - 8#64 - 8#64).toNat
      have : needGo = 0 := rfl
      rw [hrsp16]; lia
    case hacc =>
      show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧
        V.acc t.regs.r14.toBitVec x.vi ∧ StackArea x.lo (t.regs.rsp.toBitVec - 8#64 - 8#64) ∧
        ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus.old
      exact ⟨hsacc, hvacc, harea16, hscacc⟩
    case hstk =>
      show StackAt 0 (t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 8)
      have e : t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 8
          = t.regs.rsp.toBitVec - 8#64 - 8#64 := rfl
      rw [e]
      exact harea16.guard (by rw [hrsp16]; lia)
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inr ⟨?_, ?_⟩)
      · exact ConLecheX86.Prove.Exit.GiveUpAt.trans hends rfl rfl ⟨rfl, rfl, rfl, rfl⟩
      · exact drop_frame (by simp only [Frame]; xent) hm'
    case hret =>
      intro s' hres
      simp only [goCallC]
      refine wpS_open3' (fun st' img' vi' hφ => ?_)
      obtain ⟨hpr, hok', hvok', hvacc', hgrow, hlr', hscr', hsrc', hdecl', hnw', hcz', hpz'⟩ := hφ
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hpr hvacc'
      rw [hh32] at hpr
      simp only [ConLecheX86.F2.Prove.Cap16.CallArgs.cells, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        O_SCR_BASE, Frame]
      xstep 2
      case' hrok =>
        show RdOK (t.regs.rsp.toBitVec - 8#64) 8
        refine hat8.1.within ?_
        show ((t.regs.rsp.toBitVec - 8#64) - (t.regs.rsp.toBitVec - BitVec.ofNat 64 8)).toNat + 8 ≤ 8 + 8
        rw [BitVec.sub_self]
        decide
      intro m2 hm2
      refine wp_nil (runs_of_wpS_cont (infix_b1 hk) hm2 ?_)
      xstep
      case' hrok =>
        show RdOK t.regs.rsp.toBitVec 8
        simpa using hstk.1
      intro m3 hm3
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres
      refine Runs.done (Or.inl ⟨rfl, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩,
        ⟨rfl, rfl, rfl, rfl⟩, trivial⟩)
      have hpure : PromotedW x.src x.st st' x.sb x.h.toNat
            (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat ∧
          StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧
          Grow2 x.img img' ∧ LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.sus.old ∧
          SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
          (∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → x.st.node? hh = none →
            F2.Prove.Env.nw img'.us hh = 0) ∧
          ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧ ConLecheX86.Model.Store.PadsOK2 st' img'.us := by
        refine ⟨promotedW_of_promoted hge ?_, hok', hvok', hvacc', hgrow, hlr', hscr', hsrc', hdecl',
          hnw', hcz', hpz'⟩
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hres]
        exact hpr
      refine sysv_ret_mem (d := 0) (by lia) (SepProp.Satisfies.mono ?_ hm3)
      rw [← hea]
      refine SepProp.entails_trans (ret_ent_call (V := V) x (r := t.regs.rsp.toBitVec) hneed) ?_
      refine SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left ?_))
      refine SepProp.entails_trans (SepProp.pure_intro hpure) ?_
      intro h hp
      exact ⟨st', img', vi', BitVec.setWidth 32 s'.regs.rax.toBitVec, hp⟩

/-- **`cap_promote_field` meets `fieldC`**, with `cap_promote_go`'s own `Meets` as its premise. The caller is
`cap_promote` itself; no walker takes it. -/
theorem fieldMeets (V : Tables2) {k : Nat} (hk : XInfixAt code k)
    (hgo : (goCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_go")) :
    (fieldC V).Meets 0 (Kraken.Labels.label! "cap_promote_field") :=
  field_meets_of_go V hk hgo

end ConLecheX86.F2.Prove.Cap16.Field
