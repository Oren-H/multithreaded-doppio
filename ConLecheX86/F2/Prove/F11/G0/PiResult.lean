import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.G0.PiResult
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.F2.Prove.F11.G0.StripCode (code)
open ConLecheX86.Prove.F11.WalkPureAux (kids lt3 lt_fuel fuel_lt ok_bind)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewBind_apply)

/-- The body after every leading `forallE` of the term at `h` (M4b `piResult`'s value). -/
def piResP (st : Store) (h : Handle) : Handle :=
  match st.viewE? h with
  | some (.forallE _ b) => if hc : b < h then piResP st b else h
  | _ => h
termination_by h
decreasing_by exact hc

theorem piResP_pi {st : Store} {h ty b : Handle} (hv : st.viewE? h = some (.forallE ty b)) (hb : b < h) :
    piResP st h = piResP st b := by
  rw [piResP.eq_1, hv]; exact dite_eq_left hb

theorem piResP_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ ty b, v ≠ .forallE ty b) : piResP st h = h := by
  rw [piResP.eq_1, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

variable {σ : Type} [IndCtx σ]

/-- **M4b's `piResult` is total** on an expression node of a well-formed store below `3 * fuel`: it answers the
memo-free value and leaves the state as it was. -/
theorem piResult_runP {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle),
    ((IndCtx.store s).viewE? h).isSome = true → h < 3 * fuel →
    (piResult (σ := σ) fuel h) s = .ok (piResP (IndCtx.store s) h, s)
  | 0, h, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, hvs, hlt => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := kids hwf hv
    have e1 : (piResult (σ := σ) (fuel + 1) h) s = ((tagOf h : AM σ ETag) s) >>= fun p =>
        (if p.1 == ETag.forallE then do
          match ← viewBind h with
          | none => failDanglingE
          | some (_, b) => piResult fuel b
        else pure h : AM σ Handle) p.2 := rfl
    rw [e1, ExprOpsAux.tagOf_apply, hv]
    simp only []
    rw [ok_bind]
    cases w with
    | forallE ty b =>
      obtain ⟨-, ⟨hb, hb3⟩⟩ := hk
      rw [piResP_pi hv (lt3 hb3)]
      have e2 : ((do
          match ← viewBind h with
          | none => failDanglingE
          | some (_, b) => piResult fuel b : AM σ Handle)) s =
          ((viewBind h : AM σ (Option (Handle × Handle))) s) >>= fun p =>
            (match p.1 with
            | none => failDanglingE
            | some (_, b) => piResult fuel b : AM σ Handle) p.2 := rfl
      simp only [ConLecheX86.Link.Ind.Facts.ExprOpsAux.tagV, beq_self_eq_true, ↓reduceIte]
      rw [e2, ExprOpsAux.viewBind_apply, hv]
      simp only []
      rw [ok_bind]
      exact piResult_runP hwf fuel b hb (fuel_lt hb3 hlt)
    | bvar _ => rw [piResP_other hv (by intro _ _ h; cases h)]; rfl
    | fvar _ _ => rw [piResP_other hv (by intro _ _ h; cases h)]; rfl
    | sort _ => rw [piResP_other hv (by intro _ _ h; cases h)]; rfl
    | const _ _ => rw [piResP_other hv (by intro _ _ h; cases h)]; rfl
    | app _ _ => rw [piResP_other hv (by intro _ _ h; cases h)]; rfl
    | lam _ _ => rw [piResP_other hv (by intro _ _ h; cases h)]; rfl
    | letE _ _ _ => rw [piResP_other hv (by intro _ _ h; cases h)]; rfl
    | natLit _ => rw [piResP_other hv (by intro _ _ h; cases h)]; rfl
    | strLit _ => rw [piResP_other hv (by intro _ _ h; cases h)]; rfl
    | proj _ _ _ => rw [piResP_other hv (by intro _ _ h; cases h)]; rfl

/-- At the contract's fuel: `e < 2^32`. -/
theorem piResult_core {s : σ} (hwf : (IndCtx.store s).WF) {e : Handle}
    (hv : ((IndCtx.store s).viewE? e).isSome = true) (h32 : e < 2 ^ 32) :
    (piResult (σ := σ) coreWalkFuel e) s = .ok (piResP (IndCtx.store s) e, s) :=
  piResult_runP hwf coreWalkFuel e hv (lt_fuel h32)

/-! ## The arena: a node's tag byte and word 1 -/

open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 pack fld pack_toNat)
open ConLecheX86.F2.Prove.F11 (viewE_tag viewE_fields viewE_span)
open ConLecheX86.Prove.F11 (words_e_ge)

theorem tag_pi_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 7 ↔ ∃ ty b, v = .forallE ty b := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

/-- A node of the arena: its tag byte, its word 1, its place (`h + 3 ≤ |ws|`, `h < 2^32`). -/
theorem node_facts {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2} (har : ConLecheX86.F2.Prove.F11.G0.ArenaR st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (img.us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) ∧ FieldsOK2 img.us h (.e v) ∧
      1 ≤ h ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  obtain ⟨hwf, hao⟩ := har
  have hsp := viewE_span hwf hao hv
  have h3 : 3 ≤ (Node.e v).units := Nat.le_trans (words_e_ge v) (Node.words_le_units _)
  have hcap := hwf.cap_le
  have hlen := hao.len
  have hsp2 := hsp.2
  simp only [Handle] at *
  refine ⟨viewE_tag hao hv, viewE_fields hao hv, hsp.1, by omega, by omega⟩

theorem tag_byte (w : BitVec 32) : (BitVec.setWidth 8 w).toNat = w.toNat % 256 := by
  simp [BitVec.toNat_setWidth]

/-! ## The cut table -/

variable [XHost]

inductive Cut | entry | loop (cur : Nat)

/-- The argument `e` (the low half of `rdi` at the call). -/
abbrev eArg (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat % 2 ^ 32

/-- What holds at the loop head: `rax` = the current node `cur`; the model's run answers `piResP st cur`. -/
def LoopRegs (x : ConLecheX86.F2.Prove.F11.G0.RArgs σ) (t : MachineData) (cur : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rax.toBitVec.toNat = cur ∧
  piResult coreWalkFuel (eArg t) x.s = .ok (piResP (IndCtx.store x.s) cur, x.s) ∧
  ((IndCtx.store x.s).viewE? cur).isSome

def cuts (x : ConLecheX86.F2.Prove.F11.G0.RArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_pi_result" | .loop _ => "ib_pi_result__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ (ConLecheX86.F2.Prove.F11.G0.piResultC σ).args x s ∧ (ConLecheX86.F2.Prove.F11.G0.piResultC σ).acc x s ∧
        RdOK s.regs.rsp.toBitVec 8
    | .loop cur => fun s => LoopRegs x t cur s ∧ ConLecheX86.F2.Prove.F11.G0.ArenaR (IndCtx.store x.s) x.img ∧
        RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ConLecheX86.F2.Prove.F11.G0.piResultC σ).pre x t.noMem ∗ R))
    | .loop _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((s.regs.r15.toBitVec ↦₃₂* x.img.us) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop cur => fun _ => cur

/-- A return of `ib_pi_result`. -/
theorem pr_ret {x : ConLecheX86.F2.Prove.F11.G0.RArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (ConLecheX86.F2.Prove.F11.G0.piResultC σ).res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.r15.toBitVec ↦₃₂* x.img.us) ∗ R)) :
    (ConLecheX86.F2.Prove.F11.G0.piResultC σ).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [ConLecheX86.F2.Prove.F11.G0.piResultC, ConLecheX86.F2.Prove.F11.G0.Arena, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)) hm

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : ConLecheX86.F2.Prove.F11.G0.RArgs σ) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x R ra t).Region ((ConLecheX86.F2.Prove.F11.G0.piResultC σ).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, ⟨har, hlive⟩, hacc, hrS⟩ := hpre
  have hacc' : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hacc
  simp only [ConLecheX86.F2.Prove.F11.G0.piResultC, ConLecheX86.F2.Prove.F11.G0.Arena, MachineData.noMem]
  rw [← hsaved.2.2.2.2.2]
  rw [hdi] at hlive
  xrun hk
  xcut (.loop (eArg t))
  · refine ⟨⟨hsp, hsaved, hdf, hkept, ?_, ?_, hlive⟩, har, hacc', hrS⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = eArg t
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; unfold eArg; omega
    · exact piResult_core har.1.toWF hlive (Nat.mod_lt _ (by decide))
  · xsep hm
  · show eArg t < 2 ^ 64; unfold eArg; omega

set_option maxHeartbeats 1000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : ConLecheX86.F2.Prove.F11.G0.RArgs σ) (R : SepProp) (ra : Int64)
    (t : MachineData) (cur : Nat) : (cuts x R ra t).Region ((ConLecheX86.F2.Prove.F11.G0.piResultC σ).Outcome 0 x R ra t) (.loop cur) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hax, hrun, hlive⟩, har, hacc, hrS⟩ := hpre
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, hfl, h1, h3, h32⟩ := node_facts har hv
  have hax' : s.regs.rax.toBitVec.toNat < x.img.us.length := by omega
  xrun hk
  ·
    have hb : BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 7#8 := by assumption
    rw [hax] at hb
    have h7 : ConLecheX86.Prove.Store.tagOf (.e v) = 7 := by
      rw [← htag]; have := congrArg BitVec.toNat hb; rw [tag_byte] at this; exact this
    obtain ⟨ty, b, rfl⟩ := (tag_pi_iff v).mp h7
    have hw1 : x.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 b := hfl.2
    obtain ⟨-, hlb, hty3, hb3⟩ := ConLecheX86.Prove.F11.echild2 har.1.toWF hv (Or.inr (Or.inr rfl))
    simp only [Handle] at hty3 hb3
    xrun hk
    xcut (.loop b)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ?_, ?_, hlb⟩, har, hacc, hrS⟩
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = b
        rw [hax, hw1, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      · rw [hrun, piResP_pi hv (lt3 hb3)]
    · xsep hm
    · exact lt3 hb3
  ·
    have hb : (BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) == 7#8) = false := by
      assumption
    rw [hax] at hb
    have hna : ∀ ty b, v ≠ .forallE ty b := by
      rintro ty b rfl
      have h8 : BitVec.setWidth 8 (x.img.us.getD cur 0#32) = 7#8 := by
        apply BitVec.eq_of_toNat_eq; rw [tag_byte]; exact htag
      rw [h8] at hb; exact absurd hb (by decide)
    xend
    refine pr_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · exact ⟨cur, hrun.trans (by rw [piResP_other hv hna]), hax⟩
    · show m ⊨ _
      rw [hsp, hsaved.2.2.2.2.2] at hm
      exact hm

/-- **`ib_pi_result` meets `piResultC σ`** on every host that holds the file's code, at every placement `k`. -/
theorem ib_pi_result_meets_code {k : Nat} (hk : XInfixAt code k) :
    (ConLecheX86.F2.Prove.F11.G0.piResultC σ).Meets 0 (Kraken.Labels.label! "ib_pi_result") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop cur => r_loop hk x R ra t cur)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-- **`ib_pi_result`, the pinned text**: the code the reader reads
from the file, placed anywhere in any host program, meets `G0.piResultC σ` with reservation 0, for every model
state type `σ` with `[IndCtx σ]`. -/
theorem ib_pi_result_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (ConLecheX86.F2.Prove.F11.G0.piResultC σ).Meets 0 (Kraken.Labels.label! "ib_pi_result") :=
  ib_pi_result_meets_code (F2.Prove.F11.G0.StripCode.code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F11.G0.PiResult
