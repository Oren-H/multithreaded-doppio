import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.Prove.F11.G0.PiBinders
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.Bits
import X86WP.Loop.Tactic
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.G0.PiBinders
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.F2.Prove.F11.G0.PiBindersCode (code)
open ConLecheX86.Prove.F11.WalkPureAux (lt3)
open ConLecheX86.Prove.F11.G0.PiBinders (piBindP piBindP_pi piBindP_other piBinders_core)

variable {σ : Type} [IndCtx σ]

/-! ## The node facts, second form -/

open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 StoreImg2)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)
open ConLecheX86.Prove.F11.G0.PiResult (tag_pi_iff)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

/-- The tag byte of a 32-bit unit. -/
theorem tag_byte32 (w : BitVec 32) : (BitVec.setWidth 8 w).toNat = w.toNat % 256 := by
  simp [BitVec.toNat_setWidth]

/-- A node of the arena (second form): its tag byte (the low byte of unit `h`), its fields, its place
(`h + 3 ≤ |us|`, `|us| ≤ 2^32`). -/
theorem node_facts {st : Store} {img : StoreImg2} (har : ConLecheX86.F2.Prove.F11.G0.ArenaR st img) {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) :
    (img.us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) ∧ FieldsOK2 img.us h (.e v) ∧
      1 ≤ h ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  obtain ⟨hwf, hao⟩ := har
  have hsp := ConLecheX86.F2.Prove.F11.viewE_span hwf hao hv
  have h3 := ConLecheX86.Prove.F11.words_e_ge v
  have hu := Node.words_le_units (Node.e v)
  have hcap := hwf.cap_le
  have hlen := hao.len
  have hsp2 := hsp.2
  simp only [Handle] at *
  refine ⟨ConLecheX86.F2.Prove.F11.viewE_tag hao hv, ConLecheX86.F2.Prove.F11.viewE_fields hao hv, hsp.1,
    by omega, by omega⟩

/-! ## The cut table -/

variable [XHost]

inductive Cut | entry | loop (cur : Nat) (pre : List Handle)

/-- The argument `e` (`rdi` at the call). -/
abbrev eArg (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat

/-- What holds at the loop head: `rdi` = the current node `cur`, `r8` = the old top, `r9` = `p` = the old top plus
4 bytes per domain read (`pre`); the model's value is `pre` then the value at `cur`. -/
def LoopRegs (x : ConLecheX86.F2.Prove.F11.G0.LArgs σ) (t : MachineData) (cur : Nat) (pre : List Handle)
    (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec.toNat = cur ∧ s.regs.r8.toBitVec = x.top ∧
  s.regs.r9.toBitVec.toNat = x.top.toNat + 4 * pre.length ∧ x.top.toNat + 4 * pre.length ≤ x.lim.toNat ∧
  IbRoomOK x.base x.top x.lim ∧
  piBindP (IndCtx.store x.s) (eArg t) =
    (pre ++ (piBindP (IndCtx.store x.s) cur).1, (piBindP (IndCtx.store x.s) cur).2) ∧
  piBinders coreWalkFuel (eArg t) x.s = .ok (piBindP (IndCtx.store x.s) (eArg t), x.s) ∧
  ((IndCtx.store x.s).viewE? cur).isSome ∧ ConLecheX86.F2.Prove.F11.G0.ArenaR (IndCtx.store x.s) x.img

/-- The access facts at the loop head. -/
def LoopAcc (x : ConLecheX86.F2.Prove.F11.G0.LArgs σ) (s : MachineData) : Prop :=
  RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ WrOK (s.regs.r14.toBitVec + 944#64) 8 ∧
  RdOK (s.regs.r14.toBitVec + 952#64) 8 ∧ WrOK x.top (x.lim.toNat - x.top.toNat) ∧ RdOK s.regs.rsp.toBitVec 8

/-- The memory at the loop head: the arena, the three room words (the top word still the old top), the list `pre`
at the old top, the free room from `p` = `r9`. -/
def LoopMem (x : ConLecheX86.F2.Prove.F11.G0.LArgs σ) (pre : List Handle) (s : MachineData) : SepProp :=
  (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 936#64) ↦₆₄ x.base) ∗
    ((s.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗ ((s.regs.r14.toBitVec + 952#64) ↦₆₄ x.lim) ∗
    IbList x.top (G0.cells32 pre) ∗ memRegion s.regs.r9.toBitVec (x.lim.toNat - x.top.toNat - 4 * pre.length)

def cuts (x : ConLecheX86.F2.Prove.F11.G0.LArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_pi_binders" | .loop _ _ => "ib_pi_binders__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ (ConLecheX86.F2.Prove.F11.G0.piBindersC σ).args x s ∧
        (ConLecheX86.F2.Prove.F11.G0.piBindersC σ).acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop cur pre => fun s => LoopRegs x t cur pre s ∧ LoopAcc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((ConLecheX86.F2.Prove.F11.G0.piBindersC σ).pre x t.noMem ∗ R))
    | .loop _ pre => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (LoopMem x pre s ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop cur _ => fun _ => cur

/-- A return of `ib_pi_binders`. -/
theorem pb_ret {x : ConLecheX86.F2.Prove.F11.G0.LArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData}
    {bs : List Handle} {r : Handle}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : piBinders coreWalkFuel t.regs.rdi.toBitVec.toNat x.s = .ok ((bs, r), x.s))
    (hax : st.regs.rax.toBitVec.toNat = r) (hdx : st.regs.rdx.toBitVec = x.top)
    (hcx : st.regs.rcx.toBitVec.toNat = bs.length)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗
        G0.IbOut t.regs.r14.toBitVec x.base x.top x.lim bs) ∗ R)) :
    (ConLecheX86.F2.Prove.F11.G0.piBindersC σ).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨bs, r, hrun, hax, hdx, hcx⟩⟩
  apply sysv_ret_mem (by omega)
  simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, ConLecheX86.F2.Prove.F11.G0.Arena, BitVec.sub_zero,
    memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro bs)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro r)
  exact SepProp.pure_intro hrun

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : ConLecheX86.F2.Prove.F11.G0.LArgs σ) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((ConLecheX86.F2.Prove.F11.G0.piBindersC σ).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, ⟨har, hlive, hok⟩, ⟨hacc, hr936, hw944, hr952, hwtop⟩, hrS⟩ := hpre
  have hacc' : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hacc
  have hr944 := RdOK.of_wr hw944
  simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, ConLecheX86.F2.Prove.F11.G0.LCells,
    ConLecheX86.F2.Prove.F11.G0.Arena, IbRoom, MachineData.noMem] at hmem ⊢
  rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1]
  rw [hdi] at hlive
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨-, -, -, h3, h32⟩ := node_facts har hv
  xrun hk
  xcut (.loop (eArg t) [])
  · refine ⟨⟨hsp, hsaved, hdf, hkept, by rw [hdi], rfl, by simp, by have := hok.le2; simp; omega, hok,
      by simp, piBinders_core har.1.toWF hlive (by show t.regs.rdi.toBitVec.toNat < 2 ^ 32; omega), hlive, har⟩,
      hacc', hw944, hr952, hwtop, hrS⟩
  · simp only [LoopMem, G0.cells32, List.map_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero, IbList,
      X86WP.Heap.pointsToWords32_nil, SepProp.emp_sepConj]
    xsep hm
  · show eArg t < 2 ^ 64; exact BitVec.isLt _

set_option maxHeartbeats 1000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : ConLecheX86.F2.Prove.F11.G0.LArgs σ) (R : SepProp)
    (ra : Int64) (t : MachineData) (cur : Nat) (pre : List Handle) :
    (cuts x R ra t).Region ((ConLecheX86.F2.Prove.F11.G0.piBindersC σ).Outcome 0 x R ra t) (.loop cur pre) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hr8, hr9, hroom, hok, hval, hrun, hlive, har⟩,
    ⟨hacc, hw944, hr952, hwtop, hrS⟩⟩ := hpre
  have hr944 := RdOK.of_wr hw944
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, hfl, h1, h3, h32⟩ := node_facts har hv
  have hdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hdi2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
  simp only [LoopMem] at hmem ⊢
  have hlim := x.lim.isLt
  have htop8 := hok.al_top
  have hlim8 := hok.al_lim
  have hle1 := hok.le2
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  ·
    have hnr : BitVec.ult (x.lim - s.regs.r9.toBitVec) 4#64 = false := by assumption
    have hb : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 7#8 := by assumption
    have hsub : (x.lim - s.regs.r9.toBitVec).toNat = x.lim.toNat - s.regs.r9.toBitVec.toNat := by
      rw [BitVec.toNat_sub]; omega
    have h4 : 4 ≤ x.lim.toNat - x.top.toNat - 4 * pre.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hsub, BitVec.toNat_ofNat] at hnr; omega
    rw [hdi] at hb
    have h7 : ConLecheX86.Prove.Store.tagOf (.e v) = 7 := by
      rw [← htag]; have := congrArg BitVec.toNat hb; rw [tag_byte32] at this; exact this
    obtain ⟨ty, b, rfl⟩ := (tag_pi_iff v).mp h7
    have hw1 : x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 ty := hfl.1
    have hw2 : x.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 b := hfl.2
    obtain ⟨-, hlb, hty3, hb3⟩ := ConLecheX86.Prove.F11.echild2 har.1.toWF hv (Or.inr (Or.inr rfl))
    simp only [Handle] at hty3 hb3
    rw [show x.lim.toNat - x.top.toNat - 4 * pre.length =
        4 + (x.lim.toNat - x.top.toNat - 4 * pre.length - 4) by omega, memRegion_split _ 4 _ (by omega)]
    xrun hk
    have hr9e : x.top + BitVec.ofNat 64 (4 * pre.length) = s.regs.r9.toBitVec := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, hr9]; omega
    xcut (.loop b (pre ++ [ty]))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ?_, hr8, ?_, ?_, hok, ?_, hrun, hlb, har⟩, hacc, hw944, hr952, hwtop, hrS⟩
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = b
        rw [hdi, hw2, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      · show (s.regs.r9.toBitVec + 4#64).toNat = _
        rw [BitVec.toNat_add, hr9, List.length_append, List.length_singleton, BitVec.toNat_ofNat]; omega
      · rw [List.length_append, List.length_singleton]; omega
      · rw [hval, piBindP_pi hv (lt3 hb3)]; simp
    · simp only [LoopMem, IbList, G0.cells32, List.map_append, List.map_cons, List.map_nil, List.length_append,
        List.length_cons, List.length_nil, X86WP.Heap.WordList.words32_append, X86WP.Heap.pointsToWords32_cons,
        X86WP.Heap.pointsToWords32_nil, SepProp.sepConj_emp, List.length_map]
      rw [hr9e, show x.lim.toNat - x.top.toNat - 4 * (pre.length + (0 + 1)) =
        x.lim.toNat - x.top.toNat - 4 * pre.length - 4 by omega]
      simp only [IbList, G0.cells32] at hm
      rw [hdi, hw1] at hm
      xsep hm
    · exact lt3 hb3
  ·
    have hb : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 7#8) = false := by
      assumption
    rw [hdi] at hb
    have hna : ∀ ty b, v ≠ .forallE ty b := by
      rintro ty b rfl
      have h8 : BitVec.setWidth 8 (x.img.us.getD cur 0#32) = 7#8 := by
        apply BitVec.eq_of_toNat_eq; rw [tag_byte32]; exact htag
      rw [h8] at hb; exact absurd hb (by decide)
    rw [piBindP_other hv hna, List.append_nil] at hval
    have hr9e : s.regs.r9.toBitVec = x.top + BitVec.ofNat 64 (4 * pre.length) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, hr9]; omega
    have hr8l : round8 (4 * pre.length) ≤ x.lim.toNat - x.top.toNat := by
      rw [ConLecheX86.Prove.F11.G0.PiBinders.round8_4]; omega
    have hp : (s.regs.r9.toBitVec &&& 4#64) + s.regs.r9.toBitVec =
        x.top + BitVec.ofNat 64 (round8 (4 * pre.length)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ConLecheX86.Prove.F11.G0.PiBinders.and4_toNat _ (by omega), BitVec.toNat_add,
        BitVec.toNat_ofNat, ConLecheX86.Prove.F11.G0.PiBinders.round8_4, hr9]
      omega
    have htr : (x.top + BitVec.ofNat 64 (round8 (4 * pre.length))).toNat =
        x.top.toNat + round8 (4 * pre.length) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have eaddr : x.top + BitVec.ofNat 64 (4 * pre.length) +
        BitVec.ofNat 64 (round8 (4 * pre.length) - 4 * pre.length) =
        x.top + BitVec.ofNat 64 (round8 (4 * pre.length)) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2; rw [ConLecheX86.Prove.F11.G0.PiBinders.round8_4]; omega
    have hsplit : memRegion s.regs.r9.toBitVec (x.lim.toNat - x.top.toNat - 4 * pre.length) =
        memRegion (x.top + BitVec.ofNat 64 (4 * pre.length)) (round8 (4 * pre.length) - 4 * pre.length) ∗
          memRegion (x.top + BitVec.ofNat 64 (round8 (4 * pre.length)))
            (x.lim.toNat - (x.top + BitVec.ofNat 64 (round8 (4 * pre.length))).toNat) := by
      rw [hr9e, show x.lim.toNat - x.top.toNat - 4 * pre.length =
          (round8 (4 * pre.length) - 4 * pre.length) +
            (x.lim.toNat - x.top.toNat - 4 * pre.length - (round8 (4 * pre.length) - 4 * pre.length)) by
          rw [ConLecheX86.Prove.F11.G0.PiBinders.round8_4] at hr8l ⊢; omega,
        memRegion_split _ _ _ (by omega), eaddr, htr]
      congr 2; rw [ConLecheX86.Prove.F11.G0.PiBinders.round8_4] at hr8l ⊢; omega
    xend
    rw [hp, hsplit] at hm
    refine pb_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (hrun.trans (by rw [hval])) ?_ ?_ ?_ ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = cur
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; omega
    · exact hr8
    · show ((s.regs.r9.toBitVec - s.regs.r8.toBitVec) >>> 2).toNat = pre.length
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, hr8, hr9, Nat.shiftRight_eq_div_pow]; omega
    · show m ⊨ _
      have hok0 : IbRoomOK x.base (x.top + BitVec.ofNat 64 (round8 (4 * pre.length))) x.lim := by
        have h1 := hok.le1; have h2 := hok.le2; have h3 := hok.al_top; have h4 := hok.al_lim
        refine ⟨?_, ?_, ?_, h4⟩ <;> rw [htr] <;>
          rw [ConLecheX86.Prove.F11.G0.PiBinders.round8_4] at hr8l ⊢ <;> omega
      have hok' : G0.IbRoomGrow x.base x.top (round8 (4 * pre.length)) x.lim :=
        ⟨hok0, by have h := hok0.le2; rw [htr] at h; exact h⟩
      simp only [G0.IbOut, X86WP.Heap.pure_sepConj_of_true hok', IbRoom, IbList, G0.cells32]
      rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
      simp only [IbList, G0.cells32] at hm
      xsep hm

theorem ib_pi_binders_meets_code {k : Nat} (hk : XInfixAt code k) :
    (ConLecheX86.F2.Prove.F11.G0.piBindersC σ).Meets 0 (Kraken.Labels.label! "ib_pi_binders") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop cur pre => r_loop hk x R ra t cur pre)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

theorem ib_pi_binders_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_pi_binders k) :
    (ConLecheX86.F2.Prove.F11.G0.piBindersC σ).Meets 0 (Kraken.Labels.label! "ib_pi_binders") :=
  ib_pi_binders_meets_code (ConLecheX86.F2.Prove.F11.G0.PiBindersCode.code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F11.G0.PiBinders
