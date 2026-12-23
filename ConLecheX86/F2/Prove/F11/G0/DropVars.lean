import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G0.Code2
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Facts.ExprOps
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.F2.M3a.Inst1LinkWF2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G0.DropVars
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.F2.Prove.F11.G0

/-! ## The model -/

section Model
variable {σ : Type} [IndCtx σ]

theorem bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {a : α}
    (hx : x s = .ok (a, s')) : (x >>= f) s = f a s' := by
  show (do let (a, s) ← x s; f a s : Except Exit (β × σ)) = _
  rw [hx]; rfl

theorem edv_zero (e : Handle) (s : σ) : exprDropVarsF2 0 e s = .ok (e, s) := rfl

theorem edv_step {m : Nat} {e z so r : Handle} {s s1 s2 s3 : σ}
    (h1 : (zeroLevelF2 : AM σ Handle) s = .ok (z, s1)) (h2 : (internSortEF2 z : AM σ Handle) s1 = .ok (so, s2))
    (h3 : (instantiate1FastF2 coreWalkFuel e so 0 : AM σ Handle) s2 = .ok (r, s3)) :
    exprDropVarsF2 (m + 1) e s = exprDropVarsF2 m r s3 := by
  show (zeroLevelF2 >>= fun z => internSortEF2 z >>= fun s0 =>
    instantiate1FastF2 coreWalkFuel e s0 0 >>= fun r => exprDropVarsF2 m r) s = _
  rw [bind_run h1, bind_run h2, bind_run h3]

theorem node_lt32 {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hn : st.node? h = some v) : h < 2 ^ 32 := by
  unfold Store.node? at hn
  cases he : st.nodes[h]? with
  | none => rw [he] at hn; cases hn
  | some ent =>
    exact Nat.lt_of_lt_of_le (hwf.lt_top he) (Nat.le_trans hwf.top_le hwf.cap_le)

theorem dec_lt32 {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeE h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Prove.F11.viewE_of_decodeE hd)
  exact node_lt32 hwf (ConLecheX86.Prove.F11.node_of_viewE hv)

variable [ConLecheX86.Link.Ind.IndLaw σ]

theorem zl_ok {s s1 : σ} {z : Handle} (hwf : (IndCtx.store s).WF2)
    (h : (zeroLevelF2 : AM σ Handle) s = .ok (z, s1)) :
    (IndCtx.store s1).WF2 ∧ (IndCtx.store s).Ext (IndCtx.store s1) ∧ (IndCtx.store s1).decodeL z = some .zero ∧
      z < 2 ^ 32 := by
  obtain ⟨st', hi, rfl⟩ := ConLecheX86.Link.Ind.Facts.ExprOpsAux.intern_okF2 (v := .l .zero) h
  rw [(ConLecheX86.Link.Ind.hI (σ := σ)).store_set]
  obtain ⟨hwf', hX, hN, -⟩ := ConLecheX86.Link.intern2_spec_WF2 (v := .l .zero) hwf trivial hi
  exact ⟨hwf', hX, (ConLecheX86.Link.mkLZero2_spec_WF2 hwf hi).2.2, node_lt32 hwf'.toWF hN⟩

theorem so_ok {s s1 : σ} {u h : Handle} {lu : ConLeche.Level} (hwf : (IndCtx.store s).WF2)
    (hu : (IndCtx.store s).decodeL u = some lu) (hr : (internSortEF2 u : AM σ Handle) s = .ok (h, s1)) :
    (IndCtx.store s1).WF2 ∧ (IndCtx.store s).Ext (IndCtx.store s1) ∧
      (IndCtx.store s1).decodeE h = some (.sort lu) ∧ h < 2 ^ 32 := by
  obtain ⟨st', hi, rfl⟩ := ConLecheX86.Link.Ind.Facts.ExprOpsAux.intern_okF2 (v := .e (.sort u)) hr
  rw [(ConLecheX86.Link.Ind.hI (σ := σ)).store_set]
  obtain ⟨hwf', hX, hd⟩ := ConLecheX86.Link.mkSort2_spec_WF2 hwf hu hi
  exact ⟨hwf', hX, hd, dec_lt32 hwf'.toWF (by rw [hd]; rfl)⟩

def Inst1WF2 : Prop :=
  ∀ {st st' : Store} {e v r : Handle} {E V : ConLeche.Expr} {d : Nat}, st.WF2 → st.decodeE e = some E →
    st.decodeE v = some V → inst1WF2 st e v d = some (r, st') →
    st'.WF2 ∧ st.Ext st' ∧ st'.decodeE r = some (E.instantiate1 V d)

theorem i1_ok (hI1 : Inst1WF2) {s s1 : σ} {e v r : Handle} {E V : ConLeche.Expr} {d : Nat}
    (hwf : (IndCtx.store s).WF2)
    (he : (IndCtx.store s).decodeE e = some E) (hv : (IndCtx.store s).decodeE v = some V)
    (hr : (instantiate1FastF2 coreWalkFuel e v d : AM σ Handle) s = .ok (r, s1)) :
    (IndCtx.store s1).WF2 ∧ (IndCtx.store s).Ext (IndCtx.store s1) ∧
      ((IndCtx.store s1).decodeE r).isSome ∧ r < 2 ^ 32 := by
  obtain ⟨st', hf, rfl⟩ := ConLecheX86.Link.Ind.Facts.ExprOpsAux.runStoreW_ok hr
  rw [(ConLecheX86.Link.Ind.hI (σ := σ)).store_set]
  obtain ⟨hwf', hX, hd⟩ := hI1 hwf he hv hf
  exact ⟨hwf', hX, by rw [hd]; rfl, dec_lt32 hwf'.toWF (by rw [hd]; rfl)⟩

end Model

/-! ## The machine -/

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of)
open ConLecheX86.F2.Prove.F11.G0.DropVarsCode (code)

inductive Cut (σ : Type) (W : SView) | entry | loop (sc : σ) (wc : W.Img)

variable [XHost]

/-- The memory at the loop head, at the cut's own `rsp` `r` (the entry's `- 24`). -/
def LoopMem {σ : Type} {W : SView} (x : WArgs σ W) (R : SepProp) (ra : Int64) (t : MachineData) (wc : W.Img)
    (r : BitVec 64) : SepProp :=
  ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
    memRegion x.lo ((r - 8#64).toNat - x.lo.toNat) ∗
    (W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec wc ∗ R)

def LoopPre {σ : Type} [IndCtx σ] {W : SView} (x : WArgs σ W) (t : MachineData) (sc : σ) (wc : W.Img)
    (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧
  W.ok (IndCtx.store sc) wc ∧ (IndCtx.store sc).WF2 ∧ ((IndCtx.store sc).decodeE s.regs.rbp.toBitVec.toNat).isSome ∧
  s.regs.rbp.toBitVec.toNat < 2 ^ 32 ∧ W.lok wc x.lo ∧ W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec wc ∧
  x.lo.toNat + 32 + W.need ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  exprDropVarsF2 t.regs.rdi.toBitVec.toNat (t.regs.rsi.toBitVec.toNat % 2 ^ 32) x.s =
    exprDropVarsF2 s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat sc ∧
  X86WP.RdOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 40

def cuts (σ : Type) [IndCtx σ] (W : SView) (x : WArgs σ W) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut σ W) where
  lab | .entry => "ib_drop_vars" | .loop _ _ => "ib_drop_vars__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (dropVarsC σ W).args x s ∧ (dropVarsC σ W).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop sc wc => LoopPre x t sc wc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((dropVarsC σ W).pre x t.noMem ∗ R))
    | .loop _ wc => fun s => SepProp.Satisfies (LoopMem x R ra t wc s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ => fun s => s.regs.rbx.toBitVec.toNat

/-- The return (`addq $8, %rsp; popq %rbp; popq %rbx; retq`): the System V return with the stack area whole. -/
theorem dv_ret {σ : Type} [IndCtx σ] {W : SView} {x : WArgs σ W} {R : SepProp} {ra : Int64} {t st : MachineData}
    (sc : σ) (wc : W.Img)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : exprDropVarsF2 t.regs.rdi.toBitVec.toNat (t.regs.rsi.toBitVec.toNat % 2 ^ 32) x.s =
        .ok (st.regs.rax.toBitVec.toNat, sc) ∧ W.ok (IndCtx.store sc) wc ∧
      W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec wc ∧ W.lok wc x.lo)
    (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat) ∗
      (W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec wc ∗ R)) :
    (dropVarsC σ W).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  have hT := t.regs.rsp.toBitVec.isLt
  have hm' : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec wc ∗ StackMem x.lo t) ∗ R) := by
    simp only [StackMem]
    rw [memRegion_zero, split24 (by omega),
      split8 (r := t.regs.rsp.toBitVec - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
      show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by bv_omega]
    xsep hm
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm'
  exact Entails.sepExists_right sc (Entails.sepExists_right wc (SepProp.pure_intro hres))

theorem low32_mod (r : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth]; omega

set_option maxHeartbeats 4000000 in
theorem r_entry (σ : Type) [IndCtx σ] (W : SView) {k : Nat} (hk : XInfixAt code k)
    (x : WArgs σ W) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts σ W x R ra t).Region ((dropVarsC σ W).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, ⟨hok, hwf, hlive, hlok, hneed⟩, ⟨hacc, hsa⟩, hstk⟩ := hpre
  simp only [dropVarsC, StackMem, MachineData.noMem, ConLecheX86.F2.Prove.F11.G0.SView.cells]
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
  have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by omega)
  rw [← hsp, split24 (by omega)]
  rw [split8 (r := s.regs.rsp.toBitVec - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
  xrun hk
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  xcut (.loop x.s x.wi)
  · dsimp only [LoopPre]
    rw [low32_mod]
    refine ⟨by rw [← hsp]; bv_omega, by rw [← hsp]; exact hal, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1,
      hsaved.2.2.2.2.2, hdf, hkept, hok, hwf, ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv,
      Nat.mod_lt _ (by decide), hlok, by rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]; exact hacc,
      by rw [← hsp]; exact hneed, by rw [← hsp]; exact hsa, by rw [hdi, hsi], ?_, ?_⟩
    · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]; exact hr32
    · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]; exact hw32
  · simp only [LoopMem, ConLecheX86.F2.Prove.F11.G0.SView.cells]
    rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
    xnormt
    xsep hm
  · exact BitVec.isLt _

omit [XHost] in
theorem cal_need {lo r T : BitVec 64} {n : Nat} (hT : T = r + 24#64) (h : lo.toNat + 32 + n ≤ T.toNat) :
    lo.toNat + n ≤ (r - 8#64).toNat := by
  subst hT
  have := r.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢
  omega

omit [XHost] in
/-- The memory after a call whose post opens two ghost values under a pure fact. -/
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `sat_open2` under a WP judgement. -/
theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

omit [XHost] in
theorem sub1_toNat {r : BitVec 64} (h : r.toNat ≠ 0) : (r - 1#64).toNat = r.toNat - 1 := by
  have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 8000000 in
theorem r_loop (σ : Type) [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) {k : Nat} (hk : XInfixAt code k)
    (hlz : (lzeroWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (sortWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hi1 : (inst1WC σ W).Meets 0 (Kraken.Labels.label! "inst1_m")) (hI1 : Inst1WF2)
    (x : WArgs σ W) (R : SepProp) (ra : Int64) (t : MachineData) (sc : σ) (wc : W.Img) :
    (cuts σ W x R ra t).Region ((dropVarsC σ W).Outcome 0 x R ra t) (.loop sc wc) := by
  xenter hk
  obtain ⟨hsp, hal8, h12, h13, h14, h15, hdf, hkept, hok, hwf, hdec, hcur32, hlok, hacc, hneed, hsa, hinv, hrS,
    hwS⟩ := hpre
  simp only [LoopMem]
  rw [← h14, ← h15]
  have hacc_s : W.acc s.regs.r15.toBitVec s.regs.r14.toBitVec wc := by rw [h14, h15]; exact hacc
  have hnd := cal_need hsp hneed
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := StackArea.below (n := 32) hsa (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
    exact this
  xrun hk
  ·
    have hb0 : (s.regs.rbx.toBitVec == 0#64) = false := ‹_›
    have hb : s.regs.rbx.toBitVec.toNat ≠ 0 := by
      intro h0
      have e : s.regs.rbx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [e] at hb0; simp at hb0
    xcallHe hlz with (⟨sc, wc, x.lo⟩ : WArgs σ W) (frame := F)
    case hd => decide
    case hmem =>
      simp only [lzeroWC, wFnC, StackMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, show s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 from rfl]
      xent
    case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hsp] at hal8; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [lzeroWC, wFnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hok, hwf, trivial, hlok, hnd⟩
    case hacc =>
      simp only [lzeroWC, wFnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hacc_s, hsa8⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hrS.within (by bv_omega), hwS.within (by bv_omega)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s1 _
      simp only [lzeroWC, wFnC, StackMem, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_open2 (fun sc1 wc1 hφ => ?_)
      obtain ⟨hz, hok1, hacc1, hlok1⟩ := hφ
      obtain ⟨hwf1, hX1, hzl, hz32⟩ := zl_ok hwf hz
      xrun hk
      xcallHe hso with (⟨sc1, wc1, x.lo⟩ : WArgs σ W) (frame := F2)
      case hd => decide
      case hmem =>
        simp only [sortWC, wFnC, StackMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero]
        xent
      case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hsp] at hal8; bv_omega
      case hdf => rfl
      case hargs =>
        simp only [sortWC, wFnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [low32_mod, Nat.mod_eq_of_lt hz32]
        exact ⟨hok1, hwf1, ⟨hz32, by rw [hzl]; rfl⟩, hlok1, hnd⟩
      case hacc =>
        simp only [sortWC, wFnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hacc1, hsa8⟩
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact ⟨hrS.within (by bv_omega), hwS.within (by bv_omega)⟩
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s2 _
        simp only [sortWC, wFnC, StackMem, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine wpS_open2 (fun sc2 wc2 hφ => ?_)
        obtain ⟨hso', hok2, hacc2, hlok2⟩ := hφ
        rw [low32_mod, Nat.mod_eq_of_lt hz32] at hso'
        obtain ⟨hwf2, hX2, hsd, hso32⟩ := so_ok hwf1 hzl hso'
        obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hdec
        have hE2 := ConLecheX86.Link.decodeE_ext hX2 (ConLecheX86.Link.decodeE_ext hX1 hE)
        xrun hk
        xcallHe hi1 with (⟨sc2, wc2, x.lo⟩ : WArgs σ W) (frame := F3)
        case hd => decide
        case hmem =>
          simp only [inst1WC, wFnC, StackMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero]
          xent
        case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hsp] at hal8; bv_omega
        case hdf => rfl
        case hargs =>
          simp only [inst1WC, wFnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [low32_mod, low32_mod, Nat.mod_eq_of_lt hcur32, Nat.mod_eq_of_lt hso32]
          exact ⟨hok2, hwf2, ⟨hcur32, hso32, ConLecheX86.Prove.F11.viewE_of_decodeE (by rw [hE2]; rfl),
            ConLecheX86.Prove.F11.viewE_of_decodeE (by rw [hsd]; rfl)⟩, hlok2, hnd⟩
        case hacc =>
          simp only [inst1WC, wFnC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hacc2, hsa8⟩
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
          exact ⟨hrS.within (by bv_omega), hwS.within (by bv_omega)⟩
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            any_of (by xent) hm'⟩))
        case hret =>
          intro s3 _
          simp only [inst1WC, wFnC, StackMem, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          refine wpS_open2 (fun sc3 wc3 hφ => ?_)
          obtain ⟨hin, hok3, hacc3, hlok3⟩ := hφ
          rw [low32_mod, low32_mod, Nat.mod_eq_of_lt hcur32, Nat.mod_eq_of_lt hso32] at hin
          have hin' : (instantiate1FastF2 coreWalkFuel s.regs.rbp.toBitVec.toNat s2.regs.rax.toBitVec.toNat 0 :
              AM σ Handle) sc2 = .ok (s3.regs.rax.toBitVec.toNat, sc3) := hin
          obtain ⟨hwf3, -, hrd, hr32⟩ := i1_ok hI1 hwf2 hE2 hsd hin'
          obtain ⟨m, hm1⟩ : ∃ m, s.regs.rbx.toBitVec.toNat = m + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hb).symm⟩
          rw [hm1, edv_step hz hso' hin'] at hinv
          xrun hk
          xcut (.loop sc3 wc3)
          · dsimp only [LoopPre]
            rw [low32_mod, Nat.mod_eq_of_lt hr32, sub1_toNat hb, hm1, Nat.add_sub_cancel]
            exact ⟨hsp, hal8, h12, h13, h14, h15, rfl, hkept, hok3, hwf3, hrd, hr32, hlok3,
              by rw [← h14, ← h15]; exact hacc3, hneed, hsa, hinv, hrS, hwS⟩
          · simp only [LoopMem]
            rw [← h14, ← h15]
            xsep hm
          · show (s.regs.rbx.toBitVec - 1#64).toNat < s.regs.rbx.toBitVec.toNat
            rw [sub1_toNat hb]; omega
  ·
    have hb0 : s.regs.rbx.toBitVec.toNat = 0 := by rw [‹s.regs.rbx.toBitVec = 0#64›]; rfl
    rw [hb0, edv_zero] at hinv
    xend
    refine dv_ret sc wc (by show s.regs.rsp.toBitVec + 32#64 = _; rw [hsp]; bv_omega) hdf
      ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hacc, hlok⟩ (by omega) ?_
    · show _ = Except.ok ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat, sc)
      rw [low32_mod, Nat.mod_eq_of_lt hcur32]; exact hinv
    · rw [hsp, ← h14, ← h15, show s.regs.rsp.toBitVec + 24#64 - 8#64 = s.regs.rsp.toBitVec + 16#64 by bv_omega,
        show s.regs.rsp.toBitVec + 24#64 - 16#64 = s.regs.rsp.toBitVec + 8#64 by bv_omega,
        show s.regs.rsp.toBitVec + 24#64 - 24#64 = s.regs.rsp.toBitVec by bv_omega,
        show s.regs.rsp.toBitVec + 24#64 - 32#64 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
      xsep hm

theorem dv_meets_code (σ : Type) [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) {k : Nat}
    (hk : XInfixAt code k)
    (hlz : (lzeroWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (sortWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hi1 : (inst1WC σ W).Meets 0 (Kraken.Labels.label! "inst1_m")) (hI1 : Inst1WF2) :
    (dropVarsC σ W).Meets 0 (Kraken.Labels.label! "ib_drop_vars") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts σ W x R ra t).runs_label
    (fun | .entry => r_entry σ W hk x R ra t | .loop sc wc => r_loop σ W hk hlz hso hi1 hI1 x R ra t sc wc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal, hargs, hacc, hstk⟩
    hmem

theorem ib_drop_vars_meets_of {σ : Type} [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.ib_drop_vars k)
    (hlz : (lzeroWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (sortWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hi1 : (inst1WC σ W).Meets 0 (Kraken.Labels.label! "inst1_m")) (hI1 : Inst1WF2) :
    (dropVarsC σ W).Meets 0 (Kraken.Labels.label! "ib_drop_vars") :=
  dv_meets_code σ W (ConLecheX86.F2.Prove.F11.G0.DropVarsCode.code_eq_text ▸ hk) hlz hso hi1 hI1

theorem inst1WF2_holds : Inst1WF2 := ConLecheX86.F2.M3a.Inst1LinkWF2.inst1W_spec_ext_WF2

theorem ib_drop_vars_meets {σ : Type} [IndCtx σ] [ConLecheX86.Link.Ind.IndLaw σ] (W : SView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.ib_drop_vars k)
    (hlz : (lzeroWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (sortWC σ W).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hi1 : (inst1WC σ W).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (dropVarsC σ W).Meets 0 (Kraken.Labels.label! "ib_drop_vars") :=
  ib_drop_vars_meets_of W hk hlz hso hi1 inst1WF2_holds

end ConLecheX86.F2.Prove.F11.G0.DropVars
