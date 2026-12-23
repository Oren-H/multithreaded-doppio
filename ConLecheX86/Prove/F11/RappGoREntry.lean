import ConLecheX86.Prove.F11.RappGoRMemo

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.Rapp.GoM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rapp

set_option hygiene false in
/-- (in `r_entry`) The guard branch: give up at `cl_exhausted`. -/
macro "xe_guard" : tactic => `(tactic| (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)))

set_option hygiene false in
/-- (in `r_entry`) The guard passed: `x.lim ≤ rsp`, the base facts. -/
macro "xe_base" : tactic => `(tactic| (
  have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; omega
  have hBase : Base dm dd x t := ⟨hE, h32, hhd, hacc, hstk', hal, hge, hd64⟩))

set_option hygiene false in
/-- (in `r_entry`) A leaf: `movl %edi, %eax; retq`, the model's `rapp_leaf`. -/
macro "xe_leaf" : tactic => `(tactic| (
  as_aux_lemma =>
    xrun hk
    all_goals first | xtagno htag | skip
    all_goals first | xe_guard | skip
    xend
    refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      (Nat.le_of_lt hd64) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws
        ⟨by
          rw [rapp_leaf x.names x.us 0 x.n hv trivial]
          simp only [Option.some.injEq, Prod.mk.injEq, and_true, BitVec.toNat_setWidth]
          simp only [hOf]; rw [hdi, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))],
          hiok, hvok, hvacc, Grow.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
    simp only [PCells, StoreCells, HotCells, WalkCells]
    rw [← hsp, ← h14, ← h15, ← hbx]
    xsep hm))

set_option hygiene false in
macro "xe_const" c:ident u:ident : tactic => `(tactic| (
  as_aux_lemma =>
    xrun hk
    all_goals first | xtagno htag | skip
    all_goals first | xe_guard | skip
    xe_base
    xcut (.const $c $u)
    · exact ⟨⟨by rw [hsp]; simp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hBase⟩, hdi, hv⟩
    · simp only [Mem0, GCells, PCells, StoreCells, HotCells, WalkCells, GS.ofA]
      rw [← hsp, ← h14, ← h15, ← hbx]
      xsep hm))

set_option hygiene false in
macro "xe_memo" v:term : tactic => `(tactic| (
  as_aux_lemma =>
    xrun hk
    all_goals first | xtagno htag | skip
    all_goals first | xe_guard | skip
    xe_base
    xcut (.memo $v)
    · exact ⟨⟨by rw [hsp]; simp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hBase⟩, hdi, hv, trivial, htag0⟩
    · simp only [Mem0, GCells, PCells, StoreCells, HotCells, WalkCells, GS.ofA]
      rw [← hsp, ← h14, ← h15, ← hbx]
      xsep hm))

variable [XHost]

end ConLecheX86.Prove.F11.Rapp.GoM
