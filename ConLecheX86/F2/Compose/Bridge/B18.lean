import ConLecheX86.Compose.Bridge.B18
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.Prove.F11.RuleBinds
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B18
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)

/-! ## The model step -/

end ConLecheX86.F2.Compose.Bridge.B18

namespace ConLecheX86.F2.Compose.Bridge.B18
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)
open_if_ns ConLecheX86.Compose.Bridge.B18

/-! ## The return, in the F11 form -/

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

/-- **The return of `ib_rule_binds`** (`ibC.out_ret` at `ruleBindsIC`, the default fields reduced). -/
theorem out_ret_rb {nd : Nat} {a : IArgs T RB} {F : SepProp} {ra : Int64} {t st : MachineData}
    (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : @ruleBinds RState T.I a.a.rP a.a.r a.σ = .ok ((), σ') ∧ KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧
      KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ emp ∗
        memRegion a.rt (rt'.toNat - a.rt.toNat) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (ruleBindsIC T nd).Outcome 0 a F ra t ⟨st, ra⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hres
  exact ConLecheX86.F2.Prove.F11.ibC.out_ret T () σ' x' φ' rt' hrsp hdf hsaved hkept ⟨h1, trivial, h2, h3, h4, h5, h6, h7, h8⟩ hm

/-! ## The cut -/

/-- The one cut: the entry, its memory `ruleBindsIC`'s `pre` unfolded (`ibC`'s, the default fields). -/
def cuts (nd : Nat) (a : IArgs T RB) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_rule_binds"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ruleBindsIC T nd).args a s ∧ (ruleBindsIC T nd).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ emp ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt RuleBinds.code k) (nd ns : Nat) (hnd : 16 + ns ≤ nd)
    (hsl : (stripLamsBodyIC T ns).Meets 0 (Kraken.Labels.label! "ib_strip_lams_body"))
    (a : IArgs T RB) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((ruleBindsIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hlive, hrP, hnf⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have ⟨hbx, hbp, h12, h13, h14s, h15s⟩ := hsaved
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hrhs : @LT.lt Nat instLTNat a.a.r.rhs (2 ^ 32) := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have hT := s.regs.rsp.toBitVec.isLt
  rw [← hsp, split8 (lo := a.lo) (r := s.regs.rsp.toBitVec) (by omega)]
  xrun hk
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have h16 := StackArea.below (n := 16) harea (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at h16
  xcallI hsl with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨a.a.rP + a.a.r.nfields, a.a.r.rhs⟩⟩ : IArgs T NE) (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F11.IAt
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, ?_, hlive⟩
    · show (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec).toNat = a.a.rP + a.a.r.nfields
      rw [BitVec.toNat_add, hdi, hsi]; omega
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = a.a.r.rhs
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdx]; omega
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed =>
    show a.lo.toNat + ns + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (any_of (by xent) hm')))
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14s
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15s
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    obtain ⟨q, hq, rfl⟩ := strip_ok T.I hM1
    have hr8 : RdOK s.regs.rsp.toBitVec 8 := by
      have := (StackArea.guard (slack := 0) harea (by omega)).1; simpa using this
    delta ConLecheX86.F2.Prove.F11.IAt
    dsimp only
    xrun hk
    ·
      xend
      exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14s h15s rfl hkept (any_of (by xent) hm)
    ·
      xend
      have hne := ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false›
      simp only [beq_eq_false_iff_ne, ne_eq] at hne
      obtain ⟨p, rfl⟩ : ∃ p, q = some p := by
        cases q with
        | none =>
          exfalso; apply hne; apply BitVec.eq_of_toNat_eq
          have h0 : s1.regs.rax.toBitVec.toNat = 0 := hres
          rw [BitVec.toNat_setWidth, h0]; rfl
        | some p => exact ⟨p, rfl⟩
      refine out_ret_rb T σ1 x1 φ1 rt1 ?_ rfl hsaved hkept
        ⟨rb_ok T.I hq, hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      · rw [emp_sepConj, ← hsp, split8 (lo := a.lo) (r := s.regs.rsp.toBitVec) (by omega)]
        xsep hm

/-- **`ib_rule_binds` meets `ruleBindsIC T nd`** on every host that holds the file's code, at every placement `k`,
whenever the code at `ib_strip_lams_body` meets `stripLamsBodyIC T ns` and `16 + ns ≤ nd`. -/
theorem rb_meets_codeI {k : Nat} (hk : XInfixAt RuleBinds.code k) (nd ns : Nat) (hnd : 16 + ns ≤ nd)
    (hsl : (stripLamsBodyIC T ns).Meets 0 (Kraken.Labels.label! "ib_strip_lams_body")) :
    (ruleBindsIC T nd).Meets 0 (Kraken.Labels.label! "ib_rule_binds") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label (fun | .entry => r_entry T hk nd ns hnd hsl x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_rule_binds` meets `ruleBindsIC T nd` (THE RESULT).** The code the reader reads from the pinned text of
`ib_rule_binds`, placed anywhere in any host program, meets `ruleBindsIC T nd` for every
tier view `T` and every stack need `nd` with `16 + ns ≤ nd`, whenever the code at `ib_strip_lams_body` meets
`stripLamsBodyIC T ns`: M4b's `ruleBinds rP r` returns `()` on the state the callee left (its image, fuel word and
room top), or the call ends at a give-up (`cl_reject` for the model's failure, or the callee's). -/
theorem ib_rule_binds_meetsI {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_rule_binds k)
    (nd ns : Nat) (hnd : 16 + ns ≤ nd)
    (hsl : (stripLamsBodyIC T ns).Meets 0 (Kraken.Labels.label! "ib_strip_lams_body")) :
    (ruleBindsIC T nd).Meets 0 (Kraken.Labels.label! "ib_rule_binds") :=
  rb_meets_codeI T (k := k) (by
    rw [RuleBinds.code_eq_text, ← ConLecheX86.Compose.CutTieC3.F11G4_1_ib_rule_binds_c3,
      ← ConLecheX86.F2.Tie.Checker5_ib_rule_binds_f2]
    exact hk) nd ns hnd hsl

end ConLecheX86.F2.Compose.Bridge.B18
