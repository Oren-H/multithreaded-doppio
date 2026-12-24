import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersStep
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.ReduceMembers

open ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode

/-! ## A give-up's memory -/

/-- A give-up's memory: every part but the frame `R` dropped into `anyHeap` (RBL's `sat_anyR`). -/
theorem sat_anyR' {m : DataMem} {P F R : SepProp} (hm : m ⊨ P) (hP : P ⊢ R ∗ F) : m ⊨ anyHeap ∗ R := by
  refine SepProp.Satisfies.mono (SepProp.entails_trans hP ?_) hm
  rw [sepConj_comm]; exact sepConj_mono_left (SepProp.entails_anyHeap _)

section Machine

variable [XHost] (T : TierI)

theorem mem_done (nd : Nat) (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T)
    (s : MachineData) (hpre : MemRegs T nd a t s g) (hbr : s.regs.r13.toBitVec = 0#64) :
    ExitS (fun a_1 s' => Runs a_1 s' ((cuts T nd a R ra t).Tgt ((rmIC T nd).Outcome 0 a R ra t) (a.a.p.k - g.i))) ra
      { regs :=
          { rax := { toBitVec := a.rt }, rbx := t.regs.rbx, rcx := s.regs.rcx, rdx := s.regs.rdx,
            rsi := s.regs.rsi, rdi := s.regs.rdi, rsp := { toBitVec := s.regs.rsp.toBitVec + 64#64 },
            rbp := t.regs.rbp, r8 := s.regs.r8, r9 := s.regs.r9, r10 := s.regs.r10, r11 := s.regs.r11,
            r12 := t.regs.r12, r13 := t.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
        zmms := s.zmms, status := Flags.add (24#64) s.regs.rsp.toBitVec, df := s.df, dmem := s.dmem }
      (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec ∗
            (s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec ∗
              (s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec ∗
                (s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec ∗
                  (s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec ∗
                    memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
                      memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
          KCells T.V a.S a.B g.x ∗
            KnotWords a.S a.lim g.φ false ∗
              IbRoom a.S a.rb g.rt a.rl ∗
                ROCells a.a.R ∗
                  a.a.b.cells ∗
                    a.rt ↦₆₄* hdrN a.a.hdr a.rt ∗
                      (a.rt + 72#64) ↦₆₄* g.dn ∗
                        s.regs.rbp.toBitVec ↦₆₄* List.drop (5 * g.i) a.a.mw ∗
                          memRegion (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k))
                              (g.rt.toNat - (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat) ∗
                            memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R).Satisfies := by
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrbp, hr13, hr12, hik,
    hdone, hlv, hdnl, hdn1, hdn2, hrep, hgeo, hka, hext, hφ, hext_pk, hrtk, hroom⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hIh, hSH, hIm, hml, hlive, hbtop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  have hl9 : a.a.hdr.length = 9 := hSH.1
  have hik' : g.i = a.a.p.k := by
    have h1 := congrArg BitVec.toNat hbr
    rw [hr13] at h1
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
    lia
  have hneed' : a.lo.toNat + (64 + nd) ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have hs0t : s0.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hs0, htsp]
  have hsN : s0.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 56 := by
    have h1 := congrArg BitVec.toNat hs0t
    rw [BitVec.toNat_add] at h1; simp only [BitVec.toNat_ofNat] at h1; lia
  have hgr := g.rt.isLt
  have hdrop : a.a.mw.drop (5 * g.i) = [] := List.drop_eq_nil_of_le (by lia)
  have hout : ∀ st : MachineData, st.regs.rax.toBitVec = a.rt →
      ((a.rt ↦₆₄* hdrN a.a.hdr a.rt) ∗ ((a.rt + 72#64) ↦₆₄* g.dn) ∗
        memRegion (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k))
          (g.rt.toNat - (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat)) ⊢
        RMOut a.a g.vs st a.rt g.rt := by
    intro st hax
    refine Entails.sepExists_right (hdrN a.a.hdr a.rt) (Entails.sepExists_right g.dn ?_)
    refine SepProp.entails_trans ?_ (SepProp.pure_intro ⟨hax, hrtk, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · have e1 : a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k) = a.rt + BitVec.ofNat 64 (72 + 40 * a.a.p.k) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have e2 : (a.rt + BitVec.ofNat 64 (72 + 40 * a.a.p.k)).toNat = a.rt.toNat + 72 + 40 * a.a.p.k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      rw [e1, e2]
      exact SepProp.entails_refl _
    · simp [hdrN, hl9]
    · simp [hdrN, List.getD_eq_getElem?_getD, hl9]
    · intro j hj
      simp only [hdrN, List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_ne (by lia)]
    · rw [hdnl, hik']
    · intro j hj
      by_cases hjl : j < 5 * g.i
      · exact hdn1 j hjl hj
      · simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by lia), List.getElem?_eq_none (by rw [hml, ← hik']; lia)]
    · intro i hi
      exact hdn2 i (by lia)
  refine exit_end fun m hm => ?_
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T g.vs g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨?_, hlv, hrep, hgeo, hka, hext, hφ, hext_pk, by lia, hroom⟩ ?_
  · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
    rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · have hd : Done T.I a.a.mode a.fe a.a.p.nP a.a.p.members a.σ a.a.p.members.length g.σ g.vs := by
      have e : a.a.p.members.length = g.i := hik'.symm
      rw [e]; exact hdone
    exact ConLecheX86.F2.Prove.F11.InstPis.Done.last hd
  · rw [hdrop, X86WP.Heap.pointsToWords64_nil] at hm
    simp only [emp_sepConj] at hm
    have h7 := frame7s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by lia) (by lia)
    refine SepProp.Satisfies.mono ?_ hm
    rw [htsp, h7]
    refine SepProp.entails_trans (sepConj_mono_left (frame_regions ra t s.regs.rsp.toBitVec a.rt)) ?_
    refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (hout _ rfl))))))))
    simp only [rmSig]
    xent

/-- **A pinned name declines:** the goal of one of `r_mem`'s seven pin compares (H word `j`) that is equal, at the
jump to `cl_decline`. `s` is the loop's state, `s1` the state after `ib_pi_result`, `x1` and `φ1` its image and
fuel. -/
theorem mem_decline (nd : Nat) (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T)
    (s s1 : MachineData) (x1 : KImg T.V) (φ1 j : Nat)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (_hdf : s.df = false) (hkept : Kept t s) :
    ExitS (fun a_1 s' => Runs a_1 s' ((cuts T nd a R ra t).Tgt ((rmIC T nd).Outcome 0 a R ra t) (a.a.p.k - g.i)))
      (Kraken.Labels.label! "cl_decline")
      { regs :=
          { rax := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64)) },
            rbx := s.regs.rbx, rcx := s1.regs.rcx, rdx := s1.regs.rdx, rsi := s1.regs.rsi, rdi := s1.regs.rdi,
            rsp := s.regs.rsp, rbp := s.regs.rbp, r8 := s1.regs.r8, r9 := s1.regs.r9, r10 := s1.regs.r10,
            r11 := s1.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
        zmms := s1.zmms,
        status := Flags.sub (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64)) (x1.hs.getD j 0#32),
        df := false, dmem := s1.dmem }
      (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us ∗
              (a.S + 72#64) ↦₆₄ BitVec.ofNat 64 x1.img.top ∗
                (a.S + 80#64) ↦₆₄ BitVec.ofNat 64 x1.img.limit ∗ ((a.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x1.img.limit - 3)) ∗
                  HotCellsApp2 a.S x1.img.tapp ∗
                    HotCellsLam2 a.S x1.img.tlam ∗
                      HotCellsPi2 a.S x1.img.tpi) ∗
            T.V.T.cells a.S x1.tv ∗
              T.V.envCells a.S a.B x1.env ∗
                ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x1.hs ∗
                T.V.keptCells a.S a.B x1.kept) ∗
          KnotWords a.S a.lim φ1 false ∗
            memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
              ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec ∗
                  (s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec ∗
                    (s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec ∗
                      (s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec ∗
                        (s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec ∗
                          memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
                            memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
                IbRoom a.S a.rb g.rt a.rl ∗
                  ROCells a.a.R ∗
                    a.a.b.cells ∗
                      a.rt ↦₆₄* hdrN a.a.hdr a.rt ∗
                        (a.rt + 72#64) ↦₆₄* g.dn ∗
                          s.regs.rbp.toBitVec ↦₆₄* List.drop (5 * g.i) a.a.mw ∗
                            memRegion (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k))
                                (g.rt.toNat - (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat) ∗
                              R).Satisfies := by
  exact exit_end fun m hm => ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 rfl hkept
    (sat_anyR' hm (by xent))

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
