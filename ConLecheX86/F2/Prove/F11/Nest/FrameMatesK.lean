import ConLecheX86.F2.Prove.F11.Nest.FrameMates
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

variable (T : TierI)

section Contracts

variable [XHost]

/-- **`ib_nest_frame_mates` keeping the environment image**: `frameMatesC T nd` in the form `ibEC`, no entry fact,
the exit fact that the new image's environment is the entry's. -/
def frameMatesKC (nd : Nat) : Contract (IArgs T NC) :=
  ibEC T (fmSig nd) (fun x fe => @nestFrameMates RState T.I fe x.C) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

end Contracts

end ConLecheX86.F2.Prove.F11.Nest

namespace ConLecheX86.F2.Prove.F11.Nest.ProofK.FrameMatesK
open_if_ns ConLecheX86.Prove.F11.Nest.ProofK.FrameMatesK
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.Proof.FrameMates
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK ListAt KindAt u32At listWords)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC)
open ConLecheX86.Prove.Env.Halves (halves length_halves words_halves)

section Cuts
variable [XHost] (T : TierI)

open ConLecheX86.Prove.F11.Nest.Code.IbNestGroup

set_option maxHeartbeats 400000 in
theorem r_entryK {k : Nat} (hk : XInfixAt code_ib_nest_frame_mates k) (W : ConLecheX86.F2.Prove.F7.KView) (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W)
    (hef : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (a : IArgs T NC) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T 48 a R ra t).Region ((frameMatesKC T 48).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hnm⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  have hC32 : a.a.C < 2 ^ 32 := by
    obtain ⟨v, hv⟩ := hnm
    exact (handle_bounds hrep.1.wf hv).2
  have hpre_eq : (frameMatesC T 48).pre a t.noMem = ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ emp ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) := rfl
  rw [hpre_eq, ← hsp, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.frame5 h40]
  xrun hk
  have hrl := s.regs.rsp.toBitVec.isLt
  have hrsp40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hφ64 : a.φ < 2 ^ 64 := by unfold fuelTop at hφ; lia
  refine wpS_callEnvFindI T (ELink.ofEq hT) (F := ?fr) (by xtgt) hef a a.x a.σ a.φ a.rt emp a.a.C ?mem h14 h15
    (zx32 hdi hC32) hnm hrep hφ64 hka harea' (by show a.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; lia)
    (by show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia) hdf ?hret ?hend
  case mem =>
    simp only [IAt]
    xent
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact ConLecheX86.Prove.F11.Nest.Proof.FrameMates.end_any' hm' (by xent)
  case hret =>
  intro s2 φ2 hφ2 hfa hdi2 h92 h102 h112
  simp only [IAt]
  unfold FindAns at hfa
  cases hfv : a.fe.findV a.σ.store a.a.C with
  | none =>
    simp only [hfv] at hfa
    have hax0 : s2.regs.rax.toBitVec = 0#64 := hfa.1
    have hblk : blk T a = [] := by simp only [blk, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.blkOf, hfv]
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    xrun hk
    ·
      xcut (.alloc ⟨φ2, [], ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x⟩)
      · exact com_intro T rfl hsp (by rw [X86WP.Heap.pointsToWords32_nil, emp_sepConj]) (by rw [hblk]; rfl) (RdOK.zero _) rfl
          h14' h15' rfl hkept (by rw [← h14']; exact h14) (by rw [← h15']; exact h15) ⟨s, hsp, hargs, hacc⟩
          (by rw [← hsp]; exact hal) hφ2 hC32 (by decide)
      · exact SepProp.Satisfies.mono (alloc_ent T rfl (by lia)
          (by rw [X86WP.Heap.pointsToWords32_nil, emp_sepConj])
          (BitVec.eq_of_toNat_eq (by rw [zx32 hdi hC32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]))
          (congrArg UInt64.toBitVec hbx) (congrArg UInt64.toBitVec hbp) (congrArg UInt64.toBitVec h12)
          (congrArg UInt64.toBitVec h13)) hm
      · show _ < _
        rw [hblk]; decide
  | some c =>
    simp only [hfv] at hfa
    have hER := (ELink.ofEq hT).ok _ _ _ _ hrep.2.2.1
    have hEA := (ELink.ofEq hT).acc _ _ _ hka.2.2.1
    obtain ⟨base, ws, lim, o, Oth, hraxN, hrdx, hcr, hlim', hbg, hb0, hwb, hEC⟩ := crec_gen (S := a.S) hfa hER hEA
    have hraxN' : s2.regs.rax.toBitVec.toNat = base.toNat + 8 * o := hraxN
    have hrdx' : s2.regs.rdx.toBitVec = base := hrdx
    have ho6 := hcr.1
    have hKC : ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x = (base ↦₆₄* ws) ∗ (StoreCells2 a.B a.S a.x.img ∗ T.V.T.cells a.S a.x.tv ∗
        Oth ∗ ConLecheX86.Prove.Store.pointsToWords32 (a.S + 8192#64) a.x.hs ∗ T.V.keptCells a.S a.B a.x.kept) := by
      simp only [ConLecheX86.F2.Prove.F7.KCells]; rw [(ELink.ofEq hT).cells, hEC]; ac_rfl
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    rw [hKC]
    have i0 : (s2.regs.rax.toBitVec - base).toNat / 8 = o := by rw [BitVec.toNat_sub, hraxN']; lia
    have i32 : (s2.regs.rax.toBitVec + 32#64 - base).toNat / 8 = o + 4 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
    have m32 : (s2.regs.rax.toBitVec + 32#64 - base).toNat % 8 = 0 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
    xrun hk
    ·
      rename_i h0
      exfalso
      have := congrArg BitVec.toNat h0
      rw [hraxN', BitVec.toNat_ofNat] at this
      lia
    ·
      rename_i _ hk4
      rw [i0] at hk4
      have hblk : blk T a = [] := by
        have hne := ConLecheX86.Prove.F11.Nest.Proof.FrameMates.kind_ne4 hcr hk4
        simp only [blk, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.blkOf, hfv]
        cases c with
        | indInfo cvF2 capsF2 => exact absurd rfl (hne cvF2 capsF2)
        | _ => rfl
      xcut (.alloc ⟨φ2, [], ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x⟩)
      · exact com_intro T rfl hsp (by rw [X86WP.Heap.pointsToWords32_nil, emp_sepConj]) (by rw [hblk]; rfl)
          (RdOK.zero _) rfl h14' h15' rfl hkept (by rw [← h14']; exact h14) (by rw [← h15']; exact h15)
          ⟨s, hsp, hargs, hacc⟩ (by rw [← hsp]; exact hal) hφ2 hC32 (by decide)
      · refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (alloc_ent T rfl (by lia)
          (by rw [X86WP.Heap.pointsToWords32_nil, emp_sepConj])
          (BitVec.eq_of_toNat_eq (by rw [zx32 hdi hC32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]))
          (congrArg UInt64.toBitVec hbx) (congrArg UInt64.toBitVec hbp) (congrArg UInt64.toBitVec h12)
          (congrArg UInt64.toBitVec h13))) hm
        rw [hKC]
        xent
      · show _ < _
        rw [hblk]; decide
    ·
      rename_i _ hk4
      rw [i0] at hk4
      have hk4' : ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 8 = 4 := by rw [← ConLecheX86.Prove.F11.Nest.Proof.FrameMates.tag_byte, hk4]; rfl
      obtain ⟨cvF2, capsF2, rfl⟩ := ConLecheX86.Prove.F11.Nest.Proof.FrameMates.kind4 hcr hk4'
      have hblk : blk T a = capsF2.all := by simp only [blk, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.blkOf, hfv]
      have hLA : ListAt ws lim (ConLecheX86.Prove.Store.fld (ws.getD (o + 4) 0#64) 0 32) capsF2.all :=
        hcr.2.2.2.2.2.2.2.2.2.2.1
      generalize hp : ConLecheX86.Prove.Store.fld (ws.getD (o + 4) 0#64) 0 32 = p at hLA
      rw [i32]
      generalize hX : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 4) 0#64)) = X
      have hXp : X.toNat = p := by
        rw [← hX, ← hp]; simp [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth]; lia
      rw [hrdx']
      have hpl := hLA.1
      have hcnt := hLA.2.1
      unfold listWords at hpl
      xrun hk
      have hwl : ws.length ≤ (halves ws).length / 2 := by rw [length_halves]; lia
      have hq : 2 * p + 1 ≤ (halves ws).length := by rw [length_halves]; lia
      have hcl : (((halves ws).drop (2 * p + 1)).take capsF2.all.length).length = capsF2.all.length := by
        rw [List.length_take, List.length_drop, length_halves]; lia
      have haddr : base + BitVec.ofNat 64 (4 * (2 * p + 1)) = base + X * 8#64 + 4#64 := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hXp]; lia
      have hK : ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x = X86WP.Heap.pointsToWords32 (base + X * 8#64 + 4#64)
          (((halves ws).drop (2 * p + 1)).take capsF2.all.length) ∗
          ((X86WP.Heap.pointsToWords32 base ((halves ws).take (2 * p + 1)) ∗
            X86WP.Heap.pointsToWords32 (base + BitVec.ofNat 64 (4 * (2 * p + 1)) +
              BitVec.ofNat 64 (4 * (((halves ws).drop (2 * p + 1)).take capsF2.all.length).length))
              (((halves ws).drop (2 * p + 1)).drop capsF2.all.length)) ∗
            (StoreCells2 a.B a.S a.x.img ∗ T.V.T.cells a.S a.x.tv ∗ Oth ∗
              ConLecheX86.Prove.Store.pointsToWords32 (a.S + 8192#64) a.x.hs ∗ T.V.keptCells a.S a.B a.x.kept)) := by
        rw [hKC, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.window base ws (2 * p + 1) capsF2.all.length hq, haddr, sepConj_assoc]
      have hcells : (((halves ws).drop (2 * p + 1)).take capsF2.all.length).map BitVec.toNat = capsF2.all := by
        apply List.ext_getElem (by rw [List.length_map, hcl])
        intro i h1 h2
        rw [List.getElem_map, List.getElem_take, List.getElem_drop, ← hLA.2.2 i h2, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.u32At_halves,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_halves]; lia)]
        congr 2; lia
      have hnb : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD X.toNat 0#64))).toNat = capsF2.all.length := by
        rw [← hcnt, hXp, ConLecheX86.Prove.Env.u32At]
        simp [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth]
        lia
      have hrd : RdOK (base + X * 8#64 + 4#64) (4 * capsF2.all.length) := by
        refine RdOK.within_wr hwb ?_
        rw [← haddr, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia
      xcut (.alloc ⟨φ2, ((halves ws).drop (2 * p + 1)).take capsF2.all.length,
        (X86WP.Heap.pointsToWords32 base ((halves ws).take (2 * p + 1)) ∗
            X86WP.Heap.pointsToWords32 (base + BitVec.ofNat 64 (4 * (2 * p + 1)) +
              BitVec.ofNat 64 (4 * (((halves ws).drop (2 * p + 1)).take capsF2.all.length).length))
              (((halves ws).drop (2 * p + 1)).drop capsF2.all.length)) ∗
            (StoreCells2 a.B a.S a.x.img ∗ T.V.T.cells a.S a.x.tv ∗ Oth ∗
              ConLecheX86.Prove.Store.pointsToWords32 (a.S + 8192#64) a.x.hs ∗ T.V.keptCells a.S a.B a.x.kept)⟩)
      · exact com_intro T rfl hsp hK (by rw [hblk]; exact hcells) (by rw [hcl]; exact hrd) (by rw [hcl]; exact hnb)
          h14' h15' rfl hkept (by rw [← h14']; exact h14) (by rw [← h15']; exact h15)
          ⟨s, hsp, hargs, hacc⟩ (by rw [← hsp]; exact hal) hφ2 hC32
          (by rw [hcl, ← hnb, BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia)
      · refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (alloc_ent T rfl (by lia) hK
          (BitVec.eq_of_toNat_eq (by rw [zx32 hdi hC32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]))
          (congrArg UInt64.toBitVec hbx) (congrArg UInt64.toBitVec hbp) (congrArg UInt64.toBitVec h12)
          (congrArg UInt64.toBitVec h13))) hm
        rw [hKC]
        xent
      · exact ConLecheX86.Prove.F11.Nest.Proof.FrameMates.lt_sq _

theorem r_allocK {k : Nat} (hk : XInfixAt code_ib_nest_frame_mates k)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T NC) (R : SepProp) (ra : Int64) (t : MachineData) (g : ConLecheX86.Prove.F11.Nest.Proof.FrameMates.GA) :
    (cuts T 48 a R ra t).Region ((frameMatesKC T 48).Outcome 0 a R ra t) (.alloc g) := by
  xenter hk
  have hcom := hpre
  obtain ⟨htsp, hK, hc, hrd, hbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hφ, hC, hlen⟩ := hpre
  obtain ⟨-, -, -, -, -, -, hneed, hroom⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  have hN : (blk T a).length = g.cells.length := by rw [← hc, List.length_map]
  unfold allocMem at hmem ⊢
  xrun hk
  have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h4n : (s.regs.rbp.toBitVec * 4#64).toNat = 4 * g.cells.length := by
    rw [BitVec.toNat_mul, hbp, BitVec.toNat_ofNat]; lia
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.callEntry_r14']
    rw [hlo', h14, hS]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [ConLecheX86.Prove.F11.Nest.Proof.FrameMates.callEntry_r14', h14, hS]; exact hra
  case hstk =>
    have := (harea.below (n := 48) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact ConLecheX86.Prove.F11.Nest.Proof.FrameMates.end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    refine ConLecheX86.Prove.F11.Nest.Proof.FrameMates.wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.callEntry_r14', ConLecheX86.Prove.F11.Nest.Proof.FrameMates.callEntry_rdi', h4n] at hal1 ⊢
    rw [hlo', h14, hS]
    xrun hk
    have hle : round8 (4 * g.cells.length) ≤ a.rl.toNat - a.rt.toNat :=
      ConLecheX86.Prove.F11.Nest.Proof.FrameMates.round8_le hal1.1 hroom.al_top hroom.al_lim
    obtain ⟨hroom8, ht8⟩ := ConLecheX86.Prove.F11.Nest.Proof.FrameMates.roomOK_alloc hroom hle (by unfold round8; lia)
    xcut (.loop ⟨g.φ, g.cells, g.Oth, 0, []⟩)
    · refine ⟨⟨⟨htsp, hK, hc, hrd, hbp, rfl, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hφ, hC, hlen⟩,
        hrax', by first | rfl | trivial, Nat.zero_le _, rfl, Nat.le_refl _, by simp, ?_, ?_, ?_⟩,
        by first | rfl | trivial⟩
      · rw [hN]; have := hroom.le2; lia
      · show IbRoomOK a.rb (a.rt + BitVec.ofNat 64 (round8 (4 * (blk T a).length))) a.rl
        rw [hN]; exact hroom8
      · rw [hN]
        exact WrOK.within hra.2.2.2 (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
    · unfold loopMem
      simp only [List.map_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero, top8, hN]
      rw [show s'.regs.rax.toBitVec = a.rt from hrax', X86WP.Heap.pointsToWords32_nil]
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, emp_sepConj]
      xsep hm
    · exact ConLecheX86.Prove.F11.Nest.Proof.FrameMates.lt_sq2 _

theorem r_loopK {k : Nat} (hk : XInfixAt code_ib_nest_frame_mates k)
    (W : ConLecheX86.F2.Prove.F7.KView) (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W)
    (a : IArgs T NC) (R : SepProp) (ra : Int64) (t : MachineData) (g : ConLecheX86.Prove.F11.Nest.Proof.FrameMates.GL) :
    (cuts T 48 a R ra t).Region ((frameMatesKC T 48).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨hcom, h12, h13, hi, hgo, hol, hout, hrl, hroom8, hwr⟩, hcx⟩ := hpre
  have hcom' := hcom
  obtain ⟨htsp, hK, hc, hrd, hbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hφ, hC, hlen⟩ := hcom'
  have hN : (blk T a).length = g.cells.length := by rw [← hc, List.length_map]
  have hr0 := s.regs.rsp.toBitVec.isLt
  obtain ⟨-, -, -, hrep, -, -, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  have hsr : RdOK s.regs.rsp.toBitVec (40 + 8) := by
    have := (harea.guard (slack := 40) (by lia)).1
    rwa [show t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec by rw [htsp]; exact BitVec.add_sub_cancel _ _]
      at this
  unfold loopMem at hmem ⊢
  xrun hk
  ·
    rename_i hlt0
    have hlt : g.i < g.cells.length := by
      have : s.regs.rcx.toBitVec.toNat < s.regs.rbp.toBitVec.toNat := by simpa [BitVec.ult] using hlt0
      lia
    have hgi : g.cells.getD s.regs.rcx.toBitVec.toNat 0#32 = g.cells[g.i] := by
      rw [hcx]
      first
        | simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        | simp [hlt]
    xrun hk
    ·
      rename_i hne _
      have hneC : g.cells[g.i].toNat ≠ a.a.C := by
        intro h; rw [hgi, (ConLecheX86.Prove.F11.Nest.Proof.FrameMates.sw_eq_iff _ hC).2 h] at hne; simp at hne
      xcut (.seen g 0)
      · exact ⟨⟨hcom, h12, h13, hi, hgo, hol, hout, hrl, hroom8, hwr⟩, hcx, hlt, congrArg (BitVec.setWidth 64) hgi,
          hneC, by first | rfl | trivial, by first | trivial | exact Nat.zero_le _,
          by first | trivial | exact fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
      · unfold loopMem; xsep hm
      · exact ConLecheX86.Prove.F11.Nest.Proof.FrameMates.meas_seen0 (N := (blk T a).length) (i := g.i) (o := g.out.length) (by lia) (by lia)
    ·
      rename_i heq
      rw [hgi] at heq
      have hcC := (ConLecheX86.Prove.F11.Nest.Proof.FrameMates.sw_eq_iff _ hC).1 heq
      have hgo' : nestFrameMates.go a.a.C ((blk T a).take (g.i + 1)) [] = g.out := by
        rw [ConLecheX86.Prove.F11.Nest.Proof.FrameMates.go_take_succ _ _ _ (by lia), hgo, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.blk_get hc _ (by lia) hlt, hcC]; simp [ConLecheX86.Prove.F11.Nest.Proof.FrameMates.step]
      xcut (.loop ⟨g.φ, g.cells, g.Oth, g.i + 1, g.out⟩)
      · refine ⟨⟨hcom, h12, h13, by dsimp only; lia, hgo', by dsimp only; lia, hout, hrl, hroom8, hwr⟩, ?_⟩
        try dsimp only
        first | (simp only [BitVec.toNat_add, hcx, BitVec.toNat_ofNat]; lia) | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · unfold loopMem; xsep hm
      · exact ConLecheX86.Prove.F11.Nest.Proof.FrameMates.meas_next (N := (blk T a).length) (i := g.i) (by lia)
  ·
    rename_i hge0
    have hiN : g.i = g.cells.length := by
      have : s.regs.rbp.toBitVec.toNat ≤ s.regs.rcx.toBitVec.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge0; exact hge0
      lia
    xend
    have hrl64 := a.rl.isLt
    have ht8 : (top8 T a).toNat = a.rt.toNat + round8 (4 * (blk T a).length) := by
      unfold top8
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 _) (by lia),
        Nat.mod_eq_of_lt (by lia)]
    have hlo4 : 4 * g.out.length ≤ round8 (4 * (blk T a).length) := by unfold round8; lia
    have hpure : a.rt.toNat ≤ a.rt.toNat ∧ a.rt.toNat + 4 * g.out.length ≤ (top8 T a).toNat ∧
        ∀ h ∈ g.out, h < 2 ^ 32 := ⟨Nat.le_refl _, by lia, hout⟩
    have hmodel : @nestFrameMates RState T.I a.fe a.a.C a.σ = .ok (g.out, a.σ) := by
      rw [ConLecheX86.Prove.F11.Nest.Proof.FrameMates.fm_model T.I T.store_eq, ← hgo, hiN, ← hN, List.take_length]
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T g.out a.σ a.x g.φ (top8 T a) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hmodel, ⟨h13, ConLecheX86.F2.Prove.F11.Nest.Proof.FrameMatesFacts.mates_facts hT hrep hmodel⟩,
        hrep, ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩, hka,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, hφ, fun _ _ _ => rfl, by lia, hroom8⟩ rfl ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · have hm' := SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
        (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
          (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
            (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
      simp only [fmSig, ConLecheX86.F2.Prove.F11.Nest.FM.out, ListOut, MachineData.noMem, emp_sepConj]
      rw [h12, pure_sepConj_of_true hpure, Nat.sub_self, memRegion_zero, emp_sepConj, hK, htsp,
        ConLecheX86.Prove.F11.Nest.Proof.FrameMates.frame5s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; lia),
        show (top8 T a).toNat - (a.rt.toNat + 4 * g.out.length) = round8 (4 * (blk T a).length) - 4 * g.out.length
          by lia]
      rw [h12] at hm'
      xsep hm'

theorem r_seenK {k : Nat} (hk : XInfixAt code_ib_nest_frame_mates k)
    (a : IArgs T NC) (R : SepProp) (ra : Int64) (t : MachineData) (g : ConLecheX86.Prove.F11.Nest.Proof.FrameMates.GL) (j : Nat) :
    (cuts T 48 a R ra t).Region ((frameMatesKC T 48).Outcome 0 a R ra t) (.seen g j) := by
  xenter hk
  obtain ⟨⟨hcom, h12, h13, hi, hgo, hol, hout, hrl, hroom8, hwr⟩, hcx, hlt, hax, hneC, hdx, hjo, hnot⟩ := hpre
  have hcom' := hcom
  obtain ⟨htsp, hK, hc, hrd, hbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hφ, hC, hlen⟩ := hcom'
  have hN : (blk T a).length = g.cells.length := by rw [← hc, List.length_map]
  have hwr' : WrOK s.regs.r12.toBitVec (round8 (4 * (blk T a).length)) := h12 ▸ hwr
  have h12n : s.regs.r12.toBitVec.toNat = a.rt.toNat := by rw [h12]
  have hrl64 := a.rl.isLt
  have hlo4 : 4 * g.out.length + 4 ≤ round8 (4 * (blk T a).length) := by unfold round8; lia
  have hrdo : RdOK s.regs.r12.toBitVec (4 * g.out.length) :=
    RdOK.within_wr hwr' (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
  have hrdo' : RdOK s.regs.r12.toBitVec (4 * (g.out.map (BitVec.ofNat 32)).length) := by
    rw [List.length_map]; exact hrdo
  unfold loopMem at hmem ⊢
  xrun hk
  ·
    rename_i hlt0
    have hj : j < g.out.length := by
      have : s.regs.rdx.toBitVec.toNat < s.regs.r13.toBitVec.toNat := by simpa [BitVec.ult] using hlt0
      lia
    have hj' : s.regs.rdx.toBitVec.toNat < (g.out.map (BitVec.ofNat 32)).length := by
      rw [List.length_map]; lia
    xrun hk
    ·
      rename_i hne
      rw [hax, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.sw32_64, hdx] at hne
      have hne' := ConLecheX86.Prove.F11.Nest.Proof.FrameMates.mate_ne hj hne
      xcut (.seen g (j + 1))
      · refine ⟨⟨hcom, h12, h13, hi, hgo, hol, hout, hrl, hroom8, hwr⟩, hcx, hlt, hax, hneC, ?_, by lia, ?_⟩
        · first | (simp only [BitVec.toNat_add, hdx, BitVec.toNat_ofNat]; lia) | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · intro q hq hqj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hqj with h | h
          · exact hnot q hq h
          · subst h; exact hne'
      · unfold loopMem; xsep hm
      · exact ConLecheX86.Prove.F11.Nest.Proof.FrameMates.meas_seen_succ hj
    ·
      rename_i heq
      rw [hax, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.sw32_64, hdx] at heq
      have hcon := ConLecheX86.Prove.F11.Nest.Proof.FrameMates.mate_eq hj hout heq
      have hgo' : nestFrameMates.go a.a.C ((blk T a).take (g.i + 1)) [] = g.out := by
        have hin : g.cells[g.i].toNat ∈ g.out := by simpa using hcon
        rw [ConLecheX86.Prove.F11.Nest.Proof.FrameMates.go_take_succ _ _ _ (by lia), hgo, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.blk_get hc _ (by lia) hlt]; simp [ConLecheX86.Prove.F11.Nest.Proof.FrameMates.step, hin]
      xcut (.loop ⟨g.φ, g.cells, g.Oth, g.i + 1, g.out⟩)
      · refine ⟨⟨hcom, h12, h13, by dsimp only; lia, hgo', by dsimp only; lia, hout, hrl, hroom8, hwr⟩, ?_⟩
        try dsimp only
        first | (simp only [BitVec.toNat_add, hcx, BitVec.toNat_ofNat]; lia) | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · unfold loopMem; xsep hm
      · exact ConLecheX86.Prove.F11.Nest.Proof.FrameMates.meas_back
  ·
    rename_i hge0
    have hj : j = g.out.length := by
      have : s.regs.r13.toBitVec.toNat ≤ s.regs.rdx.toBitVec.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge0; exact hge0
      lia
    xrun hk
    have hr4 : s.regs.r13.toBitVec * 4#64 = BitVec.ofNat 64 (4 * g.out.length) := by
      apply BitVec.eq_of_toNat_eq
      first | (simp only [BitVec.toNat_mul, h13, BitVec.toNat_ofNat]; lia) | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have ea : s.regs.r12.toBitVec + BitVec.ofNat 64 (4 * g.out.length) + 4#64 =
        s.regs.r12.toBitVec + BitVec.ofNat 64 (4 * (g.out.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      first | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hneN : (g.cells[g.i].toNat == a.a.C) = false := by simpa using hneC
    have hcon : g.out.contains g.cells[g.i].toNat = false :=
      ConLecheX86.Prove.F11.Nest.Proof.FrameMates.not_contains (fun q hq _ => hnot q hq (by lia))
    have hgo' : nestFrameMates.go a.a.C ((blk T a).take (g.i + 1)) [] = g.out ++ [g.cells[g.i].toNat] := by
      have hnin : g.cells[g.i].toNat ∉ g.out := by simpa using hcon
      rw [ConLecheX86.Prove.F11.Nest.Proof.FrameMates.go_take_succ _ _ _ (by lia), hgo, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.blk_get hc _ (by lia) hlt]; simp [ConLecheX86.Prove.F11.Nest.Proof.FrameMates.step, hneC, hnin]
    have hlt32 := g.cells[g.i].isLt
    xcut (.loop ⟨g.φ, g.cells, g.Oth, g.i + 1, g.out ++ [g.cells[g.i].toNat]⟩)
    · refine ⟨⟨hcom, h12, ?_, by dsimp only; lia, hgo', ?_, ?_, hrl, hroom8, hwr⟩, ?_⟩
      · try dsimp only
        simp only [BitVec.toNat_add, h13, BitVec.toNat_ofNat, List.length_append, List.length_singleton]; lia
      · try dsimp only
        simp only [List.length_append, List.length_singleton]; lia
      · try dsimp only
        intro h hm'
        rw [List.mem_append, List.mem_singleton] at hm'
        rcases hm' with hm' | rfl
        · exact hout h hm'
        · exact hlt32
      · try dsimp only
        first | (simp only [BitVec.toNat_add, hcx, BitVec.toNat_ofNat]; lia) | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · unfold loopMem
      rw [hr4, hax, ConLecheX86.Prove.F11.Nest.Proof.FrameMates.sw32_64, BitVec.sub_self, BitVec.toNat_zero, memRegion_zero, emp_sepConj, ea,
        show round8 (4 * (blk T a).length) - 4 * g.out.length - 0 - 4 =
          round8 (4 * (blk T a).length) - 4 * (g.out.length + 1) by lia] at hm
      try dsimp only
      simp only [List.map_append, List.map_singleton, X86WP.Heap.WordList.words32_append,
        X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp, List.length_append,
        List.length_singleton, List.length_map, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      xsep hm
    · exact ConLecheX86.Prove.F11.Nest.Proof.FrameMates.meas_back

/-- The code of `ib_nest_frame_mates` meets `frameMatesKC T 48`: the four regions joined by the cut table. -/
theorem fm_meets_codeK {k : Nat} (hk : XInfixAt code_ib_nest_frame_mates k) (W : ConLecheX86.F2.Prove.F7.KView)
    (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hef : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (frameMatesKC T 48).Meets 0 (Kraken.Labels.label! "ib_nest_frame_mates") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T 48 x R ra t).runs_label
    (fun | .entry => r_entryK T hk W hT hef x R ra t | .alloc g => r_allocK T hk hal0 x R ra t g
         | .loop g => r_loopK T hk W hT x R ra t g | .seen g j => r_seenK T hk x R ra t g j)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end Cuts

/-- **`ib_nest_frame_mates` meets its keep-env contract.** The code of the group file `ib_nest_group`, placed
anywhere in any host program, with `env_find` meeting `envFindC` and `ib_alloc` meeting `ibAllocC`: for every model
state the bytes stand for, the call returns with M4b's `nestFrameMates fe C` run from that state (the mates' list in
the room at `rax`, its length in `rdx`) and the new image's environment the entry's, or ends at a give-up of a
callee. -/
theorem _root_.ConLecheX86.F2.Prove.F11.Nest.ProofK.ib_nest_frame_mates_meets_K [XHost] {k : Nat}
    (hk : XInfixAt Code.IbNestGroup.code k) (T : TierI) (W : ConLecheX86.F2.Prove.F7.KView)
    (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W)
    (hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (frameMatesKC T 48).Meets 0 (Kraken.Labels.label! "ib_nest_frame_mates") :=
  fm_meets_codeK T hk.append_left.append_right W hT hef hal

end ConLecheX86.F2.Prove.F11.Nest.ProofK.FrameMatesK
