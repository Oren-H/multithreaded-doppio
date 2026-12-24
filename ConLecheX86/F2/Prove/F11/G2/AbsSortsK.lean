import ConLecheX86.F2.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

section OwnK

variable (T : TierI) [XHost]

/-- **`ib_abs_ctor_sorts` keeping the env image**: `absC` whose post also gives `x'.env = a.x.env`. -/
def absKC (nd : Nat) : Contract (IArgs T AbsA) :=
  ibEC T (absSig nd) (fun x fe => @checkAbsCtorSortsAllF2 RState T.I x.mode fe x.ctx x.isProp x.css x.oss)
    (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end OwnK

end ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.G2.AbsSorts
open_if_ns ConLecheX86.Prove.F11.G2.AbsSorts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-- A knot call keeps the env image. -/
theorem absK_kgeom_env {V : ConLecheX86.F2.Prove.F7.KView} {x x' : ConLecheX86.F2.Prove.F7.KImg V} (h : ConLecheX86.F2.Prove.F7.KGeom V x x') : x'.env = x.env := h.2.2.1

section ProofK

variable [XHost] (T : TierI)

/-- **A give-up** of an `ibEC` function. -/
theorem absK_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- The cut table of the keep form: `cuts` with the env fact last at the loop head. -/
def cutsK (nd : Nat) (a : IArgs T AbsA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_abs_ctor_sorts" | .loop _ => "ib_abs_ctor_sorts__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (absC T nd).args a s ∧ (absC T nd).acc a s
    | .loop g => fun s => LoopRegs T nd a t s g ∧ g.x.env = a.x.env
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((absC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.rt) ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 a.a.isProp.toNat) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        Nest.NctxFix a.a.nc a.a.ctx a.a.holes ∗ (a.a.oa ↦₆₄* a.a.ow.take (2 * g.i)) ∗
        (s.regs.r12.toBitVec ↦₆₄* a.a.ow.drop (2 * g.i)) ∗ ROCells a.a.R ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.css.flatten.length - g.i

theorem r_entryK {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T AbsA)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsK T nd a R ra t).Region ((absKC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hlen, hgrp, hcs, howl, how, hlive, hsort, hlps⟩, hrep, hφ, hlim, hneed,
    hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hroa, hoacc⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (64 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have h944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact RdOK.of_wr hra.2.1
  simp only [absC, absSig]
  delta ibC MachineData.noMem
  dsimp only
  rw [← hsp, ConLecheX86.Prove.F11.G2.AbsSorts.frame7 h56]
  simp only [IbRoom]
  rw [← h14]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hpw : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 a.a.isProp.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [ConLecheX86.Prove.F11.G2.AbsSorts.zx, hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases a.a.isProp <;> decide)]
  xcut (.loop ⟨0, a.σ, a.x, a.φ⟩)
  · refine ⟨?_, rfl⟩
    unfold LoopRegs
    refine ⟨?_, hdi, ?_, ?_, ?_, Nat.zero_le _, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
      by rw [← hsp]; exact hal, ConLecheX86.F2.Prove.F11.G2.AbsSorts.Done.zero _ _ _ _ _ _ _ _ hlen hgrp, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka,
      ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
      rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show s.regs.rdx.toBitVec = _
      rw [hdx]; simp
    · show s.regs.r8.toBitVec = _
      rw [hr8]; simp
    · show s.regs.rcx.toBitVec.toNat = _
      rw [hcx]; rfl
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
  · simp only [List.take_zero, X86WP.Heap.pointsToWords64_nil, emp_sepConj]
    rw [hbx, hbp, h12, h13, hpw, h14] at hm
    rw [hr8]
    simp only [IbRoom]
    xsep hm
  · lia

omit [XHost] in
/-- `c(%r)`, 32 bits: the half at byte `o` of word `i` of a read-only list. -/
theorem absK_rd_ro {P F : SepProp} {r : BitVec 64} {ws : List (BitVec 64)} (c i o : Nat) (h : P ⊢ (r ↦₆₄ᵣ* ws) ∗ F)
    (hi : i < ws.length) (hc : 8 * i + o = c) (ho : o + 4 ≤ 8) :
    X86WP.MemRd (Satisfies P) (r + BitVec.ofNat 64 c) .W32 (BitVec.setWidth 32 (ws.getD i 0#64 >>> (8 * o))) := by
  have := MemRd.of_words64RO_word (w := .W32) h ho hi
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, hc] at this

omit [XHost] in
/-- `c(%r)`, 64 bits: word `i` of a read-only list. -/
theorem absK_rd_ro64 {P F : SepProp} {r : BitVec 64} {ws : List (BitVec 64)} (c i : Nat) (h : P ⊢ (r ↦₆₄ᵣ* ws) ∗ F)
    (hi : i < ws.length) (hc : 8 * i = c) :
    X86WP.MemRd (Satisfies P) (r + BitVec.ofNat 64 c) .W64 (ws.getD i 0#64) := by
  have := MemRd.of_words64RO_word (w := .W64) (o := 0) h (by decide) hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero, hc, Nat.mul_zero, BitVec.ushiftRight_zero] at this
  rwa [show BitVec.setWidth Width.W64.bits (ws.getD i 0#64) = ws.getD i 0#64 from BitVec.setWidth_eq _] at this

omit [XHost] in
/-- `c(%r)`, 32 bits: the half at byte `o` of word `i` of a list. -/
theorem absK_rd {P F : SepProp} {r : BitVec 64} {ws : List (BitVec 64)} (c i o : Nat) (h : P ⊢ (r ↦₆₄* ws) ∗ F)
    (hi : i < ws.length) (hc : 8 * i + o = c) (ho : o + 4 ≤ 8) :
    X86WP.MemRd (Satisfies P) (r + BitVec.ofNat 64 c) .W32 (BitVec.setWidth 32 (ws.getD i 0#64 >>> (8 * o))) := by
  have := MemRd.of_words64_word (w := .W32) h ho hi
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, hc] at this

omit [XHost] in
/-- `0(%rsp)`, 64 bits. -/
theorem absK_rd_sp {P F : SepProp} {r v : BitVec 64} (h : P ⊢ (r ↦₆₄ v) ∗ F) :
    X86WP.MemRd (Satisfies P) (r + 0#64) .W64 v := by
  rw [BitVec.add_zero]; exact MemRd.of_pts64 h

/-- The access check of a read of `n` bytes at offset `c` of an area of `N` bytes. -/
theorem absK_acc_in {r : BitVec 64} {N : Nat} (c n : Nat) (h : RdOK r N) (hc : c + n ≤ N) :
    RdOK (r + BitVec.ofNat 64 c) n :=
  RdOK.within h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia)

/-- The same for a list of words. -/
theorem absK_acc {r : BitVec 64} {l : Nat} (c n : Nat) (h : RdOK r (8 * l)) (hc : c + n ≤ 8 * l) :
    RdOK (r + BitVec.ofNat 64 c) n := absK_acc_in c n h hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_loopK {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hlp : (allLPRG T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hop : (ConLecheX86.F2.Prove.F11.openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts"))
    (a : IArgs T AbsA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsK T nd a R ra t).Region ((absKC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, hi, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hdone,
    hrep, hgeo, hka, hext, hφ, hext_pk⟩, henv⟩ := hpre
  obtain ⟨-, -, ⟨-, hsi, -, -, -, hlen, hgrp, hcs, howl, how, hlive, hsort, hlps⟩, -, hφt, hlim, hneed, hroom⟩ :=
    id hargs
  obtain ⟨-, hra, ⟨hroa, hoacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  have hflat := ConLecheX86.Prove.F11.G2.AbsSorts.flat_len a.a.css a.a.oss hlen hgrp
  have hS14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  xrun hk
  case ht =>
    rename_i hz
    have hz' : s.regs.r13.toBitVec = 0#64 := by assumption
    have hiN : g.i = a.a.css.flatten.length := by
      have : s.regs.r13.toBitVec.toNat = 0 := by rw [hz']; rfl
      lia
    xend
    have hd' : Done T.I a.a.mode a.fe a.a.ctx a.a.isProp a.a.css a.a.oss a.σ a.a.css.flatten.length g.σ :=
      hiN ▸ hdone
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T () g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨ConLecheX86.F2.Prove.F11.G2.AbsSorts.Done.last hd', trivial, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ henv ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hm1 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono_left (pointsTo64_memRegion _ _))))))))) hm
    have hol : a.a.ow.length ≤ 2 * g.i := by lia
    rw [List.take_of_length_le hol, List.drop_of_length_le hol, X86WP.Heap.pointsToWords64_nil, emp_sepConj] at hm1
    have h56' : (s.regs.rsp.toBitVec + 56#64).toNat = t.regs.rsp.toBitVec.toNat := by rw [htsp]
    rw [htsp, ConLecheX86.Prove.F11.G2.AbsSorts.frame7 (lo := a.lo) (r := s.regs.rsp.toBitVec + 56#64) (by lia)]
    have e1 : s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e2 : s.regs.rsp.toBitVec + 56#64 - 48#64 = s.regs.rsp.toBitVec + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e3 : s.regs.rsp.toBitVec + 56#64 - 40#64 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e4 : s.regs.rsp.toBitVec + 56#64 - 32#64 = s.regs.rsp.toBitVec + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e5 : s.regs.rsp.toBitVec + 56#64 - 24#64 = s.regs.rsp.toBitVec + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e6 : s.regs.rsp.toBitVec + 56#64 - 16#64 = s.regs.rsp.toBitVec + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e7 : s.regs.rsp.toBitVec + 56#64 - 8#64 = s.regs.rsp.toBitVec + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, e2, e3, e4, e5, e6, e7]
    simp only [absSig]
    rw [pure_sepConj_of_true trivial]
    xsep hm1
  rename_i hnz
  have hne : (s.regs.r13.toBitVec == 0#64) = false := by assumption
  have hpos : 0 < s.regs.r13.toBitVec.toNat := by
    have := beq_eq_false_iff_ne.1 hne
    rcases Nat.eq_zero_or_pos s.regs.r13.toBitVec.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
    · exact h
  have hlt : g.i < a.a.css.flatten.length := by lia
  have hlto : g.i < a.a.oss.flatten.length := by lia
  obtain ⟨cw3, hin3, hl3, hnf⟩ := hcs g.i hlt
  have hin3' : InRO a.a.R s.regs.rbp.toBitVec cw3 := by rw [hrbp]; exact hin3
  have hrd3 : RdOK s.regs.rbp.toBitVec (8 * cw3.length) := ConLecheX86.Prove.F11.G2.AbsSorts.roAcc_rd hroa hin3'
  have hrdo : RdOK s.regs.r12.toBitVec (8 * (a.a.ow.drop (2 * g.i)).length) := by
    rw [hr12, List.length_drop]; exact hoacc.sub _ _ (by lia)
  have hlo2 : 2 ≤ (a.a.ow.drop (2 * g.i)).length := by rw [List.length_drop]; lia
  refine ConLecheX86.Prove.F11.G2.AbsSorts.wpS_take hin3' (by xent) ?_
  refine ConLecheX86.Prove.F11.G2.AbsSorts.wpS_nctx (C := a.a.nc) (by xent) (fun cw hcf => ?_)
  have hcl : cw.length = 11 := hcf.1
  have hrdc : RdOK s.regs.rbx.toBitVec (8 * cw.length) := by rw [hrbx, hcl]; exact hcf.2.2.2.2.2.2.2.2.2.2.2.2
  have hcl2 : 2 < cw.length := by lia
  have hcl7 : 7 < cw.length := by lia
  simp only [ConLecheX86.Prove.F11.G2.AbsSorts.NcBody]
  rw [← hrbx]
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
      (absK_rd_ro64 (r := s.regs.rbx.toBitVec) (ws := cw) 16 2 (by xent) (by lia) rfl)
      (absK_acc (r := s.regs.rbx.toBitVec) 16 8 hrdc (by lia)))) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
      (absK_rd (r := s.regs.r12.toBitVec) (ws := a.a.ow.drop (2 * g.i)) 0 0 0 (by xent) (by lia) rfl (by decide))
      (absK_acc (r := s.regs.r12.toBitVec) 0 4 hrdo (by lia)))) WrM.reg32 ?_
  xnorm
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hφa : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
  xcallK hlp with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
      ⟨cw.getD 2 0#64, a.a.ctx.lps, (a.a.oss.flatten[g.i]).2⟩⟩ : KArgs T.V LpsRE) (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => exact hS14
  case h15 => exact hB15
  case hregs =>
    refine ⟨rfl, ?_, LiveE.ext hext (hlive _ (List.getElem_mem hlto)),
      ConLecheX86.Prove.F11.G2.AbsSorts.decNs_isSome _ (fun n hn => ConLecheX86.Prove.F11.G2.AbsSorts.LiveNm.ext' hext (hlps n hn))⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (2 * g.i) a.a.ow).getD 0 0#64))).toNat = _
    rw [ConLecheX86.Prove.F11.G2.AbsSorts.zx, getD_drop', Nat.add_zero]; exact how g.i hlto
  case hrep => exact hrep
  case hn => exact hφa
  case htop => exact hφa
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact ConLecheX86.Prove.F11.G2.AbsSorts.sat_drop (by xent) hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xnorm
    xstep 2
    case ht =>
      xend
      exact absK_out_end T GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept (ConLecheX86.Prove.F11.G2.AbsSorts.sat_any (by xent) hm)
    rename_i hnz1
    refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
        (absK_rd_ro (r := s.regs.rbp.toBitVec) (ws := cw3) 8 1 0 (by xent) (by lia) rfl (by decide))
        (absK_acc (r := s.regs.rbp.toBitVec) 8 4 hrd3 (by lia)))) WrM.reg32 ?_
    xnorm
    refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
        (absK_rd (r := s.regs.r12.toBitVec) (ws := a.a.ow.drop (2 * g.i)) 0 0 0 (by xent) (by lia) rfl (by decide))
        (absK_acc (r := s.regs.r12.toBitVec) 0 4 hrdo (by lia)))) WrM.reg32 ?_
    xnorm
    refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
        (absK_rd_ro (r := s.regs.rbx.toBitVec) (ws := cw) 4 0 4 (by xent) (by lia) rfl (by decide))
        (absK_acc (r := s.regs.rbx.toBitVec) 4 4 hrdc (by lia)))) WrM.reg32 ?_
    xnorm
    refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
        (absK_rd_ro (r := s.regs.rbx.toBitVec) (ws := cw) 0 0 0 (by xent) (by lia) rfl (by decide))
        (absK_acc (r := s.regs.rbx.toBitVec) 0 4 hrdc (by lia)))) WrM.reg32 ?_
    xnorm
    xstep 1
    have hr1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
    obtain rfl : v1 = true := by
      cases v1
      · exfalso
        have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hr1)
        rw [h0] at hnz1
        simp at hnz1
      · rfl
    have hM1' : @allLevelParamsDefined RState T.I a.a.ctx.lps (a.a.oss.flatten[g.i]).2 g.σ = .ok (true, σ1) := hM1
    have hgeo1' : IGeom T g.x x1 := ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1
    have hka1 : KAcc T.V a.S a.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
    have hK : (BitVec.setWidth 32 (cw.getD 0 0#64)).toNat = a.a.ctx.names.length := hcf.2.1
    have hNP : (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).toNat = a.a.ctx.nP := hcf.2.2.1
    have hK32 := (BitVec.setWidth 32 (cw.getD 0 0#64)).isLt
    have hNP32 := (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).isLt
    have hext1' : a.σ.store.Ext σ1.store := ConLecheX86.Model.Store.Ext.trans hext hext1
    have hext1'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    refine wpS_callIE T (F := ?F2) (by xtgt) hop (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, a.rt, a.rl,
        ⟨(a.a.css.flatten[g.i]).2, (a.a.oss.flatten[g.i]).2, a.a.ctx.hiAt 0⟩⟩ : IArgs T OpA)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      simp only [IAt, emp_sepConj]
      xent
    case h14 => exact hS14
    case h15 => exact hB15
    case hregs =>
      refine ⟨?_, ?_, ?_, LiveE.ext hext1' (hlive _ (List.getElem_mem hlto))⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw3.getD 1 0#64 >>> 0))).toNat = _
        rw [BitVec.ushiftRight_zero, ConLecheX86.Prove.F11.G2.AbsSorts.zx]; exact hnf
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (2 * g.i) a.a.ow).getD 0 0#64))).toNat = _
        rw [ConLecheX86.Prove.F11.G2.AbsSorts.zx, getD_drop', Nat.add_zero]; exact how g.i hlto
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = a.a.ctx.nP + a.a.ctx.names.length + 0
        rw [BitVec.toNat_add, ConLecheX86.Prove.F11.G2.AbsSorts.zx, ConLecheX86.Prove.F11.G2.AbsSorts.zx, BitVec.ushiftRight_zero, hK, hNP]
        lia
    case hxargs => trivial
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hφa
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka1
    case hracc => exact hra
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact ConLecheX86.Prove.F11.G2.AbsSorts.sat_drop (by xent) hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
      rcases v2 with _ | ⟨fvs, r⟩
      · simp only [IAt]
        xnorm
        xstep 2
        case ht =>
          xend
          exact absK_out_end T GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept (ConLecheX86.Prove.F11.G2.AbsSorts.sat_any (by xent) hm)
        have hnz2 : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
        exfalso
        have h0 : s2.regs.rax.toBitVec.toNat = 0 := hres2
        have : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
        rw [this] at hnz2
        simp at hnz2
      · have hrdx : ∀ X : MachineData, (afterCall X s2).regs.rdx = s2.regs.rdx := fun _ => rfl
        have hres2' : s2.regs.rax.toBitVec.toNat = r ∧ LiveE σ2.store r ∧
            ∀ f ∈ fvs, ∃ i ty, σ2.store.viewE? f = some (.fvar i ty) ∧ LiveE σ2.store ty := hres2
        have hM2' : @openPisAtFvarsFF2 RState T.I (a.a.css.flatten[g.i]).2 (a.a.oss.flatten[g.i]).2 (a.a.ctx.hiAt 0) σ1 =
            .ok (some (fvs, r), σ2) := hM2
        simp only [IAt, RoomWith, hrdx]
        refine ConLecheX86.Prove.F11.G2.AbsSorts.wpS_pure (φ := fvs.length = _) (by xent) (fun hfl => ?_)
        refine ConLecheX86.Prove.F11.G2.AbsSorts.wpS_pure (φ := a.rt.toNat ≤ s2.regs.rdx.toBitVec.toNat ∧
          s2.regs.rdx.toBitVec.toNat + 4 * fvs.length ≤ rt2.toNat) (by xent) (fun hle => ?_)
        obtain ⟨hle1, hle2⟩ := hle
        xnorm
        xstep 2
        case ht =>
          xend
          exact absK_out_end T GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept (ConLecheX86.Prove.F11.G2.AbsSorts.sat_any (by xent) hm)
        xstep 1
        refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
            (absK_rd_ro (r := s.regs.rbp.toBitVec) (ws := cw3) 8 1 0 (by xent) (by lia) rfl (by decide))
            (absK_acc (r := s.regs.rbp.toBitVec) 8 4 hrd3 (by lia)))) WrM.reg32 ?_
        xnorm
        refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
            (absK_rd_ro (r := s.regs.rbx.toBitVec) (ws := cw) 4 0 4 (by xent) (by lia) rfl (by decide))
            (absK_acc (r := s.regs.rbx.toBitVec) 4 4 hrdc (by lia)))) WrM.reg32 ?_
        xnorm
        refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
            (absK_rd_ro (r := s.regs.rbx.toBitVec) (ws := cw) 0 0 0 (by xent) (by lia) rfl (by decide))
            (absK_acc (r := s.regs.rbx.toBitVec) 0 4 hrdc (by lia)))) WrM.reg32 ?_
        xnorm
        xstep 1
        refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
            (absK_rd_ro (r := s.regs.rbx.toBitVec) (ws := cw) 56 7 0 (by xent) (by lia) rfl (by decide))
            (absK_acc (r := s.regs.rbx.toBitVec) 56 4 hrdc (by lia)))) WrM.reg32 ?_
        xnorm
        refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
            (absK_rd_sp (r := s.regs.rsp.toBitVec) (v := BitVec.ofNat 64 a.a.isProp.toNat) (by xent))
            (absK_acc_in (r := s.regs.rsp.toBitVec) 0 8 hsr (by decide)))) WrM.reg64 ?_
        xnorm
        xstep 1
        have hSort : (BitVec.setWidth 32 (cw.getD 7 0#64)).toNat = a.a.ctx.sort := hcf.2.2.2.2.2.2.2.2.1
        have hnf32 := (BitVec.setWidth 32 (cw3.getD 1 0#64)).isLt
        have hext2' : a.σ.store.Ext σ2.store := ConLecheX86.Model.Store.Ext.trans hext1' hext2
        have hext2'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2 hext1'_pk hext2_pk)
        have hφ2' : φ2 ≤ fuelTop := Nat.le_trans hφ2 (Nat.le_trans hφ1 hφa)
        have hF : (s2.regs.rdx.toBitVec - a.rt).toNat = s2.regs.rdx.toBitVec.toNat - a.rt.toNat := by
          rw [BitVec.toNat_sub]; have := a.rt.isLt; have := s2.regs.rdx.toBitVec.isLt; lia
        refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX T.V (F := ?F3) (by xtgt) hfs
          (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨a.a.mode, s2.regs.rdx.toBitVec, fvs,
            (a.a.css.flatten[g.i]).2, a.a.ctx.hiAt 0, a.a.ctx.sort, a.a.isProp, false, 0#64, []⟩⟩ : KArgs T.V FieldA)
          ?hmem ?h14 ?h15 ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
        case hmem =>
          delta ConLecheX86.F2.Prove.F7.KAt
          dsimp only
          simp only [u32s, List.map_nil, ConLecheX86.Prove.F11.G2.AbsSorts.ibList_nil]
          xent
        case h14 => exact hS14
        case h15 => exact hB15
        case hregs =>
          refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, hfl ▸ Nat.le_refl _, ?_, ConLecheX86.Prove.F11.G2.AbsSorts.LiveL.ext' hext2' hsort, ?_, ?_, ?_⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw3.getD 1 0#64 >>> 0))).toNat = _
            rw [BitVec.ushiftRight_zero, ConLecheX86.Prove.F11.G2.AbsSorts.zx]; exact hnf
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)) +
              BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat =
                a.a.ctx.nP + a.a.ctx.names.length + 0
            rw [BitVec.toNat_add, ConLecheX86.Prove.F11.G2.AbsSorts.zx, ConLecheX86.Prove.F11.G2.AbsSorts.zx, BitVec.ushiftRight_zero, hK, hNP]
            lia
          · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 7 0#64 >>> 0)))).toNat = _
            rw [BitVec.toNat_setWidth, ConLecheX86.Prove.F11.G2.AbsSorts.zx, BitVec.ushiftRight_zero, Nat.mod_eq_of_lt (BitVec.isLt _)]
            exact hSort
          · show (BitVec.ofNat 64 a.a.isProp.toNat).toNat = _
            simp only [FieldA.modeWord, BitVec.toNat_ofNat, Bool.toNat_false, List.length_nil]
            cases a.a.isProp <;> decide
          · intro h hh
            obtain ⟨i, ty, hv, -⟩ := hres2'.2.2 h hh
            unfold LiveE; rw [hv]; rfl
          · show ([] : List Handle).length < 2 ^ 32
            decide
          · intro h hh; cases hh
          · show a.a.ctx.hiAt 0 + (a.a.css.flatten[g.i]).2 < 2 ^ 62
            unfold NestCtx.hiAt
            rw [← hnf]
            lia
        case hxa => rfl
        case hrep => exact hrep2
        case hn => exact hφ2'
        case htop => exact hφ2'
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hka2
        case hxacc =>
          refine ⟨(RdOK.of_wr hra.2.2.2).within ?_, fun j hj => absurd hj (by simp)⟩
          show (s2.regs.rdx.toBitVec - a.rt).toNat + 4 * fvs.length ≤ a.rl.toNat - a.rt.toNat
          rw [hF]
          have hrl2 : rt2.toNat ≤ a.rl.toNat := hroom2.le2
          lia
        case harea => exact harea'
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · exact ConLecheX86.Prove.F11.G2.AbsSorts.sat_drop (by xent) hm'
        case hret =>
          intro s3 v3 σ3 x3 φ3 hM3 _ hrep3 hgeo3 hext3 hφ3 hext3_pk
          cases v3
          delta ConLecheX86.F2.Prove.F7.KAt
          dsimp only
          have hM3' : @checkStructFieldSortsIF2 RState T.I a.a.mode a.fe a.a.isProp false a.a.ctx.sort (a.a.ctx.hiAt 0) fvs
              [] (a.a.css.flatten[g.i]).2 σ2 = .ok ((), σ3) := hM3
          have hrl2 : rt2.toNat ≤ a.rl.toNat := hroom2.le2
          simp only [u32s, List.map_nil, ConLecheX86.Prove.F11.G2.AbsSorts.ibList_nil, sepConj_emp, IbRoom]
          rw [← hS14]
          have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS14]; exact hra.2.1
          xnorm
          refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
              (MemRd.of_pts64 (a := s.regs.rsp.toBitVec + 8#64) (v := a.rt) (by xent))
              (absK_acc_in (r := s.regs.rsp.toBitVec) 8 8 hsr (by decide)))) WrM.reg64 ?_
          xnorm
          refine wpS_mov (OpRdM.rm RdM.reg64) (WrM.mem AddrEq.base_disp
              (MemWr.of_pts64 (a := s.regs.r14.toBitVec + 944#64) (by xent)) hw944) ?_
          xnorm
          xstep 4
          xcut (.loop ⟨g.i + 1, σ3, x3, φ3⟩)
          · refine ⟨?_, (absK_kgeom_env hgeo3).trans (henv2.trans ((absK_kgeom_env hgeo1).trans henv))⟩
            unfold LoopRegs
            refine ⟨htsp, hrbx, ?_, ?_, ?_, show g.i + 1 ≤ _ by lia, h14, h15, ?_, hkept, hS, hB,
              ⟨s0, hs0, hargs, hacc⟩, hal, ConLecheX86.F2.Prove.F11.G2.AbsSorts.Done.step hlt hlto hdone hM1' hM2' hM3', hrep3,
              ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1') hgeo2) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3),
              ConLecheX86.F2.Prove.F7.KAcc.of_geom hka2 hgeo3, ConLecheX86.Model.Store.Ext.trans hext2' hext3, Nat.le_trans hφ3 (Nat.le_trans hφ2
                (Nat.le_trans hφ1 hφ)), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2' hext3 hext2'_pk hext3_pk)⟩
            · show s.regs.rbp.toBitVec + 24#64 = _
              rw [hrbp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
            · show s.regs.r12.toBitVec + 16#64 = _
              rw [hr12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
            · show (s.regs.r13.toBitVec - 1#64).toNat = a.a.css.flatten.length - (g.i + 1)
              rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
              have := s.regs.r13.toBitVec.isLt
              lia
            · first | rfl | exact hdf
          · rw [hS14, hrbx] at hm
            have hrb := ConLecheX86.Prove.F11.G2.AbsSorts.room_back (fvs.map (BitVec.ofNat 32)) hle1 (by rw [List.length_map]; exact hle2) hrl2
            rw [List.length_map] at hrb
            have hm1 := ConLecheX86.Prove.F11.G2.AbsSorts.sat_conv (by xent) hrb hm
            have hm2 := ConLecheX86.Prove.F11.G2.AbsSorts.sat_conv (by simp only [ConLecheX86.Prove.F11.G2.AbsSorts.NcBody]; xent) (ConLecheX86.Prove.F11.G2.AbsSorts.nctx_close hcf) hm1
            have hm3 := ConLecheX86.Prove.F11.G2.AbsSorts.sat_give hin3' (by xent) hm2
            rw [hr12] at hm3
            rw [hr12, ← ConLecheX86.Prove.F11.G2.AbsSorts.ow_step' _ _ _ (by lia)]
            simp only [IbRoom]
            xsep hm3
          · show a.a.css.flatten.length - (g.i + 1) < a.a.css.flatten.length - g.i; lia

/-- **`ib_abs_ctor_sorts` meets `absKC`** on every host that holds the file's code, at every placement `k`,
whenever the code at its three callees meets their contracts (`ib_open_pis` at its keep form `openPisEC`). -/
theorem ib_abs_ctor_sorts_meets_keep_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hlp : (allLPRG T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hop : (ConLecheX86.F2.Prove.F11.openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (absKC T nd).Meets 0 (Kraken.Labels.label! "ib_abs_ctor_sorts") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsK T nd x R ra t).runs_label
    (fun | .entry => r_entryK T hk nd x R ra t | .loop g => r_loopK T hk nd hlp hop hfs x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ProofK

end ConLecheX86.F2.Prove.F11.G2.AbsSorts
