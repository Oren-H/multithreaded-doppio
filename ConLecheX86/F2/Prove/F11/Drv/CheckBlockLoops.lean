import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.Prove.F11.Drv.CheckBlockCode
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.G0 (nameNodupC NArgs StackMem)

theorem getD_eq_get {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l.getD i default = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem sat_swap {m : Mem 64} {P A B Q : SepProp} (hm : m ⊨ P) (hP : P ⊢ A ∗ Q) (hAB : A ⊢ B) : m ⊨ B ∗ Q :=
  Satisfies.mono (sepConj_mono_left hAB) (Satisfies.mono hP hm)

theorem le_round8 (n : Nat) : n ≤ round8 n := by unfold round8; lia

theorem round8_lt (n : Nat) : round8 n < n + 8 := by unfold round8; lia

theorem ctor_names_lt {R : RO} {b : Blk} {p : BlockShape} {hdr : List (BitVec 64)} (hS : G2.ShapeHdr R b p hdr) :
    ∀ c ∈ p.allCtors, c.1.name < 2 ^ 32 := by
  intro c hc
  unfold BlockShape.allCtors at hc
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hms
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcl
  obtain ⟨e, -, -, -, -, -, -, -, -, hcs⟩ := hS.2.2.2.2.2.2 i hi
  obtain ⟨cw, -, -, hn, -⟩ := hcs j hj
  rw [← hn]; exact BitVec.isLt _

theorem member_names_lt {R : RO} {b : Blk} {p : BlockShape} {hdr : List (BitVec 64)} (hS : G2.ShapeHdr R b p hdr) :
    ∀ m ∈ p.members, m.cvT.name < 2 ^ 32 := by
  intro m hm
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  obtain ⟨e, -, -, hn, -⟩ := hS.2.2.2.2.2.2 i hi
  rw [← hn]; exact BitVec.isLt _

theorem addr4s (a : BitVec 64) (n : Nat) :
    a + 4#64 + BitVec.ofNat 64 (4 * n) = a + BitVec.ofNat 64 (4 * (n + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * n) = BitVec.ofNat 64 (4 * (n + 1))
  rw [BitVec.ofNat_add_ofNat]; congr 1; lia

theorem w32_snoc (a : BitVec 64) (vs : List (BitVec 32)) (v : BitVec 32) :
    X86WP.Heap.pointsToWords32 a (vs ++ [v]) =
      X86WP.Heap.pointsToWords32 a vs ∗ ((a + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v) := by
  induction vs generalizing a with
  | nil =>
    rw [List.nil_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil,
      X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero, emp_sepConj, sepConj_emp]
  | cons w vs ih =>
    rw [List.cons_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, ih (a + 4#64),
      List.length_cons, addr4s, sepConj_assoc]

section Regions

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
  (QV : TablesView) (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (nd : Nat)

/-- A give-up of `ib_check_block` (its outcomes are `ibC`'s, `ibWC_outcome`). -/
theorem cb_end {a : IArgs (tierE W K I hI hN) CbA} {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a F ra t ⟨st, pc⟩ := by
  unfold cbIC
  rw [ibWC_outcome]
  exact ConLecheX86.F2.Prove.F11.ibC.out_end (tierE W K I hI hN) ha h14 h15 hdf hkept hm

/-- A callee's give-up is `ib_check_block`'s. -/
theorem cb_end_of {a : IArgs (tierE W K I hI hN) CbA} {F : SepProp} {ra : Int64} {t t' st : MachineData}
    {pc : Int64} (h : GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15)
    (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a F ra t ⟨st, pc⟩ := by
  unfold cbIC
  rw [ibWC_outcome]
  exact ConLecheX86.F2.Prove.F11.ibC.out_end_of (tierE W K I hI hN) h h14 h15 hk hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts W K I hI hN QV BK FA PS nd a R ra t).Region
      ((cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hdi, hIh, hSH, hIm, hml, -⟩ := id hregs
  obtain ⟨hka, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (64 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hn : (ConLecheX86.Prove.Env.EnvImg.n a.x.env) = a.fe.ovl.length := hrep.2.2.1.1.ovl_len.symm
  have hcoh : ROCoh a.a.R := ROCoh.of_sat_ent hmem (by delta cbIC ibCPS ibWC ibC; dsimp only; xent)
  have hk32 : a.a.p.k < 2 ^ 32 := by
    have := hSH.2.1; unfold ShK at this; rw [← this]; exact (lo32 a.a.hdr 0).isLt
  simp only [cbIC]
  delta ibCPS ibWC ibC MachineData.noMem
  dsimp only
  rw [← hsp]
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [← hdi] at hIh
  refine wpS_ent' (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (((s.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 a.fe.ovl.length) ∗ KR536 W K I hI hN a.S a.B a.x ∗
    KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ a.a.b.cells ∗
    (s.regs.rdi.toBitVec ↦₆₄ᵣ* a.a.hdr) ∗
    memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion a.lo ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat)) ∗ R) ?_ ?_
  · rw [frame7 h56, kc_536, hn, h14]
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left (ro_take hIh))))))))) ?_
    xent
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hl8 : 8 < a.a.hdr.length := by rw [hSH.1]; decide
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hka.1.1
  have hrdh : RdOK s.regs.rdi.toBitVec (8 * a.a.hdr.length) := roAcc_rd hRacc hIh
  xrun hk
  xcut (.sum 0)
  · refine ⟨⟨?_, hdi, h14', h15', ?_, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, ?_, hcoh⟩, ?_, ?_, ?_, Nat.zero_le _⟩
    · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · first | rfl | exact hdf
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
    · rw [← hsp]; exact hal
    · rfl
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.k - 0
      have := hSH.2.1; unfold ShK lo32 at this
      rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
        this, Nat.sub_zero]
    · show (0#64).toNat = ncs a.a.p 0
      simp [ncs]
  · rw [Frame_sub56, kc_536, hn]
    rw [hbx, hbp, h12, h13, h14] at hm
    refine Satisfies.drop_left (P := s.regs.rdi.toBitVec ↦₆₄ᵣ* a.a.hdr) ?_
    xsep hm
  · show 2 ^ 66 + (a.a.p.k - 0) < 2 ^ 67
    lia

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_sum {k : Nat} (hk : XInfixAt code k) (na : Nat) (hna : na ≤ nd)
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC (tierE W K I hI hN) na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts W K I hI hN QV BK FA PS nd a R ra t).Region
      ((cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a R ra t) (.sum i) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, hrdx, hrcx, hrax,
    hik⟩ := hpre
  obtain ⟨⟨-, -, hregs, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨-, hIh, hSH, hIm, hml, -, -, -, -, -, -, -, hlen, -⟩ := id hregs
  obtain ⟨hka, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hk32 : a.a.p.k < 2 ^ 32 := by
    have := hSH.2.1; unfold ShK at this; rw [← this]; exact (lo32 a.a.hdr 0).isLt
  have hNc : ncs a.a.p a.a.p.k < 2 ^ 60 := by rw [ncs_all]; exact hlen
  have hNi := ncs_le a.a.p i
  have hkk : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.k := by
    have := hSH.2.1; unfold ShK lo32 at this
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
      this]
  rw [← hrbx] at hIh
  have hrdh : RdOK s.regs.rbx.toBitVec (8 * a.a.hdr.length) := roAcc_rd hRacc hIh
  have hl8 : 8 < a.a.hdr.length := by rw [hSH.1]; decide
  rcases Nat.lt_or_ge i a.a.p.k with hlt | hge
  ·
    have hIe := ms_entry_in hIm hml hlt
    rw [← hrdx] at hIe
    have hrde : RdOK s.regs.rdx.toBitVec (8 * ((a.a.mw.drop (5 * i)).take 5).length) := roAcc_rd hRacc hIe
    have hl5 : ((a.a.mw.drop (5 * i)).take 5).length = 5 := by
      rw [List.length_take, List.length_drop]; lia
    refine wpS_ent' (P' := (s.regs.rdx.toBitVec ↦₆₄ᵣ* (a.a.mw.drop (5 * i)).take 5) ∗
      (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) ?_ ?_
    · refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (ro_copy hIe rfl))))) ?_
      xent
    have hMW := ms_words hSH hIm hml hcoh i hlt
    have hg2 : ((a.a.mw.drop (5 * i)).take 5).getD 2 0#64 = a.a.mw.getD (5 * i + 2) 0#64 :=
      getD_take_drop _ _ _ _ (by decide)
    have hnct : (BitVec.setWidth 32 (a.a.mw.getD (5 * i + 2) 0#64 >>> 32)).toNat = nct a.a.p i := by
      have := hMW.2.2.2.2.2.1
      unfold hi32 at this
      rw [hg2] at this
      rw [this]; unfold nct; rw [getD_eq_get _ _ hlt]
    have hsucc := ncs_succ a.a.p i hlt
    have hNi1 := ncs_le a.a.p (i + 1)
    xrun hk
    case ht =>
      rename_i hz
      exfalso
      have : s.regs.rcx.toBitVec.toNat = 0 := by rw [hz]; rfl
      lia
    · xcut (.sum (i + 1))
      · refine ⟨⟨htsp, hrbx, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, ?_, ?_, ?_, hlt⟩
        · first | rfl | exact hdf
        · show s.regs.rdx.toBitVec + 40#64 = _
          rw [hrdx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · rename_i hnz
          have hne : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hnz
          have hpos : 0 < s.regs.rcx.toBitVec.toNat := by
            rcases Nat.eq_zero_or_pos s.regs.rcx.toBitVec.toNat with h | h
            · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hne
            · exact h
          show (s.regs.rcx.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have := s.regs.rcx.toBitVec.isLt
          lia
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (((a.a.mw.drop (5 * i)).take 5).getD 2 0#64 >>> 32)) +
            s.regs.rax.toBitVec).toNat = _
          rw [hg2, BitVec.toNat_add, BitVec.toNat_setWidth, hnct, hrax, hsucc]
          have := (BitVec.setWidth 32 (a.a.mw.getD (5 * i + 2) 0#64 >>> 32)).isLt
          rw [hnct] at this
          rw [Nat.mod_eq_of_lt (by lia : nct a.a.p i < 2 ^ 64)]
          lia
      · exact Satisfies.drop_left hm
      · show 2 ^ 66 + (a.a.p.k - (i + 1)) < 2 ^ 66 + (a.a.p.k - i); lia
  ·
    have hieq : i = a.a.p.k := by lia
    subst hieq
    refine wpS_ent' (P' := (s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.hdr) ∗
      (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) ?_ ?_
    · refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (ro_copy hIh rfl))))) ?_
      xent
    have hrax' : s.regs.rax.toBitVec.toNat = a.a.p.allCtors.length := by rw [hrax, ncs_all]
    have h4N : (s.regs.rax.toBitVec * 4#64).toNat = 4 * a.a.p.allCtors.length := by
      rw [BitVec.toNat_mul, hrax']; simp only [BitVec.toNat_ofNat]; lia
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 64) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    xrun hk
    case ht =>
      refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hal (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
        ⟨4 * a.a.p.allCtors.length⟩⟩ : IArgs (tierE W K I hI hN) G2.AlA)
        ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
        ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem =>
        delta IAt
        dsimp only
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs => exact h4N
      case hxargs => trivial
      case hrep => exact hrep
      case htop => exact hφ
      case hlo => exact hlim
      case hneed => show a.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom
      case hacc => exact hka
      case hracc => exact hra
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (cb_end_of W K I hI hN QV BK FA PS nd hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · cbdrop hm'
      case hret =>
        intro s1 v1 σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkeep
        dsimp only at hM1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
        obtain ⟨-, rfl⟩ := cb_am_pure_ok hM1
        delta IAt
        dsimp only
        simp only [emp_sepConj, sepConj_assoc, sepConj_pure_left_comm]
        refine wpS_pure_l (fun ⟨hrax1, hrt1'⟩ => ?_)
        have hrax1' : s1.regs.rax.toBitVec = a.rt := hrax1
        xrun hk
        xcut (.fill 0 ⟨x1, φ1, rt1⟩)
        · refine ⟨⟨htsp, hrbx, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, rfl, ?_, ?_,
            hrax1', hrax', Nat.zero_le _, hrep1, hgeo1, hka1, hφ1, hext1_pk, hrt1', hroom1⟩
          · first | rfl | exact hdf
          · rw [hkk, Nat.sub_zero]
          · rw [hrax1', ncs_zero]; exact (BitVec.add_zero a.rt).symm
        · rw [cpre_zero, ncs_zero, X86WP.Heap.pointsToWords32_nil,
            show a.rt + BitVec.ofNat 64 (4 * 0) = a.rt from BitVec.add_zero a.rt, Nat.mul_zero, Nat.sub_zero,
            emp_sepConj]
          refine Satisfies.drop_left (P := s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.hdr) ?_
          xsep hm
        · show 2 ^ 35 + 2 ^ 33 * (a.a.p.k - 0) < 2 ^ 66 + (a.a.p.k - a.a.p.k)
          lia
    · rename_i hnz
      exfalso
      have hne : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hnz
      exact hne (BitVec.eq_of_toNat_eq (by rw [hrcx]; simp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_fill {k : Nat} (hk : XInfixAt code k) (na : Nat) (hna : na ≤ nd) (hd32 : 32 ≤ nd)
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC (tierE W K I hI hN) na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnd : nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat)
    (g : GA (tierE W K I hI hN)) :
    (cuts W K I hI hN QV BK FA PS nd a R ra t).Region
      ((cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a R ra t) (.fill i g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, hrdx, hrcx, hr10, hr12,
    hr13, hik, hrep, hgeo, hka, hφg, hφg_pk, hrt1, hroom⟩ := hpre
  obtain ⟨⟨-, -, hregs, -, hφ, hlim, hneed, hroom0⟩, -⟩ := id hargs
  obtain ⟨-, hIh, hSH, hIm, hml, -, -, -, -, -, -, -, hlen, -⟩ := id hregs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hk32 : a.a.p.k < 2 ^ 32 := by
    have := hSH.2.1; unfold ShK at this; rw [← this]; exact (lo32 a.a.hdr 0).isLt
  have hkk : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.k := by
    have := hSH.2.1; unfold ShK lo32 at this
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
      this]
  have hNc : ncs a.a.p a.a.p.k < 2 ^ 60 := by rw [ncs_all]; exact hlen
  have hNi := ncs_le a.a.p i
  rw [← hrbx] at hIh
  have hrdh : RdOK s.regs.rbx.toBitVec (8 * a.a.hdr.length) := roAcc_rd hRacc hIh
  have hl8 : 8 < a.a.hdr.length := by rw [hSH.1]; decide
  rcases Nat.lt_or_ge i a.a.p.k with hlt | hge
  ·
    have hIe := ms_entry_in hIm hml hlt
    rw [← hrdx] at hIe
    have hrde : RdOK s.regs.rdx.toBitVec (8 * ((a.a.mw.drop (5 * i)).take 5).length) := roAcc_rd hRacc hIe
    have hl5 : ((a.a.mw.drop (5 * i)).take 5).length = 5 := by
      rw [List.length_take, List.length_drop]; lia
    refine wpS_ent' (P' := (s.regs.rdx.toBitVec ↦₆₄ᵣ* (a.a.mw.drop (5 * i)).take 5) ∗
      (s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.hdr) ∗
      (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt1 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ X86WP.Heap.pointsToWords32 a.rt (cpre a.a.p i 0) ∗
        memRegion (a.rt + BitVec.ofNat 64 (4 * ncs a.a.p i))
          (round8 (4 * a.a.p.allCtors.length) - 4 * ncs a.a.p i) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) ?_ ?_
    · refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (ro_copy hIe rfl))))) ?_
      refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (ro_copy hIh rfl)))))) ?_
      xent
    have hMW := ms_words hSH hIm hml hcoh i hlt
    have hg2 : ((a.a.mw.drop (5 * i)).take 5).getD 2 0#64 = a.a.mw.getD (5 * i + 2) 0#64 :=
      getD_take_drop _ _ _ _ (by decide)
    have hnct : (BitVec.setWidth 32 (a.a.mw.getD (5 * i + 2) 0#64 >>> 32)).toNat = nct a.a.p i := by
      have := hMW.2.2.2.2.2.1
      unfold hi32 at this
      rw [hg2] at this
      rw [this]; unfold nct; rw [getD_eq_get _ _ hlt]
    have hnct32 : nct a.a.p i < 2 ^ 32 := by rw [← hnct]; exact BitVec.isLt _
    xrun hk
    case ht =>
      rename_i hz
      exfalso
      have : s.regs.rcx.toBitVec.toNat = 0 := by rw [hz]; rfl
      lia
    · xcut (.fctor i 0 g)
      · refine ⟨⟨htsp, hrbx, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, hrdx, hrcx, hr10,
          hr12, hr13, ?_, ?_, hlt, Nat.zero_le _, hrep, hgeo, hka, hφg, hφg_pk, hrt1, hroom⟩
        · first | rfl | exact hdf
        · rw [hg2, BitVec.ushiftRight_zero]
          show a.a.hdr.getD 7 0#64 + _ = a.a.hdr.getD 7 0#64 + _
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          have hw := Nat.mod_lt (a.a.mw.getD (5 * i + 2) 0#64).toNat (show 0 < 2 ^ 32 by decide)
          generalize (a.a.mw.getD (5 * i + 2) 0#64).toNat % 2 ^ 32 = w at hw ⊢
          have h64 : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
          rw [h64, Nat.mod_eq_of_lt (show w < 2 ^ 64 by lia), Nat.mod_eq_of_lt (show 24 < 2 ^ 64 by decide),
            Nat.mul_comm]
        · rw [hg2, BitVec.toNat_setWidth, hnct, Nat.sub_zero]
          exact Nat.mod_eq_of_lt (by lia)
      · exact Satisfies.drop_left (Satisfies.drop_left hm)
      · show 2 ^ 35 + 2 ^ 33 * (a.a.p.k - i - 1) + 1 + (nct a.a.p i - 0) < 2 ^ 35 + 2 ^ 33 * (a.a.p.k - i)
        lia
  ·
    have hieq : i = a.a.p.k := by lia
    subst hieq
    refine wpS_ent' (P' := (s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.hdr) ∗
      (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt1 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ X86WP.Heap.pointsToWords32 a.rt (cpre a.a.p a.a.p.k 0) ∗
        memRegion (a.rt + BitVec.ofNat 64 (4 * ncs a.a.p a.a.p.k))
          (round8 (4 * a.a.p.allCtors.length) - 4 * ncs a.a.p a.a.p.k) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) ?_ ?_
    · refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (ro_copy hIh rfl))))) ?_
      xent
    have hNk : ncs a.a.p a.a.p.k = a.a.p.allCtors.length := ncs_all a.a.p
    have hcl : (cpre a.a.p a.a.p.k 0).length = a.a.p.allCtors.length := by rw [cpre_all, List.length_map]
    have hr8 := le_round8 (4 * a.a.p.allCtors.length)
    have hrr := round8_lt (4 * a.a.p.allCtors.length)
    have hrl1 := hroom.le2
    have hrtl := a.rt.isLt
    have hrl := a.rl.isLt
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 64) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have hacA : RdOK a.rt (4 * (cpre a.a.p a.a.p.k 0).length) := by
      refine RdOK.within_wr hra.2.2.2 ?_
      rw [BitVec.sub_self, hcl]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; lia
    xrun hk
    case ht =>
      refine wpS_callNN (F := ?F) (by xtgt) hnd a.rt (cpre a.a.p a.a.p.k 0) a.lo ?hm ?hrdi ?hrsi ?hlen ?hlo ?hacc
        ?harea ?hal ?hdf ?hret
      case hm =>
        show _ ⊢ _ ∗ (memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ _)
        xent
      case hrdi => exact hr12
      case hrsi => rw [hcl]; exact hr13
      case hlen => rw [hcl]; exact hlen
      case hlo =>
        show a.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat
        lia
      case hacc => exact hacA
      case harea => exact harea'
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hret =>
        intro s1 hres1
        rw [cpre_all, cn32_toNat _ (ctor_names_lt hSH)] at hres1
        have hres1' : s1.regs.rax.toBitVec.toNat = (nameNodup (a.a.p.allCtors.map (·.1.name))).toNat := hres1
        xrun hk
        case ht =>
          xend
          apply cb_end W K I hI hN QV BK FA PS nd GiveUp.reject
          · exact h14
          · exact h15
          · first | rfl | exact hdf
          · exact hkept
          · cbdrop hm
        have hz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
        have hnd1 : nameNodup (a.a.p.allCtors.map (·.1.name)) = true := by
          cases hb : nameNodup (a.a.p.allCtors.map (·.1.name))
          · exfalso
            rw [hb] at hres1'
            have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hres1')
            simp [h0] at hz
          · rfl
        have h4k : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) <<< 2).toNat =
            4 * a.a.p.k := by
          rw [BitVec.toNat_shiftLeft, hkk, Nat.shiftLeft_eq]; lia
        refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hal (⟨a.S, a.B, a.fe, g.x, a.σ, g.φ, a.lo, a.lim, a.rb, g.rt1, a.rl,
          ⟨4 * a.a.p.k⟩⟩ : IArgs (tierE W K I hI hN) G2.AlA)
          ?hmemA ?h14A ?h15A ?hregsA ?hxargsA ?hrepA ?htopA ?hloA ?hneedA ?hroomA ?haccA
          ?hraccA ?hxaccA ?hareaA ?halA ?hdfA ?hretA ?hendA
        case hmemA =>
          delta IAt
          dsimp only
          xent
        case h14A => rw [h14]; exact hS
        case h15A => rw [h15]; exact hB
        case hregsA => exact h4k
        case hxargsA => trivial
        case hrepA => exact hrep
        case htopA => exact Nat.le_trans hφg hφ
        case hloA => exact hlim
        case hneedA => show a.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hroomA => exact hroom
        case haccA => exact hka
        case hraccA => exact hra.mono (by show a.rt.toNat ≤ g.rt1.toNat; lia) hroom.le2
        case hxaccA => trivial
        case hareaA => exact harea'
        case halA => exact hal0
        case hdfA => first | rfl | exact hdf
        case hendA =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (cb_end_of W K I hI hN QV BK FA PS nd hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · cbdrop hm'
        case hretA =>
          intro s2 v2 σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hkeep
          dsimp only at hM2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
          obtain ⟨-, rfl⟩ := cb_am_pure_ok hM2
          delta IAt
          dsimp only
          simp only [emp_sepConj, sepConj_assoc, sepConj_pure_left_comm]
          refine wpS_pure_l (fun ⟨hrax2, hrt2'⟩ => ?_)
          have hrax2' : s2.regs.rax.toBitVec = g.rt1 := hrax2
          xrun hk
          xcut (.mfill 0 ⟨x2, φ2, g.rt1, rt2⟩)
          · refine ⟨⟨htsp, hrbx, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, rfl, ?_, ?_,
              hrax2', Nat.zero_le _, ⟨hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo hgeo2, hka2, Nat.le_trans hφ2 hφg,
                (fun u hu hp => (hext2_pk u hu hp).trans (hφg_pk u hu hp)), hrt1, hrt2', hroom2⟩,
              hnd1⟩
            · first | rfl | exact hdf
            · rw [hkk, Nat.sub_zero]
            · first | exact hrax2' | (rw [hrax2', Nat.mul_zero]; exact (BitVec.add_zero _).symm)
          · have hm2 := sat_swap hm (by xent) (w32_region a.rt (cpre a.a.p a.a.p.k 0) (by rw [hcl]; lia))
            rw [hcl, hNk] at hm2
            have hj : g.rt1.toNat - a.rt.toNat = 4 * a.a.p.allCtors.length +
                (round8 (4 * a.a.p.allCtors.length) - 4 * a.a.p.allCtors.length) := by lia
            rw [mpre_zero, X86WP.Heap.pointsToWords32_nil, Nat.sub_zero, emp_sepConj, hj,
              ← region_join a.rt _ _ (by lia)]
            refine Satisfies.drop_left (P := s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.hdr) ?_
            xsep hm2
          · show 2 ^ 34 + (a.a.p.k - 0) < 2 ^ 35 + 2 ^ 33 * (a.a.p.k - a.a.p.k)
            lia
    · rename_i hnz
      exfalso
      have hne : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hnz
      exact hne (BitVec.eq_of_toNat_eq (by rw [hrcx]; simp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_fctor {k : Nat} (hk : XInfixAt code k)
    (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64) (t : MachineData) (i j : Nat)
    (g : GA (tierE W K I hI hN)) :
    (cuts W K I hI hN QV BK FA PS nd a R ra t).Region
      ((cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a R ra t) (.fctor i j g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, hrdx, hrcx, hr10, hr12,
    hr13, hr8, hr9, hik, hjn, hrep, hgeo, hka, hφg, hφg_pk, hrt1, hroom⟩ := hpre
  obtain ⟨⟨-, -, hregs, -, -, -, -, -⟩, -⟩ := id hargs
  obtain ⟨-, hIh, hSH, hIm, hml, -, -, -, -, -, -, -, hlen, -⟩ := id hregs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, -⟩ := id hacc
  have hMW := ms_words hSH hIm hml hcoh i hik
  have hg2 : ((a.a.mw.drop (5 * i)).take 5).getD 2 0#64 = a.a.mw.getD (5 * i + 2) 0#64 :=
    getD_take_drop _ _ _ _ (by decide)
  have hnct : (BitVec.setWidth 32 (a.a.mw.getD (5 * i + 2) 0#64 >>> 32)).toNat = nct a.a.p i := by
    have := hMW.2.2.2.2.2.1
    unfold hi32 at this
    rw [hg2] at this
    rw [this]; unfold nct; rw [getD_eq_get _ _ hik]
  have hnct32 : nct a.a.p i < 2 ^ 32 := by rw [← hnct]; exact BitVec.isLt _
  have hNc : ncs a.a.p a.a.p.k < 2 ^ 60 := by rw [ncs_all]; exact hlen
  have hNs := ncs_succ a.a.p i hik
  have hNi := ncs_le a.a.p (i + 1)
  have hNk : ncs a.a.p a.a.p.k = a.a.p.allCtors.length := ncs_all a.a.p
  have hk32 : a.a.p.k < 2 ^ 32 := by
    have := hSH.2.1; unfold ShK at this; rw [← this]; exact (lo32 a.a.hdr 0).isLt
  rcases Nat.lt_or_ge j (nct a.a.p i) with hlt | hge
  ·
    have hjl : j < a.a.p.members[i].ctors.length := by
      have := hlt; unfold nct at this; rwa [getD_eq_get _ _ hik] at this
    obtain ⟨cw, hIc, hcl3, hcn, -⟩ := hMW.2.2.2.2.2.2.2 j hjl
    have hl2 : lo32 ((a.a.mw.drop (5 * i)).take 5) 2 = lo32 a.a.mw (5 * i + 2) := by
      show BitVec.setWidth 32 _ = BitVec.setWidth 32 _
      rw [hg2]
    rw [hl2, ← hr8] at hIc
    obtain ⟨w0, w1, w2, rfl⟩ : ∃ w0 w1 w2, cw = [w0, w1, w2] := by
      match cw, hcl3 with
      | [w0, w1, w2], _ => exact ⟨w0, w1, w2, rfl⟩
    have hrdc : RdOK s.regs.r8.toBitVec 24 := roAcc_rd hRacc hIc
    have hj1 : ncs a.a.p i + j + 1 ≤ a.a.p.allCtors.length := by lia
    have hr8' := le_round8 (4 * a.a.p.allCtors.length)
    have hrr := round8_lt (4 * a.a.p.allCtors.length)
    have hrl1 := hroom.le2
    have hrtl := a.rt.isLt
    have hrl := a.rl.isLt
    have h4L : 4 ≤ round8 (4 * a.a.p.allCtors.length) - 4 * (ncs a.a.p i + j) := by lia
    have hsplit : memRegion (a.rt + BitVec.ofNat 64 (4 * (ncs a.a.p i + j)))
        (round8 (4 * a.a.p.allCtors.length) - 4 * (ncs a.a.p i + j)) =
        memRegion s.regs.r10.toBitVec 4 ∗ memRegion (s.regs.r10.toBitVec + 4#64)
          (round8 (4 * a.a.p.allCtors.length) - 4 * (ncs a.a.p i + j) - 4) := by
      rw [hr10]
      have h := memRegion_split (a.rt + BitVec.ofNat 64 (4 * (ncs a.a.p i + j))) 4
        (round8 (4 * a.a.p.allCtors.length) - 4 * (ncs a.a.p i + j) - 4) (by lia)
      rw [Nat.add_sub_of_le h4L] at h
      exact h
    have hwr : WrOK s.regs.r10.toBitVec 4 := by
      rw [hr10]
      refine WrOK.within hra.2.2.2 ?_
      rw [show a.rt + BitVec.ofNat 64 (4 * (ncs a.a.p i + j)) - a.rt = BitVec.ofNat 64 (4 * (ncs a.a.p i + j)) by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      lia
    refine wpS_ent' (P' := (s.regs.r8.toBitVec ↦₆₄ᵣ w0) ∗ ((s.regs.r8.toBitVec + 8#64) ↦₆₄ᵣ* [w1, w2]) ∗
      (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt1 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ X86WP.Heap.pointsToWords32 a.rt (cpre a.a.p i j) ∗
        memRegion s.regs.r10.toBitVec 4 ∗
        memRegion (s.regs.r10.toBitVec + 4#64) (round8 (4 * a.a.p.allCtors.length) - 4 * (ncs a.a.p i + j) - 4) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) ?_ ?_
    · rw [hsplit]
      refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (ro_copy hIc rfl))))) ?_
      rw [X86WP.Heap.pointsToWords64RO_cons]
      xent
    clear hsplit hMW
    xrun hk
    case ht =>
      rename_i hz
      exfalso
      have : s.regs.r9.toBitVec.toNat = 0 := by rw [hz]; rfl
      lia
    · xcut (.fctor i (j + 1) g)
      · refine ⟨⟨htsp, hrbx, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, hrdx, hrcx, ?_,
          hr12, hr13, ?_, ?_, hik, hlt, hrep, hgeo, hka, hφg, hφg_pk, hrt1, hroom⟩
        · first | rfl | exact hdf
        · show s.regs.r10.toBitVec + 4#64 = _
          rw [hr10, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · show s.regs.r8.toBitVec + 24#64 = _
          rw [hr8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · rename_i hnz
          have hne : s.regs.r9.toBitVec ≠ 0#64 := by simpa using hnz
          show (s.regs.r9.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have := s.regs.r9.toBitVec.isLt
          lia
      · have hcv : cn32 ((a.a.p.members.getD i default).ctors.getD j default) = BitVec.setWidth 32 w0 := by
          unfold cn32
          rw [getD_eq_get _ _ hik, getD_eq_get _ _ hjl, ← hcn]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
          rfl
        have ha1 : a.rt + BitVec.ofNat 64 (4 * (ncs a.a.p i + (j + 1))) = s.regs.r10.toBitVec + 4#64 := by
          rw [hr10, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        rw [cpre_step _ _ _ hlt, w32_snoc, cpre_length _ _ _ (Nat.le_of_lt hlt), hcv, ← hr10, ha1,
          show round8 (4 * a.a.p.allCtors.length) - 4 * (ncs a.a.p i + (j + 1)) =
            round8 (4 * a.a.p.allCtors.length) - 4 * (ncs a.a.p i + j) - 4 by lia]
        refine Satisfies.drop_left (P := s.regs.r8.toBitVec ↦₆₄ᵣ w0) ?_
        refine Satisfies.drop_left (P := (s.regs.r8.toBitVec + 8#64) ↦₆₄ᵣ* [w1, w2]) ?_
        xsep hm
      · show 2 ^ 35 + 2 ^ 33 * (a.a.p.k - i - 1) + 1 + (nct a.a.p i - (j + 1)) <
          2 ^ 35 + 2 ^ 33 * (a.a.p.k - i - 1) + 1 + (nct a.a.p i - j)
        lia
  ·
    obtain rfl : j = nct a.a.p i := by lia
    have hr9z : s.regs.r9.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr9]; simp)
    xstep 2
    rw [hr9z]
    xrun hk
    xcut (.fill (i + 1) g)
    · refine ⟨⟨htsp, hrbx, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, ?_, ?_, ?_,
        hr12, hr13, hik, hrep, hgeo, hka, hφg, hφg_pk, hrt1, hroom⟩
      · first | rfl | exact hdf
      · show s.regs.rdx.toBitVec + 40#64 = _
        rw [hrdx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · show (s.regs.rcx.toBitVec - 1#64).toNat = _
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
        have := s.regs.rcx.toBitVec.isLt
        lia
      · rw [hr10, hNs]
    · rw [← cpre_next _ _ hik, hNs]
      exact hm
    · show 2 ^ 35 + 2 ^ 33 * (a.a.p.k - (i + 1)) < 2 ^ 35 + 2 ^ 33 * (a.a.p.k - i - 1) + 1 + (nct a.a.p i - nct a.a.p i)
      lia

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_mfill {k : Nat} (hk : XInfixAt code k) (hd32 : 32 ≤ nd)
    (hnd : nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup"))
    (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat)
    (g : GM (tierE W K I hI hN)) :
    (cuts W K I hI hN QV BK FA PS nd a R ra t).Region
      ((cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a R ra t) (.mfill i g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, hrdx, hrcx, hr10, hr12,
    hik, hgm, hnc⟩ := hpre
  obtain ⟨hrep, hgeo, hka, hφg, hφg_pk, hrt1, hrt2, hroom⟩ := id hgm
  obtain ⟨⟨-, -, hregs, -, hφ, hlim, hneed, hroom0⟩, -⟩ := id hargs
  obtain ⟨-, hIh, hSH, hIm, hml, -, -, -, -, -, -, -, hlen, -⟩ := id hregs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hk32 : a.a.p.k < 2 ^ 32 := by
    have := hSH.2.1; unfold ShK at this; rw [← this]; exact (lo32 a.a.hdr 0).isLt
  have hkk : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.k := by
    have := hSH.2.1; unfold ShK lo32 at this
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
      this]
  have hr8' := le_round8 (4 * a.a.p.k)
  have hrr := round8_lt (4 * a.a.p.k)
  have hrN := le_round8 (4 * a.a.p.allCtors.length)
  have hrl1 := hroom.le2
  have hrtl := a.rt.isLt
  have hrl := a.rl.isLt
  have hra1 : IbRoomAcc a.S g.rt1 a.rl := hra.mono (by lia) (by lia)
  rw [← hrbx] at hIh
  have hrdh : RdOK s.regs.rbx.toBitVec (8 * a.a.hdr.length) := roAcc_rd hRacc hIh
  have hl8 : 8 < a.a.hdr.length := by rw [hSH.1]; decide
  rcases Nat.lt_or_ge i a.a.p.k with hlt | hge
  ·
    have hIe := ms_entry_in hIm hml hlt
    rw [← hrdx] at hIe
    have hMW := ms_words hSH hIm hml hcoh i hlt
    have hl5 : ((a.a.mw.drop (5 * i)).take 5).length = 5 := by
      rw [List.length_take, List.length_drop]; lia
    obtain ⟨e0, e1, e2, e3, e4, he⟩ : ∃ e0 e1 e2 e3 e4, (a.a.mw.drop (5 * i)).take 5 = [e0, e1, e2, e3, e4] := by
      match (a.a.mw.drop (5 * i)).take 5, hl5 with
      | [e0, e1, e2, e3, e4], _ => exact ⟨e0, e1, e2, e3, e4, rfl⟩
    rw [he] at hIe hMW
    have hrde : RdOK s.regs.rdx.toBitVec 40 := roAcc_rd hRacc hIe
    have h4L : 4 ≤ round8 (4 * a.a.p.k) - 4 * i := by lia
    have hsplit : memRegion (g.rt1 + BitVec.ofNat 64 (4 * i)) (round8 (4 * a.a.p.k) - 4 * i) =
        memRegion s.regs.r10.toBitVec 4 ∗ memRegion (s.regs.r10.toBitVec + 4#64)
          (round8 (4 * a.a.p.k) - 4 * i - 4) := by
      rw [hr10]
      have h := memRegion_split (g.rt1 + BitVec.ofNat 64 (4 * i)) 4 (round8 (4 * a.a.p.k) - 4 * i - 4) (by lia)
      rw [Nat.add_sub_of_le h4L] at h
      exact h
    have hwr : WrOK s.regs.r10.toBitVec 4 := by
      rw [hr10]
      refine WrOK.within hra1.2.2.2 ?_
      rw [show g.rt1 + BitVec.ofNat 64 (4 * i) - g.rt1 = BitVec.ofNat 64 (4 * i) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by lia)]
      lia
    refine wpS_ent' (P' := (s.regs.rdx.toBitVec ↦₆₄ᵣ e0) ∗ ((s.regs.rdx.toBitVec + 8#64) ↦₆₄ᵣ* [e1, e2, e3, e4]) ∗
      (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt2 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ memRegion a.rt (g.rt1.toNat - a.rt.toNat) ∗
        X86WP.Heap.pointsToWords32 g.rt1 (mpre a.a.p i) ∗
        memRegion s.regs.r10.toBitVec 4 ∗
        memRegion (s.regs.r10.toBitVec + 4#64) (round8 (4 * a.a.p.k) - 4 * i - 4) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) ?_ ?_
    · rw [hsplit]
      refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (ro_copy hIe rfl))))) ?_
      rw [X86WP.Heap.pointsToWords64RO_cons]
      xent
    clear hsplit
    xrun hk
    case ht =>
      rename_i hz
      exfalso
      have : s.regs.rcx.toBitVec.toNat = 0 := by rw [hz]; rfl
      lia
    · xcut (.mfill (i + 1) g)
      · refine ⟨⟨htsp, hrbx, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, ?_, ?_, ?_,
          hr12, hlt, hgm, hnc⟩
        · first | rfl | exact hdf
        · show s.regs.rdx.toBitVec + 40#64 = _
          rw [hrdx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · rename_i hnz
          have hne : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hnz
          show (s.regs.rcx.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have := s.regs.rcx.toBitVec.isLt
          lia
        · show s.regs.r10.toBitVec + 4#64 = _
          rw [hr10, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · have hcv : BitVec.ofNat 32 (a.a.p.members.getD i default).cvT.name = BitVec.setWidth 32 e0 := by
          rw [getD_eq_get _ _ hlt, ← hMW.2.1]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
          rfl
        have ha1 : g.rt1 + BitVec.ofNat 64 (4 * (i + 1)) = s.regs.r10.toBitVec + 4#64 := by
          rw [hr10, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        rw [mpre_succ _ _ hlt, w32_snoc, mpre_length _ _ (Nat.le_of_lt hlt), hcv, ← hr10, ha1,
          show round8 (4 * a.a.p.k) - 4 * (i + 1) = round8 (4 * a.a.p.k) - 4 * i - 4 by lia]
        refine Satisfies.drop_left (P := s.regs.rdx.toBitVec ↦₆₄ᵣ e0) ?_
        refine Satisfies.drop_left (P := (s.regs.rdx.toBitVec + 8#64) ↦₆₄ᵣ* [e1, e2, e3, e4]) ?_
        xsep hm
      · show 2 ^ 34 + (a.a.p.k - (i + 1)) < 2 ^ 34 + (a.a.p.k - i)
        lia
  ·
    have hieq : i = a.a.p.k := by lia
    subst hieq
    have hrcz : s.regs.rcx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrcx]; simp)
    refine wpS_ent' (P' := (s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.hdr) ∗
      (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ConLecheX86.F2.Prove.F7.KCells (tierE W K I hI hN).V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt2 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ memRegion a.rt (g.rt1.toNat - a.rt.toNat) ∗
        X86WP.Heap.pointsToWords32 g.rt1 (mpre a.a.p a.a.p.k) ∗
        memRegion (g.rt1 + BitVec.ofNat 64 (4 * a.a.p.k)) (round8 (4 * a.a.p.k) - 4 * a.a.p.k) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) ?_ ?_
    · refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (ro_copy hIh rfl))))) ?_
      xent
    have hml' : (mpre a.a.p a.a.p.k).length = a.a.p.k := mpre_length _ _ (Nat.le_refl _)
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 64) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have hacM : RdOK g.rt1 (4 * (mpre a.a.p a.a.p.k).length) := by
      refine RdOK.within_wr hra1.2.2.2 ?_
      rw [BitVec.sub_self, hml']; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; lia
    xstep 2
    rw [hrcz]
    xrun hk
    refine wpS_callNN (F := ?F) (by xtgt) hnd g.rt1 (mpre a.a.p a.a.p.k) a.lo ?hm ?hrdi ?hrsi ?hlen ?hlo ?hacc
      ?harea ?hal ?hdf ?hret
    case hm =>
      show _ ⊢ _ ∗ (memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ _)
      xent
    case hrdi => exact hr12
    case hrsi => rw [hml']; exact hkk
    case hlen => rw [hml']; lia
    case hlo =>
      show a.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat
      lia
    case hacc => exact hacM
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hret =>
      intro s1 hres1
      rw [mpre_all, mn32_toNat _ (member_names_lt hSH)] at hres1
      have hres1' : s1.regs.rax.toBitVec.toNat = (nameNodup a.a.p.memberNames).toNat := hres1
      xrun hk
      case ht =>
        xend
        apply cb_end W K I hI hN QV BK FA PS nd GiveUp.reject
        · exact h14
        · exact h15
        · first | rfl | exact hdf
        · exact hkept
        · cbdrop hm
      have hz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
      have hnd2 : nameNodup a.a.p.memberNames = true := by
        cases hb : nameNodup a.a.p.memberNames
        · exfalso
          rw [hb] at hres1'
          have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hres1')
          simp [h0] at hz
        · rfl
      xcut (.bool 0 g)
      · refine ⟨⟨htsp, hrbx, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, rfl, ?_,
          Nat.zero_le _, hgm, ⟨hnc, hnd2⟩, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
        · first | rfl | exact hdf
        · rw [hkk, Nat.sub_zero]
      · have hm2 := sat_swap hm (by xent) (w32_region g.rt1 (mpre a.a.p a.a.p.k) (by rw [hml']; lia))
        rw [hml'] at hm2
        have hj : g.rt2.toNat - a.rt.toNat = (g.rt1.toNat - a.rt.toNat) +
            (4 * a.a.p.k + (round8 (4 * a.a.p.k) - 4 * a.a.p.k)) := by lia
        have hadr : a.rt + BitVec.ofNat 64 (g.rt1.toNat - a.rt.toNat) = g.rt1 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        rw [hj, ← region_join a.rt _ _ (by lia), hadr, ← region_join g.rt1 (4 * a.a.p.k) _ (by lia)]
        refine Satisfies.drop_left (P := s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.hdr) ?_
        xsep hm2
      · show 1 + (a.a.p.k - 0) < 2 ^ 34 + (a.a.p.k - a.a.p.k)
        lia

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_bool {k : Nat} (hk : XInfixAt code k) (hpins : BoolPinsLaw (tierE W K I hI hN))
    (a : IArgs (tierE W K I hI hN) CbA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat)
    (g : GM (tierE W K I hI hN)) :
    (cuts W K I hI hN QV BK FA PS nd a R ra t).Region
      ((cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a R ra t) (.bool i g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, hrdx, hrcx, hik, hgm,
    hnds, hnp⟩ := hpre
  obtain ⟨hrep, hgeo, hka, hφg, hφg_pk, hrt1, hrt2, hroom⟩ := id hgm
  obtain ⟨⟨-, -, hregs, -, -, -, -, -⟩, -⟩ := id hargs
  obtain ⟨-, hIh, hSH, hIm, hml, -, -, -, -, -, -, -, hlen, -⟩ := id hregs
  obtain ⟨-, -, ⟨hRacc, hbacc⟩, -⟩ := id hacc
  rcases Nat.lt_or_ge i a.a.p.k with hlt | hge
  ·
    have hIe := ms_entry_in hIm hml hlt
    rw [← hrdx] at hIe
    have hMW := ms_words hSH hIm hml hcoh i hlt
    have hl5 : ((a.a.mw.drop (5 * i)).take 5).length = 5 := by
      rw [List.length_take, List.length_drop]; lia
    obtain ⟨e0, e1, e2, e3, e4, he⟩ : ∃ e0 e1 e2 e3 e4, (a.a.mw.drop (5 * i)).take 5 = [e0, e1, e2, e3, e4] := by
      match (a.a.mw.drop (5 * i)).take 5, hl5 with
      | [e0, e1, e2, e3, e4], _ => exact ⟨e0, e1, e2, e3, e4, rfl⟩
    rw [he] at hIe hMW
    have hrde : RdOK s.regs.rdx.toBitVec 40 := roAcc_rd hRacc hIe
    have hpl : 44 < g.x.hs.length :=
      (hpins _ _ _ hrep.2.2.2.1 (ConLeche.boolFalseName, 44) (by simp [boolPins])).1
    have hhs : g.x.hs = a.x.hs := hgeo.2.2.1
    have hSr : a.S = s.regs.r14.toBitVec := by rw [h14]; exact hS.symm
    have hHacc : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * g.x.hs.length) := by rw [← hSr]; exact hka.2.2.2.1
    refine wpS_ent' (P' := (s.regs.rdx.toBitVec ↦₆₄ᵣ e0) ∗ ((s.regs.rdx.toBitVec + 8#64) ↦₆₄ᵣ* [e1, e2, e3, e4]) ∗
      (Frame ra t s.regs.rsp.toBitVec (n0 W K I hI hN a) ∗
        ((s.regs.r14.toBitVec + 8364#64) ↦₃₂ g.x.hs.getD 43 0#32) ∗
        ((s.regs.r14.toBitVec + 8368#64) ↦₃₂ g.x.hs.getD 44 0#32) ∗ KRH W K I hI hN a.S a.B g.x ∗
        KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt2 a.rl ∗
        ROCells a.a.R ∗ a.a.b.cells ∗ memRegion a.rt (g.rt2.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) ?_ ?_
    · rw [kc_pins (hl := hpl), ← hSr]
      refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (ro_copy hIe rfl))))) ?_
      rw [X86WP.Heap.pointsToWords64RO_cons]
      xent
    xrun hk
    case ht =>
      rename_i hz
      exfalso
      have : s.regs.rcx.toBitVec.toNat = 0 := by rw [hz]; rfl
      lia
    case ht =>
      xend
      apply cb_end W K I hI hN QV BK FA PS nd GiveUp.reject
      · exact h14
      · exact h15
      · first | rfl | exact hdf
      · exact hkept
      · show m ⊨ anyHeap ∗ R
        have h1 := ConLecheX86.Prove.F7.any_frame hm
        iterate 11 have h1 := ConLecheX86.Prove.F7.any_absorb h1
        exact h1
    case ht =>
      xend
      apply cb_end W K I hI hN QV BK FA PS nd GiveUp.reject
      · exact h14
      · exact h15
      · first | rfl | exact hdf
      · exact hkept
      · show m ⊨ anyHeap ∗ R
        have h1 := ConLecheX86.Prove.F7.any_frame hm
        iterate 11 have h1 := ConLecheX86.Prove.F7.any_absorb h1
        exact h1
    have hn43 : (BitVec.setWidth 32 e0 == g.x.hs.getD 43 0#32) = false := by assumption
    have hn44 : (BitVec.setWidth 32 e0 == g.x.hs.getD 44 0#32) = false := by assumption
    have hnz : (s.regs.rcx.toBitVec == 0#64) = false := by assumption
    xcut (.bool (i + 1) g)
    · refine ⟨⟨htsp, hrbx, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, ?_, ?_, hlt, hgm,
        hnds, ?_⟩
      · first | rfl | exact hdf
      · show s.regs.rdx.toBitVec + 40#64 = _
        rw [hrdx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · have hne : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hnz
        show (s.regs.rcx.toBitVec - 1#64).toNat = _
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
        have := s.regs.rcx.toBitVec.isLt
        lia
      · intro m hm
        rcases Nat.lt_or_ge m i with hmi | hmi
        · exact hnp m hmi
        · rw [show m = i by lia]
          have hname : (a.a.p.members.getD i default).cvT.name = (BitVec.setWidth 32 e0).toNat := by
            rw [getD_eq_get _ _ hlt, ← hMW.2.1]; rfl
          rw [hname, ← hhs]
          constructor
          · intro h
            have h' := BitVec.eq_of_toNat_eq h
            simp [h'] at hn43
          · intro h
            have h' := BitVec.eq_of_toNat_eq h
            simp [h'] at hn44
    · rw [kc_pins (hl := hpl)]
      rw [← hSr] at hm
      simp only [sepConj_assoc]
      exact Satisfies.drop_left (Satisfies.drop_left hm)
    · show 1 + (a.a.p.k - (i + 1)) < 1 + (a.a.p.k - i)
      lia
  ·
    have hieq : i = a.a.p.k := by lia
    subst hieq
    have hrcz : s.regs.rcx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrcx]; simp)
    xstep 2
    rw [hrcz]
    xrun hk
    xcut (.done g)
    · exact ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hcoh⟩, hgm, hnds, hnp⟩
    · exact hm
    · show 0 < 1 + (a.a.p.k - a.a.p.k)
      lia

end Regions

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
