import ConLecheX86.F2.Prove.F7.LeafGuard
import ConLecheX86.Prove.F5.Wscoped
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

open_if_ns ConLecheX86.F2.Prove.F7.IotaB.Leaf
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)

variable [XHost]

omit [XHost] in
/-- The stack area split below the top `n` bytes, top-relative. -/
theorem area_split {lo r : BitVec 64} (n : Nat) (h : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 n) n ∗ memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := n) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := r.isLt
  lia

omit [XHost] in
/-- The block's 4128 bytes: the 1024 u32 cells of `F` (any contents) and the 32 bytes above them. -/
theorem blk_split (a : BitVec 64) :
    memRegion a 4128 = (∃∗ F : List (BitVec 32), ⌜F.length = 1024⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a F) ∗
      memRegion (a + 4096#64) 32 := by
  rw [show (4128 : Nat) = 4 * 1024 + 32 from rfl, memRegion_split a (4 * 1024) 32 (by decide),
    ConLecheX86.Prove.F7.WhnfCore.memRegion_words32 a 1024 (by decide)]

omit [XHost] in
/-- The 32 bytes above the block's list: the count, 16 bytes that nothing uses, the padding. -/
theorem top_split (a : BitVec 64) : memRegion (a - 56#64) 32 = memRegion (a - 56#64) 8 ∗ memRegion (a - 48#64) 16 ∗ memRegion (a - 32#64) 8 := by
  rw [show (32 : Nat) = 8 + 24 from rfl, memRegion_split (a - 56#64) 8 24 (by decide), show a - 56#64 + BitVec.ofNat 64 8 = a - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (24 : Nat) = 16 + 8 from rfl, memRegion_split (a - 48#64) 16 8 (by decide), show a - 48#64 + BitVec.ofNat 64 16 = a - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- Opening the block's cells: one list `F` of length 1024. -/
theorem wpS_openF {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : List (BitVec 32) → Prop} {C : List (BitVec 32) → SepProp} {Fr : SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (C a ∗ Fr))) :
    wpS p Q E s (Satisfies ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ Fr)) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [sepExists_sepConj] at hp
  obtain ⟨a, hp⟩ := hp
  dsimp only at hp
  rw [sepConj_assoc, pure_sepConj] at hp
  exact h a hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
/-- The frame's and the block's addresses from `sb = r - 4152`. -/
theorem sb_addrs (r : BitVec 64) :
    r - 4152#64 + 4152#64 = r ∧ r - 4152#64 + 4144#64 = r - 8#64 ∧ r - 4152#64 + 4136#64 = r - 16#64 ∧
      r - 4152#64 + 4128#64 = r - 24#64 ∧ r - 4152#64 + 4120#64 = r - 32#64 ∧
      r - 4152#64 + 4096#64 = r - 56#64 ∧ r - 4152#64 + 4104#64 = r - 48#64 ∧
      r - 4152#64 + 4112#64 = r - 40#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **The fast return** of `leaf_guard` (and every return in the native form): the outcome from the registers, the
answer's facts and the cells. -/
theorem entry_ret {x : GuardArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (v : Bool) (gen' : BitVec 32)
    (ws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : GuardPost x t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat st.regs.rax.toBitVec v gen' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec gen' ws' ∗ R)) :
    leafGuardNC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact fun h hp => ⟨(v, gen', ws'), (pure_intro hφ) h hp⟩

omit [XHost] in
theorem rd_fv2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    (us.getD h 0#32 &&& 256#32 = 0#32) ↔ st.hasFV h = false := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have hfv : (ConLecheX86.Prove.Store.fld (hdrAt us h) 8 1 = 1) = (ent.hdr.fv = true) :=
    (har.node h ent hent).1.fv
  have hh : st.hasFV h = ent.hdr.fv := by
    simp [Store.hasFV, Store.hdrD, Store.hdr?, hent]
  have hw : BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [hdrAt, BitVec.toNat_setWidth]
    have := (us.getD h 0).isLt
    show (us.getD h 0).toNat % 2 ^ 64 % 2 ^ 32 = (us.getD h 0).toNat
    lia
  rw [← hw, ConLecheX86.Prove.F5.Wscoped.rd_and256_iff, hh, hfv]
  simp

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.IotaB.Leaf.code k)
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdiT, hsiT, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
  obtain ⟨himg, hfab, hbase, hml, hst, hwb, hlo⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨-, hix3, hfab32⟩ := kid_facts2 himg (Mdl.decodeE_isSome_of_live himg.wf hfab)
  have hidx : (s.regs.rdi.toBitVec * 4#64).toNat / 4 = s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  simp only [leafGuardNC, GuardMem, WalkCells]
  rw [← h14, ← h15, ← hsp]
  xstep 3
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, by xn h14, by xn h15, by xn hdf,
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩⟩, Whnf.end_any hm (by xent)⟩
  rename_i hg
  have hg' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by simpa [BitVec.ult] using hg
  obtain ⟨hsr24, hsw24⟩ : StackAt 24 s.regs.rsp.toBitVec := hSA.guard (by lia)
  refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
      (x.wbase ↦₆₄* x.mws)) ∗ (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - BitVec.ofNat 64 24).toNat - x.lo.toNat))) ∗ R) ?_ ?_
  · rw [area_split 24 (by lia)]
    xent
  xrun hk
  ·
    rename_i hz
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hfab
    have hfv : x.st.hasFV s.regs.rdi.toBitVec.toNat = false :=
      (rd_fv2 himg.arena (ConLecheX86.Link.node?_of_viewE hv)).mp hz
    xend
    refine entry_ret true x.gen x.mws (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp])
      hdf hsaved hkept ⟨?_, rfl, hml, hst, fun _ _ _ _ _ h => ⟨h, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ ?_
    · show leafGuardS x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = some true
      rw [← hdiT, ← hsiT]
      unfold leafGuardS
      rw [hfv]
      rfl
    · simp only [GuardMem, WalkCells]
      rw [← h14, ← h15, ← hsp, area_split 24 (by lia)]
      xsep hm
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, by xn h14, by xn h15, by xn hdf,
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩⟩, Whnf.end_any hm (by xent)⟩
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, by xn h14, by xn h15, by xn hdf,
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩⟩, Whnf.end_any hm (by xent)⟩
  rename_i hr2 hr3
  have hr2' : x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by simpa [BitVec.ult] using hr2
  have hr3' : 4128 ≤ (s.regs.rsp.toBitVec - 24#64 - x.lim).toNat := by simpa [BitVec.ult] using hr3
  have h24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hroom : x.lim.toNat + 4152 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, h24] at hr3'; lia
  obtain ⟨hsrB, hswB⟩ : StackAt 4152 s.regs.rsp.toBitVec := hSA.guard (by lia)
  have esb : s.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 4128 = s.regs.rsp.toBitVec - 4152#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨-, -, hbase32⟩ := kid_facts2 himg (Mdl.decodeE_isSome_of_live himg.wf hbase)
  have hA := sb_addrs s.regs.rsp.toBitVec
  refine Whnf.wpS_ent (P' := (∃∗ F : List (BitVec 32), ⌜F.length = 1024⌝ ∗
      ConLecheX86.Prove.Store.pointsToWords32 (s.regs.rsp.toBitVec - 4152#64) F) ∗
    (((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
    (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
      (x.wbase ↦₆₄* x.mws)) ∗ (memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 4152#64).toNat - x.lo.toNat))) ∗ R)) ?_ ?_
  · rw [area_split (r := s.regs.rsp.toBitVec - 24#64) 4128 (by lia), esb, blk_split, hA.2.2.2.2.2.1, top_split]
    xent
  refine wpS_openF (fun F hF => ?_)
  have hcom : ∀ (gen : BitVec 32) (ws : List (BitVec 64)) (s' : MachineData), s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 4152#64 → s'.df = false → Kept t s' →
      s'.regs.r13 = t.regs.r13 → s'.regs.r14 = t.regs.r14 → s'.regs.r15 = t.regs.r15 → s'.regs.rbp.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) →
      s'.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) → ws.length = aWords → AllDead gen ws →
      Com x t s' ∧ s'.regs.rbp.toBitVec.toNat = t.regs.rdi.toBitVec.toNat ∧ F.length = 1024 ∧ ws.length = aWords ∧ AllDead gen ws := by
    intro gen ws s' e1 e2 e3 e13 e4 e5 e6 e7 e8 e9
    refine ⟨⟨(by rw [e1, hsp]), e2, e3, e13, e4, e5, ?_, (by rw [← hsp]; exact hal), (by rw [← hsp]; lia), (by rw [← hsp]; exact hSA), ?_, ?_⟩, ?_, hF, e8, e9⟩
    · rw [e7, ← hsiT]; simp only [BitVec.toNat_setWidth]; lia
    · show StoreImgOK2 x.st x.img ∧ (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome = true ∧
        (x.st.viewE? t.regs.rsi.toBitVec.toNat).isSome = true ∧ x.mws.length = aWords ∧ StampsLe x.gen x.mws ∧
        x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ x.lo.toNat + 32 ≤ x.lim.toNat
      rw [← hdiT, ← hsiT]; exact hargs
    · show RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
        WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧
        WrOK x.wbase (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec
      rw [← h14, ← h15, ← hsp]; exact hacc
    · rw [e6, ← hdiT]; simp only [BitVec.toNat_setWidth]; lia
  xrun hk
  ·
    rename_i hc
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by simp only [decide_eq_false_iff_not] at hc; lia
    have e : (x.gen + 1#32).toNat = x.gen.toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    xcut (.run1 (x.gen + 1#32) x.mws F)
    · refine hcom _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hml ?_
      · rfl
      · xn hdf
      · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      · xn h13
      · xn h14
      · xn h15
      · rfl
      · rfl
      · exact fun j hj => by rw [e]; have := hst j hj; lia
    · simp only [GMem, FrameG, WalkCells, BlkCells]
      rw [← h14, ← h15, ← hbx, ← hbp, ← h12, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1]
      xsep hm
  ·
    have h4152 : (s.regs.rsp.toBitVec - 4152#64).toNat = s.regs.rsp.toBitVec.toNat - 4152 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hsp8' : s.regs.rsp.toBitVec - 4152#64 - 8 = s.regs.rsp.toBitVec - 4160#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hsp8o : s.regs.rsp.toBitVec - 4152#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 4160#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have h4160 : (s.regs.rsp.toBitVec - 4160#64).toNat = s.regs.rsp.toBitVec.toNat - 4160 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [area_split (r := s.regs.rsp.toBitVec - 4152#64) 8 (by rw [h4152]; lia)]
    rw [hsp8o]
    xcallHe hw with (⟨x.mws, x.wbase, x.gen + 1#32⟩ : WrapArgs) (frame := Fw)
    case Fw =>
      exact memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ ((s.regs.rsp.toBitVec - 56#64) ↦₆₄ 0#64) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (s.regs.rsp.toBitVec - 4152#64) F ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 4160#64).toNat - x.lo.toNat) ∗ R
    case hd => lia
    case hmem =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs => exact ⟨hml, hwb⟩
    case hacc =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hW, h532, h928⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 4160) (by lia)).guard (by rw [h4160]; lia)
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      xcut (.run1 1#32 (clearStamps x.mws) F)
      · refine hcom _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ((length_clearStamps _).trans hml) ?_
        · rfl
        · first | rfl | xn hdf
        · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
        · xn h13
        · xn h14
        · xn h15
        · rfl
        · rfl
        · intro j hj
          rw [wGen_clearStamps x.mws (by rw [hml]; simp only [aSlots, aWords, kSlots, kWords] at *; lia)]
          decide
      · simp only [GMem, FrameG, WalkCells, BlkCells]
        rw [← h14, ← h15, ← hbx, ← hbp, ← h12, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1,
          hA.2.2.2.2.2.2.1, area_split (r := s.regs.rsp.toBitVec - 4152#64) 8 (by rw [h4152]; lia),
          hsp8o]
        xsep hm

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
