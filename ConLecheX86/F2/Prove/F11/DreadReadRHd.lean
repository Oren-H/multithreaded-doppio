import ConLecheX86.F2.Prove.F11.DreadReadAux
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassRead
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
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
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Dread.ReadProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open ConLecheX86.F2.Prove.F11.Dread.ReadModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassRead (code)

variable (T : TierI) [XHost]

/-! ## Helpers (fork hd) -/

omit [XHost] in
theorem hd_tagE_lt (v : NodeE) : tagOf (.e v) < 32 := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
theorem hd_app_of_tag {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢

omit [XHost] in
theorem hd_fvar_of_tag {v : NodeE} (h : tagOf (.e v) = 2) : ∃ i ty, v = .fvar i ty := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢

omit [XHost] in
theorem hd_fvarHeadP_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h) :
    fvarHeadP st h = fvarHeadP st f := by
  unfold fvarHeadP; rw [appFnP_app hv hf]

omit [XHost] in
theorem hd_fvarHeadP_fvar {st : Store} {h i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    fvarHeadP st h = some i := by
  unfold fvarHeadP
  rw [appFnP_not (by intro f a e; rw [hv] at e; cases e), hv]

omit [XHost] in
theorem hd_fvarHeadP_none {st : Store} {h : Nat} {v : NodeE} (hv : st.viewE? h = some v)
    (h5 : tagOf (.e v) ≠ 5) (h2 : tagOf (.e v) ≠ 2) : fvarHeadP st h = none := by
  unfold fvarHeadP
  rw [appFnP_not (by intro f a e; rw [hv] at e; cases e; simp [ConLecheX86.Prove.Store.tagOf] at h5), hv]
  cases v <;> first | rfl | (simp [ConLecheX86.Prove.Store.tagOf] at h2)

omit [XHost] in
theorem hd_fvar_lt {st : Store} (hwf : st.WF2) {h i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    i < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have := hwf.fits h ent he
  rw [hn] at this
  simpa [Node.fits] using this

omit [XHost] in
theorem hd_callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem hd_callEntry_rcx (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rcx = s.regs.rcx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
private theorem live_facts_u {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, hu, h32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have h3 : 3 ≤ (Node.e e).units := by
    unfold Node.units; split
    · lia
    · have := ConLecheX86.Prove.F11.words_e_ge e; lia
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by lia, by lia, by lia, by lia, h32⟩

omit [XHost] in
private theorem ix_addr4 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  lia

omit [XHost] in
private theorem rd_unit_low {Q F : SepProp} {a : BitVec 64} {us : List (BitVec 32)}
    (h : Q ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (j : Nat) (w : Width) (hw : w.bytes ≤ 4) (hj : j < us.length) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (4 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w ((us.getD j 0#32).setWidth w.bits) := by
  subst haddr
  exact ConLecheX86.Prove.Store.MemRd.of_words32_unit_lowU h hw hj

omit [XHost] in
private theorem tag_u {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e v)) :=
  ConLecheX86.Prove.Store.tagXu (ConLecheX86.Prove.Store.live_facts2 hok hv).1 (by have := hd_tagE_lt v; lia)

omit [XHost] in
private theorem hd_tag_eq_u {u : BitVec 32} {v : NodeE}
    (hw : BitVec.setWidth 32 (BitVec.setWidth 8 u) = BitVec.ofNat 32 (tagOf (.e v))) {n : Nat} (hn : n < 32)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 u) = BitVec.ofNat 32 n) : tagOf (.e v) = n := by
  rw [hw] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  have := hd_tagE_lt v
  lia

omit [XHost] in
private theorem hd_tag_ne_u {u : BitVec 32} {v : NodeE}
    (hw : BitVec.setWidth 32 (BitVec.setWidth 8 u) = BitVec.ofNat 32 (tagOf (.e v))) {n : Nat}
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 u) == BitVec.ofNat 32 n) = false) : tagOf (.e v) ≠ n := by
  intro e
  rw [hw, e] at h
  simp at h

omit [XHost] in
private theorem hd_lo_u {us : List (BitVec 32)} {j x y : Nat} (h : u64At us j = pack x y) (hx : x < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = x := by
  have hn := congrArg BitVec.toNat h
  unfold u64At pack at hn
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat] at hn
  have h0 := (us.getD j 0).isLt
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl]
  simp only [Nat.reducePow] at hn h0 hx ⊢
  lia

/-- `ib_class_of_motive_var` lent the motive positions read-only. -/
theorem hd_comvL
    (hcv : ConLecheX86.Prove.F11.ClassOfMotiveVar.comvC.Meets 0 (Kraken.Labels.label! "ib_class_of_motive_var")) :
    (lendC ConLecheX86.Prove.F11.ClassOfMotiveVar.comvC
      (fun (y : ConLecheX86.Prove.F11.ClassOfMotiveVar.Args) (_ : MachineData) => X86WP.Heap.pointsToWords32 y.m y.ms)
      (fun _ _ => emp) (fun _ _ _ => emp)).Meets 0 (Kraken.Labels.label! "ib_class_of_motive_var") :=
  X86WP.Heap.meets_lend hcv _ (fun y _ => pointsToWords32RO y.m y.ms) _ _
    (fun y _ => lends_words32 y.m y.ms)
    (fun y _ => by rw [sepConj_emp]; exact entails_refl _)
    (fun y _ _ => by rw [emp_sepConj]; exact entails_anyHeap _)
    (fun _ _ _ => SepProp.NoRO.emp)

set_option maxHeartbeats 8000000 in
theorem r_hd {k : Nat} (hk : XInfixAt code k) {nd : Nat} (hnd : 112 ≤ nd)
    (hcv : ConLecheX86.Prove.F11.ClassOfMotiveVar.comvC.Meets 0 (Kraken.Labels.label! "ib_class_of_motive_var"))
    (x : IArgs T ReadArgs) (R : SepProp) (ra : Int64) (t : MachineData) (L : Lp) (cs : List Nat) (σj : RState)
    (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) (h : Handle) :
    (cuts T nd x R ra t).Region ((readC T nd).Outcome 0 x R ra t) (.hd L cs σj xj φj rtj h) := by
  xenter hk
  obtain ⟨hb, hst, hok, ⟨hbp, hbx, h13, h12⟩, hjl, hcs32, hrc, hcx, hlh, hmR⟩ := hpre
  have hok1 := hst.rep.1
  have har := hok1.arena
  have hwf := hok1.wf
  obtain ⟨hh0, hh3, hws32, hhl, hh32⟩ := live_facts_u hok1 hlh
  have hr15 : s.regs.r15.toBitVec = x.B := by rw [hb.r15]; exact hb.fix.B
  have hB : RdOK s.regs.r15.toBitVec (4 * xj.img.us.length) := by
    rw [hr15]; exact hst.acc.1.2.1
  have ad0 : s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 = x.B + BitVec.ofNat 64 (4 * h) := by
    rw [ix_addr4 _ _ _ hcx, hr15]
  have hQ : LoopMem T x t ra R L cs xj φj rtj s.regs.rsp.toBitVec ⊢ X86WP.Heap.pointsToWords32 x.B xj.img.us ∗ ?F := by
    simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    xent
  have r0 := rd_unit_low hQ h .W8 (by decide) (by lia) ad0
  have a0 : RdOK (s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64) 1 := by
    rw [ix_addr4 _ _ _ hcx]; exact hB.sub _ _ (by lia)
  have ad1 : s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 + 4#64 = x.B + BitVec.ofNat 64 (4 * (h + 1)) := by
    rw [ad0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have r1 := rd_unit_low hQ (h + 1) .W32 (by decide) (by lia) ad1
  have a1 : RdOK (s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 + 4#64) 4 := by
    rw [ad1, ← hr15]; exact hB.sub _ _ (by lia)
  have ad2 : s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 + 8#64 = x.B + BitVec.ofNat 64 (4 * (h + 2)) := by
    rw [ad0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have r2 := rd_unit_low hQ (h + 2) .W32 (by decide) (by lia) ad2
  have a2 : RdOK (s.regs.r15.toBitVec + s.regs.rcx.toBitVec * 4#64 + 8#64) 4 := by
    rw [ad2, ← hr15]; exact hB.sub _ _ (by lia)
  have hneed := hb.fix.need
  obtain ⟨hsr, hsw⟩ := hb.fix.area.guard (slack := 112) (by lia)
  have e112 : t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 := by rw [hb.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e112] at hsr hsw
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hb.rsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsr0 : RdOK s.regs.rsp.toBitVec 112 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hsw0 : WrOK s.regs.rsp.toBitVec 112 := hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  ·
    rename_i h5
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlh
    have htag := tag_u hok1 hv
    obtain ⟨f, a, rfl⟩ := hd_app_of_tag (hd_tag_eq_u htag (by decide) h5)
    obtain ⟨hfl, hal, hf3, ha3⟩ := echild2 hwf hv (Or.inl rfl)
    obtain ⟨hw1, -⟩ : xj.img.us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ xj.img.us.getD (h + 2) 0 = BitVec.ofNat 32 a :=
      (ConLecheX86.Prove.Store.live_facts2 hok1 hv).2.1
    have hflt : f < h := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3
    have hf32 : f < 2 ^ 32 := Nat.lt_trans hflt hh32
    have hcx' : (BitVec.setWidth 64 (xj.img.us.getD (h + 1) 0#32)).toNat = f :=
      ConLecheX86.Prove.Store.unit_val hw1 hf32
    xcut (.hd L cs σj xj φj rtj f)
    · exact ⟨⟨hb.rsp, hb.df, hb.kept, hb.r14, hb.r15, hb.fix⟩, hst, hok, ⟨hbp, hbx, h13, h12⟩, hjl, hcs32, hrc,
        hcx', hfl, by rw [hmR, hd_fvarHeadP_app hv hflt]⟩
    · xsep hm
    · show 2 ^ 34 * _ + f + 1 < 2 ^ 34 * _ + h + 1
      exact Nat.add_lt_add_right (Nat.add_lt_add_left hflt _) 1
  ·
    rename_i h5 h2
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlh
    have htag := tag_u hok1 hv
    have hn5 := hd_tag_ne_u htag h5
    have hn2 := hd_tag_ne_u htag h2
    xcut (.none σj xj φj rtj)
    · refine ⟨⟨hb.rsp, hb.df, hb.kept, hb.r14, hb.r15, hb.fix⟩, hst, ?_⟩
      rw [hmR, hd_fvarHeadP_none hv hn5 hn2]; rfl
    · exact SepProp.Satisfies.mono (loopMem_none T x t ra R L cs xj φj rtj _ hok (by lia) hrc) hm
    · show 0 < _
      lia
  ·
    rename_i h5 h2
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlh
    have htag := tag_u hok1 hv
    obtain ⟨i, ty, rfl⟩ := hd_fvar_of_tag (hd_tag_eq_u htag (by decide) h2)
    have hw1 : u64At xj.img.us (h + 2) = pack i ty := (ConLecheX86.Prove.Store.live_facts2 hok1 hv).2.1
    have hi32 : i < 2 ^ 32 := hd_fvar_lt hok1.wf2 hv
    have hcx' : (BitVec.setWidth 64 (xj.img.us.getD (h + 2) 0#32)).toNat = i := hd_lo_u hw1 hi32
    have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    simp only [LoopMem]
    rw [memRegion_split_below (n := 8) h8]
    xnormt
    xrun hk
    have hmpl := motPosOf_length_le L.sls
    have hn32 := hok.n32
    have hmp32 : ∀ q ∈ motPosOf L.sls, q < 2 ^ 32 := fun q hq => Nat.lt_trans (motPosOf_lt hq) hn32
    have hposOf := posOf_u32s hmp32
    have hlenu : (u32s (motPosOf L.sls)).length = (motPosOf L.sls).length := List.length_map _
    have hsa := hok.sa
    have hm24 := hok.m
    have hmw := hok.mw
    have hr8 := le_round8 (4 * L.sls.length)
    have hle2 := hst.room.le2
    have hrlt := rtj.isLt
    have hMrd : RdOK L.M (4 * (u32s (motPosOf L.sls)).length) := by
      rw [hlenu]; exact racc_rd hb.fix.racc (by lia) (by lia)
    have hjl' : cs.length + 1 ≤ x.a.p.recs.length := hjl
    have hrc4 : (L.RC + BitVec.ofNat 64 (4 * cs.length)).toNat = L.RC.toNat + 4 * cs.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
    have hwr : WrOK s.regs.r13.toBitVec 4 := by
      rw [h13]; exact racc_wr hb.fix.racc (by lia) (by lia)
    have hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by have := hb.fix.al; lia
    have h12' : s.regs.r12.toBitVec.toNat = x.a.p.nP := h12
    xcallHe (hd_comvL hcv) with (⟨L.M, u32s (motPosOf L.sls)⟩ : ClassOfMotiveVar.Args) (frame := F1)
    case hd => decide
    case hmem =>
      simp only [lendC, memRegion_zero, emp_sepConj, sepConj_emp, IbList]
      xnormt
      xent
    case hal => exact hal16
    case hdf => exact hb.df
    case hargs =>
      refine ⟨rfl, ?_, ?_⟩
      · show BitVec.ofNat 64 (motPosOf L.sls).length = _
        rw [hlenu]
      · rw [hlenu]; lia
    case hacc => exact hMrd
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      exact ⟨hsr.within (by simp), hsw.within (by simp)⟩
    case hend =>
      intro ra' a' s' hg
      exact hg.elim
    case hret =>
      intro s1 hres1
      obtain ⟨hrax, -⟩ := hres1
      simp only [hd_callEntry_rdi, hd_callEntry_rcx] at hrax
      rw [h12', hposOf, hcx'] at hrax
      simp only [lendC, memRegion_zero, emp_sepConj, sepConj_emp]
      cases hc : classOfMotiveVar x.a.p.nP (motPosOf L.sls) i with
      | none =>
        rw [hc] at hrax
        simp only [ClassOfMotiveVar.optReg] at hrax
        have hrax' : s1.regs.rax.toBitVec = BitVec.allOnes 64 := hrax
        xnormt
        xrun hk
        ·
          xcut (.none σj xj φj rtj)
          · refine ⟨⟨hb.rsp, by first | rfl | exact hb.df, hb.kept, hb.r14, hb.r15, hb.fix⟩, hst, ?_⟩
            rw [hmR, hd_fvarHeadP_fvar hv]
            simp only [hdRest, hc]
            rfl
          · refine SepProp.Satisfies.mono (loopMem_none T x t ra R L cs xj φj rtj _ hok (by lia) hrc) ?_
            simp only [LoopMem]
            rw [memRegion_split_below (n := 8) h8]
            xnormt
            xsep hm
          · show 0 < _
            lia
        ·
          rename_i _ hmsb
          rw [hrax'] at hmsb
          exact absurd hmsb (by decide)
      | some c =>
        rw [hc] at hrax
        simp only [ClassOfMotiveVar.optReg] at hrax
        have hsplit : memRegion (L.RC + BitVec.ofNat 64 (4 * cs.length)) (4 * x.a.p.recs.length - 4 * cs.length) =
            memRegion (L.RC + BitVec.ofNat 64 (4 * cs.length)) 4 ∗
              memRegion (L.RC + BitVec.ofNat 64 (4 * cs.length) + BitVec.ofNat 64 4)
                (4 * x.a.p.recs.length - 4 * cs.length - 4) := by
          rw [← memRegion_split _ 4 _ (by lia)]; congr 1; lia
        rw [hsplit, ← h13]
        have hrax' : s1.regs.rax.toBitVec = BitVec.ofNat 64 c := hrax
        have hclt : c < (motPosOf L.sls).length := comv_lt hc
        have hc32 : c < 2 ^ 32 := by lia
        have hmsbf : (BitVec.ofNat 64 c).msb = false := by
          rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]; apply decide_eq_false; lia
        have hsw32 : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 c := by
          rw [hrax']; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
        xnormt
        xrun hk
        ·
          rename_i _ hmsb
          rw [hrax', hmsbf] at hmsb
          exact absurd hmsb (by decide)
        ·
          have hbp1 : (s.regs.rbp.toBitVec - 1#64).toNat = x.a.p.recs.length - (cs ++ [c]).length := by
            rw [List.length_append, List.length_singleton]
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
          have hbx1 : s.regs.rbx.toBitVec + 48#64 = shRecs x.a.hdr + BitVec.ofNat 64 (48 * (cs ++ [c]).length) := by
            rw [hbx, List.length_append, List.length_singleton, BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          have h131 : s.regs.r13.toBitVec + 4#64 = L.RC + BitVec.ofNat 64 (4 * (cs ++ [c]).length) := by
            rw [h13, List.length_append, List.length_singleton, BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          xcut (.loop L (cs ++ [c]) σj xj φj rtj)
          · refine ⟨⟨hb.rsp, by first | rfl | exact hb.df, hb.kept, hb.r14, hb.r15, hb.fix⟩, hst, hok,
              ⟨hbp1, hbx1, h131, h12⟩, by simp only [List.length_append, List.length_singleton]; lia, ?_, hrc, ?_⟩
            · intro c' hc'
              rcases List.mem_append.1 hc' with hc' | hc'
              · exact hcs32 c' hc'
              · rw [List.mem_singleton.1 hc']; exact hc32
            · rw [hmR, hd_fvarHeadP_fvar hv, List.length_append, List.length_singleton]
              simp only [hdRest, hc]
          · rw [hsw32] at hm
            rw [List.length_append, List.length_singleton] at h131
            have hN : 4 * x.a.p.recs.length - 4 * (cs.length + 1) = 4 * x.a.p.recs.length - 4 * cs.length - 4 := by
              lia
            simp only [LoopMem, u32s, List.map_append, List.map_cons, List.map_nil, List.length_append,
              List.length_singleton]
            rw [ibList_snoc, List.length_map, ← h13, hN, ← h131, memRegion_split_below (n := 8) h8]
            xnormt
            xsep hm
          · simp only [List.length_append, List.length_singleton]
            lia

end ConLecheX86.F2.Prove.F11.Dread.ReadProof
