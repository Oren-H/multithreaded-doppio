import ConLecheX86.F2.Prove.F11.G4T.MajorOfTail
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code)

inductive MCut | memok (g : Sp) (j : Nat) (vs : List (BitVec 32))

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

def mcuts (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts MCut where
  lab
    | .memok _ _ _ => "ib_target_major_of__memok"
  pre
    | .memok g j vs => fun s => MemokPre T L nd a t g j vs s
  mem
    | .memok g _ vs => fun s => SepProp.Satisfies (CmpMem T a ra t g vs R s.regs.rsp.toBitVec)
  meas
    | .memok _ _ _ => fun _ => 0

/-! ## The return's memory, piece by piece (no machine) -/

omit [XHost] in
/-- The stack area below the return address, as the frame's 13 cells at `b` and the area below `b`. -/
theorem frame13b {lo b : BitVec 64} (h : lo.toNat + 104 ≤ (b + 104#64).toNat)
    (hb : (b + 104#64).toNat = b.toNat + 104) :
    memRegion lo ((b + 104#64).toNat - lo.toNat) = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗
      memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗
      memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 8 ∗
      memRegion (b + 80#64) 8 ∗ memRegion (b + 88#64) 8 ∗ memRegion (b + 96#64) 8 ∗
      memRegion lo (b.toNat - lo.toNat) := by
  rw [frame13 h]
  have e0 : b + 104#64 - 104#64 = b := BitVec.add_sub_cancel _ _
  have e1 : b + 104#64 - 96#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 104#64 - 88#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 104#64 - 80#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 104#64 - 72#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 104#64 - 64#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 104#64 - 56#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 104#64 - 48#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 104#64 - 40#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 104#64 - 32#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : b + 104#64 - 24#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : b + 104#64 - 16#64 = b + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : b + 104#64 - 8#64 = b + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

omit [XHost] in
/-- The TMAJ's 12 written cells are its 8 words (two u32 cells make one u64 word, `cat32`). -/
theorem tmaj_close (r : BitVec 64) (x0 y0 x1 y1 x2 y2 : BitVec 32) (w3 w4 w5 w6 : BitVec 64) (x7 y7 : BitVec 32) :
    (r ↦₆₄* [y0 ++ x0, y1 ++ x1, y2 ++ x2, w3, w4, w5, w6, y7 ++ x7]) =
      ((r ↦₃₂ x0) ∗ ((r + 4#64) ↦₃₂ y0) ∗ ((r + 8#64) ↦₃₂ x1) ∗ ((r + 12#64) ↦₃₂ y1) ∗
        ((r + 16#64) ↦₃₂ x2) ∗ ((r + 20#64) ↦₃₂ y2) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 32#64) ↦₆₄ w4) ∗
        ((r + 40#64) ↦₆₄ w5) ∗ ((r + 48#64) ↦₆₄ w6) ∗ ((r + 56#64) ↦₃₂ x7) ∗ ((r + 60#64) ↦₃₂ y7)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  rw [← cat32 r x0 y0, ← cat32 (r + 8#64) x1 y1, ← cat32 (r + 16#64) x2 y2, ← cat32 (r + 56#64) x7 y7]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- The argument records given back: the SHAPE header, the member array (cut at member `j`'s record), the `fvs`
list opened (`HsRO`'s witness `vs`). -/
theorem cells_back (a : Args) (r : BitVec 64) (j : Nat) (vs : List (BitVec 32)) (hrun : 5 * j + 5 ≤ a.mw.length)
    (hr : r = shMembers a.hdr + BitVec.ofNat 64 (40 * j)) (hvs : vs.map BitVec.toNat = a.fvs)
    (hvr : RdOK a.fvA (4 * vs.length)) :
    ((a.pA ↦₆₄ᵣ* a.hdr) ∗ ((shMembers a.hdr ↦₆₄ᵣ* a.mw.take (5 * j)) ∗ (r ↦₆₄ᵣ* (a.mw.drop (5 * j)).take 5) ∗
      ((r + 40#64) ↦₆₄ᵣ* (a.mw.drop (5 * j)).drop 5)) ∗ (a.fvA ↦₃₂ᵣ* vs)) ⊢ cells a := by
  unfold IbTargetMajorOf.cells
  rw [ms_split (shMembers a.hdr) r a.mw j hrun hr]
  refine sepConj_mono_right (sepConj_mono_right ?_)
  unfold HsRO
  exact Entails.sepExists_right vs (by rw [pure_sepConj_of_true ⟨hvs, hvr⟩]; exact entails_refl _)

omit [XHost] in
/-- The room given back from the TMAJ's end (`S_IB_TOP = rt + 64`): the list `A`'s cells, its pad and the free
bytes above the old top are the free bytes above `rt + 64`. -/
theorem room_back (S rb rt rl : BitVec 64) (k : Nat) (vs : List (BitVec 32)) (hlen : vs.length = k)
    (htop : (topA rt k).toNat = rt.toNat + 64 + round8 (4 * k)) (hle : (topA rt k).toNat ≤ rl.toNat)
    (h64 : (rt + 64#64).toNat = rt.toNat + 64) :
    (((S + 936#64) ↦₆₄ rb) ∗ ((S + 944#64) ↦₆₄ (rt + 64#64)) ∗ ((S + 952#64) ↦₆₄ rl) ∗
      memRegion (topA rt k) (rl.toNat - (topA rt k).toNat) ∗ X86WP.Heap.pointsToWords32 (rt + 64#64) vs ∗
      memRegion (rt + 64#64 + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k)) ⊢
      IbRoom S rb (rt + 64#64) rl := by
  unfold IbRoom
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_))
  have hr8 := round8_le (4 * k)
  have hl := rl.isLt
  have e1 : memRegion (rt + 64#64) (rl.toNat - (rt + 64#64).toNat) =
      memRegion (rt + 64#64) (4 * k) ∗ memRegion (rt + 64#64 + BitVec.ofNat 64 (4 * k))
        ((round8 (4 * k) - 4 * k) + (rl.toNat - (topA rt k).toNat)) :=
    region_cut _ _ (4 * k) _ _ rfl (by rw [h64]; lia) (by lia)
  have e2 : memRegion (rt + 64#64 + BitVec.ofNat 64 (4 * k))
        ((round8 (4 * k) - 4 * k) + (rl.toNat - (topA rt k).toNat)) =
      memRegion (rt + 64#64 + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k) ∗
        memRegion (topA rt k) (rl.toNat - (topA rt k).toNat) :=
    region_cut _ _ _ _ _ (by rw [addr_step, Nat.add_sub_cancel' hr8]) rfl (by lia)
  rw [e1, e2]
  have hb : 4 * vs.length ≤ 2 ^ 64 := by rw [hlen]; lia
  have hv := ibl_region (rt + 64#64) vs hb
  rw [hlen] at hv
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hv)) ?_
  exact Entails.of_eq (by ac_rfl)

omit [XHost] in
/-- The TMAJ's 8 words at `rt` are the member arm's `out` (its `MajRest` pure). -/
theorem out_member (a : Args) (v : TargetMajor) (st : MachineData) (rt : BitVec 64) (j : Nat)
    (tm : List (BitVec 64)) (hv : v.member = some j)
    (h1 : TmOK v tm ∧ st.regs.rax.toBitVec = rt ∧ tmPfvs tm = a.pfA ∧ tmNfs tm = 0#64 ∧ v.pfvs = a.pfvs ∧
      v.nfs = [] ∧ rt.toNat + 64 ≤ (rt + 64#64).toNat)
    (h2 : ∃ ms : MemberShape, a.p.members[j]? = some ms ∧ v.ctors = ms.ctors ∧ v.ds = a.fvs.take a.p.nP ∧
      tmDs tm = a.fvA ∧ tmCtors tm = shCtors a.hdr + BitVec.ofNat 64 (24 * (msCtor0 a.mw j).toNat)) :
    (rt ↦₆₄* tm) ⊢ out a v st rt (rt + 64#64) := by
  unfold out
  refine Entails.sepExists_right tm ?_
  rw [pure_sepConj_of_true h1]
  simp only [MajRest, hv]
  rw [sepConj_comm, pure_sepConj_of_true ⟨trivial, h2⟩]
  exact entails_refl _

omit [XHost] in
/-- The return's memory from its four parts (the room, the cells, the out). -/
theorem post_mono {X K W Rm Rm' Cl Cl' O O' M F : SepProp} (h1 : Rm' ⊢ Rm) (h2 : Cl' ⊢ Cl) (h3 : O' ⊢ O) :
    (X ∗ ((K ∗ W ∗ Rm' ∗ Cl' ∗ O' ∗ M) ∗ F)) ⊢ (X ∗ ((K ∗ W ∗ Rm ∗ Cl ∗ O ∗ M) ∗ F)) :=
  sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono_left h3))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem r_memok {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 112 ≤ nd) (a : IArgs T Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : Sp) (j : Nat) (vs : List (BitVec 32)) :
    (mcuts T L nd a R ra t).Region ((majorOfC T L nd).Outcome 0 a R ra t) (.memok g j vs) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ⟨hbx, hbp, h12, h13, hcx, hdx, hsi, hr8,
    hr9, hr10, hr11, hpre11, hfi, hus, hnpa, hsp_ok, hI32, hroom, htop, hvs, hvr⟩, hr11e⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, -, -, -, -, -, hshp, hmsn, hmsi, hmsc, hnp, hpf, hpl, hrs, hlive, hmroom⟩, hrep, -, -, hneed, hroom0⟩,
    hxa⟩ := id hargs
  obtain ⟨hka, hra, ⟨hrh, hrm⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 104) (by lia)
  have e104 : t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec := by
    rw [hsp]; exact BitVec.add_sub_cancel _ _
  rw [e104] at hsr hsw
  have hwf : a.σ.store.WF := hrep.1.wf
  have hle2 : (topA a.rt g.args.length).toNat ≤ a.rl.toNat := hroom.le2
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hr8le := round8_le (4 * g.args.length)
  have hfi' := (List.findIdx?_eq_some_iff_getElem.mp hfi)
  obtain ⟨hjl, hjn, -⟩ := hfi'
  have hjk : j < a.a.p.k := by
    show j < a.a.p.members.length; simpa [BlockShape.memberNames] using hjl
  have hwl : a.a.mw.length = 5 * a.a.p.k := hmsn.1
  have hrun : 5 * j + 5 ≤ a.a.mw.length := by lia
  have hrec : 4 < ((a.a.mw.drop (5 * j)).take 5).length := by
    simp only [List.length_take, List.length_drop]; lia
  have hk32 : a.a.p.k < 2 ^ 32 := by
    have := hshp.2.1
    simp only [ShK, lo32] at this
    rw [← this]; exact BitVec.isLt _
  have hrecR : RdOK s.regs.rsi.toBitVec (8 * ((a.a.mw.drop (5 * j)).take 5).length) := by
    have e40 : (BitVec.ofNat 64 (40 * j)).toNat = 40 * j := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
    refine RdOK.within hrm ?_
    rw [hsi, bv_add_sub_cancel_left, e40, List.length_take, List.length_drop]
    lia
  have hhl : 8 < a.a.hdr.length := by rw [hshp.1]; decide
  have hrh' : RdOK s.regs.rbx.toBitVec (8 * a.a.hdr.length) := by rw [hbx]; exact hrh
  have hS14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS14]; exact hra.2.1
  have hwt : WrOK s.regs.rbp.toBitVec 64 := by
    rw [hbp]; refine WrOK.within hwr ?_
    rw [BitVec.sub_self, BitVec.toNat_zero]; lia
  simp only [CmpMem, IbList, IbRoom, FrameF]
  rw [ms_split (shMembers a.a.hdr) s.regs.rsi.toBitVec a.a.mw j hrun hsi, tmaj_split a.rt, ← hbp, ← hbx,
    show a.S + 944#64 = s.regs.r14.toBitVec + 944#64 by rw [hS14]]
  have hrt64 : (a.rt + 64#64).toNat = a.rt.toNat + 64 := by
    have := (topA a.rt g.args.length).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hb104 : (s.regs.rsp.toBitVec + 104#64).toNat = s.regs.rsp.toBitVec.toNat + 104 := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    have := harea'.2.1
    rw [← hsp]; lia
  have hlo104 : a.lo.toNat + 104 ≤ (s.regs.rsp.toBitVec + 104#64).toNat := by rw [← hsp]; lia
  have hm32 : a.a.mty < 2 ^ 32 := hlive.lt32 hwf
  have hnP32 : a.a.p.nP < 2 ^ 32 := by
    have := hshp.2.2.1
    simp only [ShNP, hi32] at this
    rw [← this]; exact BitVec.isLt _
  have hus32 : g.us < 2 ^ 32 := by
    have := hshp.2.2.2.2
    simp only [ShLvls, hi32] at this
    rw [hus, ← this]; exact BitVec.isLt _
  obtain ⟨ms, hms, hmod⟩ := memok_model T (fe := a.fe) hwf hm32 hsp_ok hfi hpl hus hnpa hnp
    (fun i hi => hpre11 i (by lia))
  have htm := memok_tmok (a := a.a) (ms := ms) hcx hI32 hr8 hus32 hr9 hnP32 hdx hjk hk32 (rfl : a.a.fvA = a.a.fvA) hms hmsi hmsc hpf hnp
  obtain ⟨htmok, htpf, htnf, hvpf, hvnf, hrest⟩ := htm
  xrun hk
  xend
  rw [hbp, h12, hS14, hr10, hbx] at hm
  refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (memberM a.a g.I g.us j ms) a.σ a.x a.φ (a.rt + 64#64) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    hkept ⟨hmod, ⟨hmroom ms (List.mem_of_getElem? hms), fun h => absurd h (by simp [memberM])⟩, hrep, ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩, hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, by rw [hrt64]; lia, ?_⟩
    rfl ?_
  · show s.regs.rsp.toBitVec + 112#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp, BitVec.add_assoc]; rfl
  · have h1 := hroom0.le1
    have h2 := hroom0.al_top
    exact ⟨by rw [hrt64]; lia, by rw [hrt64]; lia, by rw [hrt64]; lia, hroom0.al_lim⟩
  · rw [hsp, frame13b hlo104 hb104]
    refine SepProp.Satisfies.mono (entails_trans ?_ (post_mono
      (room_back a.S a.rb a.rt a.rl g.args.length (g.args.map (BitVec.ofNat 32)) (List.length_map _) htop hle2 hrt64)
      (cells_back a.a s.regs.rsi.toBitVec j vs hrun hsi hvs hvr)
      (out_member a.a _ _ a.rt j
        (memokTm a.a s.regs.rcx.toBitVec s.regs.r8.toBitVec s.regs.r9.toBitVec s.regs.rdx.toBitVec a.a.fvA j)
        rfl ⟨htmok, hbp, htpf, htnf, hvpf, hvnf, Nat.le_of_eq hrt64.symm⟩ hrest))) hm
    rw [memokTm, tmaj_close]
    xent

theorem memok_region {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 112 ≤ nd) : MemokRegion T L nd := by
  intro a R ra t g j vs s hpre hm
  exact Cuts.runs_label (mcuts T L nd a R ra t)
    (fun i => match i with | .memok g j vs => r_memok T L hk nd hnd a R ra t g j vs) (MCut.memok g j vs) rfl hpre hm

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
