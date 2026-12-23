import ConLecheX86.F2.Prove.F11.G4T.MajorOfTable
import ConLecheX86.Prove.F11.StreamRO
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
import ConLecheX86.F2.Prove.F5.Spine2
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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Blk.CGModel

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
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code code_eq_text)

/-- No member named `I`. -/
theorem findIdx_none {p : BlockShape} {I : Handle}
    (h : ∀ j (hj : j < p.members.length), (p.members[j]).cvT.name ≠ I) :
    p.memberNames.findIdx? (· == I) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  simp only [BlockShape.memberNames, List.mem_map] at hx
  obtain ⟨m, hm, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  simpa using h j hj

/-- Member `t` is the first named `I`. -/
theorem findIdx_some {p : BlockShape} {I : Handle} {t : Nat} (ht : t < p.members.length)
    (hI : (p.members[t]).cvT.name = I)
    (h : ∀ j (hj : j < t) (hk : j < p.members.length), (p.members[j]).cvT.name ≠ I) :
    p.memberNames.findIdx? (· == I) = some t := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simp [BlockShape.memberNames, ht], by simp [BlockShape.memberNames, hI], ?_⟩
  intro j hj
  simpa [BlockShape.memberNames] using h j hj (Nat.lt_trans hj ht)

/-- An `HsRO` list opened at an exit. -/
theorem ExitS_openHs [XHost] {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData}
    {X F : SepProp} {L : BitVec 64} {hs : List Handle} (hX : X ⊢ HsRO L hs ∗ F)
    (h : ∀ vs : List (BitVec 32), vs.map BitVec.toNat = hs → RdOK L (4 * vs.length) →
      ExitS E a s (SepProp.Satisfies ((L ↦₃₂ᵣ* vs) ∗ F))) :
    ExitS E a s (SepProp.Satisfies X) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono hX hm
  simp only [HsRO, sepExists_sepConj_left] at hp
  obtain ⟨v, hv⟩ := hp
  dsimp only at hv
  rw [sepConj_assoc, pure_sepConj] at hv
  exact h v hv.1.1 hv.1.2 m ⟨hh, hv.2, hk⟩

/-- The member array's record `j` (5 words) taken out at its address. -/
theorem ms_split (b r : BitVec 64) (mw : List (BitVec 64)) (j : Nat) (h : 5 * j + 5 ≤ mw.length)
    (hr : r = b + BitVec.ofNat 64 (40 * j)) :
    (b ↦₆₄ᵣ* mw) = ((b ↦₆₄ᵣ* mw.take (5 * j)) ∗ (r ↦₆₄ᵣ* (mw.drop (5 * j)).take 5) ∗
      ((r + 40#64) ↦₆₄ᵣ* (mw.drop (5 * j)).drop 5)) := by
  rw [chunk_run b mw (5 * j) 5 h, hr, show 8 * (5 * j) = 40 * j by omega]

theorem ms_word (mw : List (BitVec 64)) (j i : Nat) (hi : i < 5) (h : 5 * j + 5 ≤ mw.length) :
    ((mw.drop (5 * j)).take 5).getD i 0#64 = mw.getD (5 * j + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp [hi]

/-- Member `j`'s name word against the head's name `I` (in `ecx`): equal exactly when the member is named `I`. -/
theorem name_eq_iff {p : BlockShape} {mw : List (BitVec 64)} (hms : MsNames p mw) {j : Nat} (hj : j < p.k)
    {rcx : BitVec 64} {I : Nat} (hc : rcx.toNat = I) (hI : I < 2 ^ 32) :
    BitVec.setWidth 32 rcx = BitVec.setWidth 32 (((mw.drop (5 * j)).take 5).getD 0 0#64 >>> 0) ↔
      (p.members[j]'hj).cvT.name = I := by
  have hl := hms.1
  have hn := hms.2 j hj
  rw [BitVec.ushiftRight_zero, ms_word mw j 0 (by omega) (by omega)]
  simp only [Nat.add_zero]
  have e : p.memberNames.getD j 0 = (p.members[j]'hj).cvT.name := by
    simp only [BlockShape.memberNames, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show j < p.members.length from hj)]
    rfl
  rw [e] at hn
  simp only [lo32, BitVec.toNat_setWidth] at hn
  have h1 : rcx.toNat % 2 ^ 32 = rcx.toNat := Nat.mod_eq_of_lt (by rw [hc]; exact hI)
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at this
    rw [h1, hn, hc] at this
    exact this.symm
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    rw [h1, hn, hc, h]

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 4000000 in
theorem r_find {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 112 ≤ nd) (a : IArgs T Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Sp) :
    (cuts T L nd a R ra t).Region ((majorOfC T L nd).Outcome 0 a R ra t) (.find g) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hbx, hbp, h12, h13, hax, hcx, hdi, hdxk,
    hsi, hne, hsp_ok, hI32, hroom, htop⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, -, -, -, -, -, hshp, hmsn, hmsi, hmsc, hnp, hpf, hpl, hrs, hlive, hmroom⟩, hrep, -, -, hneed, -⟩, -⟩ := id hargs
  obtain ⟨hka, -, ⟨hrh, hrm⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 104) (by omega)
  have e104 : t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec := by
    rw [hsp]; exact BitVec.add_sub_cancel _ _
  rw [e104] at hsr hsw
  have hwf : a.σ.store.WF := hrep.1.wf
  by_cases hj : s.regs.rdx.toBitVec.toNat < a.a.p.k
  ·
    have hwl : a.a.mw.length = 5 * a.a.p.k := hmsn.1
    have hrun : 5 * s.regs.rdx.toBitVec.toNat + 5 ≤ a.a.mw.length := by omega
    have hk32 : a.a.p.k < 2 ^ 32 := by
      have := hshp.2.1
      simp only [ShK, lo32] at this
      rw [← this]; exact BitVec.isLt _
    have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
    have hlf := F5.Spine.live_facts hrep.1 hsp_ok.2.2.2
    obtain ⟨hcgI, hcgU, hcg4⟩ := ConLecheX86.F2.Prove.F11.Blk.cgNode_const hrep.1.wf2 hrep.1.arena hsp_ok.2.2.2
    have hidx1 : s.regs.rax.toBitVec.toNat + 3 < a.x.img.us.length := by
      have h4 := hcg4; (try simp only [Handle] at h4); rw [hax]; omega
    have hacc' : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := by rw [hB15]; exact RdOK.of_wr hka.1.2.1
    have hhl : 8 < a.a.hdr.length := by rw [hshp.1]; decide
    have hrh' : RdOK s.regs.rbx.toBitVec (8 * a.a.hdr.length) := by rw [hbx]; exact hrh
    have hrec : 4 < ((a.a.mw.drop (5 * s.regs.rdx.toBitVec.toNat)).take 5).length := by
      simp only [List.length_take, List.length_drop]; omega
    have hrecR : RdOK s.regs.rsi.toBitVec (8 * ((a.a.mw.drop (5 * s.regs.rdx.toBitVec.toNat)).take 5).length) := by
      have e40 : (BitVec.ofNat 64 (40 * s.regs.rdx.toBitVec.toNat)).toNat = 40 * s.regs.rdx.toBitVec.toNat := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine RdOK.within hrm ?_
      rw [hsi, bv_add_sub_cancel_left, e40, List.length_take, List.length_drop]
      omega
    simp only [FindMem, IbTargetMajorOf.cells, F7.KCells, StoreCells2]
    rw [ms_split (shMembers a.a.hdr) s.regs.rsi.toBitVec a.a.mw s.regs.rdx.toBitVec.toNat hrun hsi, ← hB15, ← hbx]
    have hrdx1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hkid := const_kids hrep.1.wf2 hsp_ok.2.2.2
    xrun hk
    ·
      rename_i heq
      exfalso
      have := congrArg BitVec.toNat heq
      omega
    ·
      have hname : (BitVec.setWidth 32 s.regs.rcx.toBitVec == BitVec.setWidth 32
          (((a.a.mw.drop (5 * s.regs.rdx.toBitVec.toNat)).take 5).getD 0 0#64 >>> 0)) = false := by assumption
      xcut (.find g)
      · refine ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hbx, hbp, h12, h13, hax, hcx, hdi, ?_,
          ?_, ?_, hsp_ok, hI32, hroom, htop⟩
        · show (s.regs.rdx.toBitVec + 1#64).toNat ≤ a.a.p.k
          rw [hrdx1]; omega
        · show s.regs.rsi.toBitVec + 40#64 =
            shMembers a.a.hdr + BitVec.ofNat 64 (40 * (s.regs.rdx.toBitVec + 1#64).toNat)
          rw [hsi, hrdx1]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · intro j hj2 hjm
          change j < (s.regs.rdx.toBitVec + 1#64).toNat at hj2
          rw [hrdx1] at hj2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj3 | rfl
          · exact hne j hj3 hjm
          · intro hn
            have := (name_eq_iff hmsn hj hcx hI32).mpr hn
            simp [this] at hname
      · simp only [FindMem, IbTargetMajorOf.cells, F7.KCells, StoreCells2]
        rw [ms_split (shMembers a.a.hdr) s.regs.rsi.toBitVec a.a.mw s.regs.rdx.toBitVec.toNat hrun hsi, ← hB15, ← hbx]
        xsep hm
      · show 2 ^ 68 + (a.a.p.k - (s.regs.rdx.toBitVec + 1#64).toNat) < 2 ^ 68 + (a.a.p.k - s.regs.rdx.toBitVec.toNat)
        rw [hrdx1]; omega
    ·
      xend
      exact majorOf_out_end T L ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (any_rest (by xent) hm)
    ·
      xend
      exact majorOf_out_end T L ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (any_rest (by xent) hm)
    ·
      have hname : BitVec.setWidth 32 s.regs.rcx.toBitVec = BitVec.setWidth 32
          (((a.a.mw.drop (5 * s.regs.rdx.toBitVec.toNat)).take 5).getD 0 0#64 >>> 0) := by assumption
      have hlv : a.x.img.us.getD (s.regs.rax.toBitVec.toNat + 3) 0#32 =
          BitVec.setWidth 32 (a.a.hdr.getD 3 0#64 >>> 32) := by assumption
      have hnpa : s.regs.r13.toBitVec.ult
          (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 32))) = false := by assumption
      refine ExitS_openHs (L := a.a.fvA) (hs := a.a.fvs) (by xent) fun vs hvs hvr => ?_
      have hname' := (name_eq_iff hmsn hj hcx hI32).mp hname
      xcut (.cmp g s.regs.rdx.toBitVec.toNat vs)
      · refine ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hbx, hbp, h12, h13, hcx, rfl, hsi,
          ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, hsp_ok, hI32, hroom, htop, hvs, hvr⟩
        · simp only [hax]
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
          exact hcgU
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 32))).toNat = a.a.p.nP
          have := hshp.2.2.1
          simp only [ShNP, hi32, BitVec.toNat_setWidth] at this
          simp only [BitVec.toNat_setWidth, Nat.reducePow]
          omega
        · show (0#64).toNat ≤ a.a.p.nP
          simp
        · intro i hi
          exact absurd hi (by simp)
        · exact findIdx_some (p := a.a.p) hj hname' fun j' hj' hjm => hne j' hj' hjm
        · have h2 : (BitVec.setWidth 32 (a.a.hdr.getD 3 0#64 >>> 32)).toNat = a.a.lv := hshp.2.2.2.2
          have h3 := congrArg BitVec.toNat hlv
          rw [h2] at h3
          simp only [hax] at h3
          first | exact hcgU.symm.trans h3 | exact h3.symm.trans hcgU | omega
        · have hn2 : ¬ (s.regs.r13.toBitVec.toNat <
              (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 32))).toNat) := by
            intro h
            have h' : s.regs.r13.toBitVec.ult
                (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 32))) = true := by
              unfold BitVec.ult; exact decide_eq_true h
            rw [h'] at hnpa; exact Bool.noConfusion hnpa
          have := hshp.2.2.1
          simp only [ShNP, hi32, BitVec.toNat_setWidth] at this hn2
          simp only [Nat.reducePow] at hn2
          omega
      · simp only [CmpMem, F7.KCells, StoreCells2]
        rw [ms_split (shMembers a.a.hdr) s.regs.rsi.toBitVec a.a.mw s.regs.rdx.toBitVec.toNat hrun hsi, ← hB15, ← hbx]
        xsep hm
      · show 2 ^ 66 + (a.a.p.nP - (0#64).toNat) < 2 ^ 68 + (a.a.p.k - s.regs.rdx.toBitVec.toNat)
        have := hshp.2.2.1
        simp only [ShNP, hi32] at this
        have : a.a.p.nP < 2 ^ 32 := by rw [← this]; exact BitVec.isLt _
        simp only [BitVec.toNat_ofNat]
        omega
  ·
    have hjk : s.regs.rdx.toBitVec.toNat = a.a.p.k := by omega
    xrun hk
    · rename_i heq
      xcut (.outside g)
      · have hm32 : a.a.mty < 4294967296 := hlive.lt32 hwf
        obtain ⟨hA', hF', -⟩ := spine_model T hwf hm32 hsp_ok.1 hsp_ok.2.1 hsp_ok.2.2.1
        have hfi := findIdx_none (p := a.a.p) (I := g.I) fun j hj => hne j (by rw [hjk]; exact hj) hj
        exact ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hbx, hbp, h12, h13, hcx, hI32,
          hsp_ok, hroom, htop, model_outside T hA' hF' hsp_ok.2.2.2 hfi⟩
      · exact hm
      · omega
    · rename_i hne'
      exfalso
      simp only [beq_eq_false_iff_ne, ne_eq] at hne'
      exact hne' (BitVec.eq_of_toNat_eq (hjk.trans hdi.symm))

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
