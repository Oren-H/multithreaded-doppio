import ConLecheX86.F2.Prove.F11.Tbl.BtCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Tbl.BlockTablesCode (code)

namespace ConLecheX86.F2.Prove.F11.Tbl.BlockTables
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

open_if_ns ConLecheX86.F2.Prove.F11.Tbl

variable [XHost] (T : TierI)

theorem r_entry {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T FA nd a R ra t).Region ((blockTablesKW T FA (64 + nd)).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, ⟨hdr, hin, hH⟩, hlive⟩, hFA, hNA⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hRacc, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (48 + (64 + nd)) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  have hrh := ro_acc hRacc hin
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  refine wpS_conseq (fun m hm => take_sat hin hm) ?_
  delta ERest
  rw [frame5 h40, ← hdi]
  rw [← hdi] at hrh
  have hhl8 : 8 < hdr.length := by rw [hhl]; decide
  have hk32 : a.a.p.members.length < 2 ^ 32 := by
    have := (lo32 hdr 0).isLt; unfold ShK BlockShape.k at hK; lia
  xrun hk
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 48#64) := harea.below (n := 48) (by lia)
  have hsub40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) halloc (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨8 + 8 * a.a.p.members.length⟩⟩ : IArgs T AlA)
    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
    ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 8#64 + 8#64).toNat = _
    rw [BitVec.ushiftRight_zero]
    unfold ShK BlockShape.k at hK
    simp only [BitVec.toNat_add, BitVec.toNat_mul, u32_toNat, BitVec.toNat_ofNat]
    show _ = 8 + 8 * a.a.p.members.length
    have : (BitVec.setWidth 32 (hdr.getD 0 0#64)).toNat = a.a.p.members.length := hK
    lia
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed =>
    show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
    lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea =>
    show StackArea a.lo (s.regs.rsp.toBitVec - 40#64 - 8#64)
    rw [show s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact harea'
  case hal =>
    show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
    lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkeep
    cases v
    delta IAt
    dsimp only
    refine wpS_pull4 (fun ⟨hrax, hrt1'⟩ => ?_)
    have hrax' : s1.regs.rax.toBitVec = a.rt := hrax
    have hσ1 : σ1 = a.σ := (pure_ok hM1).2
    have hr8 : round8 (8 + 8 * a.a.p.members.length) = 8 * (1 + a.a.p.members.length) := by
      unfold round8; lia
    rw [show memRegion a.rt (round8 (8 + 8 * a.a.p.members.length)) =
      memRegion s1.regs.rax.toBitVec (8 * (1 + a.a.p.members.length)) by rw [hrax', hr8]]
    have hwq : WrOK s1.regs.rax.toBitVec (a.rl.toNat - a.rt.toNat) := by rw [hrax']; exact hra.2.2.2
    have hlim1 : a.rt.toNat + 8 * (1 + a.a.p.members.length) ≤ a.rl.toNat := by
      have h2 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
      rw [hr8] at hrt1'; lia
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    subst hσ1
    xcut (.loop ⟨0, [], a.σ, x1, φ1, rt1, hdr⟩)
    · refine ⟨⟨?_, hdi, hrax', rfl, rfl, h14', h15', ?_, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
        by rw [← hsp]; exact hal, hin, hH, ConLecheX86.F2.Prove.F11.InstPis.Done.zero _ _ _, ?_, hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1,
        hkeep⟩,
        Nat.zero_le _⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
        rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · first | rfl | exact hdf
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
      · intro tb htb; simp at htb
    · rw [hbx, hbp, h12, h13, hdi, show 8 * (1 + a.a.p.members.length) - 0 - 8 = 8 * a.a.p.members.length by lia]
        at hm
      have hm2 := give_sat hin (Satisfies.mono (Q := (a.a.pa ↦₆₄ᵣ* hdr) ∗ (ROCells a.a.R ∗ _)) (by xent) hm)
      have hm3 := Satisfies.mono (Q := memRegion (s1.regs.rax.toBitVec + 8#64) (8 * a.a.p.members.length) ∗ _)
        (by xent) hm2
      obtain ⟨ws0, hl0, hm4⟩ := sat_front_words (by lia) hm3
      refine sat_ex_pure (a.a.pa :: ws0) ⟨TQPart.init _ _ _ _ hl0, ?_⟩ ?_
      · show 8 * (ws0.length + 1) = rt1.toNat - a.rt.toNat
        rw [hr8] at hrt1'; lia
      · delta LCells
        dsimp only
        have e40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        have e32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [pointsToWords64_cons, e40, e32, e24, e16, e8]
        xsep hm4
    · show 2 * (a.a.p.members.length - 0) + 2 < 2 ^ 70
      lia

end ConLecheX86.F2.Prove.F11.Tbl.BlockTables
