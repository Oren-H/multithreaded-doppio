import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Entry

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim stepU kidsU uAll cat2 uAll_single cat2_assoc)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tOff8 tWords uidx uslot lpuC)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK rd_unit64 u64At_lo_pack)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid any_front SetRuns)
open ConLecheX86.Prove.Kept.Fresh (Bin nodes_of_viewE viewE_of_decodeE crGo_let seqW_true seqW_false dec_let)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

/-- The words in front of a call for a let's later child, by the entry's stack pointer. -/
theorem fr3_let {R : SepProp} {ra : Int64} {p d w : BitVec 64} :
    Fr3 R ra (p - 24#64) d w = memRegion (p - 24#64) 8 ∗ (((p - 16#64) ↦₆₄ w) ∗ ((p ↦₆₄ ra.toBitVec) ∗ (((p - 8#64) ↦₆₄ d) ∗ R))) := by
  unfold Fr3
  rw [show p - 24#64 + 8#64 = p - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show p - 24#64 + 24#64 = p by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show p - 24#64 + 16#64 = p - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem fr1_let {R : SepProp} {ra : Int64} {p d : BitVec 64} : Fr1 R ra (p - 8#64) d = (p ↦₆₄ ra.toBitVec) ∗ (((p - 8#64) ↦₆₄ d) ∗ R) := by
  unfold Fr1
  rw [show p - 8#64 + 8#64 = p by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

variable [XHost]

set_option maxHeartbeats 2000000 in
/-- **A let**: its type, its value, its body. -/
theorem r_lett {k : Nat} (hk : XInfixAt goCode k) (x : NArgs) (hch : ChildRuns x.r.h) (R : SepProp) (ra : Int64) (t : MachineData) (ty w b : Handle) :
    (gcuts x R ra t).Region (NOut x R ra t) (.lett ty w b) := by
  xenter hk
  obtain ⟨hs, hst, hv⟩ := hpre
  have hG := hst.good
  obtain ⟨hrs, hsv, hdf, hrdi⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hG.ar hv
  have hu8 : (Node.e (.letE ty w b)).units = 8 := rfl
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hfld := (hG.ar.node x.r.h ent hent).2
  rw [hentv] at hfld
  obtain ⟨h1, h2, h3, d1, d2, d3⟩ := dec_let hv hst.dec
  have h32 : ∀ c : Handle, c < x.r.h → @LT.lt Nat _ c (2 ^ 32) := by intro c hc; simp only [NArgs.st0] at hl32; simp only [Handle] at hc hr1 ⊢; lia
  obtain ⟨hu1, hu2⟩ := u64At_pack hfld.1 (h32 _ h1) (h32 _ h2)
  have hu3 := u64At_lo_pack hfld.2 (h32 _ h3)
  have hdi : s.regs.rdi.toBitVec.toNat = x.r.h := by rw [hrdi]; exact hst.rdi
  have hroom := hst.room
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hrs]; exact hst.wrS 8 (by lia)
  have hW16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by rw [hrs]; exact hst.wrS 16 (by lia)
  have hR8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr hW8
  have hR16 : RdOK (s.regs.rsp.toBitVec - 16#64) 8 := RdOK.of_wr hW16
  simp only [NArgs.st0] at hrB hl32 hu1 hu2 hu3
  try simp only [Handle] at hr1 hr2 hdi
  have hix2 : s.regs.rdi.toBitVec.toNat + 2 < x.r.us.length := by lia
  have hCn := kid_unit (x := x) (v := x.st0) (j := 2) hdi (h32 _ h1) hu1
  have hrw : crGo { x.r.st with res := {} } x.r.V x.r.lN x.r.lS {} x.r.h x.r.vis = seqW (Kid x.r ty x.r.vis) fun vis => seqW (Kid x.r w vis) fun vis => seqW (Kid x.r b vis) fun vis =>
      some (true, vis.insert x.r.h) := crGo_let (st := { x.r.st with res := {} }) hst.new hv h1 h2 h3
  have hU : x.U x.r.h = cat2 (cat2 (x.U ty) (x.U w)) (x.U b) := by
    rw [names_step hst.fix.used hv hst.lp, cat2_assoc]
    show cat2 (x.U ty) (cat2 (x.U w) (uAll x.U [b])) = _
    rw [uAll_single]
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hrs]
  have hsp24 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hrs]
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hrs]
  have hsN8 := sub8_toNat (p := s.regs.rsp.toBitVec) (lo := x.r.lo.toNat) (by lia)
  have hsplit : memRegion x.r.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.r.lo.toNat) = memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion x.r.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.r.lo.toNat)) := by
    rw [area16 (by lia), show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 8#64 - 16#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  show wpS _ _ _ _ (Satisfies (OMem x R ra t x.st0))
  rw [omem_eq hs hst.rbx]
  unfold NOpen
  rw [area8 (by lia)]
  simp only [NArgs.st0] at hCn ⊢
  xrun hk
  refine wpS_nown (x := x) (v := x.st0) (c := ty) (F := Fr1 R ra (s.regs.rsp.toBitVec - 8#64) s.regs.rdi.toBitVec) (fun ra' t' hp => hch (x.at x.st0 ty) _ ra' t' h1 hp) ?_ d1 (by xtgt) ?_ ?_ ?_ ?_
  · exact hst.walk 8 (.inl rfl) hsv hdf hsp8 hG hCn
  · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr1_let]
    unfold NOpen
    simp only [NArgs.st0]
    xent
  ·
    intro s1 v1 k1 g1 _ c1
    have k1 : Kid x.r ty x.r.vis = some (true, v1.vis) := k1
    obtain ⟨-, hrB1, -, -, -, hlen1, hl321⟩ := hst.acc hsv g1
    have hix3 : s.regs.rdi.toBitVec.toNat + 3 < v1.us.length := by lia
    have hCn1 := kid_unit (x := x) (v := v1) (j := 3) hdi (h32 _ h2) ((keep_unit hst.fix.wf g1 hv (by lia) (by lia)).trans hu2)
    rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr1_let]
    unfold NOpen
    rw [hsplit]
    xrun hk
    refine wpS_nown (x := x) (v := v1) (c := w) (F := Fr3 R ra (s.regs.rsp.toBitVec - 24#64) s.regs.rdi.toBitVec s1.regs.rax.toBitVec) (fun ra' t' hp => hch (x.at v1 w) _ ra' t' h2 hp) ?_ d2 (by xtgt) ?_ ?_ ?_ ?_
    · exact hst.walk 24 (.inr rfl) hsv rfl hsp24 g1 hCn1
    · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_let]
      unfold NOpen
      xent
    ·
      intro s2 v2 k2 g2 p2 c2
      obtain ⟨-, hrB2, -, -, -, hlen2, hl322⟩ := hst.acc hsv g2
      have hix6 : s.regs.rdi.toBitVec.toNat + 6 < v2.us.length := by lia
      have hCn2 := kid_unit (x := x) (v := v2) (j := 6) hdi (h32 _ h3) ((keep_unit hst.fix.wf g2 hv (by lia) (by lia)).trans hu3)
      rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_let]
      unfold NOpen
      xrun hk
      refine wpS_nown (x := x) (v := v2) (c := b) (F := Fr3 R ra (s.regs.rsp.toBitVec - 24#64) s.regs.rdi.toBitVec (s1.regs.rax.toBitVec ||| s2.regs.rax.toBitVec))
        (fun ra' t' hp => hch (x.at v2 b) _ ra' t' h3 hp) ?_ d3 (by xtgt) ?_ ?_ ?_ ?_
      · exact hst.walk 24 (.inr rfl) hsv rfl hsp24 g2 hCn2
      · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_let]
        unfold NOpen
        xent
      · intro s3 v3 k3 g3 p3 c3
        rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_let]
        unfold NOpen
        xrun hk
        xcut (.put v3)
        · refine ⟨hs.push rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, ?_, g3, ?_⟩
          · unfold RwRes; rw [hrw, k1, seqW_true, k2, seqW_true, k3, seqW_true]
          · rw [hU]
            show Claim v3.D _ (s3.regs.rax.toBitVec ||| (s1.regs.rax.toBitVec ||| s2.regs.rax.toBitVec))
            rw [BitVec.or_comm]
            exact Claim.cat ((Claim.cat (c1.prefix p2 g2.nodup) c2).prefix p3 g3.nodup) c3
        · rw [pmem_push hs hst.rbx]
          unfold NOpen
          rw [hsplit]
          xsep hm
      · intro a' s' v' hat h1' hg' hsv' hdf' hm
        refine Runs.done (.inl (out_miss3 hst.room ?_ ?_ ?_ hsv' hdf' (by unfold RwRes; rw [hrw, k1, seqW_true, k2, seqW_true, h1', seqW_false]) hg' (by rw [← hrdi]; exact hm)))
        · exact hsv
        · exact hsp24
        · exact hat
      · intro ra' a' s' hg ha hm
        exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any3 hm)))
    · intro a' s' v' hat h1' hg' hsv' hdf' hm
      refine Runs.done (.inl (out_miss3 hst.room ?_ ?_ ?_ hsv' hdf' (by unfold RwRes; rw [hrw, k1, seqW_true, h1', seqW_false]) hg' (by rw [← hrdi]; exact hm)))
      · exact hsv
      · exact hsp24
      · exact hat
    · intro ra' a' s' hg ha hm
      exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any3 hm)))
  · intro a' s' v' hat h1' hg' hsv' hdf' hm
    have h1' : Kid x.r ty x.r.vis = some (false, v'.vis) := h1'
    refine Runs.done (.inl (out_miss1 hst.room ?_ ?_ ?_ hsv' hdf' (by unfold RwRes; rw [hrw, h1', seqW_false]) hg' (by rw [← hrdi]; exact hm)))
    · exact hsv
    · exact hsp8
    · exact hat
  · intro ra' a' s' hg ha hm
    exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any1 hm)))

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
