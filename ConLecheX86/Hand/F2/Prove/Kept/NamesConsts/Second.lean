import ConLecheX86.Hand.F2.Prove.Kept.MarkByte
import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Two

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim stepU kidsU uAll cat2 cat2_nil_right)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tOff8 tWords uidx uslot idx_eq idx_eq32 slot_cells slot_rd lpuMC lpuC)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK rd_unit64)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid any_front SetRuns)
open ConLecheX86.Prove.Kept.Fresh (Bin nodes_of_viewE viewE_of_decodeE crGo_vis)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable [XHost]

omit [XHost] in
/-- The words in front of a call for the second child: 16 bytes below the node's. -/
theorem fr3_up {R : SepProp} {ra : Int64} {p d w : BitVec 64} :
    Fr3 R ra (p - 16#64) d w = memRegion (p - 16#64) 8 ∗ (((p - 8#64) ↦₆₄ w) ∗ (((p + 8#64) ↦₆₄ ra.toBitVec) ∗ ((p ↦₆₄ d) ∗ R))) := by
  unfold Fr3
  rw [show p - 16#64 + 8#64 = p - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show p - 16#64 + 24#64 = p + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show p - 16#64 + 16#64 = p by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

set_option maxHeartbeats 1000000 in
/-- **The second child**: its name bit, its slot, its constants' bit. -/
theorem r_b {k : Nat} (hk : XInfixAt goCode k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Handle) (v : NSt) :
    (gcuts x R ra t).Region (NOut x R ra t) (.b f a v) := by
  xenter hk
  obtain ⟨hs, hst, h2, hda⟩ := hpre
  have hG := hda.2.1
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨w, hw, hbin⟩ := h2.bin
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hst.good.ar hw
  have htdi := hst.rdi
  have hla := h2.la
  have hR8 : RdOK s.regs.rsp.toBitVec 8 := by rw [hrs]; exact RdOK.of_wr (hst.wrS 8 (by lia))
  try simp only [Handle] at hr1 hr2 htdi hla
  have hix : t.regs.rdi.toBitVec.toNat + 2 < v.us.length := by lia
  have hCn := kid_unit (x := x) (v := v) (j := 2) htdi (by lia) ((keep_unit hst.fix.wf hG hw (by lia) (by lia)).trans h2.ua)
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (v.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0#32) = C := ⟨_, rfl⟩
  rw [hC] at hCn
  try simp only [Handle] at hCn
  have hixC : C.toNat < v.us.length := by lia
  have hlp : (v.us.getD C.toNat 0#32 &&& 512#32 = 0#32) ↔ x.r.st.hasLP a = false := by rw [hCn]; exact kid_lp hG h2.da
  have hrb : (v.us.getD C.toNat 0#32 &&& 1024#32 = 0#32) ↔ v.vis.contains a = true := by rw [hCn]; exact kid_res hG h2.da
  have hlook : ∀ s2 : MachineData, s2.regs.rdi.toBitVec = C → Look x a s2 := fun s2 h => ⟨by rw [h]; exact hCn, h2.da, h2.la⟩
  obtain ⟨hKr, hMr⟩ := slot_rd (b := s.regs.rbx.toBitVec) C hwT
  show wpS _ _ _ _ (Satisfies (PMem x R ra t v))
  have hback : ∀ mm : Mem 64, mm ⊨ _ → mm ⊨ PMem x R ra t v := fun mm hm => (pmem_eq (v := v) hs hst.rbx) ▸ hm
  rw [pmem_eq hs hst.rbx]
  unfold Fr1 at hback ⊢
  rw [nopen_slot C hG.len] at hback ⊢
  obtain ⟨H, hH⟩ : ∃ H, uidx C = H := ⟨_, rfl⟩
  rw [hH] at hKr hMr hback ⊢
  xstep 3
  rw [hC]
  xrun hk
  ·
    have hz := hlp.1 (by assumption)
    xcut (.bnone f a v)
    · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, h2, hda, hlook _ rfl, hz⟩
    · exact hback _ (by xsep hm)
  ·
    have hl1 := bit_true hlp (by assumption)
    rw [idx_eq, hH]
    xrun hk
    ·
      xcut (.bwalk f a v)
      · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, h2, hda, hlook _ rfl, hH.symm, hl1⟩
      · exact hback _ (by xsep hm)
    ·
      have hkey : v.ws.getD (2 * uslot C) 0#64 = C := by assumption
      xcut (.bres f a v)
      · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, h2, hda, hlook _ rfl, bit_false hrb (by assumption), hkey⟩
      · exact hback _ (by xsep hm)
    ·
      have hkey : v.ws.getD (2 * uslot C) 0#64 = C := by assumption
      xcut (.bkept f a v v)
      · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, h2, hda, crGo_vis (hrb.1 (by assumption)), hG, rfl, C, hCn, hH.symm, hkey⟩
      · exact hback _ (by xsep hm)

set_option maxHeartbeats 1000000 in
/-- **The second child has a kept mask and is resolved**: the mask is read into the first child's. -/
theorem r_bkept {k : Nat} (hk : XInfixAt goCode k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Handle) (v w : NSt) :
    (gcuts x R ra t).Region (NOut x R ra t) (.bkept f a v w) := by
  xenter hk
  obtain ⟨hs, hst, h2, ⟨h1, -, hcl1⟩, h3, hg, hD, c, hc, hcx, hkey⟩ := hpre
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hg
  have hcl := kept_claim hst.fix.wf hg (by rw [hc]; exact h2.da) hkey
  rw [hc] at hcl
  obtain ⟨hKr, hMr⟩ := slot_rd (b := s.regs.rbx.toBitVec) c hwT
  show wpS _ _ _ _ (Satisfies (PMem x R ra t w))
  rw [pmem_eq hs hst.rbx, nopen_slot c hg.len]
  rw [← hcx] at hKr hMr ⊢
  unfold Fr1
  xrun hk
  xcut (.put w)
  · refine ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, two_yes h2 hst.new h1 h3, hg, ?_⟩
    rw [h2.names]
    exact Claim.cat (by rw [hD]; exact hcl1) hcl
  · rw [pmem_eq hs hst.rbx, nopen_slot c hg.len, ← hcx]
    unfold Fr1
    xsep hm

set_option maxHeartbeats 1000000 in
/-- **The second child has no level name**: its constants alone are asked. -/
theorem r_bnone {k : Nat} (hk : XInfixAt goCode k) (hset : ∀ n, SetRuns n) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Handle) (v : NSt) :
    (gcuts x R ra t).Region (NOut x R ra t) (.bnone f a v) := by
  xenter hk
  obtain ⟨hs, hst, h2, ⟨h1, hG, hcl1⟩, ⟨hdi, hdc, hlt⟩, hl0⟩ := hpre
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨w, hw, hbin⟩ := h2.bin
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hst.good.ar hw
  have hrb : (v.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32) ↔ v.vis.contains a = true := by rw [hdi]; exact kid_res hG h2.da
  have hnil := used_none hst.fix.used hdc hl0
  have hU : x.U x.r.h = x.U f := by rw [h2.names, hnil, cat2_nil_right]
  have hroom := hst.room
  have hsp16 : s.regs.rsp.toBitVec - 16#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by rw [hrs]; exact sub8_toNat (lo := x.r.lo.toNat) (by lia)
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hrs, show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hst.wrS 16 (by lia)
  have hR8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr hW8
  try simp only [Handle] at hr1 hr2 hdi hlt
  have hix : s.regs.rdi.toBitVec.toNat < v.us.length := by lia
  show wpS _ _ _ _ (Satisfies (PMem x R ra t v))
  rw [pmem_eq hs hst.rbx]
  unfold Fr1 NOpen
  rw [area16 (by lia)]
  xrun hk
  ·
    xcut (.put v)
    · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, two_yes h2 hst.new h1 (crGo_vis (hrb.1 (by assumption))), hG, by rw [hU]; exact hcl1⟩
    · rw [pmem_eq hs hst.rbx]
      unfold Fr1 NOpen
      rw [area16 (by lia)]
      xsep hm
  ·
    have hnc := bit_false hrb (by assumption)
    refine wpS_nset hset (x := x) (v := v) (c := a) (F := Fr3 R ra (s.regs.rsp.toBitVec - 16#64) t.regs.rdi.toBitVec s.regs.rax.toBitVec) ?_ hdc hnc rfl (by xtgt) ?_ ?_ ?_ ?_
    · exact hst.call 24 (.inr rfl) hsv hdf hsp16 hG hdi
    · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_up]
      unfold NOpen
      xent
    · intro s' v' h3 hg' hD _ _ _
      rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_up]
      unfold NOpen
      xrun hk
      xcut (.put v')
      · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, two_yes h2 hst.new h1 h3, hg', by rw [hU, hD]; exact hcl1⟩
      · rw [pmem_eq hs hst.rbx]
        unfold Fr1 NOpen
        rw [area16 (by lia)]
        xsep hm
    · intro s' v' h3 hg' hsv' hdf' hdx hm
      refine Runs.done (.inl (out_miss3 hst.room ?_ ?_ ?_ hsv' hdf' (two_no2 h2 hst.new h1 h3) hg' hm))
      · exact hsv
      · exact hsp16
      · exact .inl ⟨rfl, congrArg UInt64.toBitVec hdx⟩
    · intro ra' a' s' hg ha hm
      exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any3 hm)))

set_option maxHeartbeats 1000000 in
/-- **The second child has a kept mask and is not resolved**: its constants are asked, then the mask is read. -/
theorem r_bres {k : Nat} (hk : XInfixAt goCode k) (hset : ∀ n, SetRuns n) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Handle) (v : NSt) :
    (gcuts x R ra t).Region (NOut x R ra t) (.bres f a v) := by
  xenter hk
  obtain ⟨hs, hst, h2, ⟨h1, hG, hcl1⟩, ⟨hdi, hdc, hlt⟩, hnc, hkey⟩ := hpre
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨w, hw, hbin⟩ := h2.bin
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hst.good.ar hw
  have hroom := hst.room
  have htdi := hst.rdi
  have hsp16 : s.regs.rsp.toBitVec - 16#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by rw [hrs]; exact sub8_toNat (lo := x.r.lo.toNat) (by lia)
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hrs, show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hst.wrS 16 (by lia)
  have hR8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr hW8
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := by rw [hrs]; exact RdOK.of_wr (hst.wrS 8 (by lia))
  try simp only [Handle] at hr1 hr2 hdi hlt htdi
  show wpS _ _ _ _ (Satisfies (PMem x R ra t v))
  rw [pmem_eq hs hst.rbx]
  unfold Fr1 NOpen
  rw [area16 (by lia)]
  xrun hk
  refine wpS_nset hset (x := x) (v := v) (c := a) (F := Fr3 R ra (s.regs.rsp.toBitVec - 16#64) t.regs.rdi.toBitVec s.regs.rax.toBitVec) ?_ hdc hnc rfl (by xtgt) ?_ ?_ ?_ ?_
  · exact hst.call 24 (.inr rfl) hsv hdf hsp16 hG hdi
  · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_up]
    unfold NOpen
    xent
  · intro s' v' h3 hg' hD _ hws _
    obtain ⟨-, hrB', -, -, -, hlen', hl32'⟩ := hst.acc hsv hg'
    have hu := kid_unit (x := x) (v := v') (j := 2) htdi (by lia) ((keep_unit hst.fix.wf hg' hw (by lia) (by lia)).trans h2.ua)
    have hix : t.regs.rdi.toBitVec.toNat + 2 < v'.us.length := by lia
    rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_up]
    unfold NOpen
    xrun hk
    rw [idx_eq32]
    have hC : BitVec.setWidth 64 (v'.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0#32) = s.regs.rdi.toBitVec := BitVec.eq_of_toNat_eq (by rw [hu, hdi])
    rw [hC]
    xcut (.bkept f a v v')
    · refine ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, h2, ⟨h1, hG, hcl1⟩, h3, hg', hD, s.regs.rdi.toBitVec, hdi, rfl, by rw [hws]; exact hkey⟩
    · rw [pmem_eq hs hst.rbx]
      unfold Fr1 NOpen
      rw [area16 (by lia)]
      xsep hm
  · intro s' v' h3 hg' hsv' hdf' hdx hm
    refine Runs.done (.inl (out_miss3 hst.room ?_ ?_ ?_ hsv' hdf' (two_no2 h2 hst.new h1 h3) hg' hm))
    · exact hsv
    · exact hsp16
    · exact .inl ⟨rfl, congrArg UInt64.toBitVec hdx⟩
  · intro ra' a' s' hg ha hm
    exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any3 hm)))

set_option maxHeartbeats 1000000 in
/-- **The second child has a level name and no kept mask**: it is walked, by `lpu_go_m` where it is resolved. -/
theorem r_bwalk {k : Nat} (hk : XInfixAt goCode k) (hlpm : lpuMC.Meets 0 (Kraken.Labels.label! "lpu_go_m")) (x : NArgs) (hgo : GoRuns x.r.h) (R : SepProp) (ra : Int64) (t : MachineData)
    (f a : Handle) (v : NSt) : (gcuts x R ra t).Region (NOut x R ra t) (.bwalk f a v) := by
  xenter hk
  obtain ⟨hs, hst, h2, ⟨h1, hG, hcl1⟩, ⟨hdi, hdc, hlt⟩, hcx, hl1⟩ := hpre
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨w, hw, hbin⟩ := h2.bin
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hst.good.ar hw
  have hrb : (v.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32) ↔ v.vis.contains a = true := by rw [hdi]; exact kid_res hG h2.da
  have hroom := hst.room
  have hlt' := hlt
  have hsp16 : s.regs.rsp.toBitVec - 16#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by rw [hrs]; exact sub8_toNat (lo := x.r.lo.toNat) (by lia)
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hrs, show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hst.wrS 16 (by lia)
  have hR8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr hW8
  try simp only [Handle] at hr1 hr2 hdi hlt'
  have hix : s.regs.rdi.toBitVec.toNat < v.us.length := by lia
  have hput : ∀ (v' : NSt) (r : BitVec 64), Good x v' → v.D <+: v'.D → Claim v'.D (x.U a) r → Claim v'.D (x.U x.r.h) (r ||| s.regs.rax.toBitVec) := by
    intro v' r hg' hp hcl
    rw [h2.names, BitVec.or_comm]
    exact Claim.cat (hcl1.prefix hp hg'.nodup) hcl
  show wpS _ _ _ _ (Satisfies (PMem x R ra t v))
  rw [pmem_eq hs hst.rbx]
  unfold Fr1 NOpen
  rw [area16 (by lia)]
  xrun hk
  ·
    have hnc := bit_false hrb (by assumption)
    refine wpS_nown (x := x) (v := v) (c := a) (F := Fr3 R ra (s.regs.rsp.toBitVec - 16#64) t.regs.rdi.toBitVec s.regs.rax.toBitVec) (fun ra' t' hp => hgo (x.at v a) _ ra' t' hlt hp hl1 hnc)
      ?_ hdc (by xtgt) ?_ ?_ ?_ ?_
    · exact hst.walk 24 (.inr rfl) hsv hdf hsp16 hG hdi
    · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_up]
      unfold NOpen
      xent
    · intro s' v' h3 hg' hp hcl
      rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_up]
      unfold NOpen
      xrun hk
      xcut (.put v')
      · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, two_yes h2 hst.new h1 h3, hg', hput v' _ hg' hp hcl⟩
      · rw [pmem_eq hs hst.rbx]
        unfold Fr1 NOpen
        rw [area16 (by lia)]
        xsep hm
    · intro a' s' v' hat h3 hg' hsv' hdf' hm
      refine Runs.done (.inl (out_miss3 hst.room ?_ ?_ ?_ hsv' hdf' (two_no2 h2 hst.new h1 h3) hg' hm))
      · exact hsv
      · exact hsp16
      · exact hat
    · intro ra' a' s' hg ha hm
      exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any3 hm)))
  ·
    have hrv := hrb.1 (by assumption)
    refine wpS_nlp hlpm (x := x) (v := v) (c := a) (F := Fr3 R ra (s.regs.rsp.toBitVec - 16#64) t.regs.rdi.toBitVec s.regs.rax.toBitVec) ?_ (kid_kind hdc) ⟨hl1, hcx, trivial⟩
      (by xtgt) ?_ ?_ ?_
    · exact hst.call 24 (.inr rfl) hsv hdf hsp16 hG hdi
    · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_up]
      unfold NOpen
      xent
    · intro s' v' hg' hvis hp hcl
      rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, fr3_up]
      unfold NOpen
      xrun hk
      xcut (.put v')
      · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, two_yes h2 hst.new h1 (by rw [hvis]; exact crGo_vis hrv), hg', hput v' _ hg' hp hcl⟩
      · rw [pmem_eq hs hst.rbx]
        unfold Fr1 NOpen
        rw [area16 (by lia)]
        xsep hm
    · intro ra' a' s' hg ha hm
      exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any3 hm)))

set_option maxHeartbeats 1000000 in
/-- **The put**: the node's mask into its slot, the node resolved, the return. -/
theorem r_put {k : Nat} (hk : XInfixAt goCode k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NSt) :
    (gcuts x R ra t).Region (NOut x R ra t) (.put v) := by
  xenter hk
  obtain ⟨hs, hst, hres, hG, hcl⟩ := hpre
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsv
  obtain ⟨hwB, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨w, hw⟩ := viewE_of_decodeE hst.dec
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hst.good.ar hw
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hw
  have hroom := hst.room
  have htdi := hst.rdi
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := by rw [hrs]; exact RdOK.of_wr (hst.wrS 8 (by lia))
  have e8 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hR1 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [e8]; have := hst.wrS 0 (by lia); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this; exact RdOK.of_wr this
  try simp only [Handle] at hr1 hr2 htdi
  have hix : t.regs.rdi.toBitVec.toNat < v.us.length := by lia
  obtain ⟨hh, hhh⟩ : ∃ hh, t.regs.rdi.toBitVec = hh := ⟨_, rfl⟩
  rw [hhh] at htdi hix
  have hWH : WrOK (s.regs.r15.toBitVec + hh * 4#64 + 1#64) 1 := by rw [h15]; exact hst.fix.kw.mark (viewE?_some.mp hw) htdi
  have hW := slot_wr (b := s.regs.rbx.toBitVec) hh hwT
  obtain ⟨H, hH⟩ : ∃ H, uidx hh = H := ⟨_, rfl⟩
  show wpS _ _ _ _ (Satisfies (PMem x R ra t v))
  rw [pmem_eq hs hst.rbx, nopen_slot hh hG.len, hhh]
  unfold Fr1
  rw [hH] at hW ⊢
  obtain ⟨hW1, hW2⟩ := hW
  xstep 4
  rw [idx_eq, hH]
  xrun hk
  xend
  rw [ConLecheX86.Hand.F2.Prove.Kept.ResMark.putU_mark, htdi] at hm
  have hnode : x.r.st.nodes[hh.toNat]? ≠ none := by rw [htdi, hent]; exact fun h => nomatch h
  refine .inl ⟨rfl, by show s.regs.rsp.toBitVec + 16#64 = _; rw [← e8]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf,
    { v with vis := v.vis.insert x.r.h, us := v.us.set x.r.h (v.us.getD x.r.h 0#32 &&& ~~~1024#32), ws := (v.ws.set (2 * uslot hh) hh).set (2 * uslot hh + 1) s.regs.rax.toBitVec }, hcl, hres,
    ⟨ConLecheX86.F2.Prove.Kept.Fresh.ArenaOK2.mark hst.fix.wf hG.ar hent, ConLecheX86.F2.Prove.Kept.Fresh.FreshW.mark hG.fr hent (by simp only [Handle]; lia), hG.grow, hG.dict,
      by simp only [List.length_set]; exact hG.len, hG.inv.write (uslot hh) hnode (by rw [htdi]; exact hcl)⟩, ?_⟩
  rw [ncells_eq (G := s.regs.rbx.toBitVec) (by rw [hbx, hst.rbx]), ← h14, ← h15,
    nopen_slot_set (v := { v with vis := v.vis.insert x.r.h, us := v.us.set x.r.h (v.us.getD x.r.h 0#32 &&& ~~~1024#32) }) hh hh s.regs.rax.toBitVec hG.len, hH,
    area8 (by lia), ← hrs, ← e8]
  refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
  xsep hm

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
