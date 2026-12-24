import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Mem

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim stepU kidsU uAll cat2)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tOff8 tWords uidx uslot idx_eq idx_eq32 slot_cells slot_rd lpuMC lpuC)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK rd_unit64)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid any_front SetRuns)
open ConLecheX86.Prove.Kept.Fresh (Bin nodes_of_viewE viewE_of_decodeE crGo_vis)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The first child**: the node pushed, the child's name bit, its slot, its constants' bit. -/
theorem r_two {k : Nat} (hk : XInfixAt goCode k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Handle) :
    (gcuts x R ra t).Region (NOut x R ra t) (.two f a) := by
  xenter hk
  obtain ⟨hs, hst, h2⟩ := hpre
  have hG := hst.good
  obtain ⟨hrs, hsv, hdf, hrdi⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨w, hw, hbin⟩ := h2.bin
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hG.ar hw
  have hdi : s.regs.rdi.toBitVec.toNat = x.r.h := by rw [hrdi]; exact hst.rdi
  have hlf := h2.lf
  have huf := h2.uf
  simp only [NArgs.st0] at hrB hl32
  try simp only [Handle] at hr1 hr2 hdi hlf huf
  have hroom := hst.room
  have hix : s.regs.rdi.toBitVec.toNat + 1 < x.r.us.length := by omega
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (x.r.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = f := by rw [← hC, hdi]; exact rd_unit64 huf (by omega)
  have hixC : C.toNat < x.r.us.length := by omega
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hrs]; exact hst.wrS 8 (by omega)
  have hlp : (x.r.us.getD C.toNat 0#32 &&& 512#32 = 0#32) ↔ x.r.st.hasLP f = false := by rw [hCn]; exact kid_lp hG h2.df
  have hrb : (x.r.us.getD C.toNat 0#32 &&& 1024#32 = 0#32) ↔ x.r.vis.contains f = true := by rw [hCn]; exact kid_res hG h2.df
  have hlook : ∀ s2 : MachineData, s2.regs.rdi.toBitVec = C → Look x f s2 := fun s2 h => ⟨by rw [h]; exact hCn, h2.df, h2.lf⟩
  obtain ⟨hKr, hMr⟩ := slot_rd (b := s.regs.rbx.toBitVec) C hwT
  show wpS _ _ _ _ (Satisfies (OMem x R ra t x.st0))
  rw [omem_eq hs hst.rbx, nopen_slot C hG.len, area8 (by rw [hrs]; omega)]
  have hback : ∀ mm : Mem 64, mm ⊨ _ → mm ⊨ PMem x R ra t x.st0 := fun mm hm => (pmem_push (v := x.st0) hs hst.rbx) ▸ hm
  rw [nopen_slot C hG.len] at hback
  obtain ⟨H, hH⟩ : ∃ H, uidx C = H := ⟨_, rfl⟩
  rw [hH] at hKr hMr hback ⊢
  simp only [NArgs.st0] at hback ⊢
  xstep 3
  rw [hC]
  xrun hk
  ·
    have hz := hlp.1 (by assumption)
    xcut (.anone f a)
    · exact ⟨hs.push rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, h2, hlook _ rfl, hz⟩
    · exact hback _ (by xsep hm)
  ·
    have hl1 := bit_true hlp (by assumption)
    rw [idx_eq, hH]
    xrun hk
    ·
      xcut (.awalk f a)
      · exact ⟨hs.push rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, h2, hlook _ rfl, hH.symm, hl1⟩
      · exact hback _ (by xsep hm)
    ·
      have hkey : x.ws.getD (2 * uslot C) 0#64 = C := by assumption
      xcut (.ares f a)
      · exact ⟨hs.push rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, h2, hlook _ rfl, bit_false hrb (by assumption), hkey⟩
      · exact hback _ (by xsep hm)
    ·
      have hkey : x.ws.getD (2 * uslot C) 0#64 = C := by assumption
      xcut (.akept f a x.st0)
      · exact ⟨hs.push rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, h2, crGo_vis (hrb.1 (by assumption)), hG, C, hCn, hH.symm, hkey⟩
      · exact hback _ (by xsep hm)

set_option maxHeartbeats 1000000 in
/-- **The first child has no level name**: its constants alone are asked. -/
theorem r_anone {k : Nat} (hk : XInfixAt goCode k) (hset : ∀ n, SetRuns n) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Handle) :
    (gcuts x R ra t).Region (NOut x R ra t) (.anone f a) := by
  xenter hk
  obtain ⟨hs, hst, h2, ⟨hdi, hdc, hlt⟩, hl0⟩ := hpre
  have hG := hst.good
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨w, hw, hbin⟩ := h2.bin
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hG.ar hw
  have hrb : (x.r.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32) ↔ x.r.vis.contains f = true := by rw [hdi]; exact kid_res hG h2.df
  have hnil := used_none hst.fix.used hdc hl0
  simp only [NArgs.st0] at hrB hl32
  try simp only [Handle] at hr1 hr2 hdi hlt
  have hix : s.regs.rdi.toBitVec.toNat < x.r.us.length := by omega
  show wpS _ _ _ _ (Satisfies (PMem x R ra t x.st0))
  rw [pmem_eq hs hst.rbx]
  unfold Fr1 NOpen
  simp only [NArgs.st0]
  xrun hk
  ·
    xcut (.b f a x.st0)
    · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, h2, crGo_vis (hrb.1 (by assumption)), hG, by rw [hnil]; exact Claim.nil _⟩
    · rw [pmem_eq hs hst.rbx]
      unfold Fr1 NOpen
      simp only [NArgs.st0]
      xsep hm
  ·
    have hnc := bit_false hrb (by assumption)
    refine wpS_nset hset (x := x) (v := x.st0) (c := f) (F := Fr1 R ra s.regs.rsp.toBitVec t.regs.rdi.toBitVec) (hst.call 8 (.inl rfl) hsv hdf hrs hG hdi) hdc hnc rfl (by xtgt) ?_ ?_ ?_ ?_
    · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
      unfold NOpen Fr1
      simp only [NArgs.st0]
      xent
    · intro s' v' h1 hg' hD _ _ _
      rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
      unfold NOpen Fr1
      xrun hk
      xcut (.b f a v')
      · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, h2, h1, hg', by rw [hnil]; exact Claim.nil _⟩
      · rw [pmem_eq hs hst.rbx]
        unfold Fr1 NOpen
        xsep hm
    · intro s' v' h1 hg' hsv' hdf' hdx hm
      exact Runs.done (.inl (out_miss1 hst.room hsv hrs (.inl ⟨rfl, congrArg UInt64.toBitVec hdx⟩) hsv' hdf' (two_no1 h2 hst.new h1) hg' hm))
    · intro ra' a' s' hg ha hm
      exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any1 hm)))

omit [XHost] in
/-- A unit that names the child, read behind marks. -/
theorem kid_unit {x : NArgs} {v : NSt} {d : BitVec 64} {j : Nat} {c : Handle} (hd : d.toNat = x.r.h) (hc : @LT.lt Nat _ c (2 ^ 32)) (hu : v.us.getD (x.r.h + j) 0#32 = BitVec.ofNat 32 c) :
    (BitVec.setWidth 64 (v.us.getD (d.toNat + j) 0#32)).toNat = c := by
  rw [hd]; exact rd_unit64 hu hc

set_option maxHeartbeats 1000000 in
/-- **The first child has a kept mask and is not resolved**: its constants are asked, then the mask is read. -/
theorem r_ares {k : Nat} (hk : XInfixAt goCode k) (hset : ∀ n, SetRuns n) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Handle) :
    (gcuts x R ra t).Region (NOut x R ra t) (.ares f a) := by
  xenter hk
  obtain ⟨hs, hst, h2, ⟨hdi, hdc, hlt⟩, hnc, hkey⟩ := hpre
  have hG := hst.good
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨w, hw, hbin⟩ := h2.bin
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hG.ar hw
  have htdi := hst.rdi
  have hR8 : RdOK s.regs.rsp.toBitVec 8 := by rw [hrs]; exact RdOK.of_wr (hst.wrS 8 (by omega))
  simp only [NArgs.st0] at hrB hl32
  try simp only [Handle] at hr1 hr2 hdi hlt htdi
  show wpS _ _ _ _ (Satisfies (PMem x R ra t x.st0))
  rw [pmem_eq hs hst.rbx]
  unfold Fr1 NOpen
  simp only [NArgs.st0]
  xrun hk
  refine wpS_nset hset (x := x) (v := x.st0) (c := f) (F := Fr1 R ra s.regs.rsp.toBitVec t.regs.rdi.toBitVec) (hst.call 8 (.inl rfl) hsv hdf hrs hG hdi) hdc hnc rfl (by xtgt) ?_ ?_ ?_ ?_
  · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
    unfold NOpen Fr1
    simp only [NArgs.st0]
    xent
  · intro s' v' h1 hg' hD _ hws _
    obtain ⟨-, hrB', -, -, -, hlen', hl32'⟩ := hst.acc hsv hg'
    have hu := kid_unit (x := x) (v := v') (j := 1) htdi (by omega) ((keep_unit hst.fix.wf hg' hw (by omega) (by omega)).trans h2.uf)
    have hix : t.regs.rdi.toBitVec.toNat + 1 < v'.us.length := by omega
    rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
    unfold NOpen Fr1
    xrun hk
    rw [idx_eq32]
    have hC : BitVec.setWidth 64 (v'.us.getD (t.regs.rdi.toBitVec.toNat + 1) 0#32) = s.regs.rdi.toBitVec := BitVec.eq_of_toNat_eq (by rw [hu, hdi])
    rw [hC]
    xcut (.akept f a v')
    · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, h2, h1, hg', s.regs.rdi.toBitVec, hdi, rfl, by rw [hws]; exact hkey⟩
    · rw [pmem_eq hs hst.rbx]
      unfold Fr1 NOpen
      xsep hm
  · intro s' v' h1 hg' hsv' hdf' hdx hm
    exact Runs.done (.inl (out_miss1 hst.room hsv hrs (.inl ⟨rfl, congrArg UInt64.toBitVec hdx⟩) hsv' hdf' (two_no1 h2 hst.new h1) hg' hm))
  · intro ra' a' s' hg ha hm
    exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any1 hm)))

set_option maxHeartbeats 1000000 in
/-- **The first child has a kept mask and is resolved**: the mask is read. -/
theorem r_akept {k : Nat} (hk : XInfixAt goCode k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Handle) (v : NSt) :
    (gcuts x R ra t).Region (NOut x R ra t) (.akept f a v) := by
  xenter hk
  obtain ⟨hs, hst, h2, h1, hg, c, hc, hcx, hkey⟩ := hpre
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hg
  have hcl := kept_claim hst.fix.wf hg (by rw [hc]; exact h2.df) hkey
  rw [hc] at hcl
  obtain ⟨hKr, hMr⟩ := slot_rd (b := s.regs.rbx.toBitVec) c hwT
  show wpS _ _ _ _ (Satisfies (PMem x R ra t v))
  rw [pmem_eq hs hst.rbx, nopen_slot c hg.len]
  rw [← hcx] at hKr hMr ⊢
  unfold Fr1
  xrun hk
  xcut (.b f a v)
  · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, h2, h1, hg, hcl⟩
  · rw [pmem_eq hs hst.rbx, nopen_slot c hg.len, ← hcx]
    unfold Fr1
    xsep hm

set_option maxHeartbeats 1000000 in
/-- **The first child has a level name and no kept mask**: it is walked, by `lpu_go_m` where it is resolved. -/
theorem r_awalk {k : Nat} (hk : XInfixAt goCode k) (hlpm : lpuMC.Meets 0 (Kraken.Labels.label! "lpu_go_m")) (x : NArgs) (hgo : GoRuns x.r.h) (R : SepProp) (ra : Int64) (t : MachineData)
    (f a : Handle) : (gcuts x R ra t).Region (NOut x R ra t) (.awalk f a) := by
  xenter hk
  obtain ⟨hs, hst, h2, ⟨hdi, hdc, hlt⟩, hcx, hl1⟩ := hpre
  have hG := hst.good
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨w, hw, hbin⟩ := h2.bin
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hG.ar hw
  have hrb : (x.r.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32) ↔ x.r.vis.contains f = true := by rw [hdi]; exact kid_res hG h2.df
  have hlt' := hlt
  simp only [NArgs.st0] at hrB hl32
  try simp only [Handle] at hr1 hr2 hdi hlt'
  have hix : s.regs.rdi.toBitVec.toNat < x.r.us.length := by omega
  show wpS _ _ _ _ (Satisfies (PMem x R ra t x.st0))
  rw [pmem_eq hs hst.rbx]
  unfold Fr1 NOpen
  simp only [NArgs.st0]
  xrun hk
  ·
    have hnc := bit_false hrb (by assumption)
    refine wpS_nown (x := x) (v := x.st0) (c := f) (F := Fr1 R ra s.regs.rsp.toBitVec t.regs.rdi.toBitVec) (fun ra' t' hp => hgo (x.at x.st0 f) _ ra' t' hlt hp hl1 hnc)
      (hst.walk 8 (.inl rfl) hsv hdf hrs hG hdi) hdc (by xtgt) ?_ ?_ ?_ ?_
    · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
      unfold NOpen Fr1
      simp only [NArgs.st0]
      xent
    · intro s' v' h1 hg' _ hcl
      rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
      unfold NOpen Fr1
      xrun hk
      xcut (.b f a v')
      · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, h2, h1, hg', hcl⟩
      · rw [pmem_eq hs hst.rbx]
        unfold Fr1 NOpen
        xsep hm
    · intro a' s' v' hat h1 hg' hsv' hdf' hm
      exact Runs.done (.inl (out_miss1 hst.room hsv hrs hat hsv' hdf' (two_no1 h2 hst.new h1) hg' hm))
    · intro ra' a' s' hg ha hm
      exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any1 hm)))
  ·
    have hrv := hrb.1 (by assumption)
    refine wpS_nlp hlpm (x := x) (v := x.st0) (c := f) (F := Fr1 R ra s.regs.rsp.toBitVec t.regs.rdi.toBitVec) (hst.call 8 (.inl rfl) hsv hdf hrs hG hdi) (kid_kind hdc) ⟨hl1, hcx, trivial⟩
      (by xtgt) ?_ ?_ ?_
    · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
      unfold NOpen Fr1
      simp only [NArgs.st0]
      xent
    · intro s' v' hg' hvis _ hcl
      rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
      unfold NOpen Fr1
      xrun hk
      xcut (.b f a v')
      · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, h2, by rw [hvis]; exact crGo_vis hrv, hg', hcl⟩
      · rw [pmem_eq hs hst.rbx]
        unfold Fr1 NOpen
        xsep hm
    · intro ra' a' s' hg ha hm
      exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any1 hm)))

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
