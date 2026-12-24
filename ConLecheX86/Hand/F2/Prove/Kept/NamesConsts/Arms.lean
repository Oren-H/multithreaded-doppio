import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Entry

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim stepU kidsU uAll cat2 uAll_single cat2_assoc)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tOff8 tWords uidx uslot lpuC)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK rd_unit64 unit_zero_iff name_units u64At_lo_pack)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid any_front SetRuns)
open ConLecheX86.Prove.Kept.Fresh (Bin nodes_of_viewE viewE_of_decodeE crGo_const crGo_sort crGo_proj crGo_let seqW_true seqW_false dec_const dec_proj dec_let)
open ConLecheX86.Prove.F9.Lp (LpKind kid1 kid2 kid3 kid1_kind kid2_kind)
open ConLecheX86.F2.Prove.F9.Lp (Compound kid1_read kid2_read kid3_read)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable [XHost]

theorem r_missing (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NSt) : (gcuts x R ra t).Region (NOut x R ra t) (.missing v) := by
  intro s hpre m hm
  obtain ⟨h1, h2, h3, h4⟩ := hpre
  exact Runs.done (.inl (.inr (.inl ⟨.inr ⟨rfl, congrArg UInt64.toBitVec h1.2.2.2.1⟩, h1, h2, v, h3, h4, hm⟩)))

set_option maxHeartbeats 1000000 in
/-- **The only child**: a variable's type, a projection's term. -/
theorem r_one {k : Nat} (hk : XInfixAt goCode k) (x : NArgs) (hch : ChildRuns x.r.h) (R : SepProp) (ra : Int64) (t : MachineData) (c : Handle) :
    (gcuts x R ra t).Region (NOut x R ra t) (.one c) := by
  xenter hk
  obtain ⟨hs, hst, hrdi, hlt, hdc, hroom6, hu, hU, hyes, hno⟩ := hpre
  have hG := hst.good
  obtain ⟨hrs, hsv, hdf⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  have hdi : s.regs.rdi.toBitVec.toNat = x.r.h := by rw [hrdi]; exact hst.rdi
  have hlt' := hlt
  simp only [NArgs.st0] at hrB hl32
  try simp only [Handle] at hroom6 hdi hlt'
  have hix : s.regs.rdi.toBitVec.toNat + 3 < x.r.us.length := by omega
  have hCn := kid_unit (x := x) (v := x.st0) (j := 3) hdi (by omega) hu
  show wpS _ _ _ _ (Satisfies (PMem x R ra t x.st0))
  rw [pmem_eq hs hst.rbx]
  unfold Fr1 NOpen
  simp only [NArgs.st0] at hCn ⊢
  xrun hk
  refine wpS_nown (x := x) (v := x.st0) (c := c) (F := Fr1 R ra s.regs.rsp.toBitVec t.regs.rdi.toBitVec) (fun ra' t' hp => hch (x.at x.st0 c) _ ra' t' hlt hp) ?_ hdc (by xtgt) ?_ ?_ ?_ ?_
  · exact hst.walk 8 (.inl rfl) hsv hdf hrs hG hCn
  · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
    unfold NOpen Fr1
    simp only [NArgs.st0]
    xent
  · intro s' v' h1 hg' _ hcl
    rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
    unfold NOpen Fr1
    xrun hk
    xcut (.put v')
    · exact ⟨hs.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, hyes _ h1, hg', by rw [hU]; exact hcl⟩
    · rw [pmem_eq hs hst.rbx]
      unfold Fr1 NOpen
      xsep hm
  · intro a' s' v' hat h1 hg' hsv' hdf' hm
    exact Runs.done (.inl (out_miss1 hst.room hsv hrs hat hsv' hdf' (hno _ h1) hg' hm))
  · intro ra' a' s' hg ha hm
    exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any1 hm)))

/-- What stands at `lpu_go` in this walk: the node pushed, `u` a level or a list of levels. -/
structure AtLv (x : NArgs) (u : Handle) (j : Nat) : Prop where
  unit : x.r.us.getD (x.r.h + j) 0#32 = BitVec.ofNat 32 u
  kind : ∃ w, x.r.st.node? u = some w ∧ LpKind w
  names : x.U x.r.h = x.U u
  lt : u < x.r.h

/-- The unit of a compound node's level names. -/
theorem atlv_sort {x : NArgs} {u : Handle} (hwf : x.r.st.WF2) (har : ArenaOK2 { x.r.st with res := x.r.vis } x.r.us) (hU : UsedSpec x.r.st x.U)
    (hv : x.r.st.viewE? x.r.h = some (.sort u)) (hlp : x.r.st.hasLP x.r.h = true) : AtLv x u 2 := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hn : x.r.st.node? x.r.h = some (.e (.sort u)) := by simp [Store.node?, hent, hentv]
  obtain ⟨h1, h2⟩ := kid1_read (wf2_marks hwf x.r.vis).toWF har hn True.intro True.intro
  exact ⟨h1, kid1_kind hwf.toWF hn True.intro, by rw [names_step hU hv hlp]; exact uAll_single _ _, h2⟩

theorem atlv_const {x : NArgs} {c us : Handle} (hwf : x.r.st.WF2) (har : ArenaOK2 { x.r.st with res := x.r.vis } x.r.us) (hU : UsedSpec x.r.st x.U)
    (hv : x.r.st.viewE? x.r.h = some (.const c us)) (hlp : x.r.st.hasLP x.r.h = true) : AtLv x us 3 := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hn : x.r.st.node? x.r.h = some (.e (.const c us)) := by simp [Store.node?, hent, hentv]
  obtain ⟨h1, h2⟩ := kid2_read (wf2_marks hwf x.r.vis).toWF har hn True.intro True.intro
  exact ⟨h1, kid2_kind hwf.toWF hn True.intro, by rw [names_step hU hv hlp]; exact uAll_single _ _, h2⟩

set_option maxHeartbeats 1000000 in
/-- **A sort**: its level's names. -/
theorem r_sort {k : Nat} (hk : XInfixAt goCode k) (hlpu : lpuC.Meets 0 (Kraken.Labels.label! "lpu_go")) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (u : Handle) :
    (gcuts x R ra t).Region (NOut x R ra t) (.sort u) := by
  xenter hk
  obtain ⟨hs, hst, hv⟩ := hpre
  have hG := hst.good
  obtain ⟨hrs, hsv, hdf, hrdi⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hG.ar hv
  have hl := atlv_sort hst.fix.wf hG.ar hst.fix.used hv hst.lp
  have hlt := hl.lt
  have hdi : s.regs.rdi.toBitVec.toNat = x.r.h := by rw [hrdi]; exact hst.rdi
  have hroom := hst.room
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hrs]; exact hst.wrS 8 (by omega)
  simp only [NArgs.st0] at hrB hl32
  try simp only [Handle] at hr1 hr2 hdi hlt
  have hix : s.regs.rdi.toBitVec.toNat + 2 < x.r.us.length := by omega
  have hCn := kid_unit (x := x) (v := x.st0) (j := 2) hdi (by omega) hl.unit
  have hres : RwRes x.r true (x.r.vis.insert x.r.h) := crGo_sort (st := { x.r.st with res := {} }) hst.new hv
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hrs]
  show wpS _ _ _ _ (Satisfies (OMem x R ra t x.st0))
  rw [omem_eq hs hst.rbx]
  unfold NOpen
  rw [area8 (by rw [hrs]; omega)]
  simp only [NArgs.st0] at hCn ⊢
  xrun hk
  refine wpS_nlp hlpu (x := x) (v := x.st0) (c := u) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ R)) ?_ hl.kind trivial (by xtgt) ?_ ?_ ?_
  · exact hst.call 8 (.inl rfl) hsv hdf hsp8 hG hCn
  · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
    unfold NOpen
    simp only [NArgs.st0]
    xent
  · intro s' v' hg' hvis _ hcl
    rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
    unfold NOpen
    xrun hk
    xcut (.put v')
    · exact ⟨hs.push rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, by rw [hvis]; exact hres, hg', by rw [hl.names]; exact hcl⟩
    · rw [pmem_push hs hst.rbx]
      unfold NOpen
      xsep hm
  · intro ra' a' s' hg ha hm
    exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any_front (any_front hm))))

omit [XHost] in
/-- A name whose declaration word is 0 is not in the view. -/
theorem name_missing {st : Store} {V : EnvV} {us : List (BitVec 32)} (hN : NameOK st V us) {n : Handle} (hdn : (st.decodeN n).isSome = true) (h : us.getD (n + 4) 0#32 = 0#32) :
    (V.findV { st with res := {} } n).isSome = false := by
  cases hb : (V.findV st n).isSome
  · exact hb
  · exact absurd ((unit_zero_iff us (n + 4)).mp h) ((hN n hdn).mpr hb)

omit [XHost] in
/-- A name whose declaration word is not 0 is in the view. -/
theorem name_there {st : Store} {V : EnvV} {us : List (BitVec 32)} (hN : NameOK st V us) {n : Handle} (hdn : (st.decodeN n).isSome = true) (h : (us.getD (n + 4) 0#32 == 0#32) = false) :
    (V.findV { st with res := {} } n).isSome = true :=
  (hN n hdn).mp (fun h0 => (beq_eq_false_iff_ne.mp h) ((unit_zero_iff us (n + 4)).mpr h0))

set_option maxHeartbeats 1000000 in
/-- **A constant**: it is there; its level names. -/
theorem r_const {k : Nat} (hk : XInfixAt goCode k) (hlpu : lpuC.Meets 0 (Kraken.Labels.label! "lpu_go")) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c us : Handle) :
    (gcuts x R ra t).Region (NOut x R ra t) (.const c us) := by
  xenter hk
  obtain ⟨hs, hst, hv⟩ := hpre
  have hG := hst.good
  obtain ⟨hrs, hsv, hdf, hrdi⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hG.ar hv
  have hu6 : 6 ≤ (Node.e (.const c us)).units := by simp [Node.units, Node.small, Node.words]
  have hl := atlv_const hst.fix.wf hG.ar hst.fix.used hv hst.lp
  have hlt := hl.lt
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hfld := (hG.ar.node x.r.h ent hent).2
  rw [hentv] at hfld
  obtain ⟨hc, hdn⟩ := dec_const hv hst.dec
  have hc32 : @LT.lt Nat _ c (2 ^ 32) := by simp only [NArgs.st0] at hl32; simp only [Handle] at hc hr1 ⊢; omega
  have huc := u64At_lo_pack hfld hc32
  obtain ⟨ec, hec, hwc⟩ := name_units hdn
  obtain ⟨hc1, hc2⟩ := hst.fix.wf.span c ec hec
  have hlenc : x.r.us.length = x.r.st.cap := hG.ar.len
  have htop := hst.fix.wf.top_le
  have hN := hst.fix.name c hdn
  have hdi : s.regs.rdi.toBitVec.toNat = x.r.h := by rw [hrdi]; exact hst.rdi
  have hroom := hst.room
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hrs]; exact hst.wrS 8 (by omega)
  simp only [NArgs.st0] at hrB hl32 huc
  try simp only [Handle] at hr1 hr2 hdi hlt hc hc1 hc2
  have hix2 : s.regs.rdi.toBitVec.toNat + 2 < x.r.us.length := by omega
  have hix3 : s.regs.rdi.toBitVec.toNat + 3 < x.r.us.length := by omega
  have hCn := kid_unit (x := x) (v := x.st0) (j := 3) hdi (by omega) hl.unit
  have hNn := kid_unit (x := x) (v := x.st0) (j := 2) hdi hc32 huc
  have hrw := crGo_const (st := { x.r.st with res := {} }) (V := x.r.V) (lN := x.r.lN) (lS := x.r.lS) hst.new hv
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hrs]
  show wpS _ _ _ _ (Satisfies (OMem x R ra t x.st0))
  rw [omem_eq hs hst.rbx]
  unfold NOpen
  rw [area8 (by rw [hrs]; omega)]
  simp only [NArgs.st0] at hCn hNn ⊢
  obtain ⟨N, hNN⟩ : ∃ N, BitVec.setWidth 64 (x.r.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = N := ⟨_, rfl⟩
  rw [hNN] at hNn
  try simp only [Handle] at hNn
  have hixN : N.toNat + 4 < x.r.us.length := by omega
  xstep 2
  rw [hNN]
  xrun hk
  ·
    rename_i hz
    rw [hNn] at hz
    have hF := name_missing hst.fix.name hdn hz
    xcut (.missing x.st0)
    · exact ⟨hsv, hdf, by unfold RwRes; rw [hrw]; exact ite_eq_right (by rw [hF]; exact Bool.false_ne_true), hG⟩
    · rw [omem_eq hs hst.rbx]
      unfold NOpen
      rw [area8 (by rw [hrs]; omega)]
      simp only [NArgs.st0]
      xsep hm
  ·
    rename_i hz
    rw [hNn] at hz
    have hF := name_there hst.fix.name hdn hz
    have hres : RwRes x.r true (x.r.vis.insert x.r.h) := by unfold RwRes; rw [hrw]; exact ite_eq_left hF
    refine wpS_nlp hlpu (x := x) (v := x.st0) (c := us) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ R)) ?_ hl.kind trivial (by xtgt)
      ?_ ?_ ?_
    · exact hst.call 8 (.inl rfl) hsv hdf hsp8 hG hCn
    · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
      unfold NOpen
      simp only [NArgs.st0]
      xent
    · intro s' v' hg' hvis _ hcl
      rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
      unfold NOpen
      xrun hk
      xcut (.put v')
      · exact ⟨hs.push rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hst, by rw [hvis]; exact hres, hg', by rw [hl.names]; exact hcl⟩
      · rw [pmem_push hs hst.rbx]
        unfold NOpen
        xsep hm
    · intro ra' a' s' hg ha hm
      exact Runs.done (.inl (out_give (ra' := ra') hsv hg ha (any_front (any_front hm))))

set_option maxHeartbeats 1000000 in
/-- **A projection**: the name of its structure is there; then its term. -/
theorem r_proj {k : Nat} (hk : XInfixAt goCode k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (sn i c : Handle) :
    (gcuts x R ra t).Region (NOut x R ra t) (.proj sn i c) := by
  xenter hk
  obtain ⟨hs, hst, hv⟩ := hpre
  have hG := hst.good
  obtain ⟨hrs, hsv, hdf, hrdi⟩ := id hs
  obtain ⟨-, hrB, hrS, hwT, hgR, hlen, hl32⟩ := hst.acc hsv hG
  obtain ⟨hr1, hr2⟩ := unit_room hst.fix.wf hG.ar hv
  have hu6 : 6 ≤ (Node.e (.proj sn i c)).units := by simp [Node.units, Node.small, Node.words]
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hfld := (hG.ar.node x.r.h ent hent).2
  rw [hentv] at hfld
  obtain ⟨hlt, hsn, hdn, hdc⟩ := dec_proj hv hst.dec
  have hsn32 : @LT.lt Nat _ sn (2 ^ 32) := by simp only [NArgs.st0] at hl32; simp only [Handle] at hsn hr1 ⊢; omega
  have hc32 : @LT.lt Nat _ c (2 ^ 32) := by simp only [NArgs.st0] at hl32; simp only [Handle] at hlt hr1 ⊢; omega
  obtain ⟨huc, hue⟩ := u64At_pack hfld.1 hsn32 hc32
  obtain ⟨ec, hec, hwc⟩ := name_units hdn
  obtain ⟨hc1, hc2⟩ := hst.fix.wf.span sn ec hec
  have hlenc : x.r.us.length = x.r.st.cap := hG.ar.len
  have htop := hst.fix.wf.top_le
  have hdi : s.regs.rdi.toBitVec.toNat = x.r.h := by rw [hrdi]; exact hst.rdi
  have hroom := hst.room
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hrs]; exact hst.wrS 8 (by omega)
  simp only [NArgs.st0] at hrB hl32 huc hue
  have hroom6 : x.r.h + 6 ≤ x.r.us.length := by simp only [Handle] at hr1 ⊢; omega
  try simp only [Handle] at hr1 hr2 hdi hsn hc1 hc2
  have hix2 : s.regs.rdi.toBitVec.toNat + 2 < x.r.us.length := by omega
  have hNn := kid_unit (x := x) (v := x.st0) (j := 2) hdi hsn32 huc
  have hrw : crGo { x.r.st with res := {} } x.r.V x.r.lN x.r.lS {} x.r.h x.r.vis =
      if (x.r.V.findV { x.r.st with res := {} } sn).isSome then seqW (Kid x.r c x.r.vis) fun vis => some (true, vis.insert x.r.h) else some (false, x.r.vis) :=
    crGo_proj (st := { x.r.st with res := {} }) hst.new hv hlt
  show wpS _ _ _ _ (Satisfies (OMem x R ra t x.st0))
  rw [omem_eq hs hst.rbx]
  unfold NOpen
  rw [area8 (by rw [hrs]; omega)]
  simp only [NArgs.st0] at hNn ⊢
  obtain ⟨N, hNN⟩ : ∃ N, BitVec.setWidth 64 (x.r.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = N := ⟨_, rfl⟩
  rw [hNN] at hNn
  try simp only [Handle] at hNn
  have hixN : N.toNat + 4 < x.r.us.length := by omega
  xstep 2
  rw [hNN]
  xrun hk
  ·
    rename_i hz
    rw [hNn] at hz
    have hF := name_missing hst.fix.name hdn hz
    xcut (.missing x.st0)
    · exact ⟨hsv, hdf, by unfold RwRes; rw [hrw]; exact ite_eq_right (by rw [hF]; exact Bool.false_ne_true), hG⟩
    · rw [omem_eq hs hst.rbx]
      unfold NOpen
      rw [area8 (by rw [hrs]; omega)]
      simp only [NArgs.st0]
      xsep hm
  ·
    rename_i hz
    rw [hNn] at hz
    have hF := name_there hst.fix.name hdn hz
    have hrw2 : crGo { x.r.st with res := {} } x.r.V x.r.lN x.r.lS {} x.r.h x.r.vis = seqW (Kid x.r c x.r.vis) fun vis => some (true, vis.insert x.r.h) := by rw [hrw]; exact ite_eq_left hF
    xcut (.one c)
    · refine ⟨hs.push rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hst, hrdi, hlt, hdc, hroom6, hue, ?_, ?_, ?_⟩
      · rw [names_step hst.fix.used hv hst.lp]
        exact uAll_single _ _
      · intro vis' h; unfold RwRes; rw [hrw2, h, seqW_true]
      · intro vis' h; unfold RwRes; rw [hrw2, h, seqW_false]
    · rw [pmem_push hs hst.rbx]
      unfold NOpen
      simp only [NArgs.st0]
      xsep hm

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
