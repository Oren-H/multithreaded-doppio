import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Leaf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.E
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

/-- The room for the push of the node. -/
theorem push_room {n : Nat} {x : RArgs} {t s : MachineData} (hst : Static n x t) (hs : EntR t s) :
    x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat ∧ WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
  have hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := Nat.le_trans hst.lim hst.ge
  rw [hs.rsp]
  refine ⟨hlo, (hst.stk.guard (slack := 16) hlo).2.within ?_⟩
  rw [show t.regs.rsp.toBitVec - 8#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) = 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  decide

/-- The marks keep a node's words behind its first. -/
theorem unit_keep {n : Nat} {x : RArgs} {t : MachineData} (hst : Static n x t) {v : NodeE} (hv : x.st.viewE? x.h = some v) {us : List (BitVec 32)} (hf : FreshW x.st x.us us) {j : Nat}
    (h0 : 0 < j) (hj : j < 3) : us.getD (x.h + j) 0#32 = x.us.getD (x.h + j) 0#32 := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · lia
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; lia
  exact hf.keep hst.wf hent (by simp only [Handle]; lia) (by simp only [Handle]; lia)

/-- The marks keep a let's words. -/
theorem let_keep {n : Nat} {x : RArgs} {t : MachineData} (hst : Static n x t) {ty w b : Nat} (hv : x.st.viewE? x.h = some (.letE ty w b)) {us : List (BitVec 32)}
    (hf : FreshW x.st x.us us) {j : Nat} (h0 : 0 < j) (hj : j < 8) : us.getD (x.h + j) 0#32 = x.us.getD (x.h + j) 0#32 := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw8 : ent.node.units = 8 := by rw [hentv]; rfl
  exact hf.keep hst.wf hent (by simp only [Handle]; lia) (by simp only [Handle]; lia)

/-- A free variable has six units. -/
theorem fvar_room {n : Nat} {x : RArgs} {t : MachineData} (hst : Static n x t) {i ty : Nat} (hv : x.st.viewE? x.h = some (.fvar i ty)) : x.h + 6 ≤ x.us.length := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw6 : 6 ≤ ent.node.units := by rw [hentv]; simp [Node.units, Node.small, Node.words]
  obtain ⟨hs1, hs2⟩ := hst.wf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := hst.ar.len
  have htop := hst.wf.top_le
  simp only [Handle] at hs1 hs2 ⊢
  lia

/-- A projection has eight units. -/
theorem proj_room {n : Nat} {x : RArgs} {t : MachineData} (hst : Static n x t) {sn i e : Nat} (hv : x.st.viewE? x.h = some (.proj sn i e)) : x.h + 8 ≤ x.us.length := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw8 : 8 ≤ ent.node.units := by rw [hentv]; simp [Node.units, Node.small, Node.words]
  obtain ⟨hs1, hs2⟩ := hst.wf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := hst.ar.len
  have htop := hst.wf.top_le
  simp only [Handle] at hs1 hs2 ⊢
  lia

set_option maxHeartbeats 1000000 in
/-- **An application, a lambda, an arrow.** -/
theorem r_two {k : Nat} (hk : XInfixAt code k) (n : Nat) (hih : ∀ m, m < n → SetRuns m) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) :
    (cuts n x R ra t).Region (SetOut x R ra t) (.two f a) := by
  xenter hk
  obtain ⟨hs, hst, ⟨v, hv, hbin⟩, hc, ha, hdc, hda, hu, hu2⟩ := hpre
  have hrw : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis = seqW (Kid x f x.vis) fun vis => seqW (Kid x a vis) fun vis => some (true, vis.insert x.h) :=
    crGo_bin (st := { x.st with res := {} }) hst.new hv hbin hc ha
  have hno : ∀ vis', Kid x f x.vis = some (false, vis') → RwRes x false vis' := fun vis' h => by unfold RwRes; rw [hrw, h, seqW_false]
  have hmk : Marks x x.vis x.us := Marks.refl hst.ar
  have hbit := kid_bit hmk hdc
  obtain ⟨hwu, hcap32⟩ := units_of hst hmk
  obtain ⟨hlo, hW8⟩ := push_room hst hs
  have hs0 := hs
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩ := hs
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [h15]; exact hst.wrB
  have hroom := node_room hst hv
  have hdi : s.regs.rdi.toBitVec.toNat = x.h := by rw [hrdi]; exact hst.rdi
  try simp only [Handle] at hroom hc hdi
  have hix : s.regs.rdi.toBitVec.toNat + 1 < x.us.length := by lia
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = f := by rw [← hC, hdi]; exact rd_unit64 hu (by lia)
  have hixC : C.toNat < x.us.length := by lia
  have hmf : ∀ mm : Mem 64, mm ⊨ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat)) ∗ R) → mm ⊨ ArmMem x R ra t x.us := by
    intro mm hm
    unfold ArmMem rwCells
    rw [← hrs, ← h14, ← h15, ← hrdi]
    xsep hm
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t x.us))
  unfold OutMem rwCells
  rw [← hrs, ← h14, ← h15, area_split16 hlo]
  xstep 3
  rw [hC]
  xrun hk
  ·
    rename_i hz
    rw [hCn] at hz
    xcut (.k1 f a x.vis x.us)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hrs], hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩, hst, ⟨v, hv, hbin⟩, hc, ha, hda, hu2, crGo_vis (hbit.1 hz), hmk⟩
    · exact hmf _ (by xsep hm)
  ·
    rename_i hz
    have hnc : x.vis.contains f = false := by
      cases hc : x.vis.contains f
      · rfl
      · rw [hCn] at hz; exact absurd (hbit.2 hc) (beq_eq_false_iff_ne.mp hz)
    refine X86WP.wpS_conseq (M' := Satisfies (ArmMem x R ra t x.us)) (fun mm hm => hmf mm (by xsep hm))
      (wpS_callKid hih hst hdc hnc hmk.1 hmk.2 (fun st h => .inl h) hno
        ⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hrs], hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩ hCn ?_)
    intro s' vis' us' h1 h2 h3 hs'
    xrun hk
    xcut (.k1 f a vis' us')
    · exact ⟨⟨hs'.rsp, hs'.rbx, hs'.rbp, hs'.r12, hs'.r13, hs'.r14, hs'.r15, hs'.df, hs'.rdx, hs'.rax⟩, hst, ⟨v, hv, hbin⟩, hc, ha, hda, (unit_keep hst hv h3 (by lia) (by lia)).trans hu2, h1, h2, h3⟩
    · exact hm

set_option maxHeartbeats 1000000 in
/-- **A let.** -/
theorem r_lt {k : Nat} (hk : XInfixAt code k) (n : Nat) (hih : ∀ m, m < n → SetRuns m) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ty w b : Nat) :
    (cuts n x R ra t).Region (SetOut x R ra t) (.lt ty w b) := by
  xenter hk
  obtain ⟨hs, hst, hv, hc, hw, hb, hdc, hdw, hdb, hu, hu2, hu3⟩ := hpre
  have hrw : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis = seqW (Kid x ty x.vis) fun vis => seqW (Kid x w vis) fun vis => seqW (Kid x b vis) fun vis =>
      some (true, vis.insert x.h) := crGo_let (st := { x.st with res := {} }) hst.new hv hc hw hb
  have hno : ∀ vis', Kid x ty x.vis = some (false, vis') → RwRes x false vis' := fun vis' h => by unfold RwRes; rw [hrw, h, seqW_false]
  have hmk : Marks x x.vis x.us := Marks.refl hst.ar
  have hbit := kid_bit hmk hdc
  obtain ⟨hwu, hcap32⟩ := units_of hst hmk
  obtain ⟨hlo, hW8⟩ := push_room hst hs
  have hs0 := hs
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩ := hs
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [h15]; exact hst.wrB
  have hroom := let_room hst hv
  have hdi : s.regs.rdi.toBitVec.toNat = x.h := by rw [hrdi]; exact hst.rdi
  try simp only [Handle] at hroom hc hdi
  have hix : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by lia
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = ty := by rw [← hC, hdi]; exact rd_unit64 hu (by lia)
  have hixC : C.toNat < x.us.length := by lia
  have hmf : ∀ mm : Mem 64, mm ⊨ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat)) ∗ R) → mm ⊨ ArmMem x R ra t x.us := by
    intro mm hm
    unfold ArmMem rwCells
    rw [← hrs, ← h14, ← h15, ← hrdi]
    xsep hm
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t x.us))
  unfold OutMem rwCells
  rw [← hrs, ← h14, ← h15, area_split16 hlo]
  xstep 3
  rw [hC]
  xrun hk
  ·
    rename_i hz
    rw [hCn] at hz
    xcut (.l1 ty w b x.vis x.us)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hrs], hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩, hst, hv, hc, hw, hb, hdw, hdb, hu2, hu3, crGo_vis (hbit.1 hz), hmk⟩
    · exact hmf _ (by xsep hm)
  ·
    rename_i hz
    have hnc : x.vis.contains ty = false := by
      cases hc : x.vis.contains ty
      · rfl
      · rw [hCn] at hz; exact absurd (hbit.2 hc) (beq_eq_false_iff_ne.mp hz)
    refine X86WP.wpS_conseq (M' := Satisfies (ArmMem x R ra t x.us)) (fun mm hm => hmf mm (by xsep hm))
      (wpS_callKid hih hst hdc hnc hmk.1 hmk.2 (fun st h => .inl h) hno
        ⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hrs], hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩ hCn ?_)
    intro s' vis' us' h1 h2 h3 hs'
    xrun hk
    xcut (.l1 ty w b vis' us')
    · exact ⟨⟨hs'.rsp, hs'.rbx, hs'.rbp, hs'.r12, hs'.r13, hs'.r14, hs'.r15, hs'.df, hs'.rdx, hs'.rax⟩, hst, hv, hc, hw, hb, hdw, hdb, (let_keep hst hv h3 (by lia) (by lia)).trans hu2, (let_keep hst hv h3 (by lia) (by lia)).trans hu3, h1, h2, h3⟩
    · exact hm

set_option maxHeartbeats 1000000 in
/-- **The only child: a variable's type, a projection's term.** -/
theorem r_one {k : Nat} (hk : XInfixAt code k) (n : Nat) (hih : ∀ m, m < n → SetRuns m) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) :
    (cuts n x R ra t).Region (SetOut x R ra t) (.one c) := by
  xenter hk
  obtain ⟨hs, hst, hc, hroom, hdc, hu, hyes, hno⟩ := hpre

  have hmk : Marks x x.vis x.us := Marks.refl hst.ar
  have hbit := kid_bit hmk hdc
  obtain ⟨hwu, hcap32⟩ := units_of hst hmk
  obtain ⟨hlo, hW8⟩ := push_room hst hs
  have hs0 := hs
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩ := hs
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [h15]; exact hst.wrB
  have hdi : s.regs.rdi.toBitVec.toNat = x.h := by rw [hrdi]; exact hst.rdi
  try simp only [Handle] at hroom hc hdi
  have hix : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by lia
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = c := by rw [← hC, hdi]; exact rd_unit64 hu (by lia)
  have hixC : C.toNat < x.us.length := by lia
  have hmf : ∀ mm : Mem 64, mm ⊨ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat)) ∗ R) → mm ⊨ ArmMem x R ra t x.us := by
    intro mm hm
    unfold ArmMem rwCells
    rw [← hrs, ← h14, ← h15, ← hrdi]
    xsep hm
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t x.us))
  unfold OutMem rwCells
  rw [← hrs, ← h14, ← h15, area_split16 hlo]
  xstep 3
  rw [hC]
  xrun hk
  ·
    rename_i hz
    rw [hCn] at hz
    xcut (.mark x.vis x.us)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hrs], hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩, hst, hyes _ (crGo_vis (hbit.1 hz)), hmk⟩
    · exact hmf _ (by xsep hm)
  ·
    rename_i hz
    have hnc : x.vis.contains c = false := by
      cases hc : x.vis.contains c
      · rfl
      · rw [hCn] at hz; exact absurd (hbit.2 hc) (beq_eq_false_iff_ne.mp hz)
    refine X86WP.wpS_conseq (M' := Satisfies (ArmMem x R ra t x.us)) (fun mm hm => hmf mm (by xsep hm))
      (wpS_callKid hih hst hdc hnc hmk.1 hmk.2 (fun st h => .inl h) hno
        ⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hrs], hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩ hCn ?_)
    intro s' vis' us' h1 h2 h3 hs'
    xrun hk
    xcut (.mark vis' us')
    · exact ⟨⟨hs'.rsp, hs'.rbx, hs'.rbp, hs'.r12, hs'.r13, hs'.r14, hs'.r15, hs'.df, hs'.rdx, hs'.rax⟩, hst, hyes vis' h1, h2, h3⟩
    · exact hm

set_option maxHeartbeats 1000000 in
/-- **A projection**: the name of its structure is asked first. -/
theorem r_proj {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (sn i e : Nat) :
    (cuts n x R ra t).Region (SetOut x R ra t) (.proj sn i e) := by
  xenter hk
  obtain ⟨hs, hst, hv, hc, hsn, hdn, hdc, huN, hu⟩ := hpre
  have hrwP := crGo_proj (st := { x.st with res := {} }) (V := x.V) (lN := x.lN) (lS := x.lS) hst.new hv hc
  have hN := hst.name sn hdn
  have hmk : Marks x x.vis x.us := Marks.refl hst.ar
  obtain ⟨hwu, hcap32⟩ := units_of hst hmk
  have hs0 := hs
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩ := hs
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [h15]; exact hst.wrB
  have hroom := proj_room hst hv
  have hdi : s.regs.rdi.toBitVec.toNat = x.h := by rw [hrdi]; exact hst.rdi
  obtain ⟨ec, hec, hwc⟩ := name_units hdn
  obtain ⟨hc1, hc2⟩ := hst.wf.span sn ec hec
  have hlen : x.us.length = x.st.cap := hst.ar.len
  have htop := hst.wf.top_le
  try simp only [Handle] at hc1 hc2 hroom hdi hsn
  have hixN : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by lia
  obtain ⟨N, hNN⟩ : ∃ N, BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = N := ⟨_, rfl⟩
  have hNn : N.toNat = sn := by rw [← hNN, hdi]; exact rd_unit64 huN (by lia)
  have hixN' : N.toNat + 4 < x.us.length := by lia
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t x.us))
  unfold OutMem rwCells
  rw [← hrs, ← h14, ← h15]
  xstep
  rw [hNN]
  xrun hk
  ·
    rename_i hz
    rw [hNn] at hz
    have hF : (x.V.findV { x.st with res := {} } sn).isSome = false := by
      cases hb : (x.V.findV x.st sn).isSome
      · exact hb
      · exact absurd ((unit_zero_iff x.us (sn + 4)).mp hz) (hN.mpr hb)
    xcut (.no x.vis x.us)
    · exact ⟨hs0.saved, hdf, hdx, by unfold RwRes; rw [hrwP, hF]; rfl, hmk⟩
    · unfold OutMem rwCells; rw [← hrs, ← h14, ← h15]; xsep hm
  ·
    rename_i hz
    rw [hNn] at hz
    have hF : (x.V.findV { x.st with res := {} } sn).isSome = true :=
      hN.mp (fun h0 => (beq_eq_false_iff_ne.mp hz) ((unit_zero_iff x.us (sn + 4)).mpr h0))
    have hrw : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis = seqW (Kid x e x.vis) fun vis => some (true, vis.insert x.h) := by rw [hrwP, hF]; rfl
    xcut (.one e)
    · exact ⟨⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩, hst, hc, by simp only [Handle]; lia, hdc, hu, fun vis' h => by unfold RwRes; rw [hrw, h, seqW_true],
        fun vis' h => by unfold RwRes; rw [hrw, h, seqW_false]⟩
    · unfold OutMem rwCells; rw [← hrs, ← h14, ← h15]; xsep hm

end ConLecheX86.F2.Prove.Kept.Fresh.E
