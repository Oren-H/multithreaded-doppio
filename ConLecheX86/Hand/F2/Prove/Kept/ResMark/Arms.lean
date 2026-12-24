import ConLecheX86.Hand.F2.Prove.Kept.ResMark.Loop

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.F2.Prove.Kept.Fresh

namespace ConLecheX86.Hand.F2.Prove.Kept.ResMark
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

/-- **`node`**: the mark, and the kind. -/
theorem r_node {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.node M us W p c) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hI, hn, hroot, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hd := hI.dec (k := c) (.inr List.mem_cons_self)
  have hle := (hI.todo c (.inr List.mem_cons_self)).2.2
  obtain ⟨v, hv⟩ := viewE_of_decodeE hd
  have hrm := (room hst hmk hv).1
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  have hW : WrOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 1#64) 1 := by rw [hr.r15]; exact hst.kw.mark (ConLecheX86.Prove.Store.viewE?_some.mp hv) hdi
  try simp only [Handle] at hdi hrm
  have hix : s.regs.rdi.toBitVec.toNat < us.length := by omega
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r15]
  xstep 2
  rw [putU_mark, hdi]
  have hmk' := Marks.mark hst.wf hmk hv (by simp only [Handle]; omega)
  have hroot' : (M.insert c).contains x.h = true := by
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact hroot.imp id id
  have hturn : turns x (M.insert c) W + 16 ≤ turns x M W := by
    have := left_insert (M := M) (k := c) (n := x.h + 1) (by simp only [Handle] at hle ⊢; omega) hn
    unfold turns; omega
  have hl' : us.length = (us.set c (us.getD c 0#32 &&& ~~~1024#32)).length := by rw [List.length_set]
  rw [hl'] at hB hix hcap
  generalize us.set c (us.getD c 0#32 &&& ~~~1024#32) = us' at hmk' hB hix hcap ⊢
  have hfld := fields_of hmk' hv
  xrun hk stops ["res_mark__two"]
  ·
    xcut (.kind M us' W p c v)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hdi, hI, hn, hroot', hv, hd, hle, hmk'⟩
    · unfold WMem; rw [← hr.r15]; xsep hm
    · show turns _ _ _ + _ < turns _ _ _; omega
  ·
    rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk' hv (k := 5) (by decide) (by rw [hz]; rfl)
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.arm .two M us' W p c (.app f a))
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hdi, hI, hn, hroot', hv, hd, hle, ⟨f, a, .inl rfl⟩, hmk'⟩
    · unfold WMem; rw [← hr.r15]; xsep hm
    · show turns _ _ _ + _ < turns _ _ _; omega

set_option maxHeartbeats 1000000 in
/-- **`kind`**: one compare an arm; a variable of a binder and a sort have no children; a free variable has its type. -/
theorem r_kind {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle) (v : NodeE) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.kind M us W p c v) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hI, hn, hroot, hv, hd, hle, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hrm := room hst hmk hv
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  try simp only [Handle] at hdi hrm hle
  have hix : s.regs.rdi.toBitVec.toNat < us.length := by omega
  have arm : ∀ (a : Arm), a.Is v → ∀ (s' : MachineData), s'.regs.rsp = s.regs.rsp → s'.regs.rdx = s.regs.rdx → s'.regs.rsi = s.regs.rsi → s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp →
      s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df → s'.regs.rdi = s.regs.rdi →
      ((cuts x R ra t).pre (.arm a M us W p c v)) s' := fun a ha s' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    ⟨hr.same h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, hst, by rw [h11]; exact hdi, hI, hn, hroot, hv, hd, hle, ha, hmk⟩
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r15]
  xstep 22
  · rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk hv (k := 6) (by decide) hz
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .lam f a := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.arm .two M us W p c (.lam f a))
    · exact arm .two ⟨f, a, .inr (.inl rfl)⟩ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk hv (k := 7) (by decide) hz
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .forallE f a := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.arm .two M us W p c (.forallE f a))
    · exact arm .two ⟨f, a, .inr (.inr rfl)⟩ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk hv (k := 4) (by decide) hz
    obtain ⟨n, ls, rfl⟩ : ∃ n ls, v = .const n ls := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.arm .const M us W p c (.const n ls))
    · exact arm .const ⟨n, ls, rfl⟩ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk hv (k := 11) (by decide) hz
    obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.arm .proj M us W p c (.proj sn i e))
    · exact arm .proj ⟨sn, i, e, rfl⟩ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk hv (k := 8) (by decide) hz
    obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.arm .lett M us W p c (.letE ty w b))
    · exact arm .lett ⟨ty, w, b, rfl⟩ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk hv (k := 9) (by decide) hz
    obtain ⟨w, rfl⟩ : ∃ w, v = .natLit w := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.arm .nat M us W p c (.natLit w))
    · exact arm .nat ⟨w, rfl⟩ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk hv (k := 10) (by decide) hz
    obtain ⟨w, rfl⟩ : ∃ w, v = .strLit w := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.arm .str M us W p c (.strLit w))
    · exact arm .str ⟨w, rfl⟩ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk hv (k := 1) (by decide) hz
    obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.pop (M.insert c) us W p)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hI.step hn hv rfl, hroot, hmk⟩
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk hv (k := 3) (by decide) hz
    obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by cases v <;> simp [tagOf] at ht ⊢
    xcut (.pop (M.insert c) us W p)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hI.step hn hv rfl, hroot, hmk⟩
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  ·
    xend
    exact m_end hr.r14 hr.r15 hr.df ⟨rfl, rfl, rfl, rfl⟩ (by simp only [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm)
  ·
    rename_i hz
    rw [hdi] at hz
    have ht := tag_is hmk hv (k := 2) (by decide) hz
    obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by cases v <;> simp [tagOf] at ht ⊢
    obtain ⟨htl, hdt⟩ := dec_fvar hv hd
    have hw6 : 6 ≤ (Node.e (.fvar i ty)).units := by simp [Node.units, Node.small, Node.words]
    have hi : i < 2 ^ 32 := by
      obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
      have := hst.wf.fits c ent hent
      rw [hentv] at this
      simpa [Node.fits] using this
    try simp only [Handle] at htl
    have hu := (u64At_pack (fields_of hmk hv) hi (by omega)).2
    have hix3 : s.regs.rdi.toBitVec.toNat + 3 < us.length := by omega
    xrun hk
    xcut (.one (M.insert c) us W p ty)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, by rw [hdi]; exact rd_unit64 hu (by omega), hI.step hn hv rfl, hroot, hmk⟩
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega

/-- **An application, a lambda, an arrow.** -/
theorem r_two {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle) (v : NodeE) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.arm .two M us W p c v) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hI, hn, hroot, hv, hd, hle, ⟨f, a, hb⟩, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hrm := (room hst hmk hv).1
  obtain ⟨hf, ha, hdf, hda⟩ := dec_bin hv hb hd
  have hown : ownE { x.st with res := {} } x.V x.lN x.lS v = true := by rcases hb with rfl | rfl | rfl <;> rfl
  have hkids : kidsE v = [f, a] := by rcases hb with rfl | rfl | rfl <;> rfl
  have hI2 := hI.step (v := v) hn hv hown
  rw [hkids] at hI2
  have hfld := fields_of hmk hv
  have hu : us.getD (c + 1) 0#32 = BitVec.ofNat 32 f ∧ us.getD (c + 2) 0#32 = BitVec.ofNat 32 a := by rcases hb with rfl | rfl | rfl <;> exact hfld
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  have hfl := room_dec hst hmk hdf
  have hal := room_dec hst hmk hda
  try simp only [Handle] at hdi hrm hfl hal hf ha hle
  have hix : s.regs.rdi.toBitVec.toNat + 2 < us.length := by omega
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r15]
  xrun hk
  xcut (.both (M.insert c) us W p f a)
  · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, by rw [hdi]; exact rd_unit64 hu.1 (by omega), by rw [hdi]; exact rd_unit64 hu.2 (by omega), hI2, by simp only [Handle]; omega, by simp only [Handle]; omega, hroot, hmk⟩
  · unfold WMem; rw [← hr.r15]; exact hm
  · show turns _ _ _ + _ < turns _ _ _ + _; omega

/-- **A constant.** -/
theorem r_const {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle) (v : NodeE) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.arm .const M us W p c v) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hI, hn, hroot, hv, hd, hle, ⟨n, ls, rfl⟩, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hrm := (room hst hmk hv).1
  obtain ⟨hnl, hdn⟩ := dec_const hv hd
  have hN := hst.name.fresh hmk.2 hst.wf n hdn
  obtain ⟨ec, hec, hwc⟩ := name_units hdn
  obtain ⟨hc1, hc2⟩ := hst.wf.span n ec hec
  have hlen : us.length = x.st.cap := hmk.1.len
  have htop := hst.wf.top_le
  have hfld := u64At_lo_pack (fields_of hmk hv) (by simp only [Handle] at hnl hrm ⊢; omega)
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  try simp only [Handle] at hdi hrm hnl hc1 hc2 hle
  have hix : s.regs.rdi.toBitVec.toNat + 2 < us.length := by omega
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = n := by rw [← hC, hdi]; exact rd_unit64 hfld (by omega)
  have hixC : C.toNat + 4 < us.length := by omega
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r15]
  xstep 2
  rw [hC]
  xrun hk stops ["res_mark__no"]
  · rename_i hz
    rw [hCn] at hz
    have hF : (x.V.findV { x.st with res := {} } n).isSome = true :=
      hN.mp (fun h0 => (beq_eq_false_iff_ne.mp hz) ((unit_zero_iff us (n + 4)).mpr h0))
    xcut (.pop (M.insert c) us W p)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hI.step hn hv hF, hroot, hmk⟩
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hCn] at hz
    have hF : (x.V.findV { x.st with res := {} } n).isSome = false := by
      cases hb : (x.V.findV x.st n).isSome
      · exact hb
      · exact absurd ((unit_zero_iff us (n + 4)).mp hz) (hN.mpr hb)
    xcut (.no (M.insert c) us W p)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hI.no hn hv hF (by rw [dec0]; exact hst.dec), hmk⟩
    · unfold WMem; rw [← hr.r15]; exact hm
    · show 0 < turns _ _ _ + _; omega

/-- **A number's literal.** -/
theorem r_nat {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle) (v : NodeE) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.arm .nat M us W p c v) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hI, hn, hroot, hv, hd, hle, ⟨w, rfl⟩, hmk⟩ := hpre
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [hr.r14]; exact hst.rdS
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r14]
  xrun hk
  · rename_i hz
    have hF : x.lN = false := by rw [← hst.l0]; exact lit_bit0.mp hz
    xcut (.no (M.insert c) us W p)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hI.no hn hv hF (by rw [dec0]; exact hst.dec), hmk⟩
    · unfold WMem; rw [← hr.r14]; exact hm
    · show 0 < turns _ _ _ + _; omega
  · rename_i hz
    have hF : x.lN = true := by
      rw [← hst.l0]
      cases hb : x.lit.getLsbD 0
      · exact absurd (lit_bit0.mpr hb) (beq_eq_false_iff_ne.mp hz)
      · rfl
    xcut (.pop (M.insert c) us W p)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hI.step hn hv hF, hroot, hmk⟩
    · unfold WMem; rw [← hr.r14]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega

/-- **A string's literal**: the flag of its kind. -/
theorem r_str {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle) (v : NodeE) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.arm .str M us W p c v) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hI, hn, hroot, hv, hd, hle, ⟨w, rfl⟩, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hrm := (room hst hmk hv).2
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [hr.r14]; exact hst.rdS
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  have hkind : us.getD (c + 3) 0#32 = (if w < byteMark then 0#32 else 1#32) := by
    exact ConLecheX86.F2.Store.lit_hi (fields_of hmk hv) (ConLecheX86.F2.Store.lit_bounds hst.wf hv).2.2
  have hw6 : 6 ≤ (Node.e (.strLit w)).units := by simp [Node.units, Node.small, Node.words]
  try simp only [Handle] at hdi hrm
  have hix : s.regs.rdi.toBitVec.toNat + 3 < us.length := by omega
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r14, ← hr.r15]
  xrun hk
  · rename_i hz
    rw [hdi] at hz
    have hF : litFlagAt x.lS w = false := (lit_kind_test hst.l1 hkind).mp hz
    xcut (.no (M.insert c) us W p)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hI.no hn hv hF (by rw [dec0]; exact hst.dec), hmk⟩
    · unfold WMem; rw [← hr.r14, ← hr.r15]; exact hm
    · show 0 < turns _ _ _ + _; omega
  · rename_i hz
    rw [hdi] at hz
    have hF : litFlagAt x.lS w = true := by
      cases hb : litFlagAt x.lS w
      · exact absurd ((lit_kind_test hst.l1 hkind).mpr hb) (beq_eq_false_iff_ne.mp hz)
      · rfl
    xcut (.pop (M.insert c) us W p)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hI.step hn hv hF, hroot, hmk⟩
    · unfold WMem; rw [← hr.r14, ← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega

/-- **A projection**: the name of its structure is asked first. -/
theorem r_proj {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle) (v : NodeE) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.arm .proj M us W p c v) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hI, hn, hroot, hv, hd, hle, ⟨sn, i, e, rfl⟩, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hrm := (room hst hmk hv).2
  have hw8 : 8 ≤ (Node.e (.proj sn i e)).units := by simp [Node.units, Node.small, Node.words]
  obtain ⟨hel, hsl, hdn, hde⟩ := dec_proj hv hd
  have hN := hst.name.fresh hmk.2 hst.wf sn hdn
  obtain ⟨ec, hec, hwc⟩ := name_units hdn
  obtain ⟨hc1, hc2⟩ := hst.wf.span sn ec hec
  have hlen : us.length = x.st.cap := hmk.1.len
  have htop := hst.wf.top_le
  have hfld := (fields_of hmk hv).1
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  try simp only [Handle] at hdi hrm hel hsl hc1 hc2 hle
  obtain ⟨hu1, hu2⟩ := u64At_pack hfld (by omega) (by omega)
  have hix : s.regs.rdi.toBitVec.toNat + 3 < us.length := by omega
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = sn := by rw [← hC, hdi]; exact rd_unit64 hu1 (by omega)
  have hixC : C.toNat + 4 < us.length := by omega
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r15]
  xstep 2
  rw [hC]
  xrun hk
  · rename_i hz
    rw [hCn] at hz
    have hF : (x.V.findV { x.st with res := {} } sn).isSome = true :=
      hN.mp (fun h0 => (beq_eq_false_iff_ne.mp hz) ((unit_zero_iff us (sn + 4)).mpr h0))
    xcut (.one (M.insert c) us W p e)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, by rw [hdi]; exact rd_unit64 hu2 (by omega), hI.step hn hv hF, hroot, hmk⟩
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hCn] at hz
    have hF : (x.V.findV { x.st with res := {} } sn).isSome = false := by
      cases hb : (x.V.findV x.st sn).isSome
      · exact hb
      · exact absurd ((unit_zero_iff us (sn + 4)).mp hz) (hN.mpr hb)
    xcut (.no (M.insert c) us W p)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hI.no hn hv hF (by rw [dec0]; exact hst.dec), hmk⟩
    · unfold WMem; rw [← hr.r15]; exact hm
    · show 0 < turns _ _ _ + _; omega

/-- **A let**: the body waits, if it has no mark. -/
theorem r_let {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (c : Handle) (v : NodeE) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.arm .lett M us W p c v) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hI, hn, hroot, hv, hd, hle, ⟨ty, w, b, rfl⟩, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hrm := (room hst hmk hv).2
  have hw8 : (Node.e (.letE ty w b)).units = 8 := rfl
  obtain ⟨h1, h2, h3, d1, d2, d3⟩ := dec_let hv hd
  have hfld := fields_of hmk hv
  have hbb := bit_of hmk d3
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [hr.r14]; exact hst.rdS
  try simp only [Handle] at hdi hrm h1 h2 h3 hle
  rw [hw8] at hrm
  obtain ⟨hu1, hu2⟩ := u64At_pack hfld.1 (by omega) (by omega)
  have hu3 := u64At_lo_pack hfld.2 (by omega)
  have hix : s.regs.rdi.toBitVec.toNat + 7 < us.length := by omega
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (us.getD (s.regs.rdi.toBitVec.toNat + 6) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = b := by rw [← hC, hdi]; exact rd_unit64 hu3 (by omega)
  have hixC : C.toNat < us.length := by omega
  have hI2 : WInv x (M.insert c) W [ty, w, b] := hI.step hn hv rfl
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r15, ← hr.r14]
  xstep 2
  rw [hC]
  xstep 5
  ·
    rename_i hz
    rw [hCn] at hz
    have hmb := hbb.mp hz
    xrun hk
    xcut (.both (M.insert c) us W p ty w)
    · refine ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, by rw [hdi]; exact rd_unit64 hu1 (by omega), by rw [hdi]; exact rd_unit64 hu2 (by omega), hI2.sel (fun k hk => ?_) (fun k hk => ?_),
        by simp only [Handle]; omega, by simp only [Handle]; omega, hroot, hmk⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact .inr List.mem_cons_self
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact .inr (List.mem_cons_of_mem _ List.mem_cons_self)
          · rw [List.mem_singleton.mp hk]; exact .inl hmb
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp hk]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · unfold WMem; rw [← hr.r15, ← hr.r14]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  ·
    xend
    exact m_end hr.r14 hr.r15 hr.df ⟨rfl, rfl, rfl, rfl⟩ (by simp only [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm)
  ·
    rename_i hz hlim
    have hge : x.lim.toNat ≤ p.toNat := by
      rw [hr.rsp] at hlim
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlim; exact hlim
    have hlo : x.lo.toNat + 8 ≤ p.toNat := by have := hst.lim; omega
    have e8 : (p - 8#64).toNat = p.toNat - 8 := by
      have := p.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have htop := hr.top
    have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hr.rsp]; exact hst.wr (by omega) (by omega)
    rw [free_split hlo, ← hr.rsp]
    xrun hk
    xcut (.both (M.insert c) us (b :: W) (p - 8#64) ty w)
    · refine ⟨hr.push hlo b (by show s.regs.rsp.toBitVec - 8#64 = _; rw [hr.rsp]) rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, by rw [hdi]; exact rd_unit64 hu1 (by omega), by rw [hdi]; exact rd_unit64 hu2 (by omega),
        Inv.push (hI2.sel (P' := [b, ty, w]) (fun k hk => ?_) (fun k hk => ?_)) (by simp only [Handle]; omega), by simp only [Handle]; omega, by simp only [Handle]; omega, hroot, hmk⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
        rcases hk with h | h | h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
        · exact .inr (.inl h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
        rcases hk with h | h | h
        · exact .inr (.inr h)
        · exact .inl h
        · exact .inr (.inl h)
    · unfold WMem
      rw [List.map_cons, pointsToWords64_cons, ← word_of hCn, BitVec.sub_add_cancel, ← hr.r15, ← hr.r14, ← hr.rsp]
      xsep hm
    · show turns _ _ _ + _ < turns _ _ _ + _
      unfold turns; rw [List.length_cons]; omega

end ConLecheX86.Hand.F2.Prove.Kept.ResMark
