import ConLecheX86.Hand.F2.Prove.Kept.ResMark.Cuts

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.F2.Prove.Kept.Fresh

namespace ConLecheX86.Hand.F2.Prove.Kept.ResMark
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

/-- A decoded node lies inside the arena. -/
theorem room_dec {x : RArgs} {t : MachineData} {M : HSet} {us : List (BitVec 32)} {c : Handle} (hst : Stat x t) (h : Marks x M us) (hd : (x.st.decodeE c).isSome = true) : c + 3 ≤ us.length := by
  obtain ⟨v, hv⟩ := viewE_of_decodeE hd
  exact (room hst h hv).1

omit [XHost] in
theorem unmarked {b : Bool} {y : BitVec 32} (h : (y = 0#32) ↔ b = true) (hz : ¬ y = 0#32) : b = false := by
  cases b
  · rfl
  · exact absurd (h.mpr rfl) hz

omit [XHost] in
/-- The registers of a cut whose turn changed none of those that are kept. -/
theorem RegK.same {x : RArgs} {t s s' : MachineData} {W : List Handle} {p : BitVec 64} (h : RegK x t s W p) (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.rdx = s.regs.rdx) (h3 : s'.regs.rsi = s.regs.rsi)
    (h4 : s'.regs.rbx = s.regs.rbx) (h5 : s'.regs.rbp = s.regs.rbp) (h6 : s'.regs.r12 = s.regs.r12) (h7 : s'.regs.r13 = s.regs.r13) (h8 : s'.regs.r14 = s.regs.r14) (h9 : s'.regs.r15 = s.regs.r15)
    (h10 : s'.df = s.df) : RegK x t s' W p :=
  ⟨by rw [h1]; exact h.rsp, h.top, h.low, by rw [h2]; exact h.rdx, by rw [h3]; exact h.rsi, h4.trans h.rbx, h5.trans h.rbp, h6.trans h.r12, h7.trans h.r13, h8.trans h.r14, h9.trans h.r15, h10.trans h.df⟩

/-- **`one`**: the last child. -/
theorem r_one {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (k1 : Handle) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.one M us W p k1) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hI, hroot, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hd1 := hI.dec (k := k1) (.inr List.mem_cons_self)
  have hb1 := bit_of hmk hd1
  have hr1 := room_dec hst hmk hd1
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  try simp only [Handle] at hdi hr1
  have hix : s.regs.rdi.toBitVec.toNat < us.length := by omega
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r15]
  xrun hk stops ["res_mark__pop"]
  ·
    rename_i hz
    rw [hdi] at hz
    have hn := unmarked hb1 (beq_eq_false_iff_ne.mp hz)
    xcut (.node M us W p k1)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hdi, hI, hn, .inr hroot, hmk⟩
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hdi] at hz
    have hm1 := hb1.mp hz
    xcut (.pop M us W p)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hI.sel (fun k hk => .inl (by rw [List.mem_singleton.mp hk]; exact hm1)) (fun k hk => by cases hk), hroot, hmk⟩
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega

/-- **`both`**: the second child first. -/
theorem r_both {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (k1 k2 : Handle) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.both M us W p k1 k2) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hcx, hI, hl1, hl2, hroot, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hd2 := hI.dec (k := k2) (.inr (List.mem_cons_of_mem _ List.mem_cons_self))
  have hb2 := bit_of hmk hd2
  have hr2 := room_dec hst hmk hd2
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  try simp only [Handle] at hcx hr2
  have hix : s.regs.rcx.toBitVec.toNat < us.length := by omega
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r15]
  xrun hk stops ["res_mark__one"]
  · rename_i hz
    rw [hcx] at hz
    have hn := unmarked hb2 (beq_eq_false_iff_ne.mp hz)
    xcut (.second M us W p k1 k2)
    · exact ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hdi, hcx, hI, hl1, hl2, hn, hroot, hmk⟩
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega
  · rename_i hz
    rw [hcx] at hz
    have hm2 := hb2.mp hz
    xcut (.one M us W p k1)
    · refine ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hdi, hI.sel (fun k hk => ?_) (fun k hk => ?_), hroot, hmk⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact .inr List.mem_cons_self
        · rw [List.mem_singleton.mp hk]; exact .inl hm2
      · rw [List.mem_singleton.mp hk]; exact List.mem_cons_self
    · unfold WMem; rw [← hr.r15]; exact hm
    · show turns _ _ _ + _ < turns _ _ _ + _; omega

omit [XHost] in
/-- The stack pointer after one word more. -/
theorem RegK.push {x : RArgs} {t s s' : MachineData} {W : List Handle} {p : BitVec 64} (h : RegK x t s W p) (hl : x.lo.toNat + 8 ≤ p.toNat) (c : Handle) (h1 : s'.regs.rsp.toBitVec = p - 8#64) (h2 : s'.regs.rdx = s.regs.rdx)
    (h3 : s'.regs.rsi = s.regs.rsi) (h4 : s'.regs.rbx = s.regs.rbx) (h5 : s'.regs.rbp = s.regs.rbp) (h6 : s'.regs.r12 = s.regs.r12) (h7 : s'.regs.r13 = s.regs.r13) (h8 : s'.regs.r14 = s.regs.r14)
    (h9 : s'.regs.r15 = s.regs.r15) (h10 : s'.df = s.df) : RegK x t s' (c :: W) (p - 8#64) := by
  have e8 : (p - 8#64).toNat = p.toNat - 8 := by
    have := p.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨h1, ?_, by omega, by rw [h2]; exact h.rdx, by rw [h3]; exact h.rsi, h4.trans h.rbx, h5.trans h.rbp, h6.trans h.r12, h7.trans h.r13, h8.trans h.r14, h9.trans h.r15, h10.trans h.df⟩
  have := h.top
  rw [List.length_cons]; omega

omit [XHost] in
/-- The word that was put on the stack is the node that waits. -/
theorem word_of {r : BitVec 64} {c : Handle} (h : r.toNat = c) : r = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt r.isLt]

/-- **`second`**: the second child has no mark: it waits, if the first one has none either. -/
theorem r_second {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) (k1 k2 : Handle) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.second M us W p k1 k2) := by
  xenter hk
  obtain ⟨hr, hst, hdi, hcx, hI, hl1, hl2, hn2, hroot, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hd1 := hI.dec (k := k1) (.inr List.mem_cons_self)
  have hb1 := bit_of hmk hd1
  have hr1 := room_dec hst hmk hd1
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [hr.r14]; exact hst.rdS
  try simp only [Handle] at hdi hr1
  have hix : s.regs.rdi.toBitVec.toNat < us.length := by omega
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  unfold WMem
  rw [← hr.r15, ← hr.r14]
  xstep 5
  ·
    rename_i hz
    rw [hdi] at hz
    have hm1 := hb1.mp hz
    have hcx' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = k2 := by
      have hr2 := room_dec hst hmk (hI.dec (k := k2) (.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
      try simp only [Handle] at hr2 hcx
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega
    xrun hk
    xcut (.node M us W p k2)
    · refine ⟨hr.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hcx', hI.sel (fun k hk => ?_) (fun k hk => ?_), hn2, .inr hroot, hmk⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact .inl hm1
        · exact .inr hk
      · exact List.mem_cons_of_mem _ hk
    · unfold WMem; rw [← hr.r15, ← hr.r14]; exact hm
    · show turns _ _ _ < turns _ _ _ + _; omega
  ·
    xend
    exact m_end hr.r14 hr.r15 hr.df ⟨rfl, rfl, rfl, rfl⟩ (by simp only [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm)
  ·
    rename_i hz hlim
    rw [hdi] at hz
    have hn1 := unmarked hb1 (beq_eq_false_iff_ne.mp hz)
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
    xcut (.node M us (k2 :: W) (p - 8#64) k1)
    · refine ⟨hr.push hlo k2 (by show s.regs.rsp.toBitVec - 8#64 = _; rw [hr.rsp]) rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hdi, Inv.push (hI.sel (P' := [k2, k1]) (fun k hk => ?_) (fun k hk => ?_)) hl2, hn1, .inr hroot, hmk⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact .inr (List.mem_cons_of_mem _ List.mem_cons_self)
        · rw [List.mem_singleton.mp hk]; exact .inr List.mem_cons_self
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hk]; exact List.mem_cons_self
    · unfold WMem
      rw [List.map_cons, pointsToWords64_cons, ← word_of hcx, BitVec.sub_add_cancel, ← hr.r15, ← hr.r14, ← hr.rsp]
      xsep hm
    · show turns _ _ _ < turns _ _ _ + _
      unfold turns; rw [List.length_cons]; omega

omit [XHost] in
/-- The stack pointer after a word is taken. -/
theorem RegK.pop {x : RArgs} {t s s' : MachineData} {W : List Handle} {w : Handle} {p : BitVec 64} (h : RegK x t s (w :: W) p) (hp : p.toNat + 8 < 2 ^ 64) (h1 : s'.regs.rsp.toBitVec = p + 8#64)
    (h2 : s'.regs.rdx = s.regs.rdx) (h3 : s'.regs.rsi = s.regs.rsi) (h4 : s'.regs.rbx = s.regs.rbx) (h5 : s'.regs.rbp = s.regs.rbp) (h6 : s'.regs.r12 = s.regs.r12) (h7 : s'.regs.r13 = s.regs.r13)
    (h8 : s'.regs.r14 = s.regs.r14) (h9 : s'.regs.r15 = s.regs.r15) (h10 : s'.df = s.df) : RegK x t s' W (p + 8#64) := by
  have e8 : (p + 8#64).toNat = p.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h0 := h.low
  refine ⟨h1, ?_, by omega, by rw [h2]; exact h.rdx, by rw [h3]; exact h.rsi, h4.trans h.rbx, h5.trans h.rbp, h6.trans h.r12, h7.trans h.r13, h8.trans h.r14, h9.trans h.r15, h10.trans h.df⟩
  have := h.top
  rw [List.length_cons] at this; omega

omit [XHost] in
/-- The room with a word given back. -/
theorem free_join {lo p : BitVec 64} (h : lo.toNat ≤ p.toNat) (hp : p.toNat + 8 < 2 ^ 64) :
    memRegion lo ((p + 8#64).toNat - lo.toNat) = memRegion p 8 ∗ memRegion lo (p.toNat - lo.toNat) := by
  have e8 : (p + 8#64).toNat = p.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [free_split (p := p + 8#64) (by omega), BitVec.add_sub_cancel]

omit [XHost] in
/-- The arena's view reads the marks one by one. -/
theorem arena_congr {st : Store} {M v1 : HSet} {us : List (BitVec 32)} (h : ArenaOK2 { st with res := M } us) (he : ∀ y : Handle, v1.contains y = M.contains y) : ArenaOK2 { st with res := v1 } us := by
  refine ⟨h.len, h.unit0, h.unit1, fun y ent hy => ?_, h.fvr⟩
  have h1 := h.node y ent hy
  have e : ({ st with res := v1 } : Store).resBit y = ({ st with res := M } : Store).resBit y := he y
  rw [e]; exact h1

/-- **`pop`**: the last one that waits; the root is the end. -/
theorem r_pop {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.pop M us W p) := by
  xenter hk
  obtain ⟨hr, hst, hI, hroot, hmk⟩ := hpre
  obtain ⟨hwu, hcap⟩ := units_of hst hmk
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [hr.r15, hwu]; exact hst.wrB
  have hpt := p.isLt
  have htop := hr.top
  have htl := t.regs.rsp.toBitVec.isLt
  have hP : RdOK s.regs.rsp.toBitVec 8 := by rw [hr.rsp]; exact RdOK.of_wr (hst.wr hr.low (by omega))
  have hsp := hr.rsp
  show wpS _ _ _ _ (Satisfies (WMem x R ra t us W p))
  cases W with
  | nil =>
    have e : t.regs.rsp.toBitVec - 8#64 = p := by
      apply BitVec.eq_of_toNat_eq
      rw [List.length_nil] at htop
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hb := bit_of hmk hst.dec
    have hrh := room_dec hst hmk hst.dec
    have hrdi := hst.rdi
    try simp only [Handle] at hrh hrdi
    have hix : t.regs.rdi.toBitVec.toNat < us.length := by omega
    have hz : us.getD t.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by rw [hrdi]; exact hb.mpr hroot
    unfold WMem
    rw [e, ← hr.r15, ← hsp]
    have hT : RdOK t.regs.rsp.toBitVec 8 := RdOK.of_wr (hst.wr hst.stk.1 (Nat.le_refl _))
    have er : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec := by rw [hsp, ← e, BitVec.sub_add_cancel]
    have hsi := hr.rsi
    rw [← er] at hT ⊢
    xrun hk
    · rename_i hne
      exact absurd hsi.symm (beq_eq_false_iff_ne.mp hne)
    · xend
      obtain ⟨v1, h1, h2⟩ := hI.yes hroot (by rw [dec0]; exact hst.dec)
      refine m_ret true v1 us ?_ hr.df ⟨hr.rbx, hr.rbp, hr.r12, hr.r13, hr.r14, hr.r15⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨h1, rfl, arena_congr hmk.1 h2, hmk.2⟩ ?_
      · show s.regs.rsp.toBitVec + 16#64 = _
        rw [← er, BitVec.add_assoc]; rfl
      · refine Satisfies.mono (wmem_back (W := []) htop hr.low) ?_
        unfold WMem
        rw [e, ← hr.r15, ← hsp, ← er]
        exact hm
  | cons w W =>
    have hwd := hI.dec (k := w) (.inl List.mem_cons_self)
    have hb := bit_of hmk hwd
    have hrw := room_dec hst hmk hwd
    have hlt := hI.low w List.mem_cons_self
    have hrdi := hst.rdi
    have hrh := t.regs.rdi.toBitVec.isLt
    try simp only [Handle] at hrw hlt hrdi
    have hwn : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat]; omega
    have hix : (BitVec.ofNat 64 w).toNat < us.length := by omega
    have hne : ¬ BitVec.ofNat 64 w = s.regs.rsi.toBitVec := fun h => by
      have := congrArg BitVec.toNat h
      rw [hwn, hr.rsi, hrdi] at this; omega
    unfold WMem
    rw [List.map_cons, pointsToWords64_cons, ← hr.r15, ← hsp]
    have hp8 : p.toNat + 8 < 2 ^ 64 := by omega
    have hmem' : ∀ mm : Mem 64, mm ⊨ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec us) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ ((s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 w) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄* List.map (BitVec.ofNat 64) W)) ∗
          ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ R) → mm ⊨ WMem x R ra t us W (p + 8#64) := by
      intro mm hm
      unfold WMem
      rw [free_join hr.low hp8, ← hr.r15, ← hsp]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm |> fun hm => ?_
      xsep hm
    have hIp := hI.pop
    xrun hk
    · rename_i hz
      rw [hwn] at hz
      have hn := unmarked hb (beq_eq_false_iff_ne.mp hz)
      xcut (.node M us W (p + 8#64) w)
      · exact ⟨hr.pop hp8 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst, hwn, hIp, hn, .inr hroot, hmk⟩
      · exact hmem' _ hm
      · show turns _ _ _ < turns _ _ _ + _
        unfold turns; rw [List.length_cons]; omega
    · rename_i hz _
      rw [hwn] at hz
      have hmw := hb.mp hz
      xcut (.pop M us W (p + 8#64))
      · exact ⟨hr.pop hp8 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl rfl rfl rfl rfl rfl rfl rfl rfl, hst,
          hIp.sel (fun k hk => .inl (by rw [List.mem_singleton.mp hk]; exact hmw)) (fun k hk => by cases hk), hroot, hmk⟩
      · exact hmem' _ hm
      · show turns _ _ _ + _ < turns _ _ _ + _
        unfold turns; rw [List.length_cons]; omega

/-- **`no`**: the stack pointer of the entry is taken back. -/
theorem r_no {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (M : HSet) (us : List (BitVec 32)) (W : List Handle) (p : BitVec 64) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) (.no M us W p) := by
  xenter hk
  obtain ⟨hr, hst, hno, hmk⟩ := hpre
  have hR : RdOK s.regs.rdx.toBitVec 8 := by rw [hr.rdx]; exact RdOK.of_wr (hst.wr hst.stk.1 (Nat.le_refl _))
  refine X86WP.wpS_conseq (M' := Satisfies _) (fun m hm => Satisfies.mono (wmem_back hr.top hr.low) hm) ?_
  rw [← hr.rdx]
  xrun hk
  xend
  refine m_ret false M us ?_ hr.df ⟨hr.rbx, hr.rbp, hr.r12, hr.r13, hr.r14, hr.r15⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨hno, rfl, hmk.1, hmk.2⟩ ?_
  · show s.regs.rdx.toBitVec + 8#64 = _
    rw [hr.rdx]
  · rw [← hr.rdx]; exact hm

end ConLecheX86.Hand.F2.Prove.Kept.ResMark
