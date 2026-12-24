import ConLecheX86.F2.Prove.F11.DabsGo152Cuts

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

namespace Go152

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs (code)

variable {names : List Handle} {lvls : Handle} {holes : List Handle}

variable [XHost]

/-- **The out region** (`ib_target_abs_go__out`): the five pops put the caller's registers and the miss's two
words (the handle, the slot address) back, the three stores write the key, the generation and the result into
the slot, and the return meets the contract — the area after the put still holds kind 13's invariant
(`AfterW.put`) because the visit's result satisfies `AbsP` (`AbsP.of_run`). -/
theorem r_out {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st1 : Store) (img1 : StoreImg2)
    (vi1 : V.Img) (mws1 : List (BitVec 64)) :
    (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) (.out st1 img1 vi1 mws1) := by
  xenter hk
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hrun, hres32, hok1, hvok1, hva1,
    hgr, haf⟩ := hpre
  obtain ⟨-, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb, hmok, hmst, hslack⟩ := id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlo48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hS : WrOK t.regs.r14.toBitVec 4096 := hsa.state
  have hWs : WrOK s.regs.rsp.toBitVec 48 :=
    hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hRs : RdOK s.regs.rsp.toBitVec 48 := RdOK.of_wr hWs
  rw [← h14] at hS
  rw [missMem_at hsp]
  simp only [WalkCells, slotA]
  rw [← h14]
  have hsl : slotOf t.regs.rdi.toBitVec < 65536 := slotOf_lt t.regs.rdi.toBitVec
  have hml' : mws1.length = 2097152 := haf.1
  have hW' : WrOK x.wbase 16777216 := hW
  have hwb' : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  have hJ16 : (16 * slotOf t.regs.rdi.toBitVec + 13631488) % 16 = 0 := by omega
  have hJ2 : 16 * slotOf t.regs.rdi.toBitVec + 13631488 + 16 ≤ 16777216 := by omega
  generalize hJ : 16 * slotOf t.regs.rdi.toBitVec + 13631488 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < mws1.length := by omega
  have hj : J / 16 = kslot absKind (slotOf t.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, absKind]; omega
  rw [tslot_split x.wbase mws1 hJ16 hJl]
  have hAw : WrOK (x.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by omega)]; omega)
  have hAr : RdOK (x.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  xend
  have hm2 : m ⊨ MissMem x R ra t img1 vi1 (wPut mws1 (J / 16) t.regs.rdi.toBitVec x.gen
      (BitVec.setWidth 32 s.regs.rax.toBitVec)) := by
    rw [missMem_at hsp]
    simp only [WalkCells, slotA]
    rw [← h14, hJ, ← tslot_join x.wbase mws1 hJ16 hJl, hA]
    xsep hm
  have hp : AbsP x.names x.lvls x.holes st1 t.regs.rdi.toBitVec
      (BitVec.setWidth 32 s.regs.rax.toBitVec) := by
    have hkey : t.regs.rdi.toBitVec = BitVec.ofNat 64 t.regs.rdi.toBitVec.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt t.regs.rdi.toBitVec.isLt]
    have hr : BitVec.setWidth 32 s.regs.rax.toBitVec =
        BitVec.ofNat 32 s.regs.rax.toBitVec.toNat := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [hkey, hr]
    exact AbsP.of_run hok.wf hhl hrun (Ext.refl st1) hok1.wf hn32 hres32
  refine go_ret st1 img1 vi1 _ ?_ ?_ ?_ ?_ ?_ hok1 hvok1 hva1 hgr
    (hj ▸ AfterW.put haf hsl hp) ?_ (missMem_ret hlo48 hm2)
  · xnormt; rw [hsp]; bv_omega
  · xn hdf
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · xnormt; try rfl
    · xnormt; try rfl
    · xnormt; try rfl
    · xn h13
    · xn h14
    · xn h15
  · refine ⟨?_, ?_, ?_, ?_⟩
    · xn hkept.1
    · xn hkept.2.1
    · xn hkept.2.2.1
    · xn hkept.2.2.2
  · xn hrun
  · xnormt; omega

/-! ## The entry region: its helpers -/

private theorem tagOf_lt (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) < 256 := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

/-- The tag byte, zero-extended by `movzbl` and then written to a 32-bit register, is the whole of `rax`. -/
private theorem widen_tag {c : Nat} (hc : c < 256) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 c)) = BitVec.ofNat 64 c := by
  first
  | (apply BitVec.eq_of_toNat_eq
     simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc])
  | (apply BitVec.eq_of_toNat_eq
     simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
     omega)

private theorem tag_eq_of {X : BitVec 32} {c d : Nat} (hX : X = BitVec.ofNat 32 c) (hc : c < 256)
    (hd : d < 256) (h : X = BitVec.ofNat 32 d) : c = d := by
  rw [hX] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem tag_ne_of {X : BitVec 32} {c d : Nat} (hX : X = BitVec.ofNat 32 c) (hc : c < 256)
    (hd : d < 256) (h : (X == BitVec.ofNat 32 d) = false) : c ≠ d := by
  intro e; subst e; rw [hX] at h; simp at h

/-- A compound shape from its tag. -/
private theorem comp_of_tag' {v : NodeE} (h : ConLecheX86.Prove.Store.tagOf (.e v) = 5 ∨
    ConLecheX86.Prove.Store.tagOf (.e v) = 6 ∨ ConLecheX86.Prove.Store.tagOf (.e v) = 7 ∨
    ConLecheX86.Prove.Store.tagOf (.e v) = 8 ∨ ConLecheX86.Prove.Store.tagOf (.e v) = 11) :
    IsComp v := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp]

private theorem const_of_tag {v : NodeE} (h : ConLecheX86.Prove.Store.tagOf (.e v) = 4) :
    ∃ nm us, v = .const nm us := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

private theorem zext32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 r) = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

private theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The node behind a view, as the cut's `.get!` reads it. -/
private theorem view_get {st : Store} {v : NodeE} {s t : MachineData}
    (hv : st.viewE? s.regs.rdi.toBitVec.toNat = some v) (hrdi : s.regs.rdi = t.regs.rdi) :
    (st.viewE? t.regs.rdi.toBitVec.toNat).get! = v := by
  rw [← hrdi, hv]; rfl

/-- The tag byte of unit `h` as a 32-bit value (`movzbl 0(%r15,%rdi,4), %eax`). -/
theorem g3_tag32 {us : List (BitVec 32)} {h c : Nat} (ht : (us.getD h 0).toNat % 256 = c) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 c := by
  have hc : c < 256 := by rw [← ht]; exact Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem g3_setWidth8_eq (w : BitVec 32) : BitVec.setWidth 8 w = BitVec.ofNat 8 (w.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

/-- An expression node takes at least three units. -/
theorem g3_units_ge (v : NodeE) : 3 ≤ (Node.e v).units := by
  have := words_e_ge v
  unfold Node.units; split <;> omega

/-- A unit read by `movl c(%r15,%rdi,4)`, zero-extended into the 64-bit register. -/
theorem g3_unit64 {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a)
    (ha : a < 2 ^ 32) : BitVec.setWidth 64 (us.getD j 0#32) = BitVec.ofNat 64 a := by
  rw [show (0#32 : BitVec 32) = 0 from rfl, hf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The two units of a packed word. -/
theorem g3_u64At_pack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD j 0 = BitVec.ofNat 32 a ∧ us.getD (j + 1) 0 = BitVec.ofNat 32 b := by
  have hn := congrArg BitVec.toNat h
  rw [ConLecheX86.Prove.Store.pack_toNat ha hb] at hn
  unfold u64At at hn
  rw [BitVec.toNat_append_eq_mul_add] at hn
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  constructor
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega

/-- A constant node takes at least four units (its name and levels at units `h+2`, `h+3`). -/
theorem g3_const_units (nm us : Handle) : 4 ≤ (Node.e (.const nm us)).units := by
  have := words_e_ge (.const nm us)
  have hs : (Node.e (.const nm us)).small = false := rfl
  simp only [Node.units, hs, Bool.false_eq_true, ite_false]
  omega

/-- At a give-up of the stack guard: the walk's exhausted end. -/
theorem go_exh152 {V : Tables2} {dm : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64}
    {t s : MachineData} {m : DataMem} (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s) (hm : m ⊨ anyHeap ∗ R) :
    (goC V dm).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- At a give-up: any heap, the caller's frame `R` kept. -/
private theorem any_of152 {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) :
    m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- The entry's facts carry over to a state with the same `rsp`, `rdi`, saved registers, DF and kept
fields. -/
theorem keeps_of {V : Tables2} {dm n : Nat} {x : GoArgs V} {t s s' : MachineData}
    (h : Keeps V dm n x t s) (hsp : s'.regs.rsp = s.regs.rsp) (hdi : s'.regs.rdi = s.regs.rdi)
    (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12)
    (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = s.df) (hk1 : X86WP.Mech.keptC 0 = 0) (hk2 : X86WP.Mech.keptC 1 = 0)
    (hk3 : X86WP.Mech.keptC 2 = 0) (hk4 : X86WP.Mech.keptC 3 = 0) : Keeps V dm n x t s' := by
  obtain ⟨a1, a2, ⟨b1, b2, b3, b4, b5, b6⟩, a4, ⟨k1, k2, k3, k4⟩, a6, a7, a8, a9, a10⟩ := h
  refine ⟨hsp.trans a1, hdi.trans a2, ⟨hbx.trans b1, hbp.trans b2, h12.trans b3, h13.trans b4,
    h14.trans b5, h15.trans b6⟩, hdf.trans a4,
    ⟨hk1.trans k1, hk2.trans k2, hk3.trans k3, hk4.trans k4⟩, ?_, a7, a8, ?_, a10⟩
  · rw [hsp]; exact a6
  · rw [hsp]; exact a9

/-- **The entry region** (`ib_target_abs_go`): the stack guard, the tag byte and the six tag tests, the leaf and constant returns, the names loop and the memo probe. -/
theorem r_entry152 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hE := hpre
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hn⟩ := hpre
  obtain ⟨h13, hio, hvok, h32, hdec, hmsn, hk32, hl32, hhl, hhd, hml, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrc, hrm, hrh, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  rw [← hrdi] at h32 hdec hn
  have har := hio.arena
  have hwf := hio.wf
  have hwf2 := hio.wf2
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hspan := viewE_span hwf2 har hv
  have hw3 := g3_units_ge v
  have htag := viewE_tag har hv
  have hsa0 := hsa
  rw [← h14, ← h15] at hsa
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hRS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hsa.1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hRB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.img.us.length := hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hr13 : s.regs.r13.toBitVec = x.ctx := by rw [h13']; exact h13
  have hX := g3_tag32 htag
  have hcl : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].length = 5 :=
    rfl
  simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
  rw [← h14, ← h15, ← hr13]
  rw [← hr13] at hrc
  xrun hk
  ·
    xend
    exact go_exh152 (dm := dm) h14 h15 hdf hkept (any_of152 (by xent) hm)
  ·
    rename_i hT
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) hT
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, v, hrdi ▸ hv,
        comp_of_tag' (by omega), ?_⟩
      · xnormt
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
        exact this
      · xnormt
        rw [view_get hv hrdi]
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        simp only [BitVec.toNat_setWidth]
        omega
      · xnormt
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        rw [g3_setWidth8_eq, htag]
        exact widen_tag (tagOf_lt v)
    · rw [cuts_mem_memo]
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      xnormt
      rw [← h14, ← h15, ← hr13]
      exact hm
    · show (3 : Nat) < 2 * x.p.k + 8
      omega
  ·
    rename_i hT
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) hT
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, v, hrdi ▸ hv,
        comp_of_tag' (by omega), ?_⟩
      · xnormt
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
        exact this
      · xnormt
        rw [view_get hv hrdi]
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        simp only [BitVec.toNat_setWidth]
        omega
      · xnormt
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        rw [g3_setWidth8_eq, htag]
        exact widen_tag (tagOf_lt v)
    · rw [cuts_mem_memo]
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      xnormt
      rw [← h14, ← h15, ← hr13]
      exact hm
    · show (3 : Nat) < 2 * x.p.k + 8
      omega
  ·
    rename_i hT
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) hT
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, v, hrdi ▸ hv,
        comp_of_tag' (by omega), ?_⟩
      · xnormt
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
        exact this
      · xnormt
        rw [view_get hv hrdi]
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        simp only [BitVec.toNat_setWidth]
        omega
      · xnormt
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        rw [g3_setWidth8_eq, htag]
        exact widen_tag (tagOf_lt v)
    · rw [cuts_mem_memo]
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      xnormt
      rw [← h14, ← h15, ← hr13]
      exact hm
    · show (3 : Nat) < 2 * x.p.k + 8
      omega
  ·
    rename_i hT
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) hT
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, v, hrdi ▸ hv,
        comp_of_tag' (by omega), ?_⟩
      · xnormt
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
        exact this
      · xnormt
        rw [view_get hv hrdi]
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        simp only [BitVec.toNat_setWidth]
        omega
      · xnormt
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        rw [g3_setWidth8_eq, htag]
        exact widen_tag (tagOf_lt v)
    · rw [cuts_mem_memo]
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      xnormt
      rw [← h14, ← h15, ← hr13]
      exact hm
    · show (3 : Nat) < 2 * x.p.k + 8
      omega
  ·
    rename_i hT
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) hT
    xcutm Cut.memo
    · rw [cuts_pre_memo]
      refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, v, hrdi ▸ hv,
        comp_of_tag' (by omega), ?_⟩
      · xnormt
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
        exact this
      · xnormt
        rw [view_get hv hrdi]
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        simp only [BitVec.toNat_setWidth]
        omega
      · xnormt
        try rw [show (0#32 : BitVec 32) = 0 from rfl]
        rw [g3_setWidth8_eq, htag]
        exact widen_tag (tagOf_lt v)
    · rw [cuts_mem_memo]
      simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      xnormt
      rw [← h14, ← h15, ← hr13]
      exact hm
    · show (3 : Nat) < 2 * x.p.k + 8
      omega
  ·
    rename_i hg h5 h4 h6 h7 h8 h11
    have n5 := tag_ne_of hX (tagOf_lt v) (by decide) h5
    have n4 := tag_ne_of hX (tagOf_lt v) (by decide) h4
    have n6 := tag_ne_of hX (tagOf_lt v) (by decide) h6
    have n7 := tag_ne_of hX (tagOf_lt v) (by decide) h7
    have n8 := tag_ne_of hX (tagOf_lt v) (by decide) h8
    have n11 := tag_ne_of hX (tagOf_lt v) (by decide) h11
    have hrun := taw_leaf (names := x.names) (lvls := x.lvls) (holes := x.holes) hv n4 n5 n6 n7 n8 n11
    xend
    refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
      ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
    · xnormt; rw [hsp]
    · xn hdf
    · exact ⟨hbx, hbp, h12, h13', h14, h15⟩
    · exact hkept
    · xnormt
      rw [zext32 h32, ← hrdi]
      exact hrun
    · xnormt; rw [zext32 h32]; exact h32
    · simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13]
      rw [hsp] at hm
      exact hm
  ·
    rename_i hg h5 h4
    have hc := tag_eq_of hX (tagOf_lt v) (by decide) h4
    obtain ⟨nm, us, rfl⟩ := const_of_tag hc
    have hf : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = pack nm us := viewE_fields har hv
    obtain ⟨hnl, hul⟩ := const_kids_lt hwf hv
    have hnl' : @LT.lt Nat instLTNat nm s.regs.rdi.toBitVec.toNat := hnl
    have hul' : @LT.lt Nat instLTNat us s.regs.rdi.toBitVec.toNat := hul
    have hnm32 : @LT.lt Nat instLTNat nm (2 ^ 32) := by omega
    have hus32 : @LT.lt Nat instLTNat us (2 ^ 32) := by omega
    obtain ⟨hf2, hf3⟩ := g3_u64At_pack hf hnm32 hus32
    have hf3' : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0 = BitVec.ofNat 32 us := hf3
    have hU := g3_unit64 hf3' hus32
    have hL2 : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].getD 2 0#64 =
      BitVec.ofNat 64 x.lvls := rfl
    have hu6 := g3_const_units nm us
    have hix2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
    have hix3 : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by omega
    xrun hk
    ·
      rename_i hus _
      rw [hU, hL2] at hus
      have hl32' : @LT.lt Nat instLTNat x.lvls (2 ^ 32) := hl32
      have hul : us = x.lvls := ofNat64_inj (by omega) (by omega) hus
      subst hul
      xcutm (Cut.name 0)
      · rw [cuts_pre_name]
        refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_,
          ⟨nm, hrdi ▸ hv, ?_, hnm32, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, ?_, ?_,
          Nat.zero_le _⟩
        · xnormt
          have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
          exact this
        · xnormt
          exact g3_unit64 hf2 hnm32
        · xnormt
          rfl
        · first | rfl | (xnormt; rfl)
      · rw [cuts_mem_name]
        simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
        xnormt
        rw [← h14, ← h15, ← hr13]
        exact hm
      · show (2 : Nat) * (x.p.k - 0) + 4 < 2 * x.p.k + 8
        omega
    ·
      rename_i hus
      rw [hU, hL2] at hus
      have hne : us ≠ x.lvls := fun e => by subst e; simp at hus
      have hrun : taw x.names x.lvls x.holes s.regs.rdi.toBitVec.toNat x.st = some (s.regs.rdi.toBitVec.toNat, x.st) := by
        rw [taw_const hv, constVal_ne hne]
      xend
      refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
        ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
      · xnormt; rw [hsp]
      · xn hdf
      · exact ⟨hbx, hbp, h12, h13', h14, h15⟩
      · exact hkept
      · xnormt
        rw [zext32 h32, ← hrdi]
        exact hrun
      · xnormt; rw [zext32 h32]; exact h32
      · simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
        rw [← h14, ← h15, ← hr13]
        rw [hsp] at hm
        exact hm

/-! ## The names loop: its helpers -/

/-- The MS entry `j` (word `5 j` of the member array) as one read-only cell at `q = ms + 40 j`. -/
private theorem ms_cell (a q : BitVec 64) (ws : List (BitVec 64)) (j : Nat)
    (hq : q = a + BitVec.ofNat 64 (40 * j)) (hi : 5 * j < ws.length) :
    (a ↦₆₄ᵣ* ws) = (a ↦₆₄ᵣ* ws.take (5 * j)) ∗ (q ↦₆₄ᵣ ws.getD (5 * j) 0#64) ∗
      ((q + 8#64) ↦₆₄ᵣ* ws.drop (5 * j + 1)) := by
  have e : a + BitVec.ofNat 64 (5 * j) * 8#64 = q := by
    rw [hq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [ConLecheX86.WordArrays.wordsRO_split a ws (5 * j) hi, e]

private theorem names_length (p : Ind.BlockShape) : p.memberNames.length = p.k := by
  simp [Ind.BlockShape.memberNames, Ind.BlockShape.k]

private theorem holes_getD (hv : List (BitVec 32)) {j : Nat} (hj : j < hv.length) :
    (IbList.hs hv).getD j 0 = (hv.getD j 0#32).toNat := by
  simp only [IbList.hs, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

private theorem holes_length (hv : List (BitVec 32)) : (IbList.hs hv).length = hv.length := by
  simp [IbList.hs]

/-- **The names-loop region** (`ib_target_abs_go__name`): member `j`'s name against the constant's, on to `j + 1`, or the hole's handle, or the
constant kept. -/
theorem r_name152 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) (.name j) := by
  xenter hk
  obtain ⟨hE, hlim, ⟨nm, hv, hrdx, hnm32N, hne⟩, hrcx, hr8, hjk⟩ := hpre
  have hnm32 : @LT.lt Nat instLTNat nm (2 ^ 32) := by
    first | exact hnm32N | simp only [Handle] at hnm32N ⊢; omega
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hn⟩ := id hE
  obtain ⟨h13, hio, hvok, h32, hdec, hmsn, hk32, hl32, hhl, hhd, hml, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrc, hrm, hrh, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  rw [← hrdi] at h32 hdec hn hv
  have hr13 : s.regs.r13.toBitVec = x.ctx := by rw [h13']; exact h13
  have hcl : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].length = 5 :=
    rfl
  have hmsl : x.msw.length = 5 * x.p.k := hmsn.1
  have hj32 : j < 2 ^ 32 := by omega
  simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
  rw [← h14, ← h15, ← hr13]
  rw [← hr13] at hrc
  have hrun := taw_const (names := x.names) (lvls := x.lvls) (holes := x.holes) hv
  have hL1 : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].getD 1 0#64 =
    BitVec.ofNat 64 x.p.k := rfl
  xstep 3
  rotate_right 1
  ·
    rename_i hk8
    rw [hL1, hr8] at hk8
    have hjk' : j < x.p.k := by
      have : j ≠ x.p.k := fun e => by rw [e] at hk8; simp at hk8
      omega
    have hr8n : s.regs.r8.toBitVec.toNat = j := by rw [hr8, BitVec.toNat_ofNat]; omega
    have hrdx32 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat = nm := by
      rw [hrdx, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hname : (BitVec.setWidth 32 (x.msw.getD (5 * j) 0#64)).toNat = x.names.getD j 0 := hmsn.2 j hjk'
    rw [ms_cell x.ms s.regs.rcx.toBitVec x.msw j hrcx (by omega)]
    have hrdc : RdOK s.regs.rcx.toBitVec 8 := by rw [hrcx]; exact hrm.sub (40 * j) 8 (by omega)
    have hL3 : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].getD 3 0#64 =
      x.hl := rfl
    have hL4 : [x.ms, BitVec.ofNat 64 x.p.k, BitVec.ofNat 64 x.lvls, x.hl, BitVec.ofNat 64 x.hv.length].getD 4 0#64 =
      BitVec.ofNat 64 x.hv.length := rfl
    xrun hk
    ·
      rename_i hT
      have hnj : x.names.getD j 0 ≠ nm := by
        intro e; apply beq_eq_false_iff_ne.1 hT
        apply BitVec.eq_of_toNat_eq; rw [hrdx32, hname, e]
      xcutm (Cut.name (j + 1))
      · rw [cuts_pre_name]
        refine ⟨keeps_of hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_,
          ⟨nm, hrdi ▸ hv, ?_, hnm32N, ?_⟩, ?_, ?_, by omega⟩
        · xnormt; exact hlim
        · xnormt; exact hrdx
        · intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
          · exact hne i h
          · subst h; exact hnj
        · xnormt; rw [hrcx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
        · xnormt; rw [hr8, BitVec.ofNat_add_ofNat]
      · rw [cuts_mem_name]
        simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
        xnormt
        rw [← h14, ← h15, ← hr13, ms_cell x.ms s.regs.rcx.toBitVec x.msw j hrcx (by omega)]
        exact hm
      · show (2 : Nat) * (x.p.k - (j + 1)) + 4 < 2 * (x.p.k - j) + 4
        omega
    ·
      rename_i heq hlt
      rw [hL4] at hlt
      have hjh : j < x.hv.length := by
        simp only [BitVec.ult, decide_eq_true_eq, hr8n, BitVec.toNat_ofNat] at hlt; omega
      have hnj : x.names.getD j 0 = nm := by rw [← hname, ← hrdx32, heq]
      rw [hL3, words32RO_splitB x.hl s.regs.r8.toBitVec x.hv (by rw [hr8n]; exact hjh)]
      have hrdh : RdOK (x.hl + s.regs.r8.toBitVec * 4#64) 4 := by
        have e : s.regs.r8.toBitVec * 4#64 = BitVec.ofNat 64 (4 * j) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, hr8n]; simp only [BitVec.toNat_ofNat]; omega
        rw [e]; exact hrh.sub (4 * j) 4 (by omega)
      xrun hk
      xend
      have hval := constVal_found (names := x.names) (lvls := x.lvls) (holes := x.holes)
        (e := s.regs.rdi.toBitVec.toNat) (by rw [names_length]; exact hjk') hnj
        (fun i hi => hne i hi) (by rw [holes_length]; exact hjh)
      refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
        ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
      · xnormt; rw [hsp]
      · xn hdf
      · exact ⟨hbx, hbp, h12, h13', h14, h15⟩
      · exact hkept
      · xnormt
        rw [← hrdi, hrun, hval, holes_getD x.hv hjh, hr8n, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by have := (x.hv.getD j 0#32).isLt; omega)]
      · xnormt; rw [hr8n, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.hv.getD j 0#32).isLt; omega)]
        exact (x.hv.getD j 0#32).isLt
      · simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
        rw [← h14, ← h15, ← hr13, ms_cell x.ms s.regs.rcx.toBitVec x.msw j hrcx (by omega),
          words32RO_splitB x.hl s.regs.r8.toBitVec x.hv (by rw [hr8n]; exact hjh)]
        rw [hsp] at hm
        exact hm
    ·
      rename_i heq hge
      rw [hL4] at hge
      have hjh : x.hv.length ≤ j := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hr8n, BitVec.toNat_ofNat] at hge; omega
      have hnj : x.names.getD j 0 = nm := by rw [← hname, ← hrdx32, heq]
      have hval := constVal_found_out (names := x.names) (lvls := x.lvls) (holes := x.holes)
        (e := s.regs.rdi.toBitVec.toNat) (by rw [names_length]; exact hjk') hnj
        (fun i hi => hne i hi) (by rw [holes_length]; exact hjh)
      xend
      refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
        ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
      · xnormt; rw [hsp]
      · xn hdf
      · exact ⟨hbx, hbp, h12, h13', h14, h15⟩
      · exact hkept
      · xnormt
        rw [zext32 h32, ← hrdi, hrun, hval]
      · xnormt; rw [zext32 h32]; exact h32
      · simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
        rw [← h14, ← h15, ← hr13, ms_cell x.ms s.regs.rcx.toBitVec x.msw j hrcx (by omega)]
        rw [hsp] at hm
        exact hm
  xrun hk
  ·
    rename_i hk8
    rw [hL1, hr8] at hk8
    have hjk' : j = x.p.k := ofNat64_inj (by omega) (by omega) hk8
    have hval := constVal_none (names := x.names) (lvls := x.lvls) (holes := x.holes)
      (e := s.regs.rdi.toBitVec.toNat) (n := nm) (fun i hi => hne i (by rw [names_length] at hi; omega))
    xend
    refine go_ret x.st x.img x.vi x.ws ?_ ?_ ?_ ?_ ?_ hio hvok hva (Grow2.refl _)
      ⟨hml, hmok, hmst, fun kk _ _ => LiveFrom.refl kk x.gen x.ws⟩ ?_ ?_
    · xnormt; rw [hsp]
    · xn hdf
    · exact ⟨hbx, hbp, h12, h13', h14, h15⟩
    · exact hkept
    · xnormt
      rw [zext32 h32, ← hrdi, hrun, hval]
    · xnormt; rw [zext32 h32]; exact h32
    · simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13]
      rw [hsp] at hm
      exact hm

end Go152

end ConLecheX86.F2.Prove.F11.TargetAbs
