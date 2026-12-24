import ConLecheX86.Hand.Prove.F7.DomMatch.Go

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

variable [XHost]

/-- A give-up at `cl_exhausted` with `r14`, `r15`, DF and the kept fields as at the call. -/
theorem out_exh {n : Nat} {x : GoA} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (goBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

omit [XHost] in
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- **A return of `dom_match_go`** at the entry's frame: the answer is the call's. -/
theorem go_ret {n : Nat} {x : GoA} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (h10 : st.regs.r10 = t.regs.r10) (h11 : st.regs.r11 = t.regs.r11)
    (hres : st.regs.rax.toBitVec.toNat = (goModel x t).toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R)) :
    (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres, h10, h11⟩
  simp only [goBelow, goC, MachineData.noMem]
  rw [memRegion_zero]
  simp only [GoCells] at hm ⊢
  xsep hm

omit [XHost] in
theorem tag_is {X : BitVec 32} {c c' : Nat} (hX : X.toNat = c') (h : X = BitVec.ofNat 32 c)
    (hc : c < 2 ^ 32 := by decide) : c' = c := by
  rw [h, BitVec.toNat_ofNat] at hX; omega

omit [XHost] in
theorem tag_ne {X : BitVec 32} {c c' : Nat} (hX : X.toNat = c') (h : (X == BitVec.ofNat 32 c) = false)
    (hc : c < 2 ^ 32 := by decide) : c' ≠ c := by
  intro he; subst he
  have : X = BitVec.ofNat 32 c' := BitVec.eq_of_toNat_eq (by rw [hX, BitVec.toNat_ofNat]; omega)
  rw [this] at h; simp at h

/-! ## A node by its tag -/

omit [XHost] in
theorem node_bvar {v : NodeE} (h : tagOf (.e v) = 1) : ∃ i, v = .bvar i := by
  cases v <;> simp only [tagOf] at h <;> first | exact ⟨_, rfl⟩ | omega

omit [XHost] in
theorem node_app {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp only [tagOf] at h <;> first | exact ⟨_, _, rfl⟩ | omega

omit [XHost] in
theorem node_lam {v : NodeE} (h : tagOf (.e v) = 6) : ∃ ty b, v = .lam ty b := by
  cases v <;> simp only [tagOf] at h <;> first | exact ⟨_, _, rfl⟩ | omega

omit [XHost] in
theorem node_pi {v : NodeE} (h : tagOf (.e v) = 7) : ∃ ty b, v = .forallE ty b := by
  cases v <;> simp only [tagOf] at h <;> first | exact ⟨_, _, rfl⟩ | omega

omit [XHost] in
theorem node_let {v : NodeE} (h : tagOf (.e v) = 8) : ∃ ty w b, v = .letE ty w b := by
  cases v <;> simp only [tagOf] at h <;> first | exact ⟨_, _, _, rfl⟩ | omega

omit [XHost] in
theorem node_proj {v : NodeE} (h : tagOf (.e v) = 11) : ∃ sn i e, v = .proj sn i e := by
  cases v <;> simp only [tagOf] at h <;> first | exact ⟨_, _, _, rfl⟩ | omega

omit [XHost] in
/-- The two tag bytes compared equal: the two nodes have one tag. -/
theorem tags_eq {us : List (BitVec 32)} {j j' : Nat} {v v' : NodeE}
    (ht : ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = tagOf (.e v))
    (ht' : ConLecheX86.Prove.Store.fld (hdrAt us j') 0 8 = tagOf (.e v'))
    (h : BitVec.setWidth 8 (us.getD j' 0#32) = BitVec.setWidth 8 (us.getD j 0#32)) : tagOf (.e v') = tagOf (.e v) := by
  rw [← ht, ← ht']; exact (tag8_eq us j j').1 h

omit [XHost] in
/-- The two tag bytes compared unequal. -/
theorem tags_ne {us : List (BitVec 32)} {j j' : Nat} {v v' : NodeE}
    (ht : ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = tagOf (.e v))
    (ht' : ConLecheX86.Prove.Store.fld (hdrAt us j') 0 8 = tagOf (.e v'))
    (h : (BitVec.setWidth 8 (us.getD j' 0#32) == BitVec.setWidth 8 (us.getD j 0#32)) = false) :
    tagOf (.e v) ≠ tagOf (.e v') := by
  intro he; rw [← ht, ← ht'] at he
  have := (tag8_eq us j j').2 he.symm
  rw [this] at h; simp at h

/-- `At` at a tail jump to a child pair: the same frame and pins, the new arguments decode, the cursor below the
saturation, the handle below the bound, the same answer. -/
theorem At.tail {n : Nat} {x : GoA} {t s s' : MachineData} (hAt : At n x t s)
    (h10 : s'.regs.r10 = s.regs.r10) (h11 : s'.regs.r11 = s.regs.r11)
    (hrsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df)
    (hde : (x.st.decodeE s'.regs.rdi.toBitVec.toNat).isSome) (hdt : (x.st.decodeE s'.regs.rsi.toBitVec.toNat).isSome)
    (hd : s'.regs.rdx.toBitVec.toNat < satLbr) (hn : s'.regs.rdi.toBitVec.toNat < n)
    (hm : goModel x s = goModel x s') : At n x t s' := by
  obtain ⟨hsp, ⟨s_bx, s_bp, s12, s13, s14, s15⟩, hdf0, -, hal, hok, hlim, ⟨hbx0, hbp0, htop, -, -, -, hcs⟩, -, hrB,
    hrS, hrA, hsa, hstk, hmod, hp10, hp11⟩ := hAt
  refine ⟨by rw [hrsp]; exact hsp, ⟨hbx.trans s_bx, hbp.trans s_bp, h12.trans s12, h13.trans s13, h14.trans s14,
    h15.trans s15⟩, by rw [hdf]; exact hdf0, Kept.intro, by rw [hrsp]; exact hal, hok, hlim,
    ⟨by rw [h10]; exact hbx0, by rw [h11]; exact hbp0, htop, hde, hdt, hd, hcs⟩, hn, by rw [h15]; exact hrB,
    by rw [h14]; exact hrS, hrA, by rw [hrsp]; exact hsa, by rw [hrsp]; exact hstk, hmod.trans hm, h10.trans hp10, h11.trans hp11⟩

/-- **A return of `dom_match_go`** from an arm, at the entry's frame: the answer is the call's. -/
theorem arm_ret {n : Nat} {x : GoA} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st)
    (h10 : st.regs.r10 = t.regs.r10) (h11 : st.regs.r11 = t.regs.r11)
    (hres : st.regs.rax.toBitVec.toNat = (goModel x t).toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R)) :
    (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, Kept.intro, hres, h10, h11⟩
  simp only [goBelow, goC, MachineData.noMem]
  rw [memRegion_zero]
  simp only [GoCells] at hm ⊢
  xsep hm

/-- The memory at a cut, from the cells the region holds (the frame unchanged). -/
theorem arm_mem {n : Nat} {x : GoA} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) :
    m ⊨ AtMem n x R ra t s := by
  simp only [AtMem, goBelow, goC, GoCells, MachineData.noMem]
  rw [memRegion_zero, ← h14, ← h15]
  xsep hm

/-- The memory at a return, from the cells the region holds. -/
theorem arm_mem_ret {x : GoA} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x t ∗ R) := by
  simp only [GoCells]
  rw [hsp, h14, h15] at hm
  xsep hm

omit [XHost] in
/-- The memory of an exit under a name of its own: with the assertion a variable, stepping enters the block at the exit's
label and stops at its first load, so the facts a later load needs can be put into the context before it is met. -/
theorem exit_named {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {P : SepProp}
    (h : ∀ Q : SepProp, Q = P → ExitS E a s Q.Satisfies) : ExitS E a s P.Satisfies := h P rfl

/-- `exit_named` at the end of a block, for the block it falls into. -/
theorem fall_named {b : Program} {K : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (h : ∀ Q : SepProp, Q = P → wpS b K E s Q.Satisfies) : wpS b K E s P.Satisfies := h P rfl

omit [XHost] in
/-- `xorl %eax, %eax; cmpl %esi, %edi; sete %al` on two handles loaded as 32-bit units: the answer bit of `e == t`. -/
theorem sete_eq_u (X Y : BitVec 32) :
    ((0#64).replaceLow (BitVec.ofNat 8 (X == Y).toNat)).toNat =
      ((BitVec.setWidth 64 X).toNat == (BitVec.setWidth 64 Y).toNat).toNat := by
  have hX : (BitVec.setWidth 64 X).toNat < 2 ^ 32 := by rw [BitVec.toNat_setWidth]; have := X.isLt; omega
  have hY : (BitVec.setWidth 64 Y).toNat < 2 ^ 32 := by rw [BitVec.toNat_setWidth]; have := Y.isLt; omega
  have e := sete_eq hX hY
  have eX : BitVec.setWidth 32 (BitVec.setWidth 64 X) = X :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; have := X.isLt; omega)
  have eY : BitVec.setWidth 32 (BitVec.setWidth 64 Y) = Y :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; have := Y.isLt; omega)
  rw [eX, eY] at e
  exact e

/-- The facts of a binder pair at the cut `bin`/`bin_b`: the type and the body children of both nodes (the same
places for `lam` and `forallE`), below the nodes, decodable, read from units 1 and 2. -/
theorem bin_kids {x : GoA} {h h' ty b ty' b' : Nat} (hok : StoreImgOK2 x.st x.img)
    (hde : (x.st.decodeE h).isSome) (hdt : (x.st.decodeE h').isSome)
    (hor : (x.st.viewE? h = some (.lam ty b) ∧ x.st.viewE? h' = some (.lam ty' b')) ∨
      (x.st.viewE? h = some (.forallE ty b) ∧ x.st.viewE? h' = some (.forallE ty' b'))) :
    @LT.lt Nat instLTNat ty h ∧ @LT.lt Nat instLTNat b h ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE b).isSome ∧
      (x.st.decodeE ty').isSome ∧ (x.st.decodeE b').isSome ∧
      x.img.us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ x.img.us.getD (h + 2) 0 = BitVec.ofNat 32 b ∧
      x.img.us.getD (h' + 1) 0 = BitVec.ofNat 32 ty' ∧ x.img.us.getD (h' + 2) 0 = BitVec.ofNat 32 b' ∧
      h + 3 ≤ x.img.us.length ∧ h' + 3 ≤ x.img.us.length := by
  rcases hor with ⟨hv, hvt⟩ | ⟨hv, hvt⟩
  all_goals
    obtain ⟨-, hfl, -, hu, -⟩ := live_facts2 hok hv
    obtain ⟨-, hflt, -, hut, -⟩ := live_facts2 hok hvt
    simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at hu hut
    obtain ⟨h1, h2, hd1, hd2⟩ := kids_of_decodeE hde hv
    obtain ⟨-, -, hd1', hd2'⟩ := kids_of_decodeE hdt hvt
    exact ⟨h1, h2, hd1, hd2, hd1', hd2', hfl.1, hfl.2, hflt.1, hflt.2, hu, hut⟩

omit [XHost] in
/-- A projection's index fits 64 bits (the machine's field limit, `Node.fits`). -/
theorem proj_fits {x : GoA} {h sn i e : Nat} (hok : StoreImgOK2 x.st x.img)
    (hv : x.st.viewE? h = some (.proj sn i e)) : i < 2 ^ 64 := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have := hok.wf2.fits h ent hent
  rw [hev] at this
  simpa [Node.fits] using this

omit [XHost] in
/-- The cursor's address `top - 4 (j + 1)` (`movl -4(%r10,%rcx,4)` with `rcx = -j`) is entry `n - 1 - j` of the
range at `top - 4 n`. -/
theorem off_neg (top J : BitVec 64) {n j : Nat} (hJ : J.toNat = j) (hj : j < n) (ht : 4 * n ≤ top.toNat) :
    (top + -J * 4#64 - 4#64 - (top - BitVec.ofNat 64 (4 * n))).toNat / 4 = n - 1 - j := by
  have hn := top.isLt
  have hA : (J * 4#64).toNat = 4 * j := by
    rw [BitVec.toNat_mul, hJ, BitVec.toNat_ofNat]; omega
  have e : top + -J * 4#64 - 4#64 - (top - BitVec.ofNat 64 (4 * n)) = BitVec.ofNat 64 (4 * (n - 1 - j)) := by
    rw [BitVec.neg_mul]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg, hA, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
/-- A bound variable fits the 16-bit range field. -/
theorem bvar_fits {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h j : Nat}
    (hv : st.viewE? h = some (.bvar j)) : j < 2 ^ 16 := by
  have hn := ConLecheX86.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have := hok.wf.fits h ent hent
  rw [hev] at this
  simpa [Node.fits] using this

omit [XHost] in
/-- The range entry `P` as the model's argument. -/
theorem args_getElem {x : GoA} {P : Nat} (hP : P < x.cs.length) (hP' : P < x.args.size) :
    x.args[P]'hP' = (x.cs.getD P 0#32).toNat := by
  simp only [GoA.args, List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hP, Option.getD_some]

omit [XHost] in
theorem args_size (x : GoA) : x.args.size = x.cs.length := by
  simp only [GoA.args, List.size_toArray, List.length_map]

omit [XHost] in
/-- `cmpl %esi, %eax; movl $0, %eax; sete %al` with a 32-bit entry in `eax`. -/
theorem sete_eq32 {a : BitVec 32} {b : BitVec 64} (hb : b.toNat < 2 ^ 32) :
    ((0#64).replaceLow (BitVec.ofNat 8 (a == BitVec.setWidth 32 b).toNat)).toNat = (a.toNat == b.toNat).toNat := by
  have ha : (BitVec.setWidth 64 a).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_setWidth]; have := a.isLt; omega
  have e := sete_eq ha hb
  rw [show BitVec.setWidth 32 (BitVec.setWidth 64 a) = a from
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; have := a.isLt; omega)] at e
  rw [e, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := a.isLt; omega)]

omit [XHost] in
theorem lt32' {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hd : (st.decodeE h).isSome) :
    h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := view_of_decodeE hd
  exact (live_facts2 hok hv).2.2.2.2

omit [XHost] in
theorem b_of_z' {r : BitVec 64} {b : Bool} (h : r.toNat = b.toNat) (hz : BitVec.setWidth 32 r = 0#32) : b = false := by
  cases b
  · rfl
  · exfalso
    have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, h, Bool.toNat_true, BitVec.toNat_ofNat] at this
    omega

omit [XHost] in
theorem b_of_nz' {r : BitVec 64} {b : Bool} (h : r.toNat = b.toNat) (hz : (BitVec.setWidth 32 r == 0#32) = false) :
    b = true := by
  cases b
  · exfalso
    have : BitVec.setWidth 32 r = 0#32 := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_setWidth, h, Bool.toNat_false, BitVec.toNat_ofNat])
    rw [this] at hz; exact absurd hz (by decide)
  · rfl

omit [XHost] in
theorem split8' {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

omit [XHost] in
theorem split32' {lo T : BitVec 64} (h : lo.toNat + 32 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion lo ((T - 32#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e24 : (T - 24#64).toNat = T.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e1 : T - 8#64 - 8#64 = T - 16#64 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e2 : T - 16#64 - 8#64 = T - 24#64 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e3 : T - 24#64 - 8#64 = T - 32#64 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  rw [split8' (by omega), split8' (r := T - 8#64) (by omega), e1, split8' (r := T - 16#64) (by omega), e2,
    split8' (r := T - 24#64) (by omega), e3]

/-- `At` at the tail jump to the bodies: the same frame and pins, the new arguments decode, the cursor below the
saturation, the handle below the bound, the same answer. -/
theorem At.tailL {n : Nat} {x : GoA} {t s s' : MachineData} (hAt : At n x t s)
    (h10 : s'.regs.r10 = s.regs.r10) (h11 : s'.regs.r11 = s.regs.r11)
    (hrsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df)
    (hde : (x.st.decodeE s'.regs.rdi.toBitVec.toNat).isSome) (hdt : (x.st.decodeE s'.regs.rsi.toBitVec.toNat).isSome)
    (hd : s'.regs.rdx.toBitVec.toNat < satLbr) (hn : s'.regs.rdi.toBitVec.toNat < n)
    (hm : goModel x s = goModel x s') : At n x t s' := by
  obtain ⟨hsp, ⟨s_bx, s_bp, s12, s13, s14, s15⟩, hdf0, -, hal, hok, hlim, ⟨hbx0, hbp0, htop, -, -, -, hcs⟩, -, hrB,
    hrS, hrA, hsa, hstk, hmod, hp10, hp11⟩ := hAt
  refine ⟨by rw [hrsp]; exact hsp, ⟨hbx.trans s_bx, hbp.trans s_bp, h12.trans s12, h13.trans s13, h14.trans s14,
    h15.trans s15⟩, by rw [hdf]; exact hdf0, Kept.intro, by rw [hrsp]; exact hal, hok, hlim,
    ⟨by rw [h10]; exact hbx0, by rw [h11]; exact hbp0, htop, hde, hdt, hd, hcs⟩, hn, by rw [h15]; exact hrB,
    by rw [h14]; exact hrS, hrA, by rw [hrsp]; exact hsa, by rw [hrsp]; exact hstk, hmod.trans hm, h10.trans hp10, h11.trans hp11⟩

omit [XHost] in
/-- Two 32-bit units compared as handles. -/
theorem app_beq32 (X Y : BitVec 32) :
    ((BitVec.setWidth 64 X).toNat == (BitVec.setWidth 64 Y).toNat) = (X == Y) := by
  have hX := X.isLt; have hY := Y.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun e => BitVec.eq_of_toNat_eq e, fun e => e ▸ rfl⟩

omit [XHost] in
/-- A tag byte equal to `1` is the tag `1`. -/
theorem app_tag1 {Y : BitVec 32} {c : Nat} (hX : (BitVec.setWidth 32 (BitVec.setWidth 8 Y)).toNat = c)
    (h : BitVec.setWidth 8 Y = 1#8) : c = 1 := by
  rw [h] at hX; rw [← hX]; rfl

omit [XHost] in
/-- `cmpb $1, 0(%r15,%rcx,4)`, taken: the type is a bound variable. -/
theorem bin_bvar_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 1#8) : ∃ i, v = .bvar i := by
  obtain ⟨htg, -, -, -, -⟩ := live_facts2 hok hv
  have h8 := (tag8_toNat img.us h).trans htg
  rw [ht] at h8
  have h8' : tagOf (.e v) = 1 := h8.symm
  cases v <;> simp only [tagOf] at h8' <;> first | exact ⟨_, rfl⟩ | omega

omit [XHost] in
/-- `cmpl %r8d, %r9d` on a range entry and the unit of `ty'`: the handles compared. -/
theorem bin_cmp_beq {c u : BitVec 32} {ty' : Nat} (hu : u = BitVec.ofNat 32 ty') (h32 : ty' < 2 ^ 32) :
    (c == u) = (c.toNat == ty') := by
  subst hu
  by_cases h : c.toNat = ty'
  · have : c = BitVec.ofNat 32 ty' := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]; exact h)
    rw [this, beq_self_eq_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32, beq_self_eq_true]
  · have : c ≠ BitVec.ofNat 32 ty' := by
      intro he; apply h; rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

omit [XHost] in
theorem bin_b_of_z {r : BitVec 64} {b : Bool} (h : r.toNat = b.toNat) (hz : BitVec.setWidth 32 r = 0#32) :
    b = false := by
  cases b
  · rfl
  · exfalso
    have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, h, Bool.toNat_true, BitVec.toNat_ofNat] at this
    omega

omit [XHost] in
theorem bin_b_of_nz {r : BitVec 64} {b : Bool} (h : r.toNat = b.toNat)
    (hz : (BitVec.setWidth 32 r == 0#32) = false) : b = true := by
  cases b
  · exfalso
    have : BitVec.setWidth 32 r = 0#32 := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_setWidth, h, Bool.toNat_false, BitVec.toNat_ofNat])
    rw [this] at hz; exact absurd hz (by decide)
  · rfl

omit [XHost] in
/-- The 8-byte cell below `r` and the area below it. -/
theorem bin_split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

omit [XHost] in
/-- The four 8-byte cells below `T` (three pushes and the return address of a call) and the area below them. -/
theorem bin_split32 {lo T : BitVec 64} (h : lo.toNat + 32 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion lo ((T - 32#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e24 : (T - 24#64).toNat = T.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e1 : T - 8#64 - 8#64 = T - 16#64 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e2 : T - 16#64 - 8#64 = T - 24#64 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e3 : T - 24#64 - 8#64 = T - 32#64 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  rw [bin_split8 (by omega), bin_split8 (r := T - 8#64) (by omega), e1, bin_split8 (r := T - 16#64) (by omega), e2,
    bin_split8 (r := T - 24#64) (by omega), e3]

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
