import ConLecheX86.Hand.Prove.F7.DomMatch.GoFacts
import ConLecheX86.M3a.InstRevLink
import ConLecheX86.Hand.Prove.F7.DomMatch.Fits
import ConLecheX86.Hand.Prove.F7.DomMatch.Code0

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code0

variable [XHost]

/-- **The contract of `dom_match_go0`**: `goC`'s at the cursor `0`, for a term that fits a range of closed entries. -/
def go0C : Contract GoA :=
  { goC with args := fun x t => goC.args x t ∧ t.regs.rdx.toBitVec.toNat = 0 ∧ Fits x t.regs.rdi.toBitVec.toNat 0 }

/-- The contract of `dom_match_go0` for visited handles below `n`. -/
def go0Below (n : Nat) : Contract GoA :=
  { goBelow n with args := fun x t => (goBelow n).args x t ∧ t.regs.rdx.toBitVec.toNat = 0 ∧ Fits x t.regs.rdi.toBitVec.toNat 0 }

/-- The cuts of `dom_match_go0`: the entry, the application arm's head, the join before the function child. -/
inductive Cut0 | go | app | app_f

/-- The cut table of `dom_match_go0` for the entry `t`, the bound `n`, the frame `R`, the return address `ra`. -/
def cuts0 (n : Nat) (x : GoA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut0 where
  lab
    | .go => "dom_match_go0" | .app => "dom_match_go0__app" | .app_f => "dom_match_go0__app_f"
  pre
    | .go => fun s => At n x t s ∧ s.regs.rdx.toBitVec.toNat = 0 ∧ Fits x s.regs.rdi.toBitVec.toNat 0
    | .app => fun s => At n x t s ∧ s.regs.rdx.toBitVec.toNat = 0 ∧ Fits x s.regs.rdi.toBitVec.toNat 0 ∧
        lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rdx.toBitVec.toNat = false ∧
        ∃ f a g b, x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.app f a) ∧
          x.st.viewE? s.regs.rsi.toBitVec.toNat = some (.app g b)
    | .app_f => fun s => At n x t s ∧ s.regs.rdx.toBitVec.toNat = 0 ∧ Fits x s.regs.rdi.toBitVec.toNat 0 ∧
        lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rdx.toBitVec.toNat = false ∧
        ∃ f a g b, x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.app f a) ∧
          x.st.viewE? s.regs.rsi.toBitVec.toNat = some (.app g b) ∧
          goModel x s = domMatchGo x.st x.args x.cs.length x.cs.length f 0 g
  mem
    | _ => fun s => SepProp.Satisfies (AtMem n x R ra t s)
  meas
    | .go => fun s => 3 * s.regs.rdi.toBitVec.toNat + 2
    | .app => fun s => 3 * s.regs.rdi.toBitVec.toNat + 1
    | .app_f => fun s => 3 * s.regs.rdi.toBitVec.toNat

omit [XHost] in
/-- `cmpw $0, 2(%r15,%rdi,4)`: the range field is `0` iff the node is cut at the cursor `0`. -/
theorem cut0_iff {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16 ↔ lbrCut st h 0 = true := by
  have e := rng64u img.us h
  rw [lbr_fld hok hv] at e
  have e16 : (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)).toNat = st.lbr h := by
    rw [← e]; simp only [BitVec.toNat_setWidth]; omega
  constructor
  · intro h0
    rw [h0] at e16
    simp only [lbrCut, satLbr, ← e16, BitVec.toNat_ofNat]
    decide
  · intro hc
    apply BitVec.eq_of_toNat_eq
    simp only [lbrCut, satLbr, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [e16, BitVec.toNat_ofNat]
    omega

omit [XHost] in
/-- The range field compared with `0`, as a Boolean test. -/
theorem cut0_beq {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) == 0#16) = lbrCut st h 0 := by
  have := cut0_iff hok hv
  cases hb : lbrCut st h 0
  · rw [hb] at this
    simp only [Bool.false_eq_true, iff_false] at this
    simpa using this
  · rw [hb] at this
    simpa using this.mpr rfl

omit [XHost] in
/-- A live bound variable is never cut at the cursor `0`: its range is `min (i + 1) satLbr`, at least `1`. -/
theorem bvar_not_cut0 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h i : Nat}
    (hv : st.viewE? h = some (.bvar i)) : lbrCut st h 0 = false := by
  have hl : st.lbr h = lbrSucc i := by
    simp only [Store.lbr, ConLecheX86.Link.hdrD_of_viewE hok.wf hv, hdrOf]
  simp only [lbrCut, hl, lbrSucc, satLbr, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

omit [XHost] in
/-- A tag byte compared equal with a constant: the tag field is that constant. -/
theorem tag8_is {us : List (BitVec 32)} {j c : Nat} (h : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 c)
    (hc : c < 256 := by decide) : ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = c := by
  rw [← tag8_toNat, h, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- A tag byte compared unequal with a constant: the tag field is not that constant. -/
theorem tag8_ne {us : List (BitVec 32)} {j c : Nat}
    (h : (BitVec.setWidth 8 (us.getD j 0#32) == BitVec.ofNat 8 c) = false) (hc : c < 256 := by decide) :
    ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 ≠ c := by
  intro he
  have : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 c :=
    BitVec.eq_of_toNat_eq (by rw [tag8_toNat, he, BitVec.toNat_ofNat]; omega)
  rw [this] at h; simp at h

/-! ## A tail jump to `dom_match_go` -/

/-- **A tail jump as an exit of a region**: the
exit at a contract's entry, with the state in the contract's call form (return cell on top, `d` bytes reserved),
runs to every outcome the caller's continuation accepts. -/
theorem exitS_tail0 {α : Type} {c : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e) {x : α} {R : SepProp}
    {ra : Int64} {s : MachineData} {P : SepProp} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, P.Satisfies m → c.Outcome d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s P.Satisfies := by
  intro m hm
  have hcall : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra { s with dmem := m } := by
    refine ⟨hal, hdf, ?_⟩
    have h1 := SepProp.Satisfies.mono hmem hm
    have h2 := sat_split_retCell h1
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) h2
  exact Contract.Meets.use hc hcall hargs hacc hstk fun st hst => Eventually.done _ (hout m st hm hst)

/-- **`dom_match_go`'s outcome from the state of a tail jump is the caller's**: the tail jump is made at the
caller's `rsp` with the caller's saved registers and pins, and the answer at the jump's arguments is the caller's. -/
theorem tail_out {n : Nat} {x : GoA} {R : SepProp} {ra : Int64} {t s1 : MachineData} {st : MachineState}
    (hsp : s1.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t s1)
    (h10 : s1.regs.r10 = t.regs.r10) (h11 : s1.regs.r11 = t.regs.r11) (hmod : goModel x t = goModel x s1)
    (h : goC.Outcome 0 x R ra s1 st) : (goBelow n).Outcome 0 x R ra t st := by
  obtain ⟨hb, hp, h12, h13, h14, h15⟩ := hsv
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hb', hp', h12', h13', h14', h15'⟩, hm⟩, -, hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hb'.trans hb, hp'.trans hp, h12'.trans h12, h13'.trans h13, h14'.trans h14,
      h15'.trans h15⟩, ?_⟩, Kept.intro, ?_⟩
    · rw [hrsp, hsp]
    · simp only [goC, goBelow, GoCells, MachineData.noMem] at hm ⊢
      rw [hsp, h14, h15] at hm
      exact hm
    · obtain ⟨hr, hr10, hr11⟩ := hres
      refine ⟨?_, hr10.trans h10, hr11.trans h11⟩
      have e : goModel x t.noMem = goModel x s1.noMem := hmod
      simp only [MachineData.noMem] at hr e ⊢
      rw [e]
      exact hr
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 Kept.intro, hm⟩

/-- **The tail jump of `dom_match_go0` to `dom_match_go`** at a state `s1` with the entry's `rsp`, saved registers
and pins, the cursor `0` and the arguments' facts: every run reaches the caller's outcome. -/
theorem tail_go {N n : Nat} {ι : Type} {C : Cuts ι} {x : GoA} {R : SepProp} {ra : Int64} {t s1 : MachineData}
    {P : SepProp} (hc : goC.Meets 0 (Kraken.Labels.label! "dom_match_go"))
    (hP : P ⊢ (s1.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoCells x s1 ∗ R))
    (hsp : s1.regs.rsp = t.regs.rsp) (hal : s1.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s1.df = false)
    (hsv : Kraken.X64.SysV.SavedRegs t s1) (h10 : s1.regs.r10 = t.regs.r10) (h11 : s1.regs.r11 = t.regs.r11)
    (hargs : goC.args x s1) (hacc : goC.acc x s1) (hstk : StackAt 0 s1.regs.rsp.toBitVec)
    (hmod : goModel x t = goModel x s1) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' (C.Tgt ((goBelow n).Outcome 0 x R ra t) N))
      (Kraken.Labels.label! "dom_match_go") s1 P.Satisfies := by
  refine exitS_tail0 hc (x := x) (R := R) (ra := ra) (by decide) ?_ hal hdf hargs hacc hstk ?_
  · rw [memRegion_zero, SepProp.emp_sepConj]
    exact hP
  · intro m st _ ho
    exact Or.inl (tail_out hsp hsv h10 h11 hmod ho)

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
