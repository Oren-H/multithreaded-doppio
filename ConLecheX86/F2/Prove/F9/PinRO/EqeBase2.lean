import ConLecheX86.F2.Prove.F9.PinEql2
import ConLecheX86.F2.Prove.F9.PinRO.Spec2
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 tagOf pack fld)
open ConLecheX86.Prove.F10.B3 (rd_lp rd_tag rd_fields rd_live node_of_decodeE tag8_eq_iff pack_lo32 pack_hi32
  decodeE_fvar_view decodeE_sort_view decodeE_const_view decodeE_two_view exitS_tail)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe
open_if_ns ConLecheX86.Prove.F9.PinEq.RO.Eqe ConLecheX86.Prove.F9.PinEq.RO ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F9.PinEq.Eql (idx8 idx8p lo32_of hi32_of setz_val beq_bv beq_bv32 beq_n any2 any_absorb
  ret_mem tag_eq_of tag32_eq_iff frame_split sub_24_8 toNat_subk join3 ce_rsp ac_eq not_ult below8)

variable [XHost]

/-! ## Small facts -/

omit [XHost] in
/-- Every term node reserves at least three words (R0: `NW_FVAR`, `NW_SORT`, `NW_APP`, `NW_BIN` 3, `NW_CONST` 4). -/
theorem words_e3 (v : NodeE) : 3 ≤ ConLecheX86.Model.Node.words (.e v) := by
  cases v <;> simp only [ConLecheX86.Model.Node.words] <;> (try split) <;> omega

omit [XHost] in
/-- A term node lies in the arena units (at least three), the arena has at most `2 ^ 32` units; in `Nat`. -/
theorem live_e {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.node? h = some (.e v)) : 2 ≤ h ∧ h + 3 ≤ us.length ∧ us.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  have h5 := har.len
  have h6 : 3 ≤ ent.node.units := by
    rw [hev]; have := words_e3 v; unfold ConLecheX86.Model.Node.units; split <;> omega
  simp only [Handle] at *
  omega

omit [XHost] in
/-- The index of an fvar node fits 32 bits (M1's `Node.fits`). -/
theorem fvar_fits {st : Store} (hwf : st.WF) {h : Handle} {i ty : Nat}
    (hn : st.node? h = some (.e (.fvar i ty))) : i < 2 ^ 32 := by
  obtain ⟨ent, hent, he⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
  have := hwf.fits h ent hent
  rw [he] at this
  simpa [ConLecheX86.Model.Node.fits] using this

/-! ## The contract below a pin handle, the cut graph -/

abbrev EB (n : Nat) := pinBelow Store.decodeE Store.pinEqE subE n

inductive Cut | entry | two

/-- What both regions keep of the call: the frame, the flags, the contract's arguments and access facts. -/
def EK (n : Nat) (x : PArgs Expr) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (EB n).args x s ∧ eqeC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

/-- The cut graph of `pin_eqe`: the entry and the two-children block `pin_eqe__two` (reached from the three tags
app, lam, forallE), which the entry enters with the two nodes' views and the stack guard's slack. -/
def cuts (n : Nat) (x : PArgs Expr) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pin_eqe"
    | .two => "pin_eqe__two"
  pre
    | .entry => fun s => EK n x t s
    | .two => fun s => EK n x t s ∧ x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat ∧
        ∃ a1 a2 b1 b2 vr vp, x.st.viewE? x.r = some vr ∧ x.st.viewE? x.p = some vp ∧
          ((vr = .app a1 a2 ∧ vp = .app b1 b2) ∨ (vr = .lam a1 a2 ∧ vp = .lam b1 b2) ∨
            (vr = .forallE a1 a2 ∧ vp = .forallE b1 b2))
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (eqeC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 1
    | .two => fun _ => 0

open ConLecheX86.Prove.F9.Exh (exh meets_of_exh)

/-- The X form of the contract below a pin handle. -/
abbrev EBX (n : Nat) := exh (EB n)

theorem ebx_pre (m : Nat) (x : PArgs Expr) (t : MachineData) :
    (EBX m).pre x t = PCells x t.regs.rsp.toBitVec := rfl
theorem ebx_post (m : Nat) (x : PArgs Expr) (t s : MachineData) :
    (EBX m).post x t s = PCells x t.regs.rsp.toBitVec := rfl

section helperX
variable {α : Type} {dec : Store → Handle → Option α} {f : Store → Handle → α → Bool}
  {sub : List Name → List Name → α → α}

/-- `meets_below` in the X form. -/
theorem meets_belowX {e : Int64} (h : (exh (pinC dec f sub)).Meets 0 e) (n : Nat) :
    (exh (pinBelow dec f sub n)).Meets 0 e :=
  fun x R ra t hcall hargs hacc hstk => h x R ra t hcall hargs.1 hacc hstk

/-- **A tail jump's outcome is the caller's**, X form: the callee's give-up carries the clause on. -/
theorem tail_outX {β : Type} {dec' : Store → Handle → Option β} {f' : Store → Handle → β → Bool}
    {sub' : List Name → List Name → β → β} {x : PArgs α} {x' : PArgs β} {R : SepProp} {ra : Int64}
    {t s' : MachineData} {st : MachineState}
    (hx : PCells x' = PCells x) (hsp : s'.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t s')
    (hk : Kept t s') (hun : Untouched t s')
    (hans : f' x'.st x'.r (sub' x'.np x'.nr x'.ep) = f x.st x.r (sub x.np x.nr x.ep))
    (h : (exh (pinC dec' f' sub')).Outcome 0 x' R ra s' st) :
    (exh (pinC dec f sub)).Outcome 0 x R ra t st := by
  obtain ⟨hb, hp, h12, h13, h14, h15⟩ := hsv
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hb', hp', h12', h13', h14', h15'⟩, hm⟩, hk', hres, hun'⟩ | ⟨⟨hend, hcl⟩, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hb'.trans hb, hp'.trans hp, h12'.trans h12, h13'.trans h13, h14'.trans h14,
      h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', ?_, ?_⟩
    · rw [hrsp, hsp]
    · simp only [exh, pinC] at hm ⊢
      rw [hsp] at hm
      rw [hx] at hm
      exact hm
    · simp only at hres ⊢
      rw [hres, hans]
    · exact ⟨hun'.1.trans hun.1, hun'.2.trans hun.2⟩
  · exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hcl⟩, hm⟩

/-- **A return**, X form: the return branch of `Outcome` does not mention `ends`, so this is `p_ret`'s proof. -/
theorem p_retX {x : PArgs α} {R : SepProp} {ra : Int64} {t st : MachineData} {v : BitVec 64}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : st.regs.rax.toBitVec = v) (hv : v = if f x.st x.r (sub x.np x.nr x.ep) then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (PCells x t.regs.rsp.toBitVec ∗ R)) :
    (exh (pinC dec f sub)).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ?_, hun⟩
  · apply sysv_ret_mem (by omega)
    refine SepProp.Satisfies.mono ?_ hm
    exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)
  · show st.regs.rax.toBitVec = _
    rw [hres, hv]

/-- **A give-up**, X form: the target is the label itself, so the clause is `rfl`. -/
theorem p_exhX {x : PArgs α} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ P ∗ R) :
    (exh (pinC dec f sub)).Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl⟩,
    SepProp.Satisfies.mono (SepProp.sepConj_mono_left (X86WP.Heap.SepProp.entails_anyHeap _)) hm⟩

/-- **A tail jump to one of the three functions**, X form. -/
theorem p_tailX {β : Type} {dec' : Store → Handle → Option β} {f' : Store → Handle → β → Bool}
    {sub' : List Name → List Name → β → β} {m0 n : Nat} {e : Int64} {ι : Type} {C : Cuts ι} {N : Nat}
    (hc : (exh (pinBelow dec' f' sub' m0)).Meets 0 e) {x : PArgs α} {x' : PArgs β} {R : SepProp} {ra : Int64}
    {t s : MachineData} {P : SepProp}
    (hP : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PCells x' s.regs.rsp.toBitVec ∗ R))
    (hx : PCells x' = PCells x) (hsp : s.regs.rsp = t.regs.rsp) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hsv : Kraken.X64.SysV.SavedRegs t s) (hk : Kept t s) (hun : Untouched t s)
    (hargs : (pinBelow dec' f' sub' m0).args x' s.noMem) (hacc : (pinC dec' f' sub').acc x' s.noMem)
    (hans : f' x'.st x'.r (sub' x'.np x'.nr x'.ep) = f x.st x.r (sub x.np x.nr x.ep)) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' (C.Tgt ((exh (pinBelow dec f sub n)).Outcome 0 x R ra t) N)) e s
      P.Satisfies := by
  refine exitS_tail hc (x := x') (R := R) (ra := ra) (by omega) ?_ hal hdf hargs hacc ?_ ?_
  · rw [memRegion_zero, SepProp.emp_sepConj]; exact hP
  · exact hacc.2.2.2.2.2.guard (slack := 0) (by have := hacc.2.2.2.2.2.1; omega)
  · intro m st _ ho
    exact Or.inl (tail_outX (dec := dec) (dec' := dec') hx hsp hsv hk hun hans ho)

end helperX

end ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe
