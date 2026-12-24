import ConLecheX86.F2.Prove.Ctx.PlaceEntry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB wpS_callP afterP)

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc WkPlace wkOff)

namespace ConLecheX86.F2.Prove.Ctx.Place

/-- A part of a term: a term before it. -/
structure Kid (x : PlaceArgs) (c : Nat) : Prop where
  lt : c < x.e
  live : (x.st.decodeE c).isSome

/-- The kinds of a term that has a variable and is none. -/
inductive Kind (x : PlaceArgs) : Nat → Prop
  /-- two parts in the units 1 and 2 -/
  | two {tg c1 c2 : Nat} (ht : tg ≠ 8 ∧ tg ≠ 11) (h1 : x.img.us.getD (x.e + 1) 0#32 = BitVec.ofNat 32 c1) (h2 : x.img.us.getD (x.e + 2) 0#32 = BitVec.ofNat 32 c2)
      (hl : x.e + 3 ≤ x.img.us.length) (k1 : Kid x c1) (k2 : Kid x c2) (hp : ∀ q, Part x.st x.opened c1 q → Part x.st x.opened c2 q → Part x.st x.opened x.e q) : Kind x tg
  | letE {T v b : Nat} (hv : x.st.viewE? x.e = some (.letE T v b)) : Kind x 8
  | proj {c : Nat} (h3 : x.img.us.getD (x.e + 3) 0#32 = BitVec.ofNat 32 c) (hl : x.e + 4 ≤ x.img.us.length) (k1 : Kid x c)
      (hp : ∀ q, Part x.st x.opened c q → Part x.st x.opened x.e q) : Kind x 11

theorem unit_hi {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32) : us.getD (j + 1) 0#32 = BitVec.ofNat 32 b := by
  have e := congrArg BitVec.toNat h
  rw [toNat_u64AtU, pack, BitVec.toNat_ofNat] at e
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have h1 := (us.getD j 0).isLt
  have h2 := (us.getD (j + 1) 0).isLt
  show (us.getD (j + 1) 0).toNat = _
  lia

theorem unit_lo {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) : us.getD j 0#32 = BitVec.ofNat 32 a := by
  have e := congrArg BitVec.toNat h
  rw [toNat_u64AtU, pack, BitVec.toNat_ofNat] at e
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have h1 := (us.getD j 0).isLt
  have h2 := (us.getD (j + 1) 0).isLt
  show (us.getD j 0).toNat = _
  lia

/-- A term without variables has the header bit clear. -/
theorem cut_of_decode {st : Store} (hwf : st.WF) {e : Handle} {E : Expr} (hE : st.decodeE e = some E) (h : E.hasFvar = false) : fvCut st e = true := by
  unfold fvCut
  rw [hasFV_spec hwf hE, h]
  rfl

theorem kind_of {x : PlaceArgs} (hok : StoreImgOK2 x.st x.img) (hlive : (x.st.decodeE x.e).isSome) (hfv : fvCut x.st x.e = false)
    {v : NodeE} (hv : x.st.viewE? x.e = some v) (hnf : ∀ i T, v ≠ .fvar i T) : Kind x (tagOf (.e v)) := by
  obtain ⟨-, hfo, hsp, h32⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
  have hwf := hok.wf
  have hkl := fun c (hc : c ∈ (Node.e v).kids) => Store.WF.kids_lt hwf (ConLecheX86.Link.node?_of_viewE hv) c hc
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hlive
  have hE' := hE
  rw [decodeE_of_view hwf hv] at hE'
  have bad : E.hasFvar = false → False := fun h => by rw [cut_of_decode hwf hE h] at hfv; cases hfv
  cases v with
  | fvar i T => exact absurd rfl (hnf i T)
  | app f a =>
    obtain ⟨d1, d2⟩ := ConLecheX86.Prove.Walk.kids_app hwf hv
    exact .two (by simp only [tagOf]; decide) hfo.1 hfo.2 hsp ⟨hkl f (by simp [Node.kids]), d1⟩ ⟨hkl a (by simp [Node.kids]), d2⟩ (fun q => Part.app hwf hv)
  | lam t b =>
    obtain ⟨d1, d2⟩ := ConLecheX86.Prove.Walk.kids_lam hwf hv
    exact .two (by simp only [tagOf]; decide) hfo.1 hfo.2 hsp ⟨hkl t (by simp [Node.kids]), d1⟩ ⟨hkl b (by simp [Node.kids]), d2⟩ (fun q => Part.lam hwf hv)
  | forallE t b =>
    obtain ⟨d1, d2⟩ := ConLecheX86.Prove.Walk.kids_forallE hwf hv
    exact .two (by simp only [tagOf]; decide) hfo.1 hfo.2 hsp ⟨hkl t (by simp [Node.kids]), d1⟩ ⟨hkl b (by simp [Node.kids]), d2⟩ (fun q => Part.pi hwf hv)
  | letE t w b => exact .letE hv
  | proj s i e =>
    obtain ⟨d1, d2⟩ := ConLecheX86.Prove.Walk.kids_proj hwf hv
    have hs : s < 2 ^ 32 := Nat.lt_trans (hkl s (by simp [Node.kids])) h32
    exact .proj (unit_hi hfo.1 hs) (by exact Nat.le_trans (by simp [Node.units, Node.small, Node.words]) hsp) ⟨hkl e (by simp [Node.kids]), d2⟩ (fun q => Part.proj hwf hv)
  | _ =>
    refine (bad ?_).elim
    first
      | (cases hE'; rfl)
      | (simp only [Option.map_eq_some_iff] at hE'; obtain ⟨_, -, rfl⟩ := hE'; rfl)
      | (simp only [opt2] at hE'
         split at hE'
         · cases hE'; rfl
         · cases hE')
      | (simp only at hE'
         split at hE' <;>
           (simp only [Option.map_eq_some_iff] at hE'; obtain ⟨_, -, rfl⟩ := hE'; rfl))

variable [XHost]

/-- The child's call values. -/
def kidArgs (x : PlaceArgs) (y : PlaceRes) (c r : Nat) : PlaceArgs := { x with e := c, ser := y.ser, sers := y.sers, tab := y.tab, room := x.room - r, c := setWk x.c y.w }

/-- What a child's call asks. -/
theorem kid_args {x : PlaceArgs} {y : PlaceRes} {lo : BitVec 64} {t s : MachineData} {c r : Nat} (E : Env x lo t) (K : Kp x y t s) (hk : Kid x c) (hc : fvCut x.st c = false)
    (hdi : s.regs.rdi.toBitVec.toNat = c) (hsp : s.regs.rsp.toBitVec.toNat + r = t.regs.rsp.toBitVec.toNat + 8) (hl : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat) (hr : 8 ≤ r) (hr2 : r ≤ 32) :
    (placeBelow x.e).args (kidArgs x y c r) (callEntry s 0).noMem := by
  obtain ⟨hfr, hrm⟩ := E.frame hl
  have hroom := E.room hl
  have hT := t.regs.rsp.toBitVec.isLt
  have hsp' : ((callEntry s 0).regs.rsp.toBitVec).toNat = t.regs.rsp.toBitVec.toNat - r := by
    rw [show (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 from callEntry_rsp _ _, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨⟨K.keep.2.2.1 ▸ E.r14, K.keep.2.2.2 ▸ E.r15, hdi, E.ok, hk.live, hc, E.ctab, E.cplc, ⟨K.tab.tab, K.tab.ok, K.tab.inv, rfl⟩, E.wrS, E.rdB, E.rdE, E.acc, E.wacc,
    ⟨E.num.num, E.num.old, E.num.len, E.num.fresh, K.tab.ok⟩, E.pos, E.says, by show 24 ≤ x.room - r; lia, fun h => ?_⟩, hk.lt⟩
  show ((callEntry s 0).regs.rsp.toBitVec).toNat + 56 ≤ (x.room - r) + x.lim.toNat
  rw [hsp']
  lia

omit [XHost] in
/-- The register's 32-bit sign, for the two kinds of answers. -/
theorem sign_none {r : BitVec 64} (h : r.toNat = 4294967295) : (BitVec.setWidth 32 r).msb = true := by
  rw [BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.toNat_setWidth, h]; decide
omit [XHost] in
theorem sign_some {r : BitVec 64} (h : r.toNat < 65536) : (BitVec.setWidth 32 r).msb = false := by
  rw [BitVec.msb_eq_decide, decide_eq_false_iff_not, BitVec.toNat_setWidth]; lia

omit [XHost] in
theorem unit64 {u : BitVec 32} {c : Nat} (h : u = BitVec.ofNat 32 c) (hc : c < 2 ^ 32) : (BitVec.setWidth 64 u).toNat = c := by
  rw [h, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hc (by decide))

/-- **A child's call.** The answer is -1, or a place up to which the child's variables stand. -/
theorem wpS_kid {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {x : PlaceArgs} {y : PlaceRes} {lo : BitVec 64}
    {t : MachineData} {c r : Nat} {aw : Width} (hrec : (placeBelow x.e).Meets (Kraken.Labels.label! "ctx_place")) (E : Env x lo t) (K : Kp x y t s) (hk : Kid x c) (hc : fvCut x.st c = false)
    (hdi : s.regs.rdi.toBitVec.toNat = c) (hsp : s.regs.rsp.toBitVec.toNat + r = t.regs.rsp.toBitVec.toNat + 8) (hl : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat) (hr : 8 ≤ r) (hr2 : r ≤ 32)
    (hmem : P ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x y ∗ F))
    (hret : ∀ (y' : PlaceRes) (s' : MachineData), Kp x y' t (afterP s s') →
      (s'.regs.rax.toBitVec.toNat = 4294967295 ∨ s'.regs.rax.toBitVec.toNat < 65536 ∧ Part x.st x.opened c s'.regs.rax.toBitVec.toNat) →
      wpS rest Q Ex (afterP s s') (Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x y' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call (.rel (.sub (.label "ctx_place") .after_current_instruction)))) :: rest) Q Ex s (Satisfies P) := by
  obtain ⟨hfr, hrm⟩ := E.frame hl
  have hneed := E.need
  have hT := t.regs.rsp.toBitVec.isLt
  have e8 : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - r := by rw [sub8 (by lia)]; lia
  refine wpS_callP hrec (kidArgs x y c r) lo hmem K.df ?_ ?_ (kid_args E K hk hc hdi hsp hl hr hr2) ?_
  · have := E.area.below (n := r) (by lia)
    rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 r by
      apply BitVec.eq_of_toNat_eq
      rw [e8, BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia]
    exact this
  · show lo.toNat + (x.room - r) + 8 ≤ _
    lia
  · rintro y' s' ⟨h1, h2, h3, h4⟩
    refine hret y' s' ⟨K.keep, h2.trans K.r12, h3.trans K.r13, rfl, ⟨h1.tab, h1.ok, h1.inv, h1.mark.trans K.tab.mark⟩⟩ (h4.imp id (fun ⟨h5, h6⟩ => ⟨h5, h6⟩))

/-- The frame's words back in the stack area. -/
theorem fr_close {lo T a b : BitVec 64} {C : SepProp} (h : lo.toNat + 16 ≤ T.toNat) :
    ((T - 8#64) ↦₆₄ a) ∗ ((T - 16#64) ↦₆₄ b) ∗ memRegion lo ((T - 16#64).toNat - lo.toNat) ∗ C ⊢ memRegion lo (T.toNat - lo.toNat) ∗ C := by
  rw [area8 (T := T) (by lia), area8 (T := T - 8#64) (by rw [sub8 (by lia)]; lia), show T - 8#64 - 8#64 = T - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
  xent

/-- One word more back in the stack area. -/
theorem fr_close1 {lo T a : BitVec 64} {C : SepProp} (h : lo.toNat + 8 ≤ T.toNat) :
    ((T - 8#64) ↦₆₄ a) ∗ memRegion lo ((T - 8#64).toNat - lo.toNat) ∗ C ⊢ memRegion lo (T.toNat - lo.toNat) ∗ C := by
  rw [area8 (T := T) (by lia)]
  refine entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_
  xent

/-- The two frame words cut from the stack area. -/
theorem area16 {lo T : BitVec 64} (h : lo.toNat + 16 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗ memRegion lo ((T - 16#64).toNat - lo.toNat) := by
  rw [area8 (by lia), area8 (T := T - 8#64) (by rw [sub8 (by lia)]; lia), show T - 8#64 - 8#64 = T - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem wpS_spent {p : Program} {Q : MachineData → Prop} {T : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} (hP : P ⊢ placeSpent S ∗ F)
    (h : ∀ v : BitVec 64, wpS p Q T s (Satisfies (((S + 3976#64) ↦₆₄ v) ∗ F))) : wpS p Q T s (Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  unfold placeSpent at h1
  rw [memRegion_cells _ 1 (by decide)] at h1
  obtain ⟨g, ⟨h2, h3, hd, e, ⟨v, hv⟩, h5⟩, hg⟩ := h1
  exact h v m ⟨g, ⟨h2, h3, hd, e, (Entails.of_eq (sepConj_emp _) : _ ⊢ (S + 3976#64) ↦₆₄ v) _ hv, h5⟩, hg⟩

theorem wpS_spent_in {p : Program} {Q : MachineData → Prop} {T : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {S v : BitVec 64} (hP : P ⊢ ((S + 3976#64) ↦₆₄ v) ∗ F)
    (h : wpS p Q T s (Satisfies (placeSpent S ∗ F))) : wpS p Q T s (Satisfies P) :=
  fun m hm => h m (Satisfies.mono (entails_trans hP (sepConj_mono_left (pointsTo64_memRegion _ _))) hm)

end ConLecheX86.F2.Prove.Ctx.Place
