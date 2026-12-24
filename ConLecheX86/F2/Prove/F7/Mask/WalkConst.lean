import ConLecheX86.F2.Prove.F7.Mask.WalkMem
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.Head.Defn
import ConLecheX86.F2.Prove.Head.NameFacts
import ConLecheX86.F2.Prove.Head.LimE
import ConLecheX86.F2.Prove.F7.FindStable
import ConLecheX86.F2.Store.GivenReads
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

namespace WConst

/-! ## The model at a constant -/

section
variable {fe : EnvV} {σ σ' : RState} {h c us : Handle} {L : List MV} {p : MF} {w : MW} {ci : CInfoH}

theorem run_link : linkC fe c σ = .ok (fe.base.findH σ.store c, σ) := rfl

theorem const_none (hf : fe.base.findH σ.store c = none) : maskConstF2 fe h c us L p w σ = .ok (w.no, σ) := by
  show (linkC fe c >>= _) σ = _
  rw [bind_val run_link, hf]; rfl

theorem const_rec (hf : fe.base.findH σ.store c = some ci) (h6 : ConLecheX86.Prove.Env.ckOf ci = 6) : maskConstF2 fe h c us L p w σ = .ok (w.no, σ) := by
  obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_rec.mp h6
  show (linkC fe c >>= _) σ = _
  rw [bind_val run_link, hf]; rfl

/-- Behind the recursor's test: the constant's own turn. -/
theorem const_run (hf : fe.base.findH σ.store c = some ci) (h6 : ConLecheX86.Prove.Env.ckOf ci ≠ 6) :
    maskConstF2 fe h c us L p w σ = (if !anyOpen L then pure (.ret true w) else if 8 ≤ numH fe c then pure w.no else maskMeetF2 fe h p >>= fun
      | none => pure w.no
      | some true => pure (.ret true w)
      | some false => constW fe h us L w ci) σ := by
  show (linkC fe c >>= _) σ = _
  rw [bind_val run_link, hf]
  cases ci with
  | recInfo cv mI rP isK rules => exact absurd rfl h6
  | _ => rfl

theorem const_closed (hf : fe.base.findH σ.store c = some ci) (h6 : ConLecheX86.Prove.Env.ckOf ci ≠ 6) (ho : anyOpen L = false) :
    maskConstF2 fe h c us L p w σ = .ok (.ret true w, σ) := by rw [const_run hf h6, ho]; rfl

theorem const_num (hf : fe.base.findH σ.store c = some ci) (h6 : ConLecheX86.Prove.Env.ckOf ci ≠ 6) (ho : anyOpen L = true) (h8 : 8 ≤ numH fe c) :
    maskConstF2 fe h c us L p w σ = .ok (w.no, σ) := by rw [const_run hf h6, ho, ite_eq_right (by simp), ite_eq_left h8]; rfl

theorem const_loop (hf : fe.base.findH σ.store c = some ci) (h6 : ConLecheX86.Prove.Env.ckOf ci ≠ 6) (ho : anyOpen L = true) (h8 : ¬ 8 ≤ numH fe c) :
    maskConstF2 fe h c us L .loop w σ = constW fe h us L w ci σ := by rw [const_run hf h6, ho, ite_eq_right (by simp), ite_eq_right h8]; rfl

/-- What a head's proof record says at a place where a comparison starts, or may start. -/
def meetO : MF → Option Bool → Option Bool
  | .field, some true => none
  | _, o => o

theorem meet_run (hp : p ≠ .loop) {o : Option Bool} (hk : maskKnownF2 fe h σ = .ok (o, σ')) : maskMeetF2 fe h p σ = .ok (meetO p o, σ') := by
  cases p with
  | loop => exact absurd rfl hp
  | new => exact hk
  | field =>
    show (maskKnownF2 fe h >>= _) σ = _
    rw [bind_val hk]
    rcases o with _ | _ | _ <;> rfl

theorem const_ask (hf : fe.base.findH σ.store c = some ci) (h6 : ConLecheX86.Prove.Env.ckOf ci ≠ 6) (ho : anyOpen L = true) (h8 : ¬ 8 ≤ numH fe c) (hp : p ≠ .loop)
    {o : Option ConLeche.PropWhen} (hk : proofPWLHF2 fe h σ = .ok (o, σ')) :
    maskConstF2 fe h c us L p w σ = (match meetO p (o.map ConLeche.PropWhen.isProp) with
      | none => (pure w.no : RM MNext)
      | some true => pure (MNext.ret true w)
      | some false => constW fe h us L w ci) σ' := by
  rw [const_run hf h6, ho, ite_eq_right (by simp), ite_eq_right h8, bind_val (meet_run hp (known_run hk))]

end

/-! ## The equation over a step -/

section
variable {V : KView} {x : KArgs V WA} {lv : Nat} {g g' : St V} {w w' : MW} {X Y : RM MNext}

theorem StepIs.ends {b : Bool} (H : StepIs x lv g w X) (hr : X g.σ = .ok (.ret b w', g'.σ)) : EndIs x lv g' b w' := by
  show walkM lv x.fe x.a x.σ = _
  rw [show walkM lv x.fe x.a x.σ = _ from H, bind_val hr]; rfl

theorem StepIs.step (H : StepIs x lv g w X) (hr : X g.σ = Y g'.σ) : StepIs x lv g' w Y := by
  show walkM lv x.fe x.a x.σ = _
  rw [show walkM lv x.fe x.a x.σ = _ from H]
  exact bind_run hr

theorem WalkS.noWait (H : WalkS x lv g w) : g.ws.getD 3 0#64 ≠ 0#64 ↔ w.wait = true := by
  obtain ⟨h1, h2⟩ := H.area.wait
  rw [h1, h2]; simp

end

theorem meetO_none (p : MF) : meetO p none = none := by cases p <;> rfl
theorem meetO_false (p : MF) : meetO p (some false) = some false := by cases p <;> rfl

theorem ult1 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) : (BitVec.setWidth 32 r).ult 1#32 = decide (n < 1) := by
  simp only [BitVec.ult, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn, BitVec.toNat_ofNat]

theorem gt1 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) : (1#32).ult (BitVec.setWidth 32 r) = decide (1 < n) := by
  simp only [BitVec.ult, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn, BitVec.toNat_ofNat]

theorem wpS_fresh [XHost] {q : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A : DataMem → Prop} (P : MachineData → Prop) (hP : P s)
    (h : ∀ s', P s' → wpS q Q E s' A) : wpS q Q E s A := h s hP

theorem openBit_zero : openBit 0#64 = anyOpen [] := by decide

/-- The address of the high half of the argument `j - 1` words up in the frame, as the loop writes it. -/
theorem any_at (A r c : BitVec 64) {lv j : Nat} (hr : r = frameP A lv) (hc : c.toNat = j) (hl : lv ≤ maskLevels) (h1 : 1 ≤ j) (hj : j ≤ 31) :
    AtW A (r + c * 8#64 - 4#64) (frameAt lv + (j - 1)) 4 := by
  have h7 : maskLevels = 7 := rfl
  refine ⟨?_, by unfold frameAt; omega, by decide⟩
  subst hr
  unfold frameP
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hc]
  unfold frameAt
  omega

/-- The low half of two packed handles. -/
theorem unit_lo {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (h + 2) 0#32)).toNat = a := by
  have h1 := ConLecheX86.Prove.Store.toNat_u64AtU us (h + 2)
  rw [hf] at h1
  have h2 := (us.getD (h + 2) 0#32).isLt
  have h3 : (pack a b).toNat = a + b * 2 ^ 32 := by
    simp only [pack, BitVec.toNat_ofNat]; omega
  rw [h3] at h1
  rw [BitVec.toNat_setWidth]
  have h4 : (us.getD (h + 2) 0#32).toNat = (us.getD (h + 2) 0).toNat := rfl
  omega

/-- A store that has grown finds the same record: the two stores stand for one table. -/
theorem findH_step {st st' : Store} {V : EnvV} {img img' : StoreImg2} {e e' : ConLecheX86.Prove.Env.EnvImg} (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e)
    (hr' : ConLecheX86.F2.Prove.Env.EnvRep st' V img' e') (n : Handle) : V.base.findH st' n = V.base.findH st n := by
  unfold EnvT.findH
  rw [ConLecheX86.F2.Prove.Env.declOf_stable hr hr' n]

/-- The place of the comparison written: behind the proof question the head stands in the loop. -/
theorem place0 {V : KView} {y : KArgs V WA} {lv : Nat} {g : St V} {w : MW} {h : Handle} {L : List MV} {p : MF} {s : MachineData} (H : BareS y lv g w h L p s) :
    BareS y lv { g with ws := g.ws.set (frameAt lv + 31) 0#64 } w h L .loop s := by
  have hl := H.toWalkS.area.len
  have hlv := H.toWalkS.area.lv
  have hnx := H.toWalkS.area.nx.2
  have h1787 : maskEnvCap = 1787 := rfl
  have h7 : maskLevels = 7 := rfl
  have hne : ∀ i, i ≠ frameAt lv + 31 → (g.ws.set (frameAt lv + 31) 0#64).getD i 0#64 = g.ws.getD i 0#64 := fun i hi => getD_set_ne _ (Ne.symm hi)
  have hf : 1792 ≤ frameAt lv := Nat.le_add_right _ _
  have hf1 : frameAt (lv + 1) = frameAt lv + 32 := by unfold frameAt; omega
  have hA := H.toWalkS.area
  obtain ⟨hk1, hk2, hk3, hk4⟩ := H.toWalkS.kept
  exact
    { area :=
        { len := by rw [List.length_set]; exact hl
          nx := by rw [hne 0 (by omega)]; exact hA.nx
          row := by rw [hne 1 (by omega)]; exact hA.row
          steps := by rw [hne 2 (by omega)]; exact hA.steps
          wait := by rw [hne 3 (by omega)]; exact hA.wait
          frame := by rw [hne 4 (by omega)]; exact hA.frame
          lv := hlv }
      nx := H.toWalkS.nx
      kept := ⟨by rw [List.length_set]; exact hl, by rw [hne 4 (by omega)]; exact hk2,
        fun i h1 h2 => by have := H.toWalkS.nx; rw [hne i (by omega)]; exact hk3 i h1 h2, fun i h1 => by rw [hne i (by omega)]; exact hk4 i h1⟩
      r13 := H.r13
      args := ⟨H.args.1, fun i hi => by
        have h31 := H.args.1
        rw [hne _ (by omega)]
        exact (H.args.2 i hi).keep (LKeep.refl _) fun k _ h2 => hne k (by omega)⟩
      place := getD_set_self _ (by rw [hl]; unfold frameAt; omega)
      rbx := H.rbx
      live := H.live }

/-- `prop_pw`'s code. -/
theorem code_cases (o : Option ConLeche.PropWhen) : (o = none ∧ pwCode o = 0) ∨ (∃ q, o = some q ∧ q.isProp = false ∧ pwCode o = 1) ∨ (∃ q, o = some q ∧ q.isProp = true ∧ pwCode o = 2) := by
  cases o with
  | none => exact .inl ⟨rfl, rfl⟩
  | some q =>
    cases h : q.isProp with
    | false => exact .inr (.inl ⟨q, rfl, h, by simp [pwCode, h]⟩)
    | true => exact .inr (.inr ⟨q, rfl, h, by simp [pwCode, h]⟩)

end WConst

open WConst

attribute [local xside] rdA rdAhi rdAlo wrA

variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)

include hk in
theorem r_const (g : St (KView.withEnv W)) (w : MW) (h : Handle) (L : List MV) (p : MF) (c us : Handle) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.const g w h L p c us) := by
  xenter hk
  obtain ⟨hF, hB, hcst, hS⟩ := hpre
  have ha4 : AtW x.a.A (s.regs.rbp.toBitVec + 32#64) 4 0 := ⟨by rw [hF.rbp], by decide, by decide⟩
  have hr4 : RdOK (s.regs.rbp.toBitVec + 32#64) 8 := ha4.rd hF.rd (by decide)
  have hlen := hF.len
  have h4 : 4 < g.ws.length := by omega
  have hfr := hB.toWalkS.frame
  have h13 := hB.r13
  simp only [Cut.mem, MemF] at hmem ⊢
  xrun hk
  ·
    rename_i hz
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by rw [← h13, hz]; rfl)
    xcut (.constn g w h L p c us)
    · exact ⟨hF.same, hB.regs, hcst, hfr, by rw [hL]; exact openBit_zero, hS⟩
    · exact hm
    · show w.steps * 2 ^ 40 + 2 ^ 36 < w.steps * 2 ^ 40 + 2 ^ 38
      omega
  · rename_i hz
    have hL : 1 ≤ L.length := by
      rcases Nat.eq_zero_or_pos L.length with h0 | h0
      · exact absurd (show s.regs.r13.toBitVec = 0#64 from BitVec.eq_of_toNat_eq (h13.trans h0)) (beq_eq_false_iff_ne.mp hz)
      · exact h0
    xcut (.any g w h L p c us L.length)
    · refine ⟨hF.same, hB.regs, hcst, hfr, h13, hL, Nat.le_refl _, ?_, hS⟩
      rw [Nat.sub_self, List.take_zero]; exact openBit_zero
    · exact hm
    · have h31 := hB.args.1
      show w.steps * 2 ^ 40 + (2 ^ 37 + L.length) < w.steps * 2 ^ 40 + 2 ^ 38
      omega

include hk in
theorem r_any (g : St (KView.withEnv W)) (w : MW) (h : Handle) (L : List MV) (p : MF) (c us : Handle) (j : Nat) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.any g w h L p c us j) := by
  xenter hk
  obtain ⟨hF, hB, hcst, h11, hcx, h1, hj, hop, hS⟩ := hpre
  have hlen := hF.len
  have hlv := hB.toWalkS.area.lv
  have h31 := hB.args.1
  have hnx := hB.toWalkS.area.nx.2
  have h1787 : maskEnvCap = 1787 := rfl
  have h7 : maskLevels = 7 := rfl
  have ha := any_at x.a.A s.regs.r11.toBitVec s.regs.rcx.toBitVec (lv := lv) h11 hcx hlv h1 (by omega)
  have hr : RdOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 - 4#64) 4 := ha.rd hF.rd (by decide)
  have hv := hB.args.2 (L.length - j) (by omega)
  rw [show L.length - 1 - (L.length - j) = j - 1 by omega] at hv
  have hb : frameAt lv + (j - 1) < g.ws.length := by rw [hlen]; exact ha.lt
  have hbit := hv.bit hB.toWalkS.area.row.2.2 (by omega) hF.lt32
  have hnew : openBit (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec ||| BitVec.setWidth 32 (g.ws.getD (frameAt lv + (j - 1)) 0#64 >>> 32))) =
      anyOpen (L.take (L.length - j + 1)) := by
    rw [openBit_or, hop, hbit, anyOpen_take_succ (by omega)]
  have hsub : (s.regs.rcx.toBitVec - 1#64).toNat = j - 1 := by
    have := s.regs.rcx.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hcx]; omega
  simp only [Cut.mem, MemF] at hmem ⊢
  xrun hk
  ·
    rename_i hz
    have h2 : 2 ≤ j := by
      rcases Nat.lt_or_ge j 2 with h0 | h0
      · exact absurd (show s.regs.rcx.toBitVec = 1#64 from BitVec.eq_of_toNat_eq (by rw [hcx]; show j = 1; omega)) (beq_eq_false_iff_ne.mp hz)
      · exact h0
    xcut (.any g w h L p c us (j - 1))
    · refine ⟨hF.same, hB.regs, hcst, h11, hsub, by omega, by omega, ?_, hS⟩
      rw [show L.length - (j - 1) = L.length - j + 1 by omega]
      exact hnew
    · exact hm
    · show w.steps * 2 ^ 40 + (2 ^ 37 + (j - 1)) < w.steps * 2 ^ 40 + (2 ^ 37 + j)
      omega
  ·
    rename_i hz
    have h2 : j = 1 := by
      have := congrArg BitVec.toNat hz
      rw [hcx] at this
      exact this
    xcut (.constn g w h L p c us)
    · refine ⟨hF.same, hB.regs, hcst, h11, ?_, hS⟩
      rw [show L.length - j + 1 = L.length by omega, List.take_length] at hnew
      exact hnew
    · exact hm
    · show w.steps * 2 ^ 40 + 2 ^ 36 < w.steps * 2 ^ 40 + (2 ^ 37 + j)
      omega

include hk in
set_option maxHeartbeats 4000000 in
theorem r_constn {npw : Nat} (hnp : npw ≤ np) (hpw : (propPwC W npw).Meets 0 (Kraken.Labels.label! "prop_pw")) (g : St (KView.withEnv W)) (w : MW) (h : Handle)
    (L : List MV) (p : MF) (c us : Handle) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.constn g w h L p c us) := by
  xenter hk
  obtain ⟨hF, hB, hcst, h11, hop, hS⟩ := hpre
  have hlen := hF.len
  have hlv := hB.toWalkS.area.lv
  have h7 : maskLevels = 7 := rfl
  have hok := hF.rep.1
  obtain ⟨-, -, -, hend, ht32⟩ := live_facts2 hok hcst
  obtain ⟨⟨vN, hvN⟩, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hcst
  have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hn4 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
  have hBu := hF.units
  have hbx := hB.rbx
  have hb2 : s.regs.rbx.toBitVec.toNat + 2 < g.xi.img.us.length := by omega
  have hcX : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = c := by rw [hbx]; exact unit_lo hpk hn32 hus32
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep g.σ.store x.fe g.xi.img g.xi.env) hF.rep.2.2.1.rep
  obtain ⟨hl0, hl1⟩ := ConLecheX86.F2.Prove.Head.link_found henv hvN
  have hacc := hF.kacc
  have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [hF.r14]; exact RdOK.of_wr hacc.1.1
  have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
    refine RdOK.within hSt ?_
    rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega
  have hrdE : RdOK g.xi.env.eb (8 * g.xi.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hnum := ConLecheX86.F2.Prove.Head.num_ok W hF.rep hvN
  have F := fun (_ : Unit) => h11
  have hpl : AtW x.a.A (s.regs.r11.toBitVec + 248#64) (frameAt lv + 31) 0 := by rw [h11]; exact frame_at x.a.A hlv (i := 31) (by decide)
  have hplr : RdOK (s.regs.r11.toBitVec + 248#64) 8 := hpl.rd hF.rd (by decide)
  have hplb : frameAt lv + 31 < g.ws.length := by rw [hlen]; exact hpl.lt
  clear h11
  have hback : ∀ m', m' ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec → m' ⊨ Cut.mem x R ra t (.no g w) s.regs.rsp.toBitVec := fun _ h => h
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  clear hmem
  simp only [Cut.mem]
  simp only [MemF, KCells, StoreCells2] at hback ⊢
  rw [show (KView.withEnv W).envCells x.S x.B g.xi.env = ConLecheX86.Prove.Env.EnvCells x.S g.xi.env from rfl] at hback ⊢
  simp only [ConLecheX86.Prove.Env.EnvCells] at hback ⊢
  rw [← hF.r15, ← hF.r14] at hback ⊢
  xstep 2
  obtain ⟨X, hX⟩ : ∃ X, BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = X := ⟨_, rfl⟩
  rw [hX] at hcX ⊢
  clear hX
  have hX4 : X.toNat + 4 < g.xi.img.us.length := by omega
  have hX5 : X.toNat + 5 < g.xi.img.us.length := by omega
  xstep 3
  ·
    rename_i hz
    have h0 : (g.xi.img.us.getD (c + 4) 0#32).toNat = 0 := by rw [← hcX, hz]; rfl
    xcut (.no g w)
    · exact ⟨hF.same, WalkS.noWait hB.toWalkS, StepIs.ends hS (const_none (hl0 h0))⟩
    · exact hback _ hm
    · show 2 < w.steps * 2 ^ 40 + 2 ^ 36
      omega
  rename_i hnz
  have hne : (g.xi.img.us.getD (c + 4) 0#32).toNat ≠ 0 := by rw [← hcX]; exact ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
  obtain ⟨ci, hfc, hfv, hcr⟩ := hl1 hne
  obtain ⟨O, hO⟩ : ∃ O, BitVec.setWidth 64 (g.xi.img.us.getD (X.toNat + 4) 0#32) = O := ⟨_, rfl⟩
  have hob : O.toNat = (g.xi.img.us.getD (c + 4) 0#32).toNat := by
    rw [← hO, hcX, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
  rw [hO]
  clear hO hnz
  have hole := hcr.1
  have hetl := henv.et_le
  have hcapE := henv.ews_cap
  have hidx0 : (O * 8#64).toNat / 8 < g.xi.env.ews.length := by
    rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; omega
  have hb8 : 8 * (g.xi.img.us.getD (c + 4) 0#32).toNat < 2 ^ 64 := by omega
  xstep 3
  ·
    rename_i h6
    have h6' : ConLecheX86.Prove.Env.ckOf ci = 6 := ConLecheX86.Prove.F7.UnfoldDef.ck_eq hob hb8 hcr h6 (by decide)
    xcut (.no g w)
    · exact ⟨hF.same, WalkS.noWait hB.toWalkS, StepIs.ends hS (const_rec hfc h6')⟩
    · exact hback _ hm
    · show 2 < w.steps * 2 ^ 40 + 2 ^ 36
      omega
  rename_i h6
  have h6' : ConLecheX86.Prove.Env.ckOf ci ≠ 6 := ConLecheX86.Prove.F7.UnfoldDef.ck_ne hob hb8 hcr h6 (by decide)
  clear h6
  xstep 2
  ·
    rename_i hsf
    rw [openBit_msb, hop] at hsf
    xcut (.yes g w)
    · exact ⟨hF.same, hB.toWalkS, StepIs.ends hS (const_closed hfc h6' hsf)⟩
    · exact hback _ hm
    · show 2 < w.steps * 2 ^ 40 + 2 ^ 36
      omega
  rename_i hsf
  rw [openBit_msb, hop] at hsf
  have hnum' : 8 ≤ (g.xi.img.us.getD (X.toNat + 5) 0#32).toNat % 32 ↔ 8 ≤ numH x.fe c := by
    rw [hcX, ← hnum]; exact (numCls_ge8 _).symm
  have h24 := ConLecheX86.F2.Prove.Head.num_small hnum'
  refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_low8 (B := s.regs.r15.toBitVec) (i := X) (us := g.xi.img.us) 20 5 (by xent) rfl hX5) (fun _ => ?_)
  xstep 2
  ·
    rename_i hq
    have h8 : 8 ≤ numH x.fe c := by
      refine Nat.not_lt.mp fun hlt => ?_
      exact beq_eq_false_iff_ne.mp hq (h24.mpr hlt)
    xcut (.no g w)
    · exact ⟨hF.same, WalkS.noWait hB.toWalkS, StepIs.ends hS (const_num hfc h6' hsf h8)⟩
    · exact hback _ hm
    · show 2 < w.steps * 2 ^ 40 + 2 ^ 36
      omega
  rename_i hq
  have h8 : ¬ 8 ≤ numH x.fe c := Nat.not_le.mpr (h24.mp hq)
  clear hq h24
  refine ConLecheX86.F2.Store.Given.wpS_rd (rdA (A := x.a.A) (ws := g.ws) rfl hpl (by xent) hplb) (fun _ => ?_)
  xstep 2
  ·
    rename_i hp0
    have hp : p = .loop := by
      have := hB.place
      rw [hp0] at this
      cases p with
      | loop => rfl
      | field => exact absurd (show (0#64 : BitVec 64) = 32#64 from this) (by decide)
      | new => exact absurd rfl this.1
    subst hp
    xcut (.known g w h L c us ci)
    · exact ⟨hF.same, hB.regs, hcst, F (), hcX, rfl, hfc, fun cv mI rP isK rules e => h6' (by rw [e]; rfl), StepIs.step hS (const_loop hfc h6' hsf h8)⟩
    · exact hback _ hm
    · show w.steps * 2 ^ 40 + 2 ^ 35 < w.steps * 2 ^ 40 + 2 ^ 36
      omega
  rename_i hp0
  have hp : p ≠ .loop := by
    intro e
    have := hB.place
    rw [e] at this
    exact beq_eq_false_iff_ne.mp hp0 this
  clear hp0
  xstep 1
  refine wpS_conseq (M' := Satisfies (MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec)) (fun m' hm' => hback m' hm') ?_
  clear hback
  refine wpS_callK (KView.withEnv W) (f := Kraken.Labels.label! "prop_pw") (by xtgt) hpw
    ({ S := x.S, B := x.B, fe := x.fe, x := g.xi, σ := g.σ, φ := g.φ, e := x.e, lo := x.lo, lim := x.lim, a := ⟨h⟩ } : KArgs (KView.withEnv W) HE)
    (F := (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec)) ∗ (x.a.A ↦₆₄* g.ws) ∗ R)
    ?_ hF.r14 hF.r15 ⟨?_, hB.live⟩ hF.rep hF.fuel hF.fuel hF.lim (hF.callee hnp) hF.kacc trivial hF.area hF.al hF.df ?_ ?_
  · show _ ⊢ KCells (KView.withEnv W) x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ emp ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ _
    simp only [MemF, emp_sepConj]
    xent
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = h
    simp only [BitVec.toNat_setWidth, hbx]; omega
  · intro s' v σ' xi' φ' hm hres hrep' hgeom hext hφ hpads
    have hask := const_ask (us := us) (w := w) hfc h6' hsf h8 hp hm
    refine wpS_fresh (fun q => q.regs.rsp = s.regs.rsp ∧ q.regs.rbp = s.regs.rbp ∧ q.regs.r14 = s.regs.r14 ∧ q.regs.r15 = s.regs.r15 ∧ q.regs.rbx = s.regs.rbx ∧
      q.regs.r13 = s.regs.r13 ∧ q.df = false ∧ q.regs.rax.toBitVec.toNat = pwCode v) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hres⟩ ?_
    intro q ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
    have hF' := hF.step hrep' hgeom hext hφ hpads (s' := q) q1 (q7.trans hF.df.symm) q2 q3 q4
    have hB' := hB.keep hext (xi' := xi') (φ' := φ') (s' := q) q5 q6
    refine wpS_conseq (M' := Satisfies (MemF (KView.withEnv W) x R ra t { g with σ := σ', xi := xi', φ := φ' } q.regs.rsp.toBitVec)) (fun m' hm' => ?_) ?_
    · rw [q1]
      refine Satisfies.mono ?_ hm'
      show KCells (KView.withEnv W) x.S x.B xi' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ _ ⊢ _
      simp only [MemF, emp_sepConj]
      xent
    clear hF hB
    have hc2 : pwCode v < 2 ^ 32 := by rcases code_cases v with ⟨-, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> rw [e] <;> decide
    have hmeas : 3 < w.steps * 2 ^ 40 + 2 ^ 36 := by omega
    xstep 3
    ·
      rename_i hlt
      rw [ult1 q8 hc2] at hlt
      have hlt' := of_decide_eq_true hlt
      rcases code_cases v with ⟨rfl, e⟩ | ⟨pw, rfl, hi, e⟩ | ⟨pw, rfl, hi, e⟩
      · xcut (.no { g with σ := σ', xi := xi', φ := φ' } w)
        · refine ⟨hF'.same, WalkS.noWait hB'.toWalkS, StepIs.ends hS (hask.trans ?_)⟩
          rw [Option.map_none, meetO_none]; rfl
        · exact hm
        · show 2 < w.steps * 2 ^ 40 + 2 ^ 36
          omega
      · omega
      · omega
    ·
      rename_i hlt hgt
      rw [gt1 q8 hc2] at hgt
      have hgt' := of_decide_eq_true hgt
      rcases code_cases v with ⟨rfl, e⟩ | ⟨pw, rfl, hi, e⟩ | ⟨pw, rfl, hi, e⟩
      · omega
      · omega
      · xcut (.proof { g with σ := σ', xi := xi', φ := φ' } w L p)
        · refine ⟨hF'.same, hB'.toArgS.regs, fun e' => StepIs.ends hS (hask.trans ?_), fun e' => StepIs.ends (w' := w) hS (hask.trans ?_), hp⟩
          · rw [Option.map_some, hi, e']; rfl
          · rw [Option.map_some, hi, e']; rfl
        · exact hm
        · exact hmeas
    ·
      rename_i hlt hgt
      rw [ult1 q8 hc2] at hlt
      rw [gt1 q8 hc2] at hgt
      have hlt' := of_decide_eq_false hlt
      have hgt' := of_decide_eq_false hgt
      clear hlt hgt
      rcases code_cases v with ⟨rfl, e⟩ | ⟨pw, rfl, hi, e⟩ | ⟨pw, rfl, hi, e⟩
      · omega
      rotate_left
      · omega
      rw [Option.map_some, hi, meetO_false] at hask
      have hok' : StoreImgOK2 σ'.store xi'.img := hF'.rep.1
      have hcst' := hext.viewE? hcst
      have hend' := (live_facts2 hok' hcst').2.2.2.1
      rw [hu8] at hend'
      obtain ⟨-, -, -, -, hpk'⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok' hcst'
      have hBu' : RdOK q.regs.r15.toBitVec (4 * xi'.img.us.length) := hF'.units
      have hbx' := hB'.rbx
      have hb2' : q.regs.rbx.toBitVec.toNat + 2 < xi'.img.us.length := by rw [hbx']; omega
      have hcX' : (BitVec.setWidth 64 (xi'.img.us.getD (q.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = c := by rw [hbx']; exact unit_lo hpk' hn32 hus32
      have henv' := @id (ConLecheX86.F2.Prove.Env.EnvRep σ'.store x.fe xi'.img xi'.env) hrep'.2.2.1.rep
      have hacc' : KAcc (KView.withEnv W) x.S x.B xi' := hF'.kacc
      have hSt' : RdOK q.regs.r14.toBitVec 4096 := by rw [hF'.r14]; exact RdOK.of_wr hacc'.1.1
      have hrdEb' : RdOK (q.regs.r14.toBitVec + 1248#64) 8 := by
        refine RdOK.within hSt' ?_
        rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega
      have ha4 : AtW x.a.A (q.regs.rbp.toBitVec + 32#64) 4 0 := ⟨by rw [hF'.rbp], by decide, by decide⟩
      have hr4 : RdOK (q.regs.rbp.toBitVec + 32#64) 8 := ha4.rd hF'.rd (by decide)
      have h4 : 4 < g.ws.length := by omega
      have hfr : g.ws.getD 4 0#64 = frameP x.a.A lv := hB'.toWalkS.frame
      have hpw' : AtW x.a.A (g.ws.getD 4 0#64 + 248#64) (frameAt lv + 31) 0 := by rw [hfr]; exact frame_at x.a.A hlv (i := 31) (by decide)
      have hpww : WrOK (g.ws.getD 4 0#64 + 248#64) 8 := hpw'.wr hF'.wr (by decide)
      have hcap' : xi'.img.us.length ≤ 2 ^ 32 := by rw [hok'.arena.len]; exact hok'.wf2.cap_le
      have F' := fun (_ : Unit) => hfr
      clear hfr hpk' hpk
      have hback : ∀ m', m' ⊨ MemF (KView.withEnv W) x R ra t { g with σ := σ', xi := xi', φ := φ', ws := g.ws.set (frameAt lv + 31) 0#64 } q.regs.rsp.toBitVec →
        m' ⊨ Cut.mem x R ra t (.no { g with σ := σ', xi := xi', φ := φ', ws := g.ws.set (frameAt lv + 31) 0#64 } w) q.regs.rsp.toBitVec := fun _ h => h
      simp only [MemF, KCells, StoreCells2] at hback ⊢
      rw [show (KView.withEnv W).envCells x.S x.B xi'.env = ConLecheX86.Prove.Env.EnvCells x.S xi'.env from rfl] at hback ⊢
      simp only [ConLecheX86.Prove.Env.EnvCells] at hback ⊢
      rw [← hF'.r15, ← hF'.r14] at hback ⊢
      refine ConLecheX86.F2.Store.Given.wpS_rd (rdA (A := x.a.A) (ws := g.ws) rfl ha4 (by xent) h4) (fun _ => ?_)
      xstep 1
      refine ConLecheX86.F2.Store.Given.wpS_wr (wrA (A := x.a.A) (ws := g.ws) (v := 0#64) rfl hpw' (by xent) hplb) (fun _ => ?_)
      xrun hk
      xcut (.known { g with σ := σ', xi := xi', φ := φ', ws := g.ws.set (frameAt lv + 31) 0#64 } w h L c us ci)
      · refine ⟨(PreF.store hF'.same (List.length_set ..)).same, (place0 hB').regs, hcst', F' (), hcX', rfl, (findH_step henv henv' c).trans hfc,
          fun cv mI rP isK rules e => h6' (by rw [e]; rfl), StepIs.step hS hask⟩
      · refine hback _ (Satisfies.mono ?_ hm)
        xent
      · show w.steps * 2 ^ 40 + 2 ^ 35 < w.steps * 2 ^ 40 + 2 ^ 36
        omega
  · intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (out_end hg hF.e14 hF.e15 hF.kept (ConLecheX86.Prove.F7.UnfoldDef.to_any2 (ConLecheX86.Prove.F7.UnfoldDef.to_any2 hm'))))

end ConLecheX86.F2.Prove.F7.Mask
