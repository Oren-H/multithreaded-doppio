import ConLecheX86.Prove.F9.PinsC.NatOpCertifyIface
import ConLecheX86.Prove.F9.PinsC.NatOpGuardIface
import ConLecheX86.Prove.F9.PinsC.InternHit
import ConLecheX86.Prove.F9.PinsC.BiSlots

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.NatPins ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Store (Tables)

namespace ConLecheX86.Prove.F9.PinsC.NatOpCertify

/-- The 15 operation names of the table, in its order. -/
def opNames : List Name := natOpNames ++ natDivModNames

/-- The default entry. -/
def e0 : OpEntry := ⟨0, 0, 0, 0, []⟩

/-- The H slot index of a byte offset from `S`. -/
def sl (off : Nat) : Nat := (off - 8192) / 4

/-- **An EQN area** at H slot `i`: slot `i` the count, equation `e` at slots `i + 1 + 2e` (lhs) and `i + 2 + 2e`
(rhs), each decoding to the equation's side. -/
def EqnAreaS (st : Store) (hs : List (BitVec 32)) (i : Nat) (eqs : List (Expr × Expr)) : Prop :=
  hslot hs i = eqs.length ∧ ∀ e, e < eqs.length →
    st.decodeE (hslot hs (i + 1 + 2 * e)) = some (eqs.getD e (default, default)).1 ∧
    st.decodeE (hslot hs (i + 2 + 2 * e)) = some (eqs.getD e (default, default)).2

/-- **The H slots nat_op_certify reads**. -/
structure Slots : Prop where
  /-- the name slot of entry `j` decodes to the `j`-th op name -/
  name : ∀ st hs, PinsOK st hs → ∀ j, j < 15 →
    st.decodeN (hslot hs (sl (natOpTbl.getD j e0).nm)) = some (opNames.getD j .anonymous)
  /-- the EQN area of entry `j < 7` holds `natOpEquations 0` of its name -/
  eqn : ∀ st hs, PinsOK st hs → ∀ j, j < 7 →
    EqnAreaS st hs (sl (natOpTbl.getD j e0).dat) (natOpEquations 0 (natOpNames.getD j .anonymous))

theorem sl_nm {j : Nat} (hj : j < 15) : sl (natOpTbl.getD j e0).nm = 27 + j := by
  revert j; decide

theorem sl_dat {j : Nat} (hj : j < 7) : sl (natOpTbl.getD j e0).dat = eqnBase j := by
  revert j; decide

theorem opNames_some {j : Nat} (hj : j < 15) :
    (natOpNames ++ natDivModNames)[j]? = some (opNames.getD j .anonymous) := by
  revert j; decide

theorem natOpNames_some {j : Nat} (hj : j < 7) : natOpNames[j]? = some (natOpNames.getD j .anonymous) := by
  revert j; decide

/-- **The slots hold** (BiSlots). -/
theorem slots : Slots where
  name st hs h j hj := by rw [sl_nm hj]; exact dec_ops h (opNames_some hj)
  eqn st hs h j hj := by
    rw [sl_dat hj]
    obtain ⟨-, hc, hd⟩ := dec_eqnArea h (eqn_area (natOpNames_some hj))
    refine ⟨hc, fun e he => ?_⟩
    generalize natOpEquations 0 (natOpNames.getD j .anonymous) = L at hc hd he ⊢
    have hq : L[e]? = some (L.getD e (default, default)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]
    exact hd e _ hq

/-! ## Facts on the table and the names -/

theorem hof_eq (hs : List (BitVec 32)) (off : Nat) : hof hs off = hslot hs (sl off) := rfl

/-- The first 7 op names are `natOpNames`; the others are not in it. -/
theorem opNames_lt {j : Nat} (hj : j < 15) (hm : opNames.getD j .anonymous ∈ natOpNames) : j < 7 := by
  revert hm
  revert j
  decide

theorem opNames_getD {j : Nat} (hj : j < 7) : opNames.getD j .anonymous = natOpNames.getD j .anonymous := by
  revert j; decide

theorem findV_pushOvl_self (st : Store) (V : EnvV) (ci : CInfoH) :
    (V.pushOvl ci).findV st ci.cv.name = some ci := by
  simp [EnvV.findV, EnvV.pushOvl]

/-! ## Small list and store facts -/

theorem getD_of_lt {α : Type} (l : List α) (d : α) {i : Nat} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem nodes_of_node? {st : Store} {h : Handle} {v : Node} (hn : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent := by
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, -⟩ := hn
  exact ⟨ent, he⟩

/-! ## The entry `nat_op_guard` found is the op's -/

theorem wk_natOp_names : ∀ k ∈ WkN.natOpNames, k.name ∈ natOpNames := by decide

theorem op_of_idx {st : Store} {hs : List (BitVec 32)} (hp : PinsOK st hs) {wk : Wk} (hwk : WkOK st wk)
    {c : Handle} {j : Nat} (hj : nogIdx hs c = some j) (hn : natOpNamesH wk c = true) :
    j < 7 ∧ st.decodeN c = some (natOpNames.getD j .anonymous) := by
  obtain ⟨hlt, hpj, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  have hj15 : j < 15 := by simpa [natOpTbl_length] using hlt
  have hc : hof hs (natOpTbl.getD j e0).nm = c := by
    rw [getD_of_lt _ _ hlt]; simpa using hpj
  have hd := slots.name st hs hp j hj15
  rw [← hof_eq, hc] at hd
  simp only [natOpNamesH, nameIn, List.any_eq_true, nameIs, beq_iff_eq] at hn
  obtain ⟨k, hk, rfl⟩ := hn
  have hkn := hwk k
  rw [hkn, Option.some.injEq] at hd
  have hj7 : j < 7 := opNames_lt hj15 (hd ▸ wk_natOp_names k hk)
  exact ⟨hj7, by rw [hkn, hd, opNames_getD hj7]⟩

/-! ## The run of the block -/

variable {C : CoreI}

/-- **The block's run** from the code's three answers: the guard said `true`, the substitutions gave the pairs
`ps`, every `defeq` of them said `true`. -/
theorem natOpArmH_run {V : EnvV} {cv : CValH} {v : Handle} {hh : ReducibilityHint}
    {s : C.CS} {N : Name} (hN : (C.store s).decodeN cv.name = some N)
    (hg : guardM C V (.defnInfo cv v hh) N cv.name s = .ok (true, s))
    {ps : List (Handle × Handle)} {s1 : C.CS} (hsub : natEqsH C N cv.name v s = .ok (ps, s1))
    {s2 : C.CS} (hcert : certifyNatEqsH C V ps s1 = .ok (true, s2)) :
    natOpArmH C V (.defnInfo cv v hh) cv.name s = .ok ((), s2) := by
  simp only [guardM, bind, StateT.bind, Except.bind] at hg
  simp only [natOpArmH, nameOf, bind, StateT.bind, Except.bind, hN]
  rcases hgd : natOpGuardH C (V.pushOvl (.defnInfo cv v hh)) N s with _ | ⟨g, s'⟩
  · rw [hgd] at hg; cases hg
  · rw [hgd] at hg
    cases g
    · simp only [Bool.false_eq_true, ite_false, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hg
      exact absurd hg.1 (by decide)
    · simp only [ite_true] at hg ⊢
      simp only [StateT.bind]
      rw [hg]
      simp only [ite_true, findHd, getSt, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
      have hf := findV_pushOvl_self (C.store s) V (.defnInfo cv v hh)
      simp only [CInfoH.cv] at hf
      rw [hf]
      simp only [StateT.bind]
      rw [hsub]
      simp only [bind, Except.bind]
      rw [hcert]
      rfl

/-! ## The substitution loop -/

/-- One equation of the substitution loop: both sides found (hits), then substituted, lhs first. -/
theorem go_cons (hL : CoreLaws C) {c v : Handle} {eq : Expr × Expr} {rest : List (Expr × Expr)} {s : C.CS}
    {hl hr a b : Handle} {st1 st2 : Store}
    (hil : internExprT eq.1 (C.store s) = some (hl, C.store s))
    (hir : internExprT eq.2 (C.store s) = some (hr, C.store s))
    (h1 : substConst0H c v (C.store s) hl = some (a, st1))
    (h2 : substConst0H c v st1 hr = some (b, st2)) {r : List (Handle × Handle) × C.CS}
    (hr' : natEqsH.go C c v rest (C.withStore (C.withStore s st1) st2) = .ok r) :
    natEqsH.go C c v (eq :: rest) s = .ok ((a, b) :: r.1, r.2) := by
  simp only [natEqsH.go, exprH, CoreI.liftStore, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  rw [hil]; simp only [hL.ws]; rw [hir]; simp only [hL.ws]; rw [h1]; simp only [hL.sw]; rw [h2]
  simp only
  rw [hr']

def SubInv (C : CoreI) (N : Name) (c v : Handle) (s0 : C.CS) (e : Nat) (ps : List (Handle × Handle))
    (s : C.CS) : Prop :=
  ∀ r, natEqsH.go C c v ((natOpEquations 0 N).drop e) s = .ok r → natEqsH C N c v s0 = .ok (ps ++ r.1, r.2)

theorem subInv_start (N : Name) (c v : Handle) (s0 : C.CS) : SubInv C N c v s0 0 [] s0 := by
  intro r hr
  simp only [List.drop_zero] at hr
  simp only [natEqsH, List.nil_append, hr]

theorem subInv_step (hL : CoreLaws C) {N : Name} {c v : Handle} {s0 s : C.CS} {e : Nat}
    {ps : List (Handle × Handle)} (h : SubInv C N c v s0 e ps s) (he : e < (natOpEquations 0 N).length)
    (hwf : (C.store s).WF) {hl hr a b : Handle} {st1 st2 : Store}
    (hdl : (C.store s).decodeE hl = some ((natOpEquations 0 N).getD e (default, default)).1)
    (hdr : (C.store s).decodeE hr = some ((natOpEquations 0 N).getD e (default, default)).2)
    (h1 : substConst0H c v (C.store s) hl = some (a, st1))
    (h2 : substConst0H c v st1 hr = some (b, st2)) :
    SubInv C N c v s0 (e + 1) (ps ++ [(a, b)]) (C.withStore (C.withStore s st1) st2) := by
  intro r hr'
  have hd : (natOpEquations 0 N).drop e =
      (natOpEquations 0 N).getD e (default, default) :: (natOpEquations 0 N).drop (e + 1) := by
    rw [List.drop_eq_getElem_cons he, getD_of_lt _ _ he]
  have := h ((a, b) :: r.1, r.2) (by
    rw [hd]
    exact go_cons hL (PinsC.internExprT_hit hwf hdl) (PinsC.internExprT_hit hwf hdr) h1 h2 hr')
  rw [this, List.append_assoc, List.singleton_append]

theorem subInv_stop {N : Name} {c v : Handle} {s0 s : C.CS} {n : Nat} {ps : List (Handle × Handle)}
    (h : SubInv C N c v s0 n ps s) (hn : (natOpEquations 0 N).length ≤ n) :
    natEqsH C N c v s0 = .ok (ps, s) := by
  have := h ([], s) (by
    rw [List.drop_eq_nil_of_le hn]
    rfl)
  rw [this, List.append_nil]

/-! ## The certification loop -/

/-- **The certification loop's invariant** at pair `e`: the model's run over all pairs from `s1` is its run over
the pairs from `e` on, from the current state `s`. -/
def CertInv (C : CoreI) (V : EnvV) (ps : List (Handle × Handle)) (s1 : C.CS) (e : Nat) (s : C.CS) : Prop :=
  certifyNatEqsH C V ps s1 = certifyNatEqsH C V (ps.drop e) s

theorem certInv_start (V : EnvV) (ps : List (Handle × Handle)) (s1 : C.CS) : CertInv C V ps s1 0 s1 := rfl

theorem certInv_step {V : EnvV} {ps : List (Handle × Handle)} {s1 s s' : C.CS} {e : Nat}
    (h : CertInv C V ps s1 e s) (he : e < ps.length)
    (hd : C.defeq V 2 (ps.getD e (0, 0)).1 (ps.getD e (0, 0)).2 s = .ok (true, s')) :
    CertInv C V ps s1 (e + 1) s' := by
  unfold CertInv at h ⊢
  rw [h, List.drop_eq_getElem_cons he, ← getD_of_lt _ (0, 0) he]
  simp only [certifyNatEqsH, bind, StateT.bind, Except.bind]
  rw [hd]
  rfl

theorem certInv_stop {V : EnvV} {ps : List (Handle × Handle)} {s1 s : C.CS} {n : Nat}
    (h : CertInv C V ps s1 n s) (hn : ps.length ≤ n) : certifyNatEqsH C V ps s1 = .ok (true, s) := by
  unfold CertInv at h
  rw [h, List.drop_eq_nil_of_le hn]
  rfl

theorem substConst0H_node {n r e h : Handle} {st st' : Store} (hi : substConst0H n r st e = some (h, st'))
    (hwf' : st'.WF) : h = r ∨ h = e ∨ ∃ ent, st'.nodes[h]? = some ent := by
  rw [substConst0H] at hi
  split at hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, -⟩ := hi
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · split at hi
    · split at hi
      · split at hi
        · split at hi
          · split at hi
            · simp only [Option.some.injEq, Prod.mk.injEq] at hi
              exact Or.inr (Or.inl hi.1.symm)
            · right; right
              rcases ConLecheX86.Link.intern_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
              · exact nodes_of_node? ((hwf'.index _ h).mp hidx)
              · exact nodes_of_node? (ConLecheX86.Link.addNode_node_top _ _)
          · cases hi
        · cases hi
      · cases hi
    · cases hi
  · split at hi
    · split at hi
      · split at hi
        · simp only [Option.some.injEq, Prod.mk.injEq] at hi
          exact Or.inr (Or.inl hi.1.symm)
        · right; right
          rcases ConLecheX86.Link.intern_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
          · exact nodes_of_node? ((hwf'.index _ h).mp hidx)
          · exact nodes_of_node? (ConLecheX86.Link.addNode_node_top _ _)
      · cases hi
    · cases hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    exact Or.inr (Or.inl hi.1.symm)

/-- `substConst0H_node` with the node's kind: an answer that is not `r` or `e` is an EXPRESSION node. -/
theorem substConst0H_node_e {n r e h : Handle} {st st' : Store} (hi : substConst0H n r st e = some (h, st'))
    (hwf' : st'.WF) : h = r ∨ h = e ∨ ∃ w, st'.node? h = some (.e w) := by
  rw [substConst0H] at hi
  split at hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, -⟩ := hi
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · split at hi
    · split at hi
      · split at hi
        · split at hi
          · split at hi
            · simp only [Option.some.injEq, Prod.mk.injEq] at hi
              exact Or.inr (Or.inl hi.1.symm)
            · right; right
              rcases ConLecheX86.Link.intern_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
              · exact ⟨_, (hwf'.index _ h).mp hidx⟩
              · exact ⟨_, ConLecheX86.Link.addNode_node_top _ _⟩
          · cases hi
        · cases hi
      · cases hi
    · cases hi
  · split at hi
    · split at hi
      · split at hi
        · simp only [Option.some.injEq, Prod.mk.injEq] at hi
          exact Or.inr (Or.inl hi.1.symm)
        · right; right
          rcases ConLecheX86.Link.intern_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
          · exact ⟨_, (hwf'.index _ h).mp hidx⟩
          · exact ⟨_, ConLecheX86.Link.addNode_node_top _ _⟩
      · cases hi
    · cases hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    exact Or.inr (Or.inl hi.1.symm)

end ConLecheX86.Prove.F9.PinsC.NatOpCertify
