-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
import ConLecheX86.M3k.CtxSwitch
import ConLecheX86.M6.BiRunLink
import ConLecheX86.M4a.Pinned
import ConLecheX86.M4a.WkBase

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link

namespace ConLecheX86.Prove.F9.Pin

/-! ## The pinned table on values -/

def gRun : Option BG := runG biStrs biSteps ⟨emptyG, []⟩

/-- **The pinned table's slots, on values** (`emptyG` cannot happen: `gRun_some`). -/
def gH : Nat → Option BV :=
  match gRun with
  | some g => g.H
  | none => emptyG

/-- The ghost run of the pinned table succeeds; its view is con-leche's constants (M6's `biTable_ok`). -/
theorem gRun_some : ∃ g, gRun = some g ∧ wkG g.H = some wkExpected ∧ flagFacts g.flags = true := by
  have h := biTable_ok
  unfold gRun
  cases hr : runG biStrs biSteps ⟨emptyG, []⟩ with
  | none => rw [hr] at h; simp at h
  | some g =>
    rw [hr] at h
    change Option.map (fun v => (v, flagFacts g.flags)) (wkG g.H) = some (wkExpected, true) at h
    cases hw : wkG g.H with
    | none => rw [hw] at h; simp at h
    | some v =>
      rw [hw] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨g, rfl, h.1 ▸ hw, h.2⟩

/-- **The view of the pinned slots is con-leche's constants.** -/
theorem wkG_gH : wkG gH = some wkExpected := by
  obtain ⟨g, hg, hw, -⟩ := gRun_some
  unfold gH; rw [hg]; exact hw

/-! ## The view -/

/-- A slot's value has a variable: 18 steps of the pinned table make one. -/
def bvVar : BV → Bool
  | .e x => x.hasFvar
  | _ => false

/-- **A handle decodes to a slot's value**, said so that it is true whatever is open: a value with a variable is read under no open variable (`st.withCtx []`),
where the variables are numbered as in con-leche; every other value is the same under every context. At a value that is written out this is `Dec st h v`. -/
def DecAt (st : Store) (h : Handle) (v : BV) : Prop :=
  match bvVar v with
  | false => Dec st h v
  | true => Dec (st.withCtx []) h v

theorem DecAt.dec {st : Store} {h : Handle} {v : BV} (hd : DecAt st h v) (hv : bvVar v = false) : Dec st h v := by
  unfold DecAt at hd; rw [hv] at hd; exact hd

/-- Where nothing is open. -/
theorem decAt_closed {st : Store} (hc : st.ctx = []) {h : Handle} {v : BV} : DecAt st h v ↔ Dec st h v := by
  have e : st.withCtx [] = st := by rw [← hc]; rfl
  unfold DecAt
  split
  · exact Iff.rfl
  · rw [e]

theorem DecAt.ext {st st' : Store} (hx : Store.Ext st st') {h : Handle} {v : BV} (hd : DecAt st h v) : DecAt st' h v := by
  unfold DecAt at hd ⊢
  split at hd
  · exact dec_ext hx hd
  · exact dec_ext (hx.withCtx []) hd

theorem DecAt.withCtx {st : Store} (hwf : st.WF) {h : Handle} {v : BV} (hd : DecAt st h v) (G : List Handle) : DecAt (st.withCtx G) h v := by
  unfold DecAt at hd ⊢
  split at hd
  · rename_i hv
    cases v with
    | s x => exact hd
    | n x => show (st.withCtx G).decodeN h = _; rw [decodeN_withCtx]; exact hd
    | l x => show (st.withCtx G).decodeL h = _; rw [decodeL_withCtx]; exact hd
    | ls x => show (st.withCtx G).decodeLs h = _; rw [decodeLs_withCtx]; exact hd
    | e x => exact decode_closed' hwf hd hv
    | r x => exact hd
  · exact hd

/-- **THE PIN VIEW**: the H area's u32 cells `hs` (at `S + 8192`) stand, in the store `st`, for every slot of the
pinned table. -/
def PinsOK (st : Store) (hs : List (BitVec 32)) : Prop :=
  hs.length = cBIH ∧ ∀ i v, gH i = some v → DecAt st (hs.getD i 0#32).toNat v

/-- The store grew (M1's `Ext`): the view is kept (a handle's decode is kept). -/
theorem PinsOK.ext {st st' : Store} (hx : Store.Ext st st') {hs : List (BitVec 32)} (h : PinsOK st hs) :
    PinsOK st' hs :=
  ⟨h.1, fun i v hv => (h.2 i v hv).ext hx⟩

/-- **The pin view says nothing of what is open now.** -/
theorem PinsOK.withCtx {st : Store} (hwf : st.WF) {hs : List (BitVec 32)} (h : PinsOK st hs) (G : List Handle) : PinsOK (st.withCtx G) hs :=
  ⟨h.1, fun i v hv => (h.2 i v hv).withCtx hwf G⟩

/-- Where nothing is open every slot decodes to its value. -/
theorem PinsOK.dec {st : Store} (hc : st.ctx = []) {hs : List (BitVec 32)} (h : PinsOK st hs) {i : Nat} {v : BV} (hv : gH i = some v) :
    Dec st (hs.getD i 0#32).toNat v := (decAt_closed hc).1 (h.2 i v hv)

/-! ## The slots, by kind -/

/-- The name in a slot value. -/
def nOf : Option BV → Option Name
  | some (.n x) => some x
  | _ => none

/-- The term in a slot value. -/
def eOf : Option BV → Option Expr
  | some (.e x) => some x
  | _ => none

/-- The number in a slot value. -/
def rOf : Option BV → Option Nat
  | some (.r x) => some x
  | _ => none

theorem gN_eq (H : Nat → Option BV) (i : Nat) : gN H i = nOf (rdS H i) := rfl
theorem gE_eq (H : Nat → Option BV) (i : Nat) : gE H i = eOf (rdS H i) := rfl
theorem gR_eq (H : Nat → Option BV) (i : Nat) : gR H i = rOf (rdS H i) := rfl
theorem rdS_eq (H : Nat → Option BV) (i : Nat) : rdS H i = if i < cBIH then H i else none := rfl

theorem nOf_some {o : Option BV} {x : Name} (h : nOf o = some x) : o = some (.n x) := by
  rcases o with _ | v
  · simp [nOf] at h
  · cases v <;> simp [nOf] at h; subst h; rfl

theorem eOf_some {o : Option BV} {x : Expr} (h : eOf o = some x) : o = some (.e x) := by
  rcases o with _ | v
  · simp [eOf] at h
  · cases v <;> simp [eOf] at h; subst h; rfl

theorem rOf_some {o : Option BV} {x : Nat} (h : rOf o = some x) : o = some (.r x) := by
  rcases o with _ | v
  · simp [rOf] at h
  · cases v <;> simp [rOf] at h; subst h; rfl

/-- A slot read that gives `some v` is the slot `i` of `H`. -/
theorem rdS_some {H : Nat → Option BV} {i : Nat} {v : BV} (h : rdS H i = some v) : H i = some v := by
  rw [rdS_eq] at h
  by_cases hlt : i < cBIH
  · simpa only [hlt, ↓reduceIte] using h
  · simp [hlt] at h

/-- A name slot: under the view, the cell decodes to the slot's name. -/
theorem PinsOK.name {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) {i : Nat} {x : Name}
    (hi : gN gH i = some x) : st.decodeN (hs.getD i 0#32).toNat = some x := by
  have hv : gH i = some (.n x) := by
    rw [gN_eq] at hi
    exact rdS_some (nOf_some hi)
  exact h.2 i _ hv

/-- A term slot without a variable. -/
theorem PinsOK.expr {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) {i : Nat} {x : Expr}
    (hi : gE gH i = some x) (hx : x.hasFvar = false := by first | rfl | decide) : st.decodeE (hs.getD i 0#32).toNat = some x := by
  have hv : gH i = some (.e x) := by
    rw [gE_eq] at hi
    exact rdS_some (eOf_some hi)
  exact (h.2 i _ hv).dec hx

/-- A raw slot: the cell holds the number. -/
theorem PinsOK.raw {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) {i : Nat} {x : Nat}
    (hi : gR gH i = some x) : (hs.getD i 0#32).toNat = x := by
  have hv : gH i = some (.r x) := by
    rw [gR_eq] at hi
    exact rdS_some (rOf_some hi)
  exact h.2 i _ hv

/-! ## The well-known names and the basis blocks of the pinned table (from `wkG gH = some wkExpected`) -/

theorem wkG_eq (H : Nat → Option BV) : wkG H = (do
    let names ← WkN.all.mapM fun k => gN H k.idx
    let nA ← gN H 65
    let lZ ← gL H 66
    let bs ← blocksG H 0 basisSizes
    let ql ← recsG H 16 2
    let cs ← (List.range 8).mapM fun c => certG H (certBase c)
    pure ⟨names, nA, lZ, bs, ql, cs⟩) := rfl

theorem wkExpected_eq : wkExpected = ⟨WkN.all.map (·.name), .anonymous, .zero, basisKinds.map BasisKind.decls,
    quotLiftedPins, natDivModNames.map divModCertStmts⟩ := rfl

/-- The two parts of the pinned view this group reads: the well-known names (`k` at the slot `k.idx`) and the basis
blocks. -/
theorem gH_parts : (WkN.all.mapM fun k => gN gH k.idx) = some (WkN.all.map (·.name)) ∧
    blocksG gH 0 basisSizes = some (basisKinds.map BasisKind.decls) := by
  have h := wkG_gH
  rw [wkG_eq] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨names, hn, nA, -, lZ, -, bs, hbs, ql, -, cs, -, heq⟩ := h
  rw [wkExpected_eq] at heq
  simp only [WKV.mk.injEq] at heq
  exact ⟨heq.1 ▸ hn, heq.2.2.2.1 ▸ hbs⟩

/-- **The slot `k.idx` holds the well-known name `k`.** -/
theorem gN_wk (k : WkN) : gN gH k.idx = some k.name := mapM_map_mem gH_parts.1 k (wkN_mem_all k)

/-- The first 16 slots are the reserved basis names, in con-leche's order. -/
theorem reserved_idx : ∀ i < 16, (WkN.reservedBasisNames[i]?).map (·.idx) = some i := by decide

/-- **The reserved names' slots** 0..15 (`basis_reserved`'s 16 compares, R0 `BI_N_EQ` 8192 .. `BI_N_QUOT_SOUND` 8252). -/
theorem gN_reserved {i : Nat} (hi : i < 16) : gN gH i = reservedBasisNames[i]? := by
  obtain ⟨k, hk, hi'⟩ := Option.map_eq_some_iff.1 (reserved_idx i hi)
  rw [← wkN_reservedBasisNames_name, List.getElem?_map, hk, ← hi']
  exact gN_wk k

/-- Under the view, the cells 0..15 decode to the reserved names. -/
theorem PinsOK.reserved {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) {i : Nat} {x : Name}
    (hx : reservedBasisNames[i]? = some x) : st.decodeN (hs.getD i 0#32).toNat = some x := by
  have hi : i < 16 := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    have hl : reservedBasisNames.length = 16 := rfl
    omega
  exact h.name (by rw [gN_reserved hi, hx])

theorem blocksG_nil (H : Nat → Option BV) (r : Nat) : blocksG H r [] = some [] := rfl

theorem blocksG_cons (H : Nat → Option BV) (r n : Nat) (ns : List Nat) :
    blocksG H r (n :: ns) = (recsG H r n).bind fun b => (blocksG H (r + n) ns).bind fun bs => some (b :: bs) := rfl

/-- **The basis blocks**: the records of each of the four inductive basis kinds (and the quotient's) at its first
record. -/
theorem gH_basis : recsG gH 0 3 = some BasisKind.eqK.decls ∧ recsG gH 3 4 = some BasisKind.natK.decls ∧
    recsG gH 7 2 = some BasisKind.emptyK.decls ∧ recsG gH 9 2 = some BasisKind.falseK.decls ∧
    recsG gH 11 5 = some BasisKind.quotK.decls := by
  have h := gH_parts.2
  rw [show basisSizes = [3, 4, 2, 2, 5] from rfl, show basisKinds = [.eqK, .natK, .emptyK, .falseK, .quotK] from rfl,
    blocksG_cons, blocksG_cons, blocksG_cons, blocksG_cons, blocksG_cons, blocksG_nil] at h
  simp only [List.map, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨b0, h0, bs0, ⟨b1, h1, bs1, ⟨b2, h2, bs2, ⟨b3, h3, bs3, ⟨b4, h4, bs4, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, heq⟩ := h
  simp only [List.cons.injEq] at heq
  obtain ⟨e0, e1, e2, e3, e4, -⟩ := heq
  exact ⟨e0 ▸ h0, e1 ▸ h1, e2 ▸ h2, e3 ▸ h3, e4 ▸ h4⟩

/-- A successful `mapM` in `Option` keeps the length. -/
theorem mapM_some_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | x :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [mapM_some_length hbs]

/-- Record `j` of a run of records. -/
theorem recsG_get {H : Nat → Option BV} {r n : Nat} {cs : List ConstantInfo} (h : recsG H r n = some cs) {j : Nat}
    {c : ConstantInfo} (hj : cs[j]? = some c) : recG H (recBase (r + j)) = some c := by
  have hjn : j < n := by
    have hl := mapM_some_length h
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_range] at hl; omega
  obtain ⟨b, hb, hr⟩ := mapM_getElem? h (List.getElem?_range hjn)
  rw [hj] at hr; cases hr; exact hb

/-! ## The pinned records -/

end ConLecheX86.Prove.F9.Pin
