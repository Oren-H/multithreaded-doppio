import ConLecheX86.Prove.Env.View

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap SepProp

namespace ConLecheX86.Prove.Env

def EnvCellsR (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

/-- **The `S_ENV_TOP` word first**: `EnvCells S e = (S + 1256 ↦ eb + 8 et) ∗ EnvCellsR S e`. -/
theorem EnvCells_top (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = (((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗ EnvCellsR S e) := by
  unfold EnvCells EnvCellsR
  rw [sepConj_left_comm]

/-- **A name node's word lies inside the arena words**: `h + 2 < |img.ws|` (a name occupies at least 3 words,
`Store.WF.span`, and the arena list is the capacity, `ArenaOK.len`). -/
theorem name_word_lt {st : Store} {img : StoreImg} {h : Handle} {v : NodeN} (hok : StoreImgOK st img)
    (hn : st.node? h = some (.n v)) : h + 2 < img.ws.length := by
  unfold Store.node? at hn
  cases hent : st.nodes[h]? with
  | none => rw [hent] at hn; simp at hn
  | some ent =>
    rw [hent] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    have hsp := (hok.wf.span h ent hent).2
    have hw : 3 ≤ ent.node.words := by
      rw [hn]; cases v <;> simp [Node.words]
    have htl := hok.wf.top_le
    have hlen := hok.arena.len
    calc h + 2 < h + 3 := Nat.lt_succ_self _
      _ ≤ h + ent.node.words := Nat.add_le_add_left hw h
      _ ≤ st.top := hsp
      _ ≤ st.cap := htl
      _ = img.ws.length := hlen.symm

theorem chain_lt (nm i : Nat) : chain nm i < SLOTS := Nat.mod_lt _ (by decide)

/-- The next slot of the chain: `(chain nm i + 1) % 2^21 = chain nm (i + 1)`. -/
theorem chain_succ (nm i : Nat) : (chain nm i + 1) % SLOTS = chain nm (i + 1) := by
  simp only [chain, SLOTS]; omega

theorem chain_zero (nm : Nat) : chain nm 0 = nm % SLOTS := by
  simp only [chain, SLOTS]; omega

/-- The CREC kind code of a constant record. -/
def ckOf : CInfoH → Nat
  | .axiomInfo _ => 1
  | .defnInfo .. => 2
  | .thmInfo _ => 3
  | .indInfo .. => 4
  | .ctorInfo .. => 5
  | .recInfo .. => 6

/-- **The kind byte of a decoded CREC is its constant's kind code** (so `kindOf = CK_x` iff the constant is of
kind x: `ckOf` is injective on the six constructors). -/
theorem CRecOK.kind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : CRecOK ws lim o c) :
    kindOf ws o = ckOf c := by
  have hk := h.2.2.2.2
  unfold kindOf
  cases c <;> simp only [KindAt] at hk <;> simp only [ckOf] <;>
    first | exact hk | exact hk.1

theorem ckOf_eq_defn {c : CInfoH} : ckOf c = 2 ↔ ∃ v x hint, c = .defnInfo v x hint := by
  cases c <;> simp [ckOf]
theorem ckOf_eq_ind {c : CInfoH} : ckOf c = 4 ↔ ∃ v caps, c = .indInfo v caps := by
  cases c <;> simp [ckOf]
theorem ckOf_eq_ctor {c : CInfoH} : ckOf c = 5 ↔ ∃ v np nf ind, c = .ctorInfo v np nf ind := by
  cases c <;> simp [ckOf]
theorem ckOf_eq_rec {c : CInfoH} : ckOf c = 6 ↔ ∃ v mI rP isK rules, c = .recInfo v mI rP isK rules := by
  cases c <;> simp [ckOf]

/-- An address `b + 8o` inside an area that lies above 0 and does not wrap is not 0. -/
theorem addr_ne_zero {b : BitVec 64} {len o : Nat} (hg : 0 < b.toNat ∧ b.toNat + 8 * len < 2 ^ 64)
    (ho : o < len) : b + BitVec.ofNat 64 (8 * o) ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero] at this
  rw [Nat.mod_eq_of_lt (by omega : 8 * o < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- As `addr_ne_zero`, for an area that may end exactly at `2 ^ 64` (the ENV area is the last area of the
region, so `EnvRep.eb_geom`'s second conjunct is `≤`; an address of a CREC is still strictly inside it). -/
theorem addr_ne_zero_le {b : BitVec 64} {len o : Nat} (hg : 0 < b.toNat ∧ b.toNat + 8 * len ≤ 2 ^ 64)
    (ho : o < len) : b + BitVec.ofNat 64 (8 * o) ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero] at this
  rw [Nat.mod_eq_of_lt (by omega : 8 * o < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem CRecAt.rax_ne_zero {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hr : EnvRep st V img e) (h : CRecAt e c rax rdx) : rax ≠ 0#64 := by
  obtain ⟨o, ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩⟩ := h
  · exact addr_ne_zero_le hr.eb_geom (by have := hc.1; have := hr.et_le; omega)
  · exact addr_ne_zero hr.rb_geom (by have := hc.1; have := hr.rt_le; omega)

/-- A found table's address is not 0. -/
theorem TableAt.rax_ne_zero {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} {t : ProjTableH}
    {rax rdx rcx : BitVec 64} (hr : EnvRep st V img e) (h : TableAt e t rax rdx rcx) : rax ≠ 0#64 := by
  obtain ⟨o, p, c, -, -, rfl, -, -, -, -, -, hb, -⟩ := h
  exact addr_ne_zero_le hr.eb_geom (by unfold tableWords at hb; have := hr.et_le; omega)

/-- OVLMAP after `j` pushes has `2^21` slots (shared by the find, push and pop proofs). -/
theorem mapAt_length (e : EnvImg) : ∀ j, (mapAt e j).length = SLOTS
  | 0 => by simp [mapAt]
  | j + 1 => by rw [mapAt, List.length_set, mapAt_length e j]

end ConLecheX86.Prove.Env
