import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M4b.Proof.GenRec
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.WalkPureAux
open ConLecheX86.Link.Ind

namespace ConLecheX86.F2.Prove.F9.CrRun
open_if_ns ConLecheX86.Prove.F9.CrRun

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem bind_apply {α β : Type} (x : AM σ α) (f : α → AM σ β) (s : σ) :
    (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl

theorem getStore_bind {α : Type} (f : Store → AM σ α) (s : σ) :
    ((Ind.getStore : AM σ Store) >>= f) s = f (IndCtx.store s) s := rfl

/-! ## A live expression node's handle is below `2^32` -/

/-- Every entry lies inside `[1, top)` and the capacity is at most `2^32` (`Store.WF`), so the handle of a
live expression node is below `2^32`: fuel bound needs no hypothesis of its own. -/
theorem lt32 {st : Store} (hwf : st.WF) {h : Handle} {w : NodeE} (hv : st.viewE? h = some w) :
    h < 2 ^ 32 := by
  have hn := node_of_viewE hv
  unfold Store.node? at hn
  obtain ⟨ent, he, hent⟩ := Option.map_eq_some_iff.mp hn
  have hs := hwf.span h ent he
  have h3 : 3 ≤ ent.node.words := by rw [hent]; exact words_e_ge w
  have ht := hwf.top_le
  have hc := hwf.cap_le
  simp only [Handle] at *
  omega

/-! ## Interning a name the store already holds, in forward form -/

/-- An intern of a node the store already holds: the node's handle, the state as it was. -/
theorem intern_fixed (hsg : ∀ (s : σ), IndCtx.setStore s (IndCtx.store s) = s) {s : σ} {v : Node}
    {h : Handle} (hwf : (IndCtx.store s).WF) (hn : (IndCtx.store s).node? h = some v) :
    (Ind.internF2 v : AM σ Handle) s = .ok (h, s) := by
  have hidx : (IndCtx.store s).index[v]? = some h := (hwf.index v h).mpr hn
  have hi : (IndCtx.store s).intern2 v = some (h, IndCtx.store s) := by
    unfold Store.intern2; rw [hidx]
  unfold Ind.internF2
  rw [getStore_bind, hi]
  show Except.ok (h, IndCtx.setStore s (IndCtx.store s)) = Except.ok (h, s)
  rw [hsg]

/-- A name the store already holds, interned: its handle, the state as it was. -/
theorem internName_fixed (hsg : ∀ (s : σ), IndCtx.setStore s (IndCtx.store s) = s) :
    ∀ (n : Name) {s : σ} {h : Handle}, (IndCtx.store s).WF →
      (IndCtx.store s).decodeN h = some n → (Ind.internNameF2 n : AM σ Handle) s = .ok (h, s)
  | .anonymous, s, h, hwf, hd => by
    have hv := ConLecheX86.Link.decodeN_inv hd
    rw [Ind.internNameF2]
    exact intern_fixed hsg hwf (ConLecheX86.Link.node?_of_viewN hv)
  | .str pre x, s, h, hwf, hd => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := ConLecheX86.Link.decodeN_inv hd
    rw [Ind.internNameF2]
    simp only [bind_apply, internName_fixed hsg pre hwf hp, ok_bind, Ind.internSF2,
      intern_fixed hsg hwf (ConLecheX86.Link.node?_of_viewS hx), Ind.internNNodeF2]
    exact intern_fixed hsg hwf (ConLecheX86.Link.node?_of_viewN hv)
  | .num pre k, s, h, hwf, hd => by
    obtain ⟨ph, hv, -, hp⟩ := ConLecheX86.Link.decodeN_inv hd
    rw [Ind.internNameF2]
    simp only [bind_apply, internName_fixed hsg pre hwf hp, ok_bind, Ind.internNNodeF2]
    exact intern_fixed hsg hwf (ConLecheX86.Link.node?_of_viewN hv)

/-- A well-known name of the table, interned: its handle, the state as it was. -/
theorem internWk_fixed (hsg : ∀ (s : σ), IndCtx.setStore s (IndCtx.store s) = s) {s : σ} {wk : Wk}
    (hwf : (IndCtx.store s).WF) (hwk : WkOK (IndCtx.store s) wk) (k : WkN) :
    (Ind.internNameF2 k.name : AM σ Handle) s = .ok (wk.get k, s) :=
  internName_fixed hsg k.name hwf (hwk k)

/-- The environment view's lookup is a read. -/
theorem find_fixed {s : σ} {fe : EnvV} {n : Handle} :
    (fe.find? n : AM σ (Option CInfoH)) s = .ok (EnvV.findV (IndCtx.store s) fe n, s) := rfl

/-- `view_run` without the `StateT.run` wrapper (the two sides are the same function). -/
theorem view_fixed {s : σ} {h : Handle} {w : NodeE}
    (hv : (IndCtx.store s).viewE? h = some w) : (Ind.view (σ := σ) h) s = .ok (w, s) :=
  view_run hv

/-! ## At the tier's context on `RState` (what the knot's bridges use) -/

/-- `hsg` at the tier's context: `{ s with store := s.store } = s`. -/
theorem hsg_T (T : ConLecheX86.F2.Prove.F11.TierI) (s : RState) :
    T.I.setStore s (T.I.store s) = s := by
  rw [T.setStore_eq, T.store_eq]

end ConLecheX86.F2.Prove.F9.CrRun
