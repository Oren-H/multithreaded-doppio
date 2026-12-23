import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Base

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-- **A name node's word lies inside the arena units**: `h + 5 < |img.us|` (word 2, units `h + 4`, `h + 5`; a name
occupies at least 6 units, `Store.WF2.span`, and the arena list is the capacity, `ArenaOK2.len`). -/
theorem name_word_lt {st : Store} {img : StoreImg2} {h : Handle} {v : NodeN} (hok : StoreImgOK2 st img)
    (hn : st.node? h = some (.n v)) : h + 5 < img.us.length := by
  unfold Store.node? at hn
  cases hent : st.nodes[h]? with
  | none => rw [hent] at hn; simp at hn
  | some ent =>
    rw [hent] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    have hsp := (hok.wf2.span h ent hent).2
    have hw : 6 ≤ ent.node.units := by
      rw [hn]; cases v <;> simp [Node.units, Node.small, Node.words]
    have htl := hok.wf2.top_le
    have hlen := hok.arena.len
    calc h + 5 < h + 6 := Nat.lt_succ_self _
      _ ≤ h + ent.node.units := Nat.add_le_add_left hw h
      _ ≤ st.top := hsp
      _ ≤ st.cap := htl
      _ = img.us.length := hlen.symm

theorem CRecAt.rax_ne_zero {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hr : EnvRep st V img e) (h : ConLecheX86.Prove.Env.CRecAt e c rax rdx) : rax ≠ 0#64 := by
  obtain ⟨o, ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩⟩ := h
  · exact ConLecheX86.Prove.Env.addr_ne_zero_le hr.eb_geom (by have := hc.1; have := hr.et_le; omega)
  · exact ConLecheX86.Prove.Env.addr_ne_zero hr.rb_geom (by have := hc.1; have := hr.rt_le; omega)

/-- A found table's address is not 0. -/
theorem TableAt.rax_ne_zero {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {t : ProjTableH}
    {rax rdx rcx : BitVec 64} (hr : EnvRep st V img e) (h : ConLecheX86.Prove.Env.TableAt e t rax rdx rcx) : rax ≠ 0#64 := by
  obtain ⟨o, p, c, -, -, rfl, -, -, -, -, -, hb, -⟩ := h
  exact ConLecheX86.Prove.Env.addr_ne_zero_le hr.eb_geom (by unfold ConLecheX86.Prove.Env.tableWords at hb; have := hr.et_le; omega)

end ConLecheX86.F2.Prove.Env
