import ConLecheX86.F2.Prove.F10.BiInit.MakerModel
import ConLecheX86.F2.Prove.F10.BiInit.Common
import ConLecheX86.F2.Prove.F10.BiInit.Cuts
import ConLecheX86.F2.Prove.F10.BiInit.Step
import ConLecheX86.Prove.F10.BiInit.StepMk
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.BiInit
open_if_ns ConLecheX86.Prove.F10.BiInit

variable {T : BiTabs}

theorem slot_of_rd {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) {i : Nat} {h : Handle}
    (hh : rdS c.r.H i = some h) : (c.hs.getD i 0).toNat = h := by
  unfold rdS at hh
  split at hh
  · exact hinv.hrel.2 i h hh
  · cases hh

theorem slotE_of_ghost {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) {i : Nat} {e : Expr}
    (hv : gE c.g.H i = some e) : ∃ h, rdS c.r.H i = some h ∧ c.r.st.decodeE h = some e ∧ (c.hs.getD i 0).toNat = h := by
  obtain ⟨h, hh, hd⟩ := rel_gE hinv.rel hv
  exact ⟨h, hh, hd, slot_of_rd hinv hh⟩

theorem slotN_of_ghost {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) {i : Nat} {e : Name}
    (hv : gN c.g.H i = some e) : ∃ h, rdS c.r.H i = some h ∧ c.r.st.decodeN h = some e ∧ (c.hs.getD i 0).toNat = h := by
  obtain ⟨h, hh, hd⟩ := rel_gN hinv.rel hv
  exact ⟨h, hh, hd, slot_of_rd hinv hh⟩

theorem slotL_of_ghost {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) {i : Nat} {e : Level}
    (hv : gL c.g.H i = some e) : ∃ h, rdS c.r.H i = some h ∧ c.r.st.decodeL h = some e ∧ (c.hs.getD i 0).toNat = h := by
  obtain ⟨h, hh, hd⟩ := rel_gL hinv.rel hv
  exact ⟨h, hh, hd, slot_of_rd hinv hh⟩

theorem slotLs_of_ghost {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) {i : Nat} {e : List Level}
    (hv : gLs c.g.H i = some e) :
    ∃ h, rdS c.r.H i = some h ∧ c.r.st.decodeLs h = some e ∧ (c.hs.getD i 0).toNat = h := by
  obtain ⟨h, hh, hd⟩ := rel_gLs hinv.rel hv
  exact ⟨h, hh, hd, slot_of_rd hinv hh⟩

theorem slotS_of_ghost {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) {i : Nat} {e : String}
    (hv : gS c.g.H i = some e) : ∃ h, rdS c.r.H i = some h ∧ c.r.st.decodeS h = some e ∧ (c.hs.getD i 0).toNat = h := by
  obtain ⟨h, hh, hd⟩ := rel_gS hinv.rel hv
  exact ⟨h, hh, hd, slot_of_rd hinv hh⟩

/-- **APP's model step** (op 13), from the ghost's: both slots are defined expressions; after `mkApp` the step
writes its handle to `dst`. -/
theorem app_model {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) (hkN : k < x.ws.length)
    (hop : (decStep (x.mws.getD k 0)).op = 13) :
    ∃ hf ha, (c.hs.getD (decStep (x.mws.getD k 0)).a 0).toNat = hf ∧
      (c.hs.getD (decStep (x.mws.getD k 0)).b 0).toNat = ha ∧
      (c.r.st.decodeE hf).isSome ∧ (c.r.st.decodeE ha).isSome ∧
      ∀ h st', c.r.st.mkApp2 hf ha = some (h, st') →
        stepHMkF2 x.bs c.r (decStep (x.mws.getD k 0)) =
          some { c.r with st := st', H := upd c.r.H (decStep (x.mws.getD k 0)).dst h } := by
  obtain ⟨g', hg, -⟩ := ghost_step hinv hkN
  generalize decStep (x.mws.getD k 0) = s at hg hop ⊢
  obtain ⟨op, dst, a, b⟩ := s
  simp only at hop
  subst hop
  unfold stepG at hg
  by_cases hd : cBIH ≤ dst
  · simp only [hd, ↓reduceIte] at hg; cases hg
  simp only [hd, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨f, hf, e, he, -⟩ := hg
  obtain ⟨h1, hh1, hd1, hs1⟩ := slotE_of_ghost hinv hf
  obtain ⟨h2, hh2, hd2, hs2⟩ := slotE_of_ghost hinv he
  refine ⟨h1, h2, hs1, hs2, by rw [hd1]; rfl, by rw [hd2]; rfl, fun h st' hmk => ?_⟩
  unfold stepHMkF2
  simp only [hd, ↓reduceIte, hh1, hh2, hmk, Option.bind_eq_bind, Option.bind_some, Option.map_some]

end ConLecheX86.F2.Prove.F10.BiInit
