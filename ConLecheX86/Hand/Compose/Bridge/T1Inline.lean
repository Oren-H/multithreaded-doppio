import ConLecheX86.F2.Compose.Bridge.KeptGet
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.Infer.T1InlineK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7.Infer.Entry

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

variable {V : ConLecheX86.F2.Prove.F7.KView}

variable [XHost] {L2 : ConLecheX86.Model.Lim2}

/-- **The knot view's T1 read for `infer`'s inline probe**, at a view with a kept-table relation and a fresh-env
relation (the pieces of `typeGetK_of_meets`). -/
theorem t1Inline_of (K : KeptKRel L2 V) (F : FreshEnv L2 V K) :
    ConLecheX86.F2.Prove.F7.Infer.Entry.T1Inline V (fun fe e h => probeU fe e .infer h) := by
  intro S B lim φ fe x σ h M hrep hlive hacc
  have hn := ovl_n_iff K F hrep
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨-, hlen3, hcap, -, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨-, hB, -, -, -⟩, -, -, -, hka⟩ := hacc
  obtain ⟨-, -, -, -, ht1, -⟩ := K.acc hka
  have hE := live_isE hlive
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  have hsok := hkr.t12.side1.ok
  have hsm := ConLecheX86.F2.Prove.Kept.smallU_eq hsi hE
  have hl := ConLecheX86.Prove.Kept.get_eq hlr hh32 (sid_lt false .infer)
  have h6 : σ.getL (Slot.infer.sid false) h ≠ some 0 := fun h0 =>
    (ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi (llive_get K hkept _ _ _ h0)).1 rfl
  have hval := ConLecheX86.F2.Prove.Kept.link_type_get (x := typeArgs K F x false h) hkr.t12 hkr.x hE hsm hh32
    hn hl h6
  have hrun : probeU fe false .infer h σ = .ok ((σ.getU false .infer h).or
      (if !fe.ovl.isEmpty then σ.getL (Slot.infer.sid false) h else none), σ) := by
    rw [probeU_run]
    cases σ.getU false .infer h <;> rfl
  refine ⟨typeArgs K F x false h, typeFrame K F S B x lim φ M, ?_, rfl, rfl, by dsimp only [typeArgs]; omega,
    fun hs => ConLecheX86.F2.Prove.Kept.len5_of_isE hsi hE (by rw [← hsm]; exact hs),
    by dsimp only [typeArgs]; omega, hsok, (F.ovl _ _).isLt, RdOK.of_wr hB, ?_, ?_, ?_⟩
  · rw [← pre_type K F S B x lim φ false h M, emp_sepConj]
  · dsimp only [typeArgs]
    first
      | exact RdOK.of_wr ht1
      | (rw [hsok.len]; exact RdOK.of_wr ht1)
  · intro hp
    have hres : ConLecheX86.F2.Prove.Kept.TypeGet.res (typeArgs K F x false h) =
        ConLecheX86.F2.Prove.Kept.TypeGet.plain (typeArgs K F x false h) := by
      unfold ConLecheX86.F2.Prove.Kept.TypeGet.res
      rw [if_neg Bool.false_ne_true, if_pos hp]
    have hd : dec32 (ConLecheX86.F2.Prove.Kept.TypeGet.plain (typeArgs K F x false h)) =
        some (ConLecheX86.F2.Prove.Kept.TypeGet.plain (typeArgs K F x false h)) := by
      unfold dec32
      rw [if_neg hp]
    rw [hres, hd] at hval
    refine ⟨?_, probe_live (K.live hkept) (llive_get K hkept) hval.symm⟩
    show probeU fe false .infer h σ = _
    rw [hrun, ← hval]
  · intro hp hn0
    have hres : ConLecheX86.F2.Prove.Kept.TypeGet.res (typeArgs K F x false h) = 0 := by
      unfold ConLecheX86.F2.Prove.Kept.TypeGet.res
      rw [if_neg Bool.false_ne_true, if_neg (fun h' => h' hp), if_pos hn0]
    rw [hres] at hval
    show probeU fe false .infer h σ = _
    rw [hrun, ← hval]
    rfl

/-- **The knot view's T1 read for `infer`'s inline probe, with the model's lasting kept type**: `t1Inline_of`'s ghost, and at the
same ghost T1's plain read is `keptTypeH false`. -/
theorem t1InlineK_of (K : KeptKRel L2 V) (F : FreshEnv L2 V K) :
    ConLecheX86.F2.Prove.F7.Infer.Entry.T1InlineK V (fun fe e h => probeU fe e .infer h) := by
  intro S B lim φ fe x σ h M hrep hlive hacc
  have hn := ovl_n_iff K F hrep
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨-, hlen3, hcap, -, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨-, hB, -, -, -⟩, -, -, -, hka⟩ := hacc
  obtain ⟨-, -, -, -, ht1, -⟩ := K.acc hka
  have hE := live_isE hlive
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  have hsok := hkr.t12.side1.ok
  have hsm := ConLecheX86.F2.Prove.Kept.smallU_eq hsi hE
  have hl := ConLecheX86.Prove.Kept.get_eq hlr hh32 (sid_lt false .infer)
  have h6 : σ.getL (Slot.infer.sid false) h ≠ some 0 := fun h0 =>
    (ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi (llive_get K hkept _ _ _ h0)).1 rfl
  have hval := ConLecheX86.F2.Prove.Kept.link_type_get (x := typeArgs K F x false h) hkr.t12 hkr.x hE hsm hh32
    hn hl h6
  have hrun : probeU fe false .infer h σ = .ok ((σ.getU false .infer h).or
      (if !fe.ovl.isEmpty then σ.getL (Slot.infer.sid false) h else none), σ) := by
    rw [probeU_run]
    cases σ.getU false .infer h <;> rfl
  refine ⟨typeArgs K F x false h, typeFrame K F S B x lim φ M, ⟨?_, rfl, rfl, by dsimp only [typeArgs]; omega,
    fun hs => ConLecheX86.F2.Prove.Kept.len5_of_isE hsi hE (by rw [← hsm]; exact hs),
    by dsimp only [typeArgs]; omega, hsok, (F.ovl _ _).isLt, RdOK.of_wr hB, ?_, ?_, ?_⟩, ?_⟩
  · rw [← pre_type K F S B x lim φ false h M, emp_sepConj]
  · dsimp only [typeArgs]
    first
      | exact RdOK.of_wr ht1
      | (rw [hsok.len]; exact RdOK.of_wr ht1)
  · intro hp
    have hres : ConLecheX86.F2.Prove.Kept.TypeGet.res (typeArgs K F x false h) =
        ConLecheX86.F2.Prove.Kept.TypeGet.plain (typeArgs K F x false h) := by
      unfold ConLecheX86.F2.Prove.Kept.TypeGet.res
      rw [if_neg Bool.false_ne_true, if_pos hp]
    have hd : dec32 (ConLecheX86.F2.Prove.Kept.TypeGet.plain (typeArgs K F x false h)) =
        some (ConLecheX86.F2.Prove.Kept.TypeGet.plain (typeArgs K F x false h)) := by
      unfold dec32
      rw [if_neg hp]
    rw [hres, hd] at hval
    refine ⟨?_, probe_live (K.live hkept) (llive_get K hkept) hval.symm⟩
    show probeU fe false .infer h σ = _
    rw [hrun, ← hval]
  · intro hp hn0
    have hres : ConLecheX86.F2.Prove.Kept.TypeGet.res (typeArgs K F x false h) = 0 := by
      unfold ConLecheX86.F2.Prove.Kept.TypeGet.res
      rw [if_neg Bool.false_ne_true, if_neg (fun h' => h' hp), if_pos hn0]
    rw [hres] at hval
    show probeU fe false .infer h σ = _
    rw [hrun, ← hval]
    rfl
  · have hg := ConLecheX86.F2.Prove.Kept.plain_getU (x := typeArgs K F x false h) hkr.t12 hE hsm
    have hk : keptTypeH false h σ = .ok (dec32 (ConLecheX86.F2.Prove.Kept.TypeGet.plain (typeArgs K F x false h)), σ) := by
      show (Except.ok (((σ.memos false).get .infer).get? h, σ) : Except _ _) = _
      exact congrArg (fun o => (Except.ok (o, σ) : Except _ (Option Handle × RState))) hg.symm
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rw [hk]; unfold dec32; rw [if_neg hp]
    · rw [hk]; unfold dec32; rw [if_pos hp]

end ConLecheX86.F2.Compose.Bridge.Kept
