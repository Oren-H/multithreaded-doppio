import ConLecheX86.F2.Compose.Bridge.KeptWcore
import ConLecheX86.Hand.Prove.F7.WcT2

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

/-- **The knot view's plain whnfCore read for `whnf_core`'s inline probe**, at a view with a kept-table relation
and a fresh-env relation (the pieces of `wgetK_of_meets`). -/
theorem wcT2_of (K : KeptKRel L2 V) (F : FreshEnv L2 V K) :
    ConLecheX86.Hand.Prove.F7.WcT2.WcT2 V (fun fe e => probeU fe e .whnfCore) := by
  intro S B lim φ fe x σ h M hrep hlive hfv hacc
  have hn := ovl_n_iff K F hrep
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨-, hlen3, hcap, -, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨-, hB, -, -, -⟩, -, -, -, hka⟩ := hacc
  obtain ⟨-, -, -, -, -, -, hs2⟩ := K.acc hka
  have hE := live_isE hlive
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  have hside : T2OK (K.t2m x.kept) := ⟨hkr.t12.side2.ok, hkr.t12.sh2⟩
  have hsm := ConLecheX86.F2.Prove.Kept.smallU_eq hsi hE
  have hl := ConLecheX86.Prove.Kept.get_eq hlr hh32 (sid_lt false .whnfCore)
  have h6 : σ.getL (Slot.whnfCore.sid false) h ≠ some 0 := fun h0 =>
    (ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi (llive_get K hkept _ _ _ h0)).1 rfl
  have hval := ConLecheX86.F2.Prove.Kept.link_wcore_get (x := wgArgs K F x false h) hkr.t12 hkr.x hE hfv hsm hh32
    hn hl h6
  have hrun : probeU fe false .whnfCore h σ = .ok ((σ.getU false .whnfCore h).or
      (if !fe.ovl.isEmpty then σ.getL (Slot.whnfCore.sid false) h else none), σ) := by
    rw [ConLecheX86.Prove.F7.WhnfCore.probeU_run]
    have hq : ((σ.memos false).get .whnfCore).get? h = σ.getU false .whnfCore h := rfl
    rw [hq]
    cases σ.getU false .whnfCore h <;> rfl
  refine ⟨wgArgs K F x false h, M ∗ wgFrame K F S B x lim φ, ?_, rfl, rfl, rfl, by dsimp only [wgArgs]; lia,
    fun hs => h5_lt_of_E hsi hE hs, by dsimp only [wgArgs]; lia, hside, (F.ovl _ _).isLt, hB,
    ?_, ?_, ?_⟩
  · have e := pre_wget K F S B x lim φ false h M (ovl_len K F hrep).2
    rw [emp_sepConj] at e
    rw [e]
    ac_rfl
  · dsimp only [wgArgs]
    first
      | exact RdOK.of_wr hs2
      | (rw [hside.len]; exact RdOK.of_wr hs2)
  · intro hp
    have hres : ConLecheX86.F2.Prove.Kept.WcoreGet.res (wgArgs K F x false h) =
        ConLecheX86.F2.Prove.Kept.WcoreGet.plain (wgArgs K F x false h) :=
      ConLecheX86.F2.Prove.Kept.WcoreGet.res_hit rfl hp
    have hd : dec32 (ConLecheX86.F2.Prove.Kept.WcoreGet.plain (wgArgs K F x false h)) =
        some (ConLecheX86.F2.Prove.Kept.WcoreGet.plain (wgArgs K F x false h)) := by
      unfold dec32
      rw [if_neg hp]
    rw [hres, hd] at hval
    refine ⟨?_, probe_live (K.live hkept) (llive_get K hkept) hval.symm⟩
    show probeU fe false .whnfCore h σ = _
    rw [hrun, ← hval]
  · intro hp hn0
    have hres : ConLecheX86.F2.Prove.Kept.WcoreGet.res (wgArgs K F x false h) = 0 :=
      ConLecheX86.F2.Prove.Kept.WcoreGet.res_zero rfl hp hn0
    rw [hres] at hval
    show probeU fe false .whnfCore h σ = _
    rw [hrun, ← hval]
    rfl

end ConLecheX86.F2.Compose.Bridge.Kept
