import ConLecheX86.F2.Prove.Head.WmHeadBase
import ConLecheX86.F2.Prove.Head.WmHeadArg
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.KCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resH)
open ConLecheX86.Prove.F7.WhnfCore (MA)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.WhnfCore (mkAppNK)

namespace ConLecheX86.F2.Prove.Head.WmHead

section

variable [XHost] {W : KView} {n : Nat} {y : KArgs (KView.withEnv W) HA} {t : MachineData} {b : BitVec 64} {g : HG W} {s : MachineData} {R : SepProp} {ra : Int64}

/-- The frame at the state behind a call. -/
abbrev HG.step (g : HG W) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat) : HG W := { g with σ := σ', x := x', φ := φ' }

/-- **A call from the frame.** -/
theorem wpS_callH {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {f : Int64}
    {β γ : Type} {sig : KSig β γ} {m : β → EnvV → Bool → RM γ} {N : Nat} {X : SepProp}
    (hC : Core n y t b g s)
    (htgt : ∀ mm, SepProp.Satisfies (HMem y R ra t b g) mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmC (KView.withEnv W) sig m N).Meets 0 f) (a : β) (hX : Loc b y.a.d g = sig.xcells a ∗ X)
    (hregs : sig.regs g.σ a (callEntry s 0).noMem) (hN : g.φ ≤ N) (hneed : sig.need + 144 ≤ hNeed) (hxacc : sig.xacc a)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat), m a y.fe y.e g.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      Core n y t b (g.step σ' x' φ') (afterCall s s') → g.σ.store.Ext σ'.store →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (HMem y R ra t b (g.step σ' x' φ'))))
    (hend : ∀ (ra' a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra').noMem a' s'.noMem → (s'.dmem ⊨ SepProp.anyHeap ∗ R) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies (HMem y R ra t b g)) := by
  have hF := hC.facts
  have hN' : hNeed = 131072 := rfl
  refine ConLecheX86.F2.Prove.F7.wpS_callK (KView.withEnv W) (F := X ∗ Saved ra t ∗ R) htgt hc { y with x := g.x, σ := g.σ, φ := g.φ, a := a } ?_ hF.h14 hF.h15 hregs hC.rep hN hF.ftop
    hC.ent.slack ?_ hF.acc hxacc hF.area hF.al hC.df ?_ ?_
  · simp only [HMem, KAt]
    rw [hX, hC.rsp]
    xent
  · have := hF.low
    show y.lo.toNat + sig.need + 8 ≤ _
    omega
  · intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    refine wp_ent ?_ (hret s' v σ' x' φ' h1 h2 (hC.move h3 h4 (.of_ext h5) h6 h7 ⟨hC.l16, hC.l32, hC.l48⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩) h5)
    have hX' : Loc b y.a.d (g.step σ' x' φ') = sig.xcells a ∗ X := hX
    simp only [HMem, KAt]
    rw [hX', hC.rsp]
    xent
  · intro ra' a' s' hg hm
    exact hend ra' a' s' hg (Satisfies.mono (by
      refine SepProp.entails_trans (Q := (anyHeap ∗ X ∗ Saved ra t) ∗ R) (by xent) (sepConj_mono_left (entails_anyHeap _))) hm)

omit [XHost] in
/-- A piece of the arguments in the frame's units. -/
theorem piece_units {L : List (BitVec 32)} {as : List Handle} {p c : Nat} (haw : L.drop (8 - as.length) = as.map (BitVec.ofNat 32)) :
    (L.drop (8 - as.length + p)).take c = ((as.drop p).take c).map (BitVec.ofNat 32) := by
  rw [← List.drop_drop, haw, List.map_take, List.map_drop]

/-- **`mk_app_n` on the `c` arguments from the place `p` on.** -/
theorem wpS_mkn {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {f : Int64} {nm : Nat}
    (hC : Core n y t b g s)
    (htgt : ∀ mm, SepProp.Satisfies (HMem y R ra t b g) mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hmk : (mkAppNK W nm).Meets 0 f) (hnm : nm + 144 ≤ hNeed) {as : List Handle} (hA : Args b g as) {p c : Nat} (hpc : p + c ≤ as.length) {e : Handle} (hle : LiveE g.σ.store e)
    (hdi : s.regs.rdi.toBitVec.toNat = e) (hsi : s.regs.rsi.toBitVec = argAt b (as.length - p)) (hdx : s.regs.rdx.toBitVec.toNat = 0) (hcx : s.regs.rcx.toBitVec.toNat = c)
    (hret : ∀ (s' : MachineData) (v : Handle) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat), Red.mkAppRangeF2 e ((as.drop p).take c).toArray 0 c g.σ = .ok (v, σ') →
      s'.regs.rax.toBitVec.toNat = v → LiveE σ'.store v → Core n y t b (g.step σ' x' φ') (afterCall s s') → g.σ.store.Ext σ'.store →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (HMem y R ra t b (g.step σ' x' φ'))))
    (hend : ∀ (ra' a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra').noMem a' s'.noMem → (s'.dmem ⊨ SepProp.anyHeap ∗ R) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies (HMem y R ra t b g)) := by
  have hF := hC.facts
  have h8 := hA.le8
  have hl := hC.l48
  have hT := t.regs.rsp.toBitVec.isLt
  have htop := hF.top
  have hbase : b + 48#64 + BitVec.ofNat 64 (4 * (8 - as.length + p)) = argAt b (as.length - p) := by
    unfold argAt
    rw [show 80 - 4 * (as.length - p) = 48 + 4 * (8 - as.length + p) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
  have hbN : (argAt b (as.length - p)).toNat = b.toNat + (80 - 4 * (as.length - p)) := by
    unfold argAt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlen : (((as.drop p).take c).map (BitVec.ofNat 32)).length = c := by
    rw [List.length_map, List.length_take, List.length_drop]; omega
  have hlive : ∀ a ∈ (as.drop p).take c, LiveE g.σ.store a := fun a ha => hA.live a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
  have h32 : ∀ a ∈ (as.drop p).take c, a < 2 ^ 32 := fun a ha => (hlive a ha).lt32 hC.rep.1.wf
  have hargs : (((as.drop p).take c).map (BitVec.ofNat 32)).map BitVec.toNat = (as.drop p).take c := ConLecheX86.F2.Prove.F7.Infer.Body.App.map_toNat_ofNat32 h32
  have hs1 := split32 (b + 48#64) g.L48 (8 - as.length + p) (by omega)
  have hs2 := split32 (b + 48#64 + BitVec.ofNat 64 (4 * (8 - as.length + p))) (g.L48.drop (8 - as.length + p)) c (by rw [List.length_drop]; omega)
  rw [piece_units hA.aw, hbase] at hs2
  rw [hbase, hs2] at hs1
  refine wpS_callH hC htgt hmk (⟨e, argAt b (as.length - p), ((as.drop p).take c).map (BitVec.ofNat 32), 0, c⟩ : MA)
    (X := (b ↦₆₄ BitVec.ofNat 64 y.a.d) ∗ ((b + 8#64) ↦₆₄ g.w8) ∗ X86WP.Heap.pointsToWords32 (b + 16#64) g.L16 ∗ X86WP.Heap.pointsToWords32 (b + 32#64) g.L32 ∗
      (X86WP.Heap.pointsToWords32 (b + 48#64) (g.L48.take (8 - as.length + p)) ∗
        X86WP.Heap.pointsToWords32 (argAt b (as.length - p) + BitVec.ofNat 64 (4 * c)) ((g.L48.drop (8 - as.length + p)).drop c)) ∗
      ((b + 80#64) ↦₆₄ g.w80) ∗ ((b + 88#64) ↦₆₄ g.w88) ∗ memRegion (b + 96#64) 8) ?_ ?_ hF.ftop hnm ?_ ?_ hend
  · have hx : MA.xcells ⟨e, argAt b (as.length - p), ((as.drop p).take c).map (BitVec.ofNat 32), 0, c⟩ =
        X86WP.Heap.pointsToWords32 (argAt b (as.length - p)) (((as.drop p).take c).map (BitVec.ofNat 32)) := by
      delta MA.xcells
      exact (ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Loop.words32_heap _ _).symm
    unfold Loc
    rw [hs1]
    dsimp only
    rw [hx]
    ac_rfl
  · refine ⟨hdi, hsi, hdx, hcx, Nat.zero_le _, Nat.le_of_eq hlen.symm, ?_, hle, fun v hv => ?_⟩
    · show (argAt b (as.length - p)).toNat + 4 * _ < 2 ^ 64
      rw [hbN, hlen]; omega
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]; exact hlive a ha
  · show RdOK (argAt b (as.length - p)) (4 * _)
    rw [hlen]
    refine RdOK.within_wr hF.fr ?_
    unfold argAt
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
  · intro s' v σ' x' φ' h1 h2 h3 h4
    have h1' : Red.mkAppRangeF2 e ((((as.drop p).take c).map (BitVec.ofNat 32)).map BitVec.toNat).toArray 0 c g.σ = .ok (v, σ') := h1
    rw [hargs] at h1'
    exact hret s' v σ' x' φ' h1' h2.1 h2.2 h3 h4

end

end ConLecheX86.F2.Prove.Head.WmHead
