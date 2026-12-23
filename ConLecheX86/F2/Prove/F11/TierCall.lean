import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.TierCall

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

variable (T : TierI) [XHost]

/-- The caller's assertion at a call of an F11 function: the reduction state at the ghost `y`'s registers, the
image `x`, the fuel `φ`, the room's top `rt`, the callee's argument cells `xc`, the stack area up to `r`, a frame. -/
def IAt {β : Type} (y : IArgs T β) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (xc : SepProp) (r : BitVec 64)
    (F : SepProp) : SepProp :=
  KCells T.V y.S y.B x ∗ KnotWords y.S y.lim φ false ∗ IbRoom y.S y.rb rt y.rl ∗ xc ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗ F

/-- **THE CALL RULE OF THE F11 FORM.** -/
theorem wpS_callI {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ibC T sig m).Meets 0 f) (y : IArgs T β)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (sig.xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      m y.a y.fe y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      KRep T.V (sig.view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt' (sig.xcells y.a ∗ sig.out y.a v (afterCall s s').noMem y.rt rt')
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗ sig.xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [IAt]
    rw [hsplit]
    xent
  ·
    refine ⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    delta ibC at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hext_pk, hrt, hroom'⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hext_pk hrt hroom' mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

theorem wpS_callIW {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {wpre : β → SepProp} {m : β → EnvV → RM γ} {wargs : IArgs T β → Prop}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ibWC T sig wpre m wargs).Meets 0 f) (y : IArgs T β)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (sig.xcells y.a ∗ wpre y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl) (hw : wargs y)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      m y.a y.fe y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      KRep T.V (sig.view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt' (sig.xcells y.a ∗ sig.out y.a v (afterCall s s').noMem y.rt rt')
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (sig.xcells y.a ∗ wpre y.a) ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [IAt]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩, hw⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    delta ibWC ibC at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hext_pk, hrt, hroom'⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hext_pk hrt hroom' mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]; delta Reg64s.get64
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

macro_rules
  | `(tactic| xcallI $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.wpS_callI _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.F2.Prove.F11
