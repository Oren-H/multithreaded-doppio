import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KSig KnotWords)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

variable (V : KView) [XHost]

/-- **The knot form with a fact at the entry and a fact at the return.** -/
def rmCQ {α β : Type} (sig : KSig α β) (pf : EnvV → RState → KImg V → α → Prop) (qf : α → RState → KImg V → Nat → β → RState → KImg V → Nat → Prop)
    (m : α → EnvV → Bool → RM β) (n : Nat) : Contract (KArgs V α) :=
  { rmC V sig m n with
    args := fun a t => (rmC V sig m n).args a t ∧ pf a.fe a.σ a.x a.a
    post := fun a t s => ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
      ⌜(m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
        a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ KPadsKept a.σ.store σ'.store a.x.img x'.img) ∧ qf a.a a.σ a.x a.φ v σ' x' φ'⌝ ∗
      (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ sig.xcells a.a ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

/-- **The call rule of `rmCQ`**: `wpS_callK` with the caller's fact and what the return says. -/
theorem wpS_callQ {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ConLecheX86.Prove.F7.KSig β γ} {pf : EnvV → RState → KImg V → β → Prop}
    {qf : β → RState → KImg V → Nat → γ → RState → KImg V → Nat → Prop}
    {m : β → EnvV → Bool → RM γ} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmCQ V sig pf qf m n).Meets 0 f) (y : KArgs V β)
    (hmem : P ⊢ KAt V y y.x y.φ (sig.xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem) (hpf : pf y.fe y.σ y.x y.a)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ ConLecheX86.Prove.F7.fuelTop)
    (hlo : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ →
      ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → qf y.a y.σ y.x y.φ v σ' x' φ' →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' (sig.xcells y.a) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F7.callEntry_rsp s 0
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
      ((ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
        sig.xcells y.a ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [KAt]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩, hpf⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [rmCQ, rmC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hm, hres, hrep', hgeom, hext, hφ, hpads⟩, hq⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hpads hq mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨hacc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end ConLecheX86.F2.Prove.Head
