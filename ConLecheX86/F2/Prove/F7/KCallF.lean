import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable (V : KView) [XHost]

/-- **The knot form with a fact about the view and the state at the call** (see the module doc). -/
def rmCF {α β : Type} (sig : KSig α β) (xi : α → KImg V → Prop) (xf : α → EnvV → RState → Prop)
    (m : α → EnvV → Bool → RM β) (n : Nat) : Contract (KArgs V α) :=
  { rmCX V sig xi m n with args := fun a t => (rmCX V sig xi m n).args a t ∧ xf a.a a.fe a.σ }

/-- **THE CALL RULE OF `rmCF`**: `wpS_callKX` with the caller's fact `xf y.a y.fe y.σ` about the view. -/
theorem wpS_callKF {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : KSig β γ} {xi : β → KImg V → Prop} {xf : β → EnvV → RState → Prop}
    {m : β → EnvV → Bool → RM γ} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmCF V sig xi xf m n).Meets 0 f) (y : KArgs V β)
    (hmem : P ⊢ KAt V y y.x y.φ (sig.xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem) (hxi : xi y.a y.x) (hxf : xf y.a y.fe y.σ)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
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
      ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sig.xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [KAt]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩, hxi⟩, hxf⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [rmCF, rmCX, rmC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hext_pk⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hext_pk mm ⟨hh, ?_, hh2⟩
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

/-- `xcallKF2 hc with y (frame := f)`: a call to a function in the form `rmCF` (`wpS_callKF`); the goals left are
`wpS_callKF`'s, named by its hypotheses (`?hxi` the image fact, `?hxf` the view fact). -/
syntax "xcallKF2 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKF2 $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F7.wpS_callKF _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxi ?hxf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.F2.Prove.F7
